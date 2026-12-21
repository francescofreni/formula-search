"""ADMG input: the graph layer, the lifted procedures, completeness and numerical soundness."""

import hashlib
import json
import random
from pathlib import Path

import pytest

from id_formulas import (
    ADMG,
    DAG,
    HedgeError,
    PROCEDURE_RUNNERS,
    admg_projection,
    as_graph,
    identify,
    identify_effect,
    latent_projection,
    projection_by_paths,
)
from id_formulas.numeric import CausalBayesNet, random_admg, random_dag

BOW = ADMG(["T", "Y"], [("T", "Y")], [("T", "Y")])
FRONT_DOOR = ADMG(["T", "M", "Y"], [("T", "M"), ("M", "Y")], [("T", "Y")])
NAPKIN = ADMG(["W", "Z", "X", "Y"], [("W", "Z"), ("Z", "X"), ("X", "Y")], [("W", "X"), ("W", "Y")])
VERMA = ADMG(["A", "B", "C", "D"], [("A", "B"), ("B", "C"), ("C", "D")], [("A", "C"), ("B", "D")])
ORIGINAL = ["g_formula", "backdoor_adjustment", "complete_adjustment", "frontdoor_adjustment", "id_projection"]


def assert_sound(g, t, y, seed=0, sizes=2):
    """Every formula equals P(y | do(t)) of a random model on the canonical DAG of ``g``."""
    dag, _ = g.canonical_dag()
    model = CausalBayesNet.random(dag, sizes, seed=seed)
    joint = model.joint(observed=g.nodes)
    reg = identify(g, t, y)
    for t_val in model.domains[t]:
        truth = model.interventional(t, t_val, y)
        for rec in reg:
            for y_val, p in truth.items():
                assert rec.evaluate(joint, t_val, y_val) == pytest.approx(p, abs=1e-10), (rec.procedures, rec.formula_display)
    return reg


# ------------------------------------------------------------------ graph layer


def test_canonical_dag_adds_one_latent_per_bidirected_edge():
    dag, latents = NAPKIN.canonical_dag()
    assert latents == {"U[W,X]", "U[W,Y]"}
    assert dag.parents("X") == {"Z", "U[W,X]"} and dag.children("U[W,Y]") == {"W", "Y"}
    assert latent_projection(dag, NAPKIN.nodes) == NAPKIN


def test_canonical_latent_names_avoid_collisions():
    g = ADMG(["A", "B", "U[A,B]"], [], [("A", "B")])
    dag, latents = g.canonical_dag()
    assert latents == {"U[A,B]'"} and "U[A,B]" in dag.nodes


def test_m_separation():
    assert not FRONT_DOOR.m_separated({"T"}, {"Y"}, {"M"})
    assert FRONT_DOOR.m_separated({"M"}, {"Y"}, {"T"}) is False
    g = ADMG(["A", "B", "C"], [], [("A", "B"), ("B", "C")])
    assert g.m_separated({"A"}, {"C"}) and not g.m_separated({"A"}, {"C"}, {"B"})


def test_districts_descendants_and_as_graph():
    assert VERMA.district_of("A") == {"A", "C"} and VERMA.descendants("B") == {"B", "C", "D"}
    assert as_graph(VERMA) is VERMA
    assert isinstance(as_graph([("A", "B")]), DAG)
    assert not FRONT_DOOR.is_dag and ADMG.from_dag(DAG([("A", "B")])).is_dag


@pytest.mark.parametrize("seed", range(20))
def test_admg_projection_matches_path_definition(seed):
    rng = random.Random(seed)
    g = random_admg(rng.randint(3, 6), 0.4, 0.3, seed=seed)
    observed = set(rng.sample(list(g.nodes), rng.randint(1, len(g.nodes))))
    assert admg_projection(g, observed) == projection_by_paths(g.canonical_dag()[0], observed)


# ------------------------------------------------------------------ lifted procedures


def test_bow_is_not_identifiable():
    reg = identify(BOW, "T", "Y")
    assert len(reg) == 0
    assert reg.metadata["g_formula"]["applicable"] is False
    assert reg.metadata["id_projection"]["non_identifiable"]


def test_front_door_admg():
    reg = assert_sound(FRONT_DOOR, "T", "Y")
    fd = next(r for r in reg if "frontdoor_adjustment" in r.procedures)
    assert fd.formula_display == "Σ_{m} P(m | t) [Σ_{t'} P(t') P(y | t', m)]"
    assert fd.procedures == ["frontdoor_adjustment", "id_projection", "tian_identify", "primal_fixability", "conditional_frontdoor"]
    assert reg.backdoor_sets == [] and reg.complete_adjustment_sets == []


def test_backdoor_through_a_confounded_covariate():
    # T <- Z <-> Y: Z blocks the back-door path T <- Z <- U -> Y.
    g = ADMG(["Z", "T", "Y"], [("Z", "T"), ("T", "Y")], [("Z", "Y")])
    reg = assert_sound(g, "T", "Y")
    assert reg.backdoor_sets == [frozenset({"Z"})]
    assert reg.complete_adjustment_sets == [frozenset({"Z"})]


def test_candidates_are_observed_nodes_only():
    g = ADMG(["T", "Y"], [("T", "Y")], [("T", "Y")])
    reg = identify(g, "T", "Y", procedures=["backdoor_adjustment", "complete_adjustment"])
    assert reg.metadata["backdoor"]["eligible_covariates"] == []
    assert reg.metadata["complete_adjustment"]["eligible_covariates"] == []


def test_admg_without_bidirected_edges_matches_the_dag():
    for seed in range(10):
        dag = random_dag(5, 0.5, seed=seed)
        t, y = dag.nodes[0], dag.nodes[-1]
        a = identify(dag, t, y)
        b = identify(ADMG.from_dag(dag), t, y)
        assert [r.formula_id for r in a] == [r.formula_id for r in b]
        assert [r.procedures for r in a] == [r.procedures for r in b]


def test_queries_record_the_admg():
    reg = identify(FRONT_DOOR, "T", "Y")
    assert reg.query.graph == FRONT_DOOR
    assert reg.query.to_dict()["graph"]["bidirected"] == [["T", "Y"]]
    json.loads(reg.to_json())


# ------------------------------------------------------------------ DAG regression


def test_original_procedures_unchanged_on_dags():
    """The five original procedures reproduce, byte for byte, their output before ADMG support.

    The snapshot hashes ``registry.to_dict()`` with each record's references removed.
    """
    cases = json.loads((Path(__file__).parent / "data" / "dag_regression.json").read_text())
    assert len(cases) == 180
    for case in cases:
        seed = case["seed"]
        g = random_dag(3 + seed % 5, [0.3, 0.5, 0.7][seed % 3], seed=seed)
        d = identify(g, case["treatment"], case["outcome"], procedures=ORIGINAL).to_dict()
        for r in d["formulas"]:
            del r["references"]
        assert [r["formula_id"] for r in d["formulas"]] == case["formula_ids"]
        text = json.dumps(d, sort_keys=True, ensure_ascii=False)
        assert hashlib.sha256(text.encode()).hexdigest() == case["sha256"], case


# ------------------------------------------------------------------ completeness and soundness


@pytest.mark.parametrize("name, g, t, y", [
    ("napkin", NAPKIN, "X", "Y"),
    ("verma", VERMA, "A", "D"),
    ("front_door", FRONT_DOOR, "T", "Y"),
])
def test_named_graphs_sound(name, g, t, y):
    reg = assert_sound(g, t, y, seed=3)
    assert len(reg) > 0


def _random_query(seed):
    rng = random.Random(seed)
    g = random_admg(rng.randint(3, 5), rng.choice([0.3, 0.5, 0.7]), rng.choice([0.1, 0.25, 0.4]), seed=seed)
    i, j = sorted(rng.sample(range(len(g.nodes)), 2))
    t, y = (g.nodes[i], g.nodes[j]) if rng.random() < 0.85 else (g.nodes[j], g.nodes[i])
    return g, t, y


@pytest.mark.parametrize("seed", range(60))
def test_random_admgs_sound_and_complete(seed):
    g, t, y = _random_query(seed)
    reg = assert_sound(g, t, y, seed=seed)
    try:
        identify_effect(t, y, g, g.topological_order)
        identifiable = True
    except HedgeError:
        identifiable = False
    assert (len(reg) > 0) == identifiable
    for procedure in ("tian_identify", "nested_fixing"):
        assert bool(reg.by_procedure(procedure)) == identifiable, procedure
    assert reg.metadata["procedures"] == list(PROCEDURE_RUNNERS)
