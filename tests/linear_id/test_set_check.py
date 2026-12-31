"""Formulas and criteria whose summed roles are sets of variables."""

import random

import pytest
from id_formulas.expressions import render

from discovery.loop import criterion_lang, lean
from discovery.terms import Term, formula
from experiments.linear_id_nontrivial import set_exhaustive
from experiments.linear_id_nontrivial.set_check import (
    bind_sets,
    canonical,
    graph_keys,
    latent_parents,
    members,
    parameters,
    valid,
)
from linear_id.admg import ADMG
from linear_id.latent import latent_model

BACKDOOR = Term(("B",), (("B", ()), ("Y", ("B", "T"))))


def dsep(x: str, z: str, s: str, under: str = "") -> dict[str, object]:
    return {
        "op": "dsep",
        "bar": [],
        "under": list(under),
        "x": list(x),
        "z": list(z),
        "s": list(s),
    }


# Roles t, y, a: the adjustment set. The back-door criterion, and when a
# variable b of the set is redundant.
CRITERION = {
    "op": "and",
    "args": [
        {
            "op": "not",
            "arg": {"op": "anc", "bar": [], "under": [], "u": "t", "v": "a"},
        },
        dsep("t", "y", "a", under="t"),
    ],
}
DROPS = [{"op": "or", "args": [dsep("y", "b", "at"), dsep("t", "b", "a")]}]


def graph(key: str, size: int) -> ADMG:
    nodes = ("T", "Y", *members((0, size))["B"])
    return ADMG.from_key(nodes, key)


def holds(g: ADMG, size: int, pruned: bool) -> bool:
    parents = latent_parents(g)
    binding = {"t": ("T",), "y": ("Y",), "a": members((0, size))["B"]}
    if pruned:
        return criterion_lang.holds_pruned(CRITERION, DROPS, parents, binding)
    return criterion_lang.holds_sets(CRITERION, parents, binding)


def test_bind_sets_uses_joint_conditionals() -> None:
    expr = bind_sets(BACKDOOR.expr(), {"B": ("B1", "B2")})
    assert render(expr) == "Σ_{b1, b2} P(b1, b2) P(y | b1, b2, t)"
    data = expr.to_dict()
    assert sorted(data["over"]) == ["B1", "B2"]
    empty = bind_sets(BACKDOOR.expr(), {"B": ()})
    assert empty.to_dict()["given"] == ["T"]


def test_redundant_descendant_of_the_treatment() -> None:
    """In Z -> T, Z -> Y, T -> Y, T -> W, the set {Z, W} is valid, fails the
    back-door criterion, and passes once W is removed."""
    g = graph("B1>T,B1>Y,T>B2,T>Y|", 2)
    assert valid(bind_sets(BACKDOOR.expr(), {"B": ("B1", "B2")}), g)
    assert not holds(g, 2, pruned=False)
    assert holds(g, 2, pruned=True)


def test_collider_path_opened_by_two_variables() -> None:
    """T <-> B1 <-> B2 <-> Y: either variable alone is fine, both are not."""
    g = graph("|B1-B2,B1-T,B2-Y", 2)
    expr = bind_sets(BACKDOOR.expr(), {"B": ("B1", "B2")})
    assert not valid(expr, g)
    assert not holds(g, 2, pruned=True)
    for one in ("B1", "B2"):
        assert valid(bind_sets(BACKDOOR.expr(), {"B": (one,)}), g)


def test_variables_leave_in_order() -> None:
    """T -> B1 -> B2 <- Y needs two removals, for different reasons."""
    g = graph("B1>B2,T>B1,Y>B2|", 2)
    assert valid(bind_sets(BACKDOOR.expr(), {"B": ("B1", "B2")}), g)
    assert holds(g, 2, pruned=True)


def test_back_door_with_removals_is_complete_adjustment() -> None:
    expr = bind_sets(BACKDOOR.expr(), members((0, 2)))
    keys = graph_keys("dags", (0, 2), 0, 0)
    for key in keys:
        g = graph(key, 2)
        assert holds(g, 2, pruned=True) == valid(expr, g), key


def test_canonical_merges_renamings() -> None:
    a = ADMG.from_key(("T", "Y", "B1", "B2"), "B1>T|B2-Y")
    b = ADMG.from_key(("T", "Y", "B1", "B2"), "B2>T|B1-Y")
    assert canonical(a, (0, 2)) == canonical(b, (0, 2))


def test_one_variable_per_role_is_the_single_criterion() -> None:
    rng = random.Random(0)
    roles = ("t", "y", "a", "b")
    names = dict(zip(roles, ("T", "Y", "A1", "B1"), strict=True))
    for _ in range(300):
        parents = {
            v: frozenset(
                u for u in list(names.values())[:i] if rng.random() < 0.5
            )
            for i, v in enumerate(names.values())
        }
        x, z, *rest = rng.sample(roles, 4)
        s = rest[: rng.randint(0, 2)]
        for crit in (
            dsep(x, z, "".join(s), under=rng.choice(roles)),
            {"op": "anc", "bar": s, "under": [], "u": x, "v": z},
        ):
            single = criterion_lang.holds(crit, parents, names)
            sets = {r: (v,) for r, v in names.items()}
            assert criterion_lang.holds_sets(crit, parents, sets) == single


def test_empty_role() -> None:
    parents = {v: frozenset[str]() for v in "TY"}
    sets = {"t": ("T",), "y": ("Y",), "a": ()}
    anc = {"op": "anc", "bar": [], "under": [], "u": "t", "v": "a"}
    assert not criterion_lang.holds_sets(anc, parents, sets)
    assert criterion_lang.holds_sets(dsep("t", "a", ""), parents, sets)


def test_set_statement_text() -> None:
    term = Term(("A",), (("A", ()), ("Y", ("A", "T"))))
    text = lean.assemble(
        "Shape99", term, CRITERION, "sufficient", "BODY\n", drops=DROPS
    )
    assert "import IdTheory.SetFormula" in text
    assert "def D : Fin 1 → Crit 4 := ![" in text
    assert "Formula.SetSufficient" in text and "of_pruned" in text
    assert "(IdTheory.Crit.pruned" in text
    necessary = lean.footer("Shape99", "necessary", term, sets=True)
    assert "SetNecessaryMixed" in necessary and "of_pruned" not in necessary
    with pytest.raises(ValueError, match="one removal criterion"):
        lean.header("Shape99", term, CRITERION, drops=[*DROPS, *DROPS])


def cancel(
    when: dict[str, object], then: dict[str, object]
) -> dict[str, object]:
    """A cancelling factor of the second role whose variables may always
    leave the outcome factor."""
    always, never = {"op": "true"}, {"op": "not", "arg": {"op": "true"}}
    return {
        "parts": [1],
        "when": when,
        "leave": never,
        "drops": [[never, never, always], [never, never, always]],
        "then": [
            {"criterion": then, "drops": [never, never]},
            {"criterion": never, "drops": [never, never]},
        ],
    }


def test_cancelling_factor() -> None:
    """The shared part {B2} leaves, and the criterion holds for B1 alone."""
    never = {"op": "not", "arg": {"op": "true"}}
    rule = cancel(dsep("t", "b", "c"), dsep("t", "b", ""))
    sets = {"t": ("T",), "y": ("Y",), "a": (), "b": ("B1", "B2")}
    none = frozenset[str]()
    chain = {
        "T": none,
        "Y": none,
        "B1": none,
        "B2": frozenset({"T"}),
    }
    drops = [never, never]
    assert not criterion_lang.holds_pruned(never, drops, chain, sets)
    assert criterion_lang.holds_pruned(never, drops, chain, sets, rule)
    tied = {**chain, "B1": frozenset({"T"})}
    # All of B may be shared; without that part no condition is left to fail.
    assert criterion_lang.holds_pruned(never, drops, tied, sets, rule)
    closed = {**rule, "when": never}
    assert not criterion_lang.holds_pruned(never, drops, chain, sets, closed)
    stuck = {**rule, "drops": [[never] * 3, [never] * 3]}
    late = {**stuck, "when": {"op": "true"}}
    assert not criterion_lang.holds_pruned(never, drops, tied, sets, late)


def test_cancelling_factor_statement() -> None:
    term = Term(("A", "B"), (("A", ()), ("B", ()), ("Y", ("A", "B"))))
    crit = dsep("t", "y", "ab", under="t")
    drops = [dsep("y", "c", "ab"), dsep("y", "c", "ab")]
    rule = cancel(dsep("t", "b", "c"), crit)
    text = lean.assemble(
        "Shape99", term, crit, "necessary", "BODY\n", drops=drops, cancel=rule
    )
    assert "import IdTheory.SetCancel" in text
    assert "GraphCond.cancel 1 W L D₁ D₂" in text
    assert "SetNecessaryMixed IdTheory.Discovered.Shape99.F" in text
    assert "Shape99.H :=" in text and "Shape99.D)" not in text
    bad = {**rule, "drops": [[crit], [crit]]}
    with pytest.raises(ValueError, match="every role"):
        lean.header("Shape99", term, crit, drops=drops, cancel=bad)


def test_large_models_are_undecided() -> None:
    """Counting parameters agrees with the model, and a graph that needs a
    huge model is reported as undecided instead of being built."""
    small = graph("B1>T|B1-B2,B1-T,B2-Y", 2)
    for states in (2, 3):
        model = latent_model(small.mixed(), None, states)
        assert parameters(small, states) == len(model.parameters)
    nodes = ("T", "Y", "A1", "A2", "A3", "B1")
    big = ADMG.from_key(nodes, "T>A1|A1-A2,A1-A3,A1-T,A2-B1,A2-Y")
    term = Term(
        ("A", "B"),
        (("A", ("B", "T")), ("B", ()), ("Y", ("A", "T"))),
    )
    expr = bind_sets(term.expr(), {"A": ("A1", "A2", "A3"), "B": ("B1",)})
    assert parameters(big, 34) > 50_000
    assert valid(expr, big) is None


def test_step_to_a_simpler_formula() -> None:
    """A part of one role becomes a role of its own, and the roles are
    regrouped before the condition of the simpler formula is read."""
    never = {"op": "not", "arg": {"op": "true"}}
    then = {
        "shape": "simpler",
        "criterion": dsep("t", "b", ""),
        "drops": [never, never],
    }
    step = {
        "parts": [1],
        "when": dsep("t", "c", ""),
        "roles": [["a", "b"], ["c"]],
        "then": then,
    }
    sets = {"t": ("T",), "y": ("Y",), "a": (), "b": ("B1", "B2")}
    none = frozenset[str]()
    tied = {"T": none, "Y": none, "B1": frozenset({"T"}), "B2": none}
    condition = {"criterion": never, "drops": [never, never]}
    assert not criterion_lang.holds_condition(condition, tied, sets)
    # The part {B2}, or none, takes the place of b in the simpler formula.
    assert criterion_lang.holds_condition(
        {**condition, "via": [step]}, tied, sets
    )
    closed = {**step, "when": never}
    assert not criterion_lang.holds_condition(
        {**condition, "via": [closed]}, tied, sets
    )


def test_step_statement_text() -> None:
    term = Term(("A", "B"), (("A", ()), ("B", ()), ("Y", ("A", "B"))))
    crit = dsep("t", "y", "ab", under="t")
    drops = [dsep("y", "c", "ab"), dsep("y", "c", "ab")]
    then = {"shape": "simpler", "criterion": crit, "drops": drops}
    via = [
        {"parts": [], "when": crit, "roles": [["a"], ["b"]], "then": then},
        {
            "parts": [0, 1],
            "when": dsep("c", "d", ""),
            "roles": [["a", "c"], ["d"]],
            "then": {
                **then,
                "via": [
                    {
                        "parts": [],
                        "when": crit,
                        "roles": [["a"], []],
                        "then": then,
                    }
                ],
            },
        },
    ]
    text = lean.header("Shape99", term, crit, drops=drops, via=via)
    assert "import IdTheory.SetVia" in text
    assert "GraphCond.viaWhole W_1 ![[0], [1], [2], [3]]" in text
    assert "GraphCond.viaTwo 0 1 W_2 ![[0], [1], [2, 4], [5]] H_2" in text
    assert "GraphCond.viaWhole W_2_1 ![[0], [1], [2], []]" in text


def test_exhaustive_agrees_with_the_exact_test() -> None:
    """All DAGs with one variable in the set, and a sample with three."""
    data = {
        "term": {"summed": ["B"], "factors": [["B", []], ["Y", ["B", "T"]]]},
    }
    expr = bind_sets(formula(data["term"]), {"B": ("B1", "B2")})
    nodes = ("T", "Y", "B1", "B2")
    codes = set_exhaustive.all_dags(4)
    assert len(codes) == 543
    ok = set_exhaustive.agrees(
        expr.to_dict(), codes, nodes, set_exhaustive.tables(0, 4)
    )
    for code, numeric in zip(codes.tolist(), ok.tolist(), strict=True):
        key = set_exhaustive.key(code, nodes)
        assert valid(expr, ADMG.from_key(nodes, key)) == numeric, key


def test_classes_and_samples() -> None:
    # Burnside: a swap of two variables fixes 25 DAGs, those over three nodes.
    for sizes, count in (((1, 1), 543), ((2, 0), (543 + 25) // 2)):
        codes = set_exhaustive.classes(sizes)
        assert len(codes) == count
    sample = set_exhaustive.random_dags(5, 200, 0)
    known = set(set_exhaustive.all_dags(5).tolist())
    assert set(sample.tolist()) <= known and len(known) == 29281


def _chain(leaves_together: bool) -> bool:
    """Formula 25 on a graph where B1, B3 read the treatment or A, in turn:
    B2 and B3 depend on the outcome, B1 on the treatment."""
    never = {"op": "not", "arg": {"op": "true"}}
    rule = {
        "op": "or",
        "args": [
            dsep("e", "at", "cbd"),
            {
                "op": "and",
                "args": [dsep("e", "c", "abtd"), dsep("e", "y", "btd")],
            },
        ],
    }
    step = {
        "parts": [0, 1],
        "when": dsep("c", "ab", "t"),
        "role": "d",
        "rule": rule,
    }
    empty = {
        "op": "not",
        "arg": {"op": "anc", "bar": [], "under": [], "u": "b", "v": "b"},
    }
    condition = {
        "criterion": empty,
        "drops": [never, never],
        **({"joint": [step]} if leaves_together else {}),
    }
    parents = {
        "T": frozenset[str](),
        "A1": frozenset({"T"}),
        "Y": frozenset({"A1"}),
        "B2": frozenset({"Y"}),
        "B1": frozenset({"B2", "T"}),
        "B3": frozenset({"B1", "Y"}),
    }
    sets = {"t": ("T",), "y": ("Y",), "a": ("A1",), "b": ("B1", "B2", "B3")}
    return criterion_lang.holds_condition(condition, parents, sets)


def test_parts_leave_together_in_alternating_order() -> None:
    assert _chain(leaves_together=True)
    assert not _chain(leaves_together=False)


def test_step_with_a_role_that_is_emptied() -> None:
    """The step holds when every variable of b leaves by its rule."""
    never = {"op": "not", "arg": {"op": "true"}}
    then = {
        "shape": "simpler",
        "criterion": {"op": "true"},
        "drops": [never, never],
    }
    step = {
        "parts": [],
        "when": {"op": "true"},
        "role": "b",
        "rule": dsep("c", "t", "b"),
        "roles": [["a"], ["b"]],
        "then": then,
    }
    condition = {
        "criterion": never,
        "drops": [never, never],
        "via": [step],
    }
    sets = {"t": ("T",), "y": ("Y",), "a": (), "b": ("B1", "B2")}
    none = frozenset[str]()
    chain = {
        "T": none,
        "Y": none,
        "B1": frozenset({"T"}),
        "B2": frozenset({"B1"}),
    }
    # B2 is separated from T given B1, but B1 never is.
    assert not criterion_lang.holds_condition(condition, chain, sets)
    free = {**chain, "B1": none}
    assert criterion_lang.holds_condition(condition, free, sets)


def test_joint_statement_text() -> None:
    term = Term(("A", "B"), (("A", ()), ("B", ()), ("Y", ("A", "B"))))
    crit = dsep("t", "y", "ab", under="t")
    drops = [dsep("y", "c", "ab"), dsep("y", "c", "ab")]
    then = {"shape": "simpler", "criterion": crit, "drops": drops}
    via = [
        {
            "parts": [],
            "when": {"op": "true"},
            "role": "b",
            "rule": dsep("c", "t", "b"),
            "roles": [["a"], ["b"]],
            "then": then,
        }
    ]
    joint = [
        {
            "parts": [0, 1],
            "when": dsep("c", "ab", "t"),
            "role": "d",
            "rule": dsep("e", "at", "cbd"),
        }
    ]
    text = lean.header(
        "Shape99", term, crit, drops=drops, via=via, joint=joint
    )
    assert "import IdTheory.SetJoint" in text
    assert "GraphCond.viaEmptied 1 O_1 W_1 ![[0], [1], [2], [3]]" in text
    assert "GraphCond.PrunedJoint" in text
    assert " D 0 1 WJ 3 OJ" in text


def test_hidden_common_causes() -> None:
    """Every graph gets each pattern of common causes once, and the limit on
    the number of edges counts theirs."""
    codes = set_exhaustive.all_dags(3)
    n = len(codes)
    assert len(set_exhaustive.with_hidden(codes, 3, 1, 64)) == 4 * n
    assert len(set_exhaustive.with_hidden(codes, 3, 2, 64)) == 6 * n
    # Without other edges, one cause of two of the three variables.
    assert len(set_exhaustive.with_hidden(codes, 3, 1, 2)) == 3


def test_graph_encoding_rejects_overflow() -> None:
    with pytest.raises(ValueError, match="at most 8 nodes"):
        set_exhaustive.random_dags(9, 8, 1)
