"""Bibliographic references and the catalog of identification procedures."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

PRIORITY_DISCLAIMER = (
    "This paper establishes the identification procedure; it is not claimed to be the "
    "first publication of this graph-specific formula."
)


@dataclass(frozen=True)
class Reference:
    """A published paper that establishes an identification procedure.

    ``doi`` is preferred; ``link`` is used for papers without a DOI.
    """

    key: str
    authors: tuple[str, ...]
    year: int
    title: str
    venue: str
    volume: str = ""
    issue: str = ""
    pages: str = ""
    doi: str = ""
    note: str = ""
    link: str = ""

    @property
    def url(self) -> str:
        return f"https://doi.org/{self.doi}" if self.doi else self.link

    def citation(self) -> str:
        authors = ", ".join(self.authors)
        where = self.venue
        if self.volume:
            where += f", {self.volume}" + (f"({self.issue})" if self.issue else "")
        if self.pages:
            where += f", {self.pages}"
        out = f"{authors} ({self.year}). {self.title}. {where}."
        return f"{out} {self.url}" if self.url else out

    def to_dict(self) -> dict[str, Any]:
        return {
            "key": self.key,
            "authors": list(self.authors),
            "year": self.year,
            "title": self.title,
            "venue": self.venue,
            "volume": self.volume,
            "issue": self.issue,
            "pages": self.pages,
            "doi": self.doi,
            "url": self.url,
            "note": self.note,
        }


@dataclass(frozen=True)
class Procedure:
    """An identification procedure and the papers that establish it."""

    id: str
    name: str
    description: str
    references: tuple[Reference, ...]

    @property
    def reference(self) -> Reference:
        """The primary reference (the first one)."""
        return self.references[0]

    def to_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "name": self.name,
            "description": self.description,
            "references": [r.to_dict() for r in self.references],
        }


ROBINS_1986 = Reference(
    key="robins1986",
    authors=("Robins, J. M.",),
    year=1986,
    title=(
        "A new approach to causal inference in mortality studies with a sustained exposure "
        "period—application to control of the healthy worker survivor effect"
    ),
    venue="Mathematical Modelling",
    volume="7",
    issue="9–12",
    pages="1393–1512",
    doi="10.1016/0270-0255(86)90088-6",
    note=(
        "Foundational g-computation reference. The truncated-factorization expression used "
        "here is the standard DAG formulation of the g-formula, not necessarily the paper's "
        "verbatim formula. " + PRIORITY_DISCLAIMER
    ),
)

PEARL_1995 = Reference(
    key="pearl1995",
    authors=("Pearl, J.",),
    year=1995,
    title="Causal diagrams for empirical research",
    venue="Biometrika",
    volume="82",
    issue="4",
    pages="669–688",
    doi="10.1093/biomet/82.4.669",
    note="Introduces the back-door criterion and adjustment formula. " + PRIORITY_DISCLAIMER,
)

SHPITSER_VANDERWEELE_ROBINS_2010 = Reference(
    key="shpitser2010",
    authors=("Shpitser, I.", "VanderWeele, T. J.", "Robins, J. M."),
    year=2010,
    title="On the validity of covariate adjustment for estimating causal effects",
    venue="Proceedings of the Twenty-Sixth Conference on Uncertainty in Artificial Intelligence (UAI)",
    pages="526–535",
    note="Introduces the (sound and complete) adjustment criterion for DAGs. " + PRIORITY_DISCLAIMER,
)

PERKOVIC_2018 = Reference(
    key="perkovic2018",
    authors=("Perković, E.", "Textor, J.", "Kalisch, M.", "Maathuis, M. H."),
    year=2018,
    title=(
        "Complete graphical characterization and construction of adjustment sets in Markov "
        "equivalence classes of ancestral graphs"
    ),
    venue="Journal of Machine Learning Research",
    volume="18",
    issue="220",
    pages="1–62",
    link="https://www.jmlr.org/papers/v18/16-319.html",
    note=(
        "Generalized adjustment criterion; its forbidden set and proper back-door graph are "
        "used here, specialized to DAGs. " + PRIORITY_DISCLAIMER
    ),
)

SHPITSER_PEARL_2006 = Reference(
    key="shpitser2006",
    authors=("Shpitser, I.", "Pearl, J."),
    year=2006,
    title="Identification of joint interventional distributions in recursive semi-Markovian causal models",
    venue="Proceedings of the Twenty-First National Conference on Artificial Intelligence (AAAI)",
    pages="1219–1226",
    link="https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf",
    note=(
        "The ID algorithm. It is applied here to latent projections of the input graph (a DAG "
        "or an ADMG) onto subsets of variables. " + PRIORITY_DISCLAIMER
    ),
)

VAN_DER_ZANDER_2019 = Reference(
    key="vanderzander2019",
    authors=("van der Zander, B.", "Liśkiewicz, M.", "Textor, J."),
    year=2019,
    title="Separators and adjustment sets in causal graphs: complete criteria and an algorithmic framework",
    venue="Artificial Intelligence",
    volume="270",
    pages="1–40",
    doi="10.1016/j.artint.2018.12.006",
    note=(
        "Complete adjustment criterion for graphs with latent confounding; used here for ADMG "
        "input through the canonical DAG. " + PRIORITY_DISCLAIMER
    ),
)

TIAN_PEARL_2002 = Reference(
    key="tian2002general",
    authors=("Tian, J.", "Pearl, J."),
    year=2002,
    title="A general identification condition for causal effects",
    venue="Proceedings of the Eighteenth National Conference on Artificial Intelligence (AAAI)",
    pages="567–573",
    link="https://cdn.aaai.org/AAAI/2002/AAAI02-085.pdf",
    note=(
        "Theorems 3 and 4: P_t(v) is identifiable iff no bidirected path connects T to a child "
        "of T, applied here in the subgraph over An(Y). " + PRIORITY_DISCLAIMER
    ),
)

TIAN_PEARL_2003 = Reference(
    key="tian2003identification",
    authors=("Tian, J.", "Pearl, J."),
    year=2003,
    title="On the identification of causal effects",
    venue="Technical report R-290-L, Cognitive Systems Laboratory, University of California, Los Angeles",
    link="http://www.cs.iastate.edu/~jtian/r290L.pdf",
    note="The Identify(C, T, Q) algorithm based on c-component factorization. " + PRIORITY_DISCLAIMER,
)

HUANG_VALTORTA_2006 = Reference(
    key="huang2006identifiability",
    authors=("Huang, Y.", "Valtorta, M."),
    year=2006,
    title="Identifiability in causal Bayesian networks: a sound and complete algorithm",
    venue="Proceedings of the Twenty-First National Conference on Artificial Intelligence (AAAI)",
    pages="1149–1154",
    link="https://cdn.aaai.org/AAAI/2006/AAAI06-180.pdf",
    note=(
        "States the Identify algorithm of Tian & Pearl (2003) with the algorithm computing Q[S] "
        "and P_t(s), and proves it sound and complete; the version implemented here. "
        + PRIORITY_DISCLAIMER
    ),
)

BHATTACHARYA_NABI_SHPITSER_2022 = Reference(
    key="bhattacharya2022semiparametric",
    authors=("Bhattacharya, R.", "Nabi, R.", "Shpitser, I."),
    year=2022,
    title="Semiparametric inference for causal effects in graphical models with hidden variables",
    venue="Journal of Machine Learning Research",
    volume="23",
    issue="295",
    pages="1–76",
    link="https://jmlr.org/papers/v23/20-296.html",
    note=(
        "Primal fixability and the primal identifying functional in terms of Markov pillows "
        "(Section 4, Eqs. 13–14). " + PRIORITY_DISCLAIMER
    ),
)

RICHARDSON_EVANS_ROBINS_SHPITSER_2023 = Reference(
    key="richardson2023nested",
    authors=("Richardson, T. S.", "Evans, R. J.", "Robins, J. M.", "Shpitser, I."),
    year=2023,
    title="Nested Markov properties for acyclic directed mixed graphs",
    venue="The Annals of Statistics",
    volume="51",
    issue="1",
    pages="334–361",
    doi="10.1214/22-AOS2253",
    note=(
        "Fixing operation on kernels (Definition 19, Eq. 20) and identification of "
        "p(y | do(t)) from intrinsic districts (Theorem 48). " + PRIORITY_DISCLAIMER
    ),
)

XU_2024 = Reference(
    key="xu2024conditional",
    authors=("Xu, Z.", "Cheng, D.", "Li, J.", "Liu, J.", "Liu, L.", "Yu, K."),
    year=2024,
    title="Causal inference with conditional front-door adjustment and identifiable variational autoencoder",
    venue="International Conference on Learning Representations (ICLR)",
    link="https://openreview.net/pdf/61971822380ee8ab8823422eec90ea99e5dcecce.pdf",
    note=(
        "Conditional front-door criterion (Definition 4) and adjustment formula (Theorem 3). The "
        "conditioning set W is additionally required to contain no descendant of T, as in the "
        "paper's setting of a pre-treatment W. " + PRIORITY_DISCLAIMER
    ),
)

G_FORMULA = "g_formula"
BACKDOOR_ADJUSTMENT = "backdoor_adjustment"
COMPLETE_ADJUSTMENT = "complete_adjustment"
FRONTDOOR_ADJUSTMENT = "frontdoor_adjustment"
ID_PROJECTION = "id_projection"
TIAN_IDENTIFY = "tian_identify"
PRIMAL_FIXABILITY = "primal_fixability"
NESTED_FIXING = "nested_fixing"
CONDITIONAL_FRONTDOOR = "conditional_frontdoor"

PROCEDURES: dict[str, Procedure] = {
    G_FORMULA: Procedure(
        id=G_FORMULA,
        name="G-formula / truncated factorization",
        description=(
            "P(y | do(t)) = Σ_{V∖{T,Y}} Π_{W ∈ V∖{T}} P(w | pa(W)), evaluated at T=t, Y=y."
        ),
        references=(ROBINS_1986,),
    ),
    BACKDOOR_ADJUSTMENT: Procedure(
        id=BACKDOOR_ADJUSTMENT,
        name="Classical back-door adjustment",
        description=(
            "For Z satisfying the back-door criterion relative to (T, Y): "
            "P(y | do(t)) = Σ_z P(y | t, z) P(z)."
        ),
        references=(PEARL_1995,),
    ),
    COMPLETE_ADJUSTMENT: Procedure(
        id=COMPLETE_ADJUSTMENT,
        name="Complete (generalized) adjustment",
        description=(
            "For Z disjoint from Forb(T,Y;G) that d-separates T and Y in the proper back-door "
            "graph: P(y | do(t)) = Σ_z P(y | t, z) P(z)."
        ),
        references=(SHPITSER_VANDERWEELE_ROBINS_2010, PERKOVIC_2018, VAN_DER_ZANDER_2019),
    ),
    FRONTDOOR_ADJUSTMENT: Procedure(
        id=FRONTDOOR_ADJUSTMENT,
        name="Front-door adjustment",
        description=(
            "For M satisfying the front-door criterion relative to (T, Y): "
            "P(y | do(t)) = Σ_m P(m | t) Σ_{t'} P(y | t', m) P(t')."
        ),
        references=(PEARL_1995,),
    ),
    ID_PROJECTION: Procedure(
        id=ID_PROJECTION,
        name="ID algorithm over latent projections",
        description=(
            "For each O ⊇ {T, Y}, run the ID algorithm on the latent projection P(G, O) "
            "under each (capped) topological order and return every identified expression."
        ),
        references=(SHPITSER_PEARL_2006,),
    ),
    TIAN_IDENTIFY: Procedure(
        id=TIAN_IDENTIFY,
        name="Tian–Pearl Identify algorithm",
        description=(
            "P(y | do(t)) = Σ_{D∖Y} Q[D] with D = An(Y) in G_{V∖T}; each Q[D_i] of a district D_i "
            "of G_D is computed by Identify(D_i, S_j, Q[S_j]) from the c-factor of the district S_j "
            "of G containing it, under each (capped) topological order."
        ),
        references=(TIAN_PEARL_2003, HUANG_VALTORTA_2006),
    ),
    PRIMAL_FIXABILITY: Procedure(
        id=PRIMAL_FIXABILITY,
        name="Primal fixability",
        description=(
            "If dis(T) ∩ ch(T) = ∅ in G_{An(Y)}: P(y | do(t)) = Σ_{V∖{T,Y}} Π_{M_i} p(M_i | mp(M_i))|_{T=t} "
            "Σ_T Π_{L_i} p(L_i | mp(L_i)) p(C), with Markov pillows mp under each (capped) admissible order."
        ),
        references=(TIAN_PEARL_2002, BHATTACHARYA_NABI_SHPITSER_2022),
    ),
    NESTED_FIXING: Procedure(
        id=NESTED_FIXING,
        name="Identification by fixing in the nested Markov model",
        description=(
            "If every district D of G_{Y*}, Y* = An(Y) in G_{V∖T}, is intrinsic: "
            "P(y | do(t)) = Σ_{Y*∖Y} Π_D φ_{V∖D}(p; G), fixing V∖D along one valid sequence."
        ),
        references=(RICHARDSON_EVANS_ROBINS_SHPITSER_2023,),
    ),
    CONDITIONAL_FRONTDOOR: Procedure(
        id=CONDITIONAL_FRONTDOOR,
        name="Conditional front-door adjustment",
        description=(
            "For M satisfying the conditional front-door criterion with conditioning set W: "
            "P(y | do(t)) = Σ_{m,w} P(m | t, w) P(w) Σ_{t'} P(y | t', m, w) P(t' | w)."
        ),
        references=(XU_2024,),
    ),
}


def get_procedure(procedure_id: str) -> Procedure:
    try:
        return PROCEDURES[procedure_id]
    except KeyError:
        raise KeyError(f"unknown identification procedure {procedure_id!r}") from None
