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
        "The ID algorithm. It is applied here to latent projections of the fully observed "
        "DAG onto subsets of variables. " + PRIORITY_DISCLAIMER
    ),
)

G_FORMULA = "g_formula"
BACKDOOR_ADJUSTMENT = "backdoor_adjustment"
COMPLETE_ADJUSTMENT = "complete_adjustment"
FRONTDOOR_ADJUSTMENT = "frontdoor_adjustment"
ID_PROJECTION = "id_projection"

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
        references=(SHPITSER_VANDERWEELE_ROBINS_2010, PERKOVIC_2018),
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
}


def get_procedure(procedure_id: str) -> Procedure:
    try:
        return PROCEDURES[procedure_id]
    except KeyError:
        raise KeyError(f"unknown identification procedure {procedure_id!r}") from None
