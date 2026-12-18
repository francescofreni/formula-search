"""Lean proofs that a formula identifies a causal query.

See ``README.md`` in this package.
"""

from .certify import Certificate, certify
from .checker import LeanProject, check
from .emit import Problem, lean_file
from .ir import (
    LeanExpr,
    UnsupportedFormula,
    from_expression,
    from_hiprof,
    to_hiprof,
)
from .search import Proof, Simplified, find_proof, find_simplified

__all__ = [
    "Certificate",
    "LeanExpr",
    "LeanProject",
    "Problem",
    "Proof",
    "Simplified",
    "UnsupportedFormula",
    "certify",
    "check",
    "find_proof",
    "find_simplified",
    "from_expression",
    "from_hiprof",
    "lean_file",
    "to_hiprof",
]
