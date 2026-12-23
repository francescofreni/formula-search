"""Guide candidate selection using the pairwise distance."""

from .validity_domain import INSTRUCTIONS as VALIDITY_DOMAIN

INSTRUCTIONS = VALIDITY_DOMAIN + """

For each candidate, consider which graphical assumptions it relies on.
Which added arrows, alone or together, could invalidate it? Would the same
changes invalidate the other formulas you are considering? A formula may
still work even if a particular derivation no longer applies.

Two formulas can look different and still score zero if they work on exactly
the same graphs. Two similar-looking formulas can score highly if they often
stop working at very different points along a chain.

Once you have at least one valid formula, adding another raises the mean
pairwise distance exactly when its average distance to the existing formulas
exceeds their current mean pairwise distance. A distinct valid formula can
still be worth including if it lowers the mean, since count also matters."""
