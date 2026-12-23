"""One-step discovery with a formula count objective."""

from .basic import INSTRUCTIONS as BASIC

INSTRUCTIONS = BASIC + """

Your collection is graded on the number of distinct valid formulas you
return. Aim for as many as you can justify."""
