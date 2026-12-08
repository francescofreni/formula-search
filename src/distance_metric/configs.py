"""Distance experiment presets."""

from dataclasses import replace

from .config import DistanceConfig

# Either edge breaks one formula first, giving distance 1/2 in both orders.
ADJUSTMENT_01_A_VS_B = DistanceConfig(
    graph="A -> B; B -> X; A -> Y; X -> Y",
    target="p(Y | do(X))",
    formulas=(
        "sum_{A} { p(A) p(Y | A, X) }",
        "sum_{B} { p(B) p(Y | B, X) }",
    ),
    optional_edges=("A -> X", "B -> Y"),
    epsilon=0.05,
    delta=0.01,
    seed=0,
)

# Both formulas fail if X <-> Y comes first. The mean distance is 1/3.
ADJUSTMENT_02_SHARED_CONFOUNDING = replace(
    ADJUSTMENT_01_A_VS_B,
    optional_edges=("A -> X", "B -> Y", "X <-> Y"),
)

ADJUSTMENT_03_AUTOMATIC = replace(ADJUSTMENT_01_A_VS_B, optional_edges=None)

ADJUSTMENT_04_THREE_FORMULAS = replace(
    ADJUSTMENT_03_AUTOMATIC,
    formulas=(
        *ADJUSTMENT_03_AUTOMATIC.formulas,
        "sum_{A, B} { p(A, B) p(Y | A, B, X) }",
    ),
)

CONFIG = ADJUSTMENT_03_AUTOMATIC
