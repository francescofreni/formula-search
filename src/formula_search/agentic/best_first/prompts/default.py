"""Default instructions for a best-first search decision."""

INSTRUCTIONS = (
    "Discover as many distinct valid identifying formulas as you can. Aim for "
    "formulas that stay valid under different changes to the graph. Each "
    "option shows a partial formula and one legal next move. Choose one move "
    "from any open branch. UNRESOLVED marks a term that still needs a proof. "
    "A submit move records a completed formula. All other options remain "
    "available after each move. The remaining budget includes this move and "
    'is shared across branches. Return only the chosen ID as {"move": ID}.'
)
