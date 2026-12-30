import OMAStatements.S_oeis_a353077

-- Reduction oeis-a353077.R1 of A353077: Triangle read by rows, where the n-th row consists of the lexicographically earliest solution for n integers in 0..p-1 whose n*(n-
-- Credit: @adavidzh

namespace OMA.R_oeis_a353077_R1
open OMA.S_oeis_a353077

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 3 ≤ k → (¬ HasSolution k ↔ ¬ IsPrimePow (k - 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 3 ≤ k → (¬ HasSolution k ↔ ¬ IsPrimePow (k - 1))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a353077.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_oeis_a353077_R1
