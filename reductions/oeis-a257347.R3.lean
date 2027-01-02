import OMAStatements.S_oeis_a257347

-- Reduction oeis-a257347.R3 of A257347: 1 followed by the numbers successively added to the four arms of the spirals in A257329, A257330, A257331, A257332.
-- Credit: @adavidzh

namespace OMA.R_oeis_a257347_R3
open OMA.S_oeis_a257347

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 2 ≤ m → ∃ n : ℕ, m ∈ tab n

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 2 ≤ m → ∃ n : ℕ, m ∈ tab n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a257347.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a257347_R3
