import OMAStatements.S_mo_313122

-- Reduction mo-313122.R1 of Irrationality of the values of the prime zeta function
-- Credit: @adavidzh

namespace OMA.R_mo_313122_R1
open OMA.S_mo_313122

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 2 ≤ k → Irrational (primeZeta k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 2 ≤ k → Irrational (primeZeta k)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_313122.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_mo_313122_R1
