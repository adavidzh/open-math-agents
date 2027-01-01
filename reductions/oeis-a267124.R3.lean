import OMAStatements.S_oeis_a267124

-- Reduction oeis-a267124.R3 of A267124: Primitive practical numbers: practical numbers that are squarefree or practical numbers that when divided by any of its prime fact
-- Credit: @adavidzh

namespace OMA.R_oeis_a267124_R3
open OMA.S_oeis_a267124

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → Odd n → 3 ≤ n →
    ∃ p m : ℕ, p.Prime ∧ IsPrimitivePractical m ∧ p + m = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → Odd n → 3 ≤ n →
    ∃ p m : ℕ, p.Prime ∧ IsPrimitivePractical m ∧ p + m = n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a267124.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a267124_R3
