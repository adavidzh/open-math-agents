import OMAStatements.S_oeis_a354773_c2

-- Reduction oeis-a354773-c2.R1 of A354773: For terms of A354169 that are the sum of two distinct powers of 2, the exponent of the smaller power of 2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a354773_c2_R1
open OMA.S_oeis_a354773_c2
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → a n = sloane a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → a n = sloane a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a354773_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a354773_c2_R1
