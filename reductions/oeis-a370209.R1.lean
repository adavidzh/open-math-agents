import OMAStatements.S_oeis_a370209

-- Reduction oeis-a370209.R1 of A370209: a(n) is the smallest number of the form 2^k * p * (2^(k+1) * p + 1) where 2 < p < 2^(k+1) is the n-th prime and 2^(k+1) * p + 1 is
-- Credit: @adavidzh

namespace OMA.R_oeis_a370209_R1
open OMA.S_oeis_a370209
open Classical

/-- First half. -/
def H1 : Prop :=
  { n : ℕ | (2 ≤ n ∧ a n ≠ -1) ∧ n % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { n : ℕ | (2 ≤ n ∧ a n ≠ -1) ∧ n % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a370209.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a370209_R1
