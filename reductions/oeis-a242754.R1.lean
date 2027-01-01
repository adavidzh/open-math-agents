import OMAStatements.S_oeis_a242754

-- Reduction oeis-a242754.R1 of A242754: Positive integers k such that k*p == 1 (mod prime(k)) for some prime p < prime(k).
-- Credit: @adavidzh

namespace OMA.R_oeis_a242754_R1
open OMA.S_oeis_a242754

/-- First half. -/
def H1 : Prop :=
  { k : ℕ | (T k) ∧ k % 2 = 0 }.Infinite

/-- Second half. -/
def H2 : Prop :=
  { k : ℕ | (T k) ∧ k % 2 ≠ 0 }.Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a242754.main := by
  intro h1 h2
  exact h1.mono (by intro x hx; exact hx.1)

end OMA.R_oeis_a242754_R1
