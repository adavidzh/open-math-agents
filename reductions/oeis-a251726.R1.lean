import OMAStatements.S_oeis_a251726

-- Reduction oeis-a251726.R1 of A251726: Numbers n > 1 for which gpf(n) < lpf(n)^2, where lpf and gpf (least and greatest prime factor of n) are given by A020639(n) and A0
-- Credit: @adavidzh

namespace OMA.R_oeis_a251726_R1
open OMA.S_oeis_a251726

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → InSeq n → InSeq (A003961 n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → InSeq n → InSeq (A003961 n)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a251726.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a251726_R1
