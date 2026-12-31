import OMAStatements.S_oeis_a261339

-- Reduction oeis-a261339.R1 of A261339: Least positive integer k such that both k and k*n belong to the set {m>0: m+1, m^2+1 and m^2+prime(m)^2 are all prime}.
-- Credit: @adavidzh

namespace OMA.R_oeis_a261339_R1
open OMA.S_oeis_a261339

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℚ), Nonempty (ℚ) → 0 < r → ∃ m ∈ S, ∃ n ∈ S, r = (m : ℚ) / n

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℚ), ¬ Nonempty (ℚ) → 0 < r → ∃ m ∈ S, ∃ n ∈ S, r = (m : ℚ) / n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a261339.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : Nonempty (ℚ)
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_oeis_a261339_R1
