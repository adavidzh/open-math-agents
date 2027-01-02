import OMAStatements.S_mo_220938_c2

-- Reduction mo-220938-c2.R1 of Constructing a generating function using a series with all negative and positive powers of a variable
-- Credit: @adavidzh

namespace OMA.R_mo_220938_c2_R1
open OMA.S_mo_220938_c2
open scoped Ring

/-- First half. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] (t z : R) (N : ℕ), Nonempty R → t^(N+1) = 0 → z^(N+1) = 0 →
    FF t z = z * ∏ i ∈ Finset.range (N+1),
      factor ((advance (original t) t z)^[i] (start t))

/-- Second half. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] (t z : R) (N : ℕ), ¬ Nonempty R → t^(N+1) = 0 → z^(N+1) = 0 →
    FF t z = z * ∏ i ∈ Finset.range (N+1),
      factor ((advance (original t) t z)^[i] (start t))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_220938_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro R _inst1 t z N
  by_cases hc : Nonempty R
  · exact @h1 R _inst1 t z N hc
  · exact @h2 R _inst1 t z N hc

end OMA.R_mo_220938_c2_R1
