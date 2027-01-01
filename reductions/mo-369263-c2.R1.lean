import OMAStatements.S_mo_369263_c2

-- Reduction mo-369263-c2.R1 of Localization of Chow groups and flat base change
-- Credit: @adavidzh

namespace OMA.R_mo_369263_c2_R1
open OMA.S_mo_369263_c2
open scoped TensorProduct

/-- First half. -/
def H1 : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Field L] [Algebra k A] [Algebra k L] [Algebra.FiniteType k A], Nonempty k → Function.Surjective (flatPullback k A L)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k A L : Type) [Field k] [CommRing A] [IsDomain A] [Field L] [Algebra k A] [Algebra k L] [Algebra.FiniteType k A], ¬ Nonempty k → Function.Surjective (flatPullback k A L)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_369263_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k A L _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7
  by_cases hc : Nonempty k
  · exact @h1 k A L _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 hc
  · exact @h2 k A L _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 hc

end OMA.R_mo_369263_c2_R1
