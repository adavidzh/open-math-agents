import OMAStatements.S_mo_118460_c2

-- Reduction mo-118460-c2.R1 of The symmetric group and the field with one element
-- Credit: @adavidzh

namespace OMA.R_mo_118460_c2_R1
open OMA.S_mo_118460_c2
open Matrix

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → Function.Injective (action n) ∧
    Set.range (action n) = {A | orthogonalPoints n A} ∧
    Set.range ((action n).comp (alternatingGroup (Fin n)).subtype) =
      {A | specialPoints n A}

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → Function.Injective (action n) ∧
    Set.range (action n) = {A | orthogonalPoints n A} ∧
    Set.range ((action n).comp (alternatingGroup (Fin n)).subtype) =
      {A | specialPoints n A}

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_118460_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_118460_c2_R1
