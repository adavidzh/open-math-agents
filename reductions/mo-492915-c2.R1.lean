import OMAStatements.S_mo_492915_c2

-- Reduction mo-492915-c2.R1 of Is $D_\text{fd}(A)$ a Krull–Schmidt category?
-- Credit: @adavidzh

namespace OMA.R_mo_492915_c2_R1
open OMA.S_mo_492915_c2
open CategoryTheory CategoryTheory.Limits

/-- First half. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] [IsIdempotentComplete C], Nonempty k → (∀ X : C, Module.Finite k (X ⟶ X)) →
    IsKrullSchmidt C ∧
    ∀ X : C, IsLocalRing (End X) ↔ ¬ IsZero X ∧ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] [IsIdempotentComplete C], ¬ Nonempty k → (∀ X : C, Module.Finite k (X ⟶ X)) →
    IsKrullSchmidt C ∧
    ∀ X : C, IsLocalRing (End X) ↔ ¬ IsZero X ∧ ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_492915_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k _inst1 C _inst3 _inst4 _inst5 _inst6 _inst7
  by_cases hc : Nonempty k
  · exact @h1 k _inst1 C _inst3 _inst4 _inst5 _inst6 _inst7 hc
  · exact @h2 k _inst1 C _inst3 _inst4 _inst5 _inst6 _inst7 hc

end OMA.R_mo_492915_c2_R1
