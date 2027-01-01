import OMAStatements.S_mo_418434_c2

-- Reduction mo-418434-c2.R1 of Fibrations from parametric monads
-- Credit: @adavidzh

namespace OMA.R_mo_418434_c2_R1
open OMA.S_mo_418434_c2
open CategoryTheory
open scoped CategoryTheory.Prod

/-- First half. -/
def H1 : Prop :=
  ∀ (A B : Type) [Category.{0} A] [Category.{0} B], Nonempty A → (∀ F : A × B ⥤ B, (projection F).IsFibered) ∧
    (∀ G : A ⥤ B, ∃ e : Total (CategoryTheory.Prod.fst A B ⋙ G) ≌ Comma G (𝟭 B),
      e.functor ⋙ Comma.fst G (𝟭 B) = projection (CategoryTheory.Prod.fst A B ⋙ G))

/-- Second half. -/
def H2 : Prop :=
  ∀ (A B : Type) [Category.{0} A] [Category.{0} B], ¬ Nonempty A → (∀ F : A × B ⥤ B, (projection F).IsFibered) ∧
    (∀ G : A ⥤ B, ∃ e : Total (CategoryTheory.Prod.fst A B ⋙ G) ≌ Comma G (𝟭 B),
      e.functor ⋙ Comma.fst G (𝟭 B) = projection (CategoryTheory.Prod.fst A B ⋙ G))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_418434_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A B _inst1 _inst2
  by_cases hc : Nonempty A
  · exact @h1 A B _inst1 _inst2 hc
  · exact @h2 A B _inst1 _inst2 hc

end OMA.R_mo_418434_c2_R1
