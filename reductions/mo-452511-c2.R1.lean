import OMAStatements.S_mo_452511_c2

-- Reduction mo-452511-c2.R1 of Are $\mathscr{V}$-modules uniquely (nicely) enrichable?
-- Credit: @adavidzh

namespace OMA.R_mo_452511_c2_R1
open OMA.S_mo_452511_c2
open CategoryTheory MonoidalCategory

/-- First half. -/
def H1 : Prop :=
  ∀ {V M : Type} [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V] [Category.{0} M] (J : Vᵒᵖ ⥤ V ⥤ V) (_ : Closure J) (A : V ⥤ M ⥤ M) (H : Mᵒᵖ ⥤ M ⥤ V) (D : ClosedModule A H), Nonempty V → ∃! E : Ops H, Compatible D E

/-- Second half. -/
def H2 : Prop :=
  ∀ {V M : Type} [Category.{0} V] [MonoidalCategory V] [SymmetricCategory V] [Category.{0} M] (J : Vᵒᵖ ⥤ V ⥤ V) (_ : Closure J) (A : V ⥤ M ⥤ M) (H : Mᵒᵖ ⥤ M ⥤ V) (D : ClosedModule A H), ¬ Nonempty V → ∃! E : Ops H, Compatible D E

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_452511_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V M _inst1 _inst2 _inst3 _inst4 J _v6_0 A H D
  by_cases hc : Nonempty V
  · exact @h1 V M _inst1 _inst2 _inst3 _inst4 J _v6_0 A H D hc
  · exact @h2 V M _inst1 _inst2 _inst3 _inst4 J _v6_0 A H D hc

end OMA.R_mo_452511_c2_R1
