import OMAStatements.S_mo_337763_c2

-- Reduction mo-337763-c2.R1 of Concerning the definition of a 2-crossed module
-- Credit: @adavidzh

namespace OMA.R_mo_337763_c2_R1
open OMA.S_mo_337763_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Nonempty G → (((MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 ↔
        ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ Subgroup.center G) ∧
    ((MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 →
        ∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Nonempty G → (((MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 ↔
        ∀ (α : MulAut G) (g : G), g⁻¹ * α g ∈ Subgroup.center G) ∧
    ((MulAut.conj : MulAut G →* MulAut (MulAut G)).comp (MulAut.conj : G →* MulAut G) = 1 →
        ∀ a b c : G, a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_337763_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 hc
  · exact @h2 G _inst1 hc

end OMA.R_mo_337763_c2_R1
