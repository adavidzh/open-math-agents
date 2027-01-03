import OMAStatements.S_wp_borel_conjecture_c2

-- Reduction wp-borel-conjecture-c2.R1 of Borel conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_borel_conjecture_c2_R1
open OMA.S_wp_borel_conjecture_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N], m % 2 = 0 → ClosedManifold m M → ClosedManifold n N → Aspherical M → Aspherical N →
      ∀ f : ContinuousMap.HomotopyEquiv M N, ∃ h : M ≃ₜ N,
        ContinuousMap.Homotopic f.toFun h.toHomotopyEquiv.toFun

/-- Second half. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N], m % 2 ≠ 0 → ClosedManifold m M → ClosedManifold n N → Aspherical M → Aspherical N →
      ∀ f : ContinuousMap.HomotopyEquiv M N, ∃ h : M ≃ₜ N,
        ContinuousMap.Homotopic f.toFun h.toHomotopyEquiv.toFun

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_borel_conjecture_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m n M N _inst2 _inst3 _inst4 _inst5
  by_cases hc : m % 2 = 0
  · exact @h1 m n M N _inst2 _inst3 _inst4 _inst5 hc
  · exact @h2 m n M N _inst2 _inst3 _inst4 _inst5 hc

end OMA.R_wp_borel_conjecture_c2_R1
