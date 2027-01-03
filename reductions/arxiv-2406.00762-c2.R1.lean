import OMAStatements.S_arxiv_2406_00762_c2

-- Reduction arxiv-2406.00762-c2.R1 of Mechanisms of unstable blowup in a quadratic nonlinear Schrödinger equation
-- Credit: @adavidzh

namespace OMA.R_arxiv_2406_00762_c2_R1
open OMA.S_arxiv_2406_00762_c2
open Filter
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (u₀ : Data), Nonempty (Data) → RealData u₀ → (Summable fun k => ‖u₀ k‖) → u₀ ≠ 0 →
    (IsGlobalSchrodinger u₀ ↔ ¬ InStrongStableManifold u₀)

/-- Second half. -/
def H2 : Prop :=
  ∀ (u₀ : Data), ¬ Nonempty (Data) → RealData u₀ → (Summable fun k => ‖u₀ k‖) → u₀ ≠ 0 →
    (IsGlobalSchrodinger u₀ ↔ ¬ InStrongStableManifold u₀)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2406_00762_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro u₀
  by_cases hc : Nonempty (Data)
  · exact @h1 u₀ hc
  · exact @h2 u₀ hc

end OMA.R_arxiv_2406_00762_c2_R1
