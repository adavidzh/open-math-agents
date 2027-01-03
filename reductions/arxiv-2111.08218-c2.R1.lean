import OMAStatements.S_arxiv_2111_08218_c2

-- Reduction arxiv-2111.08218-c2.R1 of The tightest knot is not necessarily the smallest
-- Credit: @adavidzh

namespace OMA.R_arxiv_2111_08218_c2_R1
open OMA.S_arxiv_2111_08218_c2
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (γ : ℝ → Space), Function.Injective γ → IsIdeal γ → SameType torusCurve γ →
    ∃ δ : ℝ → Space, IsClosedCurve δ ∧ IsThick δ ∧ SameType torusCurve δ ∧
      tubeHullVolume δ < tubeHullVolume γ

/-- Second half. -/
def H2 : Prop :=
  ∀ (γ : ℝ → Space), ¬ Function.Injective γ → IsIdeal γ → SameType torusCurve γ →
    ∃ δ : ℝ → Space, IsClosedCurve δ ∧ IsThick δ ∧ SameType torusCurve δ ∧
      tubeHullVolume δ < tubeHullVolume γ

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2111_08218_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro γ
  by_cases hc : Function.Injective γ
  · exact @h1 γ hc
  · exact @h2 γ hc

end OMA.R_arxiv_2111_08218_c2_R1
