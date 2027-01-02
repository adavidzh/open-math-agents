import OMAStatements.S_arxiv_2501_12805_c2

-- Reduction arxiv-2501.12805-c2.R1 of A fractal local smoothing problem for the wave equation
-- Credit: @adavidzh

namespace OMA.R_arxiv_2501_12805_c2_R1
open OMA.S_arxiv_2501_12805_c2
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 1 ≤ d → ∀ (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo (1 / 4 : ℝ) 4 →
    ∀ (E : Set ℝ), E ⊆ Set.Icc 1 2 →
    ∀ (p q s : ℝ), 1 < p → p ≤ q → p / (p - 1) < q →
      criticalExponent d E p q < s →
      ∃ C : ℝ, 0 < C ∧
        ∀ (j : ℕ), 1 ≤ j → ∀ F : Finset ℝ, IsDiscretization E ((2 : ℝ) ^ j)⁻¹ F →
          ∀ f : SchwartzMap (Space d) ℂ,
            ENNReal.rpow
              (∑ t ∈ F, ENNReal.rpow
                (eLpNorm (localizedHalfWave φ j t f) (ENNReal.ofReal q) volume) q)
              (1 / q) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm f (ENNReal.ofReal p) volume

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 1 ≤ d → ∀ (φ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → tsupport φ ⊆ Set.Ioo (1 / 4 : ℝ) 4 →
    ∀ (E : Set ℝ), E ⊆ Set.Icc 1 2 →
    ∀ (p q s : ℝ), 1 < p → p ≤ q → p / (p - 1) < q →
      criticalExponent d E p q < s →
      ∃ C : ℝ, 0 < C ∧
        ∀ (j : ℕ), 1 ≤ j → ∀ F : Finset ℝ, IsDiscretization E ((2 : ℝ) ^ j)⁻¹ F →
          ∀ f : SchwartzMap (Space d) ℂ,
            ENNReal.rpow
              (∑ t ∈ F, ENNReal.rpow
                (eLpNorm (localizedHalfWave φ j t f) (ENNReal.ofReal q) volume) q)
              (1 / q) ≤
              ENNReal.ofReal (C * (2 : ℝ) ^ ((j : ℝ) * s)) *
                eLpNorm f (ENNReal.ofReal p) volume

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2501_12805_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_2501_12805_c2_R1
