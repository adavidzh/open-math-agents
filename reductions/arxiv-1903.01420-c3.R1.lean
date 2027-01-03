import OMAStatements.S_arxiv_1903_01420_c3

-- Reduction arxiv-1903.01420-c3.R1 of Fibers of maps to totally nonnegative spaces
-- Credit: @adavidzh

namespace OMA.R_arxiv_1903_01420_c3_R1
open OMA.S_arxiv_1903_01420_c3

/-- First half. -/
def H1 : Prop :=
  ∀ (n N d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (e f h : Fin n → Matrix (Fin N) (Fin N) ℝ), n % 2 = 0 → IsFiniteCartan A → IsChevalley A e f h →
    ∀ (Q : Fin d → Fin n) (p : Matrix (Fin N) (Fin N) ℝ),
      ∃ dim : Finset (Fin d) → ℕ, ∀ S : Finset (Fin d), (cell e Q p S).Nonempty →
        (∃ φ : EuclideanSpace ℝ (Fin (dim S)) → (Fin d → ℝ),
          ContinuousOn φ (Metric.closedBall 0 1) ∧ Set.InjOn φ (Metric.closedBall 0 1) ∧
          φ '' Metric.ball 0 1 = cell e Q p S ∧
          φ '' Metric.closedBall 0 1 = closure (cell e Q p S)) ∧
        ∀ t ∈ closure (cell e Q p S), t ∉ cell e Q p S →
          ∃ T : Finset (Fin d), dim T < dim S ∧ t ∈ cell e Q p T

/-- Second half. -/
def H2 : Prop :=
  ∀ (n N d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (e f h : Fin n → Matrix (Fin N) (Fin N) ℝ), n % 2 ≠ 0 → IsFiniteCartan A → IsChevalley A e f h →
    ∀ (Q : Fin d → Fin n) (p : Matrix (Fin N) (Fin N) ℝ),
      ∃ dim : Finset (Fin d) → ℕ, ∀ S : Finset (Fin d), (cell e Q p S).Nonempty →
        (∃ φ : EuclideanSpace ℝ (Fin (dim S)) → (Fin d → ℝ),
          ContinuousOn φ (Metric.closedBall 0 1) ∧ Set.InjOn φ (Metric.closedBall 0 1) ∧
          φ '' Metric.ball 0 1 = cell e Q p S ∧
          φ '' Metric.closedBall 0 1 = closure (cell e Q p S)) ∧
        ∀ t ∈ closure (cell e Q p S), t ∉ cell e Q p S →
          ∃ T : Finset (Fin d), dim T < dim S ∧ t ∈ cell e Q p T

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1903_01420_c3.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n N d A e f h
  by_cases hc : n % 2 = 0
  · exact @h1 n N d A e f h hc
  · exact @h2 n N d A e f h hc

end OMA.R_arxiv_1903_01420_c3_R1
