import OMAStatements.S_mo_353723

-- Reduction mo-353723.R1 of Nash-Tognoli Theorem
-- Credit: @adavidzh

namespace OMA.R_mo_353723_R1
open OMA.S_mo_353723

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (p₁ p₂ p₃ p₄ t lam : ℝ) (Ric : Matrix (Fin n) (Fin n) ℝ), n % 2 = 0 → (spherePoly x = 0 → ∃ j : Fin (n + 1), 2 * x j ≠ 0) ∧ (HasDerivAt (fun s : ℝ => spherePoly (Function.update x i (x i + s))) (2 * x i) 0) ∧ (p₁ ^ 2 + p₂ ^ 2 = 1 → p₃ ^ 2 + p₄ ^ 2 = 1 → ∀ a b : ℝ, a * (2 * p₁) = 0 → a * (2 * p₂) = 0 → b * (2 * p₃) = 0 → b * (2 * p₄) = 0 → a = 0 ∧ b = 0) ∧ (((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 ∧ (1 - t ^ 2) / (1 + t ^ 2) ≠ -1) ∧ (0 < n → Ric = lam • 1 → Ric.trace = (n : ℝ) * lam ∧ tracelessRic Ric = 0) ∧ (0 < n → (tracelessRic Ric = 0 ↔ Ric = (Ric.trace / (n : ℝ)) • 1)) ∧ (0 < n → Ric = lam • 1 → (Ric = 0 ↔ Ric.trace = 0)) ∧ ((einsteinTensor Ric).trace = (1 - (n : ℝ) / 2) * Ric.trace) ∧ (3 ≤ n → (einsteinTensor Ric = 0 ↔ Ric = 0))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (p₁ p₂ p₃ p₄ t lam : ℝ) (Ric : Matrix (Fin n) (Fin n) ℝ), n % 2 ≠ 0 → (spherePoly x = 0 → ∃ j : Fin (n + 1), 2 * x j ≠ 0) ∧ (HasDerivAt (fun s : ℝ => spherePoly (Function.update x i (x i + s))) (2 * x i) 0) ∧ (p₁ ^ 2 + p₂ ^ 2 = 1 → p₃ ^ 2 + p₄ ^ 2 = 1 → ∀ a b : ℝ, a * (2 * p₁) = 0 → a * (2 * p₂) = 0 → b * (2 * p₃) = 0 → b * (2 * p₄) = 0 → a = 0 ∧ b = 0) ∧ (((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 + (2 * t / (1 + t ^ 2)) ^ 2 = 1 ∧ (1 - t ^ 2) / (1 + t ^ 2) ≠ -1) ∧ (0 < n → Ric = lam • 1 → Ric.trace = (n : ℝ) * lam ∧ tracelessRic Ric = 0) ∧ (0 < n → (tracelessRic Ric = 0 ↔ Ric = (Ric.trace / (n : ℝ)) • 1)) ∧ (0 < n → Ric = lam • 1 → (Ric = 0 ↔ Ric.trace = 0)) ∧ ((einsteinTensor Ric).trace = (1 - (n : ℝ) / 2) * Ric.trace) ∧ (3 ≤ n → (einsteinTensor Ric = 0 ↔ Ric = 0))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_353723.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n x i p₁ p₂ p₃ p₄ t lam Ric
  by_cases hc : n % 2 = 0
  · exact @h1 n x i p₁ p₂ p₃ p₄ t lam Ric hc
  · exact @h2 n x i p₁ p₂ p₃ p₄ t lam Ric hc

end OMA.R_mo_353723_R1
