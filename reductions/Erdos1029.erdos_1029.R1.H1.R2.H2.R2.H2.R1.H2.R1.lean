import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H1.R2.H2.R2.H2.R1.H2.R1 of step Erdos1029.erdos_1029.R1.H1.R2.H2.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1_H2_R1

open SimpleGraph

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ), a % 2 = 0 → 302 < a → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ), a % 2 ≠ 0 → 302 < a → ∃ M : ℕ, ∀ s : ℕ, M ≤ s →
    let k := 2 * (2 * s)
    let n := a * (k * 2 ^ (2 * s))
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (ℋ : Finset (Finset (Fin N))) (q : ℝ),
      0 ≤ q ∧ q ≤ 1 ∧
      (∀ S ∈ ℋ, S.card = k) ∧
      (∀ S : Finset (Fin N), (G.IsNClique k S ∨ Gᶜ.IsNClique k S) → S ∈ ℋ) ∧
      (n : ℝ) ≤ (N : ℝ) * q - (ℋ.card : ℝ) * q ^ k

theorem main : H1 → H2 →
    OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : a % 2 = 0
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos1029_erdos_1029_R1_H1_R2_H2_R2_H2_R1_H2_R1
