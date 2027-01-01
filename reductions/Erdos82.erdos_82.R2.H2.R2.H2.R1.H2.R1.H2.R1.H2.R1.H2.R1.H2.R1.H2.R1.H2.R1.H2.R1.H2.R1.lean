import OMAReductions.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos82.erdos_82.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos82.erdos_82.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open OMA.R_Erdos82_erdos_82_R2_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (K : ℕ), K % 2 = 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → ∃ T : ℕ, ∀ t ≥ T, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)), 2 ^ (2 * t ^ 2) ≤ U.card →
    (∀ A B : Finset (Fin n), A ⊆ U → B ⊆ U → Disjoint A B →
      U.card ≤ 2 ^ t * A.card → U.card ≤ 2 ^ t * B.card →
      (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)) →
    ∃ S : Subgraph G, S.verts ⊆ (U : Set (Fin n)) ∧
      Erdos82.IsRegularInduced S ∧ K * (t + 1) ^ 2 ≤ S.verts.ncard

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : ℕ), K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → K % 2 ≠ 0 → ∃ T : ℕ, ∀ t ≥ T, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    (U : Finset (Fin n)), 2 ^ (2 * t ^ 2) ≤ U.card →
    (∀ A B : Finset (Fin n), A ⊆ U → B ⊆ U → Disjoint A B →
      U.card ≤ 2 ^ t * A.card → U.card ≤ 2 ^ t * B.card →
      (∃ a ∈ A, ∃ b ∈ B, G.Adj a b) ∧ (∃ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)) →
    ∃ S : Subgraph G, S.verts ⊆ (U : Set (Fin n)) ∧
      Erdos82.IsRegularInduced S ∧ K * (t + 1) ^ 2 ≤ S.verts.ncard

theorem main : H1 → H2 →
    OMA.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K
  by_cases hc : K % 2 = 0
  · exact @h1 K hc
  · exact @h2 K hc

end OMA.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
