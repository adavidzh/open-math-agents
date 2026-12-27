import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open scoped Classical

/-- Sparse six-vertex prime graphs with at most 8 ordered adjacent pairs. -/
def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 8 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

/-- Sparse six-vertex prime graphs with 9 or 10 ordered adjacent pairs. -/
def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    8 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ∧
      (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 10 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main :
    H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 H hprime h10
  by_cases h8 : (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 8
  · exact h1 H hprime h8
  · exact h2 H hprime ⟨by omega, h10⟩

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
