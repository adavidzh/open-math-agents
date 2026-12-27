import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open scoped Classical

/-- Middle six-vertex prime graphs with 11 or 12 ordered adjacent pairs. -/
def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    10 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ∧
      (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 12 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

/-- Middle six-vertex prime graphs with 13 or 14 ordered adjacent pairs. -/
def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    12 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ∧
      (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 14 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main :
    H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 H hprime hmid
  by_cases h12 : (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 12
  · exact h1 H hprime ⟨hmid.1, h12⟩
  · exact h2 H hprime ⟨by omega, hmid.2⟩

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
