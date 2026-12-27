import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open scoped Classical

/-- Dense six-vertex prime graphs with at most 16 ordered adjacent pairs. -/
def H1 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    14 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ∧
      (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 16 →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

/-- Remaining dense six-vertex prime graphs with more than 16 pairs. -/
def H2 : Prop :=
  ∀ (H : SimpleGraph (Fin 6)),
    (∀ S : Finset (Fin 6), 2 ≤ S.card → S.card < 6 →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    16 < (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main :
    H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 H hprime hgt
  by_cases h16 : (Finset.univ.filter fun p : Fin 6 × Fin 6 => H.Adj p.1 p.2).card ≤ 16
  · exact h1 H hprime ⟨hgt, h16⟩
  · exact h2 H hprime (by omega)

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
