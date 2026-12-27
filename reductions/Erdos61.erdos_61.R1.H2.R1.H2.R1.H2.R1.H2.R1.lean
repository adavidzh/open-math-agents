import OMAReductions.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Prime forbidden graphs on at least seven vertices, even order. -/
def H1 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 7 ≤ m → Even m →
    (∀ S : Finset (Fin m), 2 ≤ S.card → S.card < m →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

/-- Prime forbidden graphs on at least seven vertices, odd order. -/
def H2 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), 7 ≤ m → Odd m →
    (∀ S : Finset (Fin m), 2 ≤ S.card → S.card < m →
      ¬ (∀ u ∉ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u v ↔ H.Adj u w)) →
    ∃ k : ℕ, Erdos61.IsErdosHajnalLowerBound H
      (fun n : ℕ => (n : ℝ) ^ (1 / ((k : ℝ) + 1)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m H hm hprime
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m H hm he hprime
  · exact h2 m H hm ho hprime

end OMA.R_Erdos61_erdos_61_R1_H2_R1_H2_R1_H2_R1_H2_R1
