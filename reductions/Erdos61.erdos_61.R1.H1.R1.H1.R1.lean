import OMAReductions.R_Erdos61_erdos_61_R1_H1_R1

namespace OMA.R_Erdos61_erdos_61_R1_H1_R1_H1_R1

/-- Complete-graph bound at even vertex orders. -/
def H1 : Prop :=
  ∀ m : ℕ, Even m →
    ((∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (⊤ : SimpleGraph (Fin m))
      (fun n : ℕ => (n : ℝ) ^ c)))

/-- Complete-graph bound at odd vertex orders. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m →
    ((∃ c > (0 : ℝ), Erdos61.IsErdosHajnalLowerBound (⊤ : SimpleGraph (Fin m))
      (fun n : ℕ => (n : ℝ) ^ c)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H1_R1.H1 := by
  intro h1 h2 m
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m he
  · exact h2 m ho

end OMA.R_Erdos61_erdos_61_R1_H1_R1_H1_R1
