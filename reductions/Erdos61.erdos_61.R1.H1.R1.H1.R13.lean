import OMAReductions.R_Erdos61_erdos_61_R1_H1_R1

-- Reduction Erdos61.erdos_61.R1.H1.R1.H1.R13 of step Erdos61.erdos_61.R1.H1.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos61_erdos_61_R1_H1_R1_H1_R13

open Filter
open Finset
open Erdos61

/-- Residue class `14`: `14` divides the split parameter. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 14 = 0 → ((∃ c > (0 : ℝ), IsErdosHajnalLowerBound (⊤ : SimpleGraph (Fin m)) (fun n : ℕ => (n : ℝ) ^ c)))

/-- Complement of the residue class `14`. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 14 ≠ 0 → ((∃ c > (0 : ℝ), IsErdosHajnalLowerBound (⊤ : SimpleGraph (Fin m)) (fun n : ℕ => (n : ℝ) ^ c)))

theorem main : H1 → H2 → OMA.R_Erdos61_erdos_61_R1_H1_R1.H1 := by
  intro h1 h2 m
  by_cases hc : m % 14 = 0
  · exact h1 m hc
  · exact h2 m hc

end OMA.R_Erdos61_erdos_61_R1_H1_R1_H1_R13
