import OMAReductions.R_Erdos661_erdos_661_R2_H2_R2_H2_R1

-- Reduction Erdos661.erdos_661.R2.H2.R2.H2.R1.H1.R1 of step Erdos661.erdos_661.R2.H2.R2.H2.R1.H1
-- Credit: @adavidzh

namespace OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1_H1_R1

open Filter EuclideanGeometry
open scoped Classical

/-- Even point count `n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℝ²) (D : Finset ℝ), n % 2 = 0 → 3*n ≤ S.card →
    (∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y).card ≤ n) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      Erdos661.crossDistanceSet A B ⊆ D

/-- Odd point count `n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℝ²) (D : Finset ℝ), n % 2 ≠ 0 → 3*n ≤ S.card →
    (∀ x ∈ S, (S.filter fun y => Relation.ReflTransGen
        (fun a b => a ∈ S ∧ b ∈ S ∧ dist a b ∉ D) x y).card ≤ n) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      Erdos661.crossDistanceSet A B ⊆ D

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 n S D hS hsm
  by_cases h : n % 2 = 0
  · exact h1 n S D h hS hsm
  · exact h2 n S D h hS hsm

end OMA.R_Erdos661_erdos_661_R2_H2_R2_H2_R1_H1_R1
