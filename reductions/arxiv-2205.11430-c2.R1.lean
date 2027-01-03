import OMAStatements.S_arxiv_2205_11430_c2

-- Reduction arxiv-2205.11430-c2.R1 of Conjectures on the Khovanov Homology of Torus Knots, Twist Knots, and Legendrian Simple Knots
-- Credit: @adavidzh

namespace OMA.R_arxiv_2205_11430_c2_R1
open OMA.S_arxiv_2205_11430_c2
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (n q : ℕ) (b : Bool), n % 2 = 0 → 1 ≤ n → 2 ≤ q → Nat.Coprime (n + 1) q →
    ∀ K : Braid, IsKnot K →
      (∀ i j : ℤ, Nonempty (Kh K i j ≃ₗ[ℤ] Kh (torus n q b) i j)) →
      Relation.EqvGen Markov K (torus n q b)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n q : ℕ) (b : Bool), n % 2 ≠ 0 → 1 ≤ n → 2 ≤ q → Nat.Coprime (n + 1) q →
    ∀ K : Braid, IsKnot K →
      (∀ i j : ℤ, Nonempty (Kh K i j ≃ₗ[ℤ] Kh (torus n q b) i j)) →
      Relation.EqvGen Markov K (torus n q b)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2205_11430_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n q b
  by_cases hc : n % 2 = 0
  · exact @h1 n q b hc
  · exact @h2 n q b hc

end OMA.R_arxiv_2205_11430_c2_R1
