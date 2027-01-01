import OMAStatements.S_mo_164725_c2

-- Reduction mo-164725-c2.R1 of Sets of polynomials with restricted set of products
-- Credit: @adavidzh

namespace OMA.R_mo_164725_c2_R1
open OMA.S_mo_164725_c2
open Finset
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] (n m : ℕ), Nonempty K → ((∃ F : Finset (Polynomial K), F.card = n ∧ (∀ f ∈ F, f.Monic) ∧
          (∀ f ∈ F, f ^ 2 ∉ products F) ∧ (products F).card = m) ↔
        (∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, a + a ∉ sums A) ∧
          (sums A).card = m)) ∧
      (∀ F : Finset (Polynomial K), F.card = n → (∀ f ∈ F, f.Monic) →
        (∀ f ∈ F, f ^ 2 ∉ products F) →
        2 * n - 3 ≤ (products F).card ∧ (products F).card ≤ n.choose 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] (n m : ℕ), ¬ Nonempty K → ((∃ F : Finset (Polynomial K), F.card = n ∧ (∀ f ∈ F, f.Monic) ∧
          (∀ f ∈ F, f ^ 2 ∉ products F) ∧ (products F).card = m) ↔
        (∃ A : Finset ℕ, A.card = n ∧ (∀ a ∈ A, a + a ∉ sums A) ∧
          (sums A).card = m)) ∧
      (∀ F : Finset (Polynomial K), F.card = n → (∀ f ∈ F, f.Monic) →
        (∀ f ∈ F, f ^ 2 ∉ products F) →
        2 * n - 3 ≤ (products F).card ∧ (products F).card ≤ n.choose 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_164725_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 n m
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 n m hc
  · exact @h2 K _inst1 n m hc

end OMA.R_mo_164725_c2_R1
