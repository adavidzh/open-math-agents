import OMAStatements.S_arxiv_2611_14105_c2

-- Reduction arxiv-2611.14105-c2.R1 of Thom Morphisms, Self-Intersection, and the Sectional Category of a Section
-- Credit: @adavidzh

namespace OMA.R_arxiv_2611_14105_c2_R1
open OMA.S_arxiv_2611_14105_c2
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (k r : ℕ), k % 2 = 0 → (∀ j : ℕ, x k r ^ (r + j) = (-uS k r) ^ j * x k r ^ r) ∧
    x k r ^ (k + r) ≠ 0 ∧ x k r ^ (k + r + 1) = 0 ∧
    Ideal.span {x k r} ^ (k + r) ≠ ⊥ ∧ Ideal.span {x k r} ^ (k + r + 1) = ⊥

/-- Second half. -/
def H2 : Prop :=
  ∀ (k r : ℕ), k % 2 ≠ 0 → (∀ j : ℕ, x k r ^ (r + j) = (-uS k r) ^ j * x k r ^ r) ∧
    x k r ^ (k + r) ≠ 0 ∧ x k r ^ (k + r + 1) = 0 ∧
    Ideal.span {x k r} ^ (k + r) ≠ ⊥ ∧ Ideal.span {x k r} ^ (k + r + 1) = ⊥

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2611_14105_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k r
  by_cases hc : k % 2 = 0
  · exact @h1 k r hc
  · exact @h2 k r hc

end OMA.R_arxiv_2611_14105_c2_R1
