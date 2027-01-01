import OMAStatements.S_mo_162399_c2

-- Reduction mo-162399-c2.R1 of When is a product of hyperbolic matrices hyperbolic?
-- Credit: @adavidzh

namespace OMA.R_mo_162399_c2_R1
open OMA.S_mo_162399_c2
open scoped ComplexConjugate

/-- First half. -/
def H1 : Prop :=
  ∀ (S : Set M), S.Nonempty → (∀ A ∈ S, admissible A) →
      (good S ↔ ∀ w : List M, w ≠ [] → (∀ A ∈ w, A ∈ S) → spectral w) ∧
      ((∃ P : M, P.det ≠ 0 ∧ ∀ A ∈ S, ∃ B : M,
        A * P = P * B ∧ B 1 0 = 0 ∧ 2 * ‖B 0 0‖ + 1 < ‖B 0 0‖ ^ 2) → good S)

/-- Second half. -/
def H2 : Prop :=
  ∀ (S : Set M), ¬ S.Nonempty → (∀ A ∈ S, admissible A) →
      (good S ↔ ∀ w : List M, w ≠ [] → (∀ A ∈ w, A ∈ S) → spectral w) ∧
      ((∃ P : M, P.det ≠ 0 ∧ ∀ A ∈ S, ∃ B : M,
        A * P = P * B ∧ B 1 0 = 0 ∧ 2 * ‖B 0 0‖ + 1 < ‖B 0 0‖ ^ 2) → good S)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_162399_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro S
  by_cases hc : S.Nonempty
  · exact @h1 S hc
  · exact @h2 S hc

end OMA.R_mo_162399_c2_R1
