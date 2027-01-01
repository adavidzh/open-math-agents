import OMAStatements.S_mo_277570_c2

-- Reduction mo-277570-c2.R1 of A cubic system with two nested limit cycles with opposite orientations(2)
-- Credit: @adavidzh

namespace OMA.R_mo_277570_c2_R1
open OMA.S_mo_277570_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (c d : Fin 10 → ℝ) (a b : ℝ), Function.Injective c → 0 < a → a < b →
    (∀ x y, x ^ 2 + y ^ 2 = a → radial c d x y = 0) →
    (∀ x y, x ^ 2 + y ^ 2 = b → radial c d x y = 0) →
    (((∀ x y, x ^ 2 + y ^ 2 = a → 0 < angular c d x y) ∧
        (∀ x y, x ^ 2 + y ^ 2 = b → angular c d x y < 0)) ∨
      ((∀ x y, x ^ 2 + y ^ 2 = a → angular c d x y < 0) ∧
        (∀ x y, x ^ 2 + y ^ 2 = b → 0 < angular c d x y))) →
    ∃ x y, a < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < b ∧ cubic c x y = 0 ∧ cubic d x y = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (c d : Fin 10 → ℝ) (a b : ℝ), ¬ Function.Injective c → 0 < a → a < b →
    (∀ x y, x ^ 2 + y ^ 2 = a → radial c d x y = 0) →
    (∀ x y, x ^ 2 + y ^ 2 = b → radial c d x y = 0) →
    (((∀ x y, x ^ 2 + y ^ 2 = a → 0 < angular c d x y) ∧
        (∀ x y, x ^ 2 + y ^ 2 = b → angular c d x y < 0)) ∨
      ((∀ x y, x ^ 2 + y ^ 2 = a → angular c d x y < 0) ∧
        (∀ x y, x ^ 2 + y ^ 2 = b → 0 < angular c d x y))) →
    ∃ x y, a < x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 < b ∧ cubic c x y = 0 ∧ cubic d x y = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_277570_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro c d a b
  by_cases hc : Function.Injective c
  · exact @h1 c d a b hc
  · exact @h2 c d a b hc

end OMA.R_mo_277570_c2_R1
