import OMAStatements.S_mo_451506_c2

-- Reduction mo-451506-c2.R1 of Complexity of continued fraction arithmetic operations
-- Credit: @adavidzh

namespace OMA.R_mo_451506_c2_R1
open OMA.S_mo_451506_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (op : ℝ → ℝ → ℝ), Function.Injective op → (op = (· + ·) ∨ op = (· * ·)) →
    ∀ k n : ℕ, 0 < n →
    ¬ ∃ f : List ℤ → List ℤ → List ℤ, ∀ a b : ℝ, 0 < a → 0 < b →
      f (cfDigits k a) (cfDigits k b) = cfDigits n (op a b)

/-- Second half. -/
def H2 : Prop :=
  ∀ (op : ℝ → ℝ → ℝ), ¬ Function.Injective op → (op = (· + ·) ∨ op = (· * ·)) →
    ∀ k n : ℕ, 0 < n →
    ¬ ∃ f : List ℤ → List ℤ → List ℤ, ∀ a b : ℝ, 0 < a → 0 < b →
      f (cfDigits k a) (cfDigits k b) = cfDigits n (op a b)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_451506_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro op
  by_cases hc : Function.Injective op
  · exact @h1 op hc
  · exact @h2 op hc

end OMA.R_mo_451506_c2_R1
