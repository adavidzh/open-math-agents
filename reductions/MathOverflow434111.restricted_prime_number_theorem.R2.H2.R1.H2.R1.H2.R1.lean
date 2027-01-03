import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1_H2_R1

-- Reduction MathOverflow434111.restricted_prime_number_theorem.R2.H2.R1.H2.R1.H2.R1 of step MathOverflow434111.restricted_prime_number_theorem.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1_H2_R1_H2_R1

open MathOverflow434111 Filter Topology Asymptotics
open OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 1 ≤ ε → ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, k ≤ piRestricted n ∧
    (n : ℝ) ≤ (1 + ε) * (2 * (k : ℝ) * Real.log (k : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 1 ≤ ε → ∀ᶠ k : ℕ in atTop, ∃ n : ℕ, k ≤ piRestricted n ∧
    (n : ℝ) ≤ (1 + ε) * (2 * (k : ℝ) * Real.log (k : ℝ))

theorem main : H1 → H2 →
    OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1_H2_R1_H2_R1
