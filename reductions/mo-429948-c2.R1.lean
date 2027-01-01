import OMAStatements.S_mo_429948_c2

-- Reduction mo-429948-c2.R1 of What kind of points are left in the set with rationals subtracted, who contains all rationals and is null?
-- Credit: @adavidzh

namespace OMA.R_mo_429948_c2_R1
open OMA.S_mo_429948_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (q : ℕ → ℚ), Function.Injective q → Function.Surjective q →
    let G : Set ℝ := ⋂ n : ℕ, ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
    ∀ x : ℝ, x ∈ G \ Set.range ((↑) : ℚ → ℝ) ↔
      Irrational x ∧ ∀ m : ℕ, ∃ i ≥ m, ∃ k : ℕ,
        2 ^ (i + 2) ≤ (10 : ℕ) ^ k ∧ 10 ^ k < 10 * 2 ^ (i + 2) ∧
        |⌊(10 : ℝ) ^ (k + m) * x⌋ - ⌊(10 : ℝ) ^ (k + m) * (q i : ℝ)⌋| ≤ 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (q : ℕ → ℚ), ¬ Function.Injective q → Function.Surjective q →
    let G : Set ℝ := ⋂ n : ℕ, ⋃ i : ℕ,
      Set.Ioo ((q i : ℝ) - 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
        ((q i : ℝ) + 1 / (2 ^ (i + 2) * ((n : ℝ) + 1)))
    ∀ x : ℝ, x ∈ G \ Set.range ((↑) : ℚ → ℝ) ↔
      Irrational x ∧ ∀ m : ℕ, ∃ i ≥ m, ∃ k : ℕ,
        2 ^ (i + 2) ≤ (10 : ℕ) ^ k ∧ 10 ^ k < 10 * 2 ^ (i + 2) ∧
        |⌊(10 : ℝ) ^ (k + m) * x⌋ - ⌊(10 : ℝ) ^ (k + m) * (q i : ℝ)⌋| ≤ 1

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_429948_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro q
  by_cases hc : Function.Injective q
  · exact @h1 q hc
  · exact @h2 q hc

end OMA.R_mo_429948_c2_R1
