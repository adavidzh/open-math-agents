import OMAStatements.S_oeis_a289002_c2

-- Reduction oeis-a289002-c2.R1 of A289002: Positions of 0 in A289235; complement of A289151.
-- Credit: @adavidzh

namespace OMA.R_oeis_a289002_c2_R1
open OMA.S_oeis_a289002_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (m : ℝ), m ≤ 1 ∧ 1.28 ≤ m ∧ m < 1.29 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
        ∀ n : ℕ, 3 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < m - 1

/-- Second half. -/
def H2 : Prop :=
  ∃ (m : ℝ), ¬ m ≤ 1 ∧ 1.28 ≤ m ∧ m < 1.29 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds m) ∧
        ∀ n : ℕ, 3 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < m - 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a289002_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨m, _hc, hrest⟩
  exact ⟨m, hrest⟩

end OMA.R_oeis_a289002_c2_R1
