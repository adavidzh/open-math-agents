import OMAStatements.S_arxiv_1805_02126_c2

-- Reduction arxiv-1805.02126-c2.R1 of Motivic multiple zeta values reletive to μ_2
-- Credit: @adavidzh

namespace OMA.R_arxiv_1805_02126_c2_R1
open OMA.S_arxiv_1805_02126_c2
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (s N : ℕ), s % 2 = 0 → 3 ≤ s → s + 3 ≤ N → N % 2 = (s + 1) % 2 →
    (Matrix.of fun k n : T N s => e k.1 n.1).det ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (s N : ℕ), s % 2 ≠ 0 → 3 ≤ s → s + 3 ≤ N → N % 2 = (s + 1) % 2 →
    (Matrix.of fun k n : T N s => e k.1 n.1).det ≠ 0

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1805_02126_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s N
  by_cases hc : s % 2 = 0
  · exact @h1 s N hc
  · exact @h2 s N hc

end OMA.R_arxiv_1805_02126_c2_R1
