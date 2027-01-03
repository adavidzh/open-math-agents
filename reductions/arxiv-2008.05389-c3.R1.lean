import OMAStatements.S_arxiv_2008_05389_c3

-- Reduction arxiv-2008.05389-c3.R1 of Bridge to Hyperbolic Polygonal Billiards
-- Credit: @adavidzh

namespace OMA.R_arxiv_2008_05389_c3_R1
open OMA.S_arxiv_2008_05389_c3
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → ∀ᶠ p in residual {p : Fin (n + 3) → Plane // IsSimple p ∧ ¬ Convex ℝ (inside p)},
      ∀ r : ℝ, 0 < r → IsConnected (table p.1 r) → IsErgodicBilliard p.1 r

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → ∀ᶠ p in residual {p : Fin (n + 3) → Plane // IsSimple p ∧ ¬ Convex ℝ (inside p)},
      ∀ r : ℝ, 0 < r → IsConnected (table p.1 r) → IsErgodicBilliard p.1 r

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2008_05389_c3.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2008_05389_c3_R1
