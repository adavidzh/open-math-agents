import OMAStatements.S_arxiv_2208_07418_c2

-- Reduction arxiv-2208.07418-c2.R1 of Identities with coefficients in simple compact Lie groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_2208_07418_c2_R1
open OMA.S_arxiv_2208_07418_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)), n % 2 = 0 → IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) →
    IsConnected (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) →
    IsSimpleGroup G → NoIdentities G

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)), n % 2 ≠ 0 → IsClosed (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) →
    IsConnected (G : Set (Matrix.unitaryGroup (Fin n) ℂ)) →
    IsSimpleGroup G → NoIdentities G

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2208_07418_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n G
  by_cases hc : n % 2 = 0
  · exact @h1 n G hc
  · exact @h2 n G hc

end OMA.R_arxiv_2208_07418_c2_R1
