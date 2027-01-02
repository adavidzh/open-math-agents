import OMAStatements.S_arxiv_2402_00158_c2

-- Reduction arxiv-2402.00158-c2.R1 of Zero fibers of quaternionic quotient singularities
-- Credit: @adavidzh

namespace OMA.R_arxiv_2402_00158_c2_R1
open OMA.S_arxiv_2402_00158_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (Sp n)) (g : ℕ), n % 2 = 0 → 0 < n → Finite W →
    Subgroup.closure {w : Sp n | w ∈ W ∧ IsReflection w} = W → IsIrreducible W →
    g * n = 2 * Set.ncard {w : Sp n | w ∈ W ∧ IsReflection w} →
    ∃ K : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ), zeroFiberIdeal W ≤ K ∧
      Module.finrank ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ K) = (g + 1) ^ n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (W : Subgroup (Sp n)) (g : ℕ), n % 2 ≠ 0 → 0 < n → Finite W →
    Subgroup.closure {w : Sp n | w ∈ W ∧ IsReflection w} = W → IsIrreducible W →
    g * n = 2 * Set.ncard {w : Sp n | w ∈ W ∧ IsReflection w} →
    ∃ K : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ), zeroFiberIdeal W ≤ K ∧
      Module.finrank ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ K) = (g + 1) ^ n

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2402_00158_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n W g
  by_cases hc : n % 2 = 0
  · exact @h1 n W g hc
  · exact @h2 n W g hc

end OMA.R_arxiv_2402_00158_c2_R1
