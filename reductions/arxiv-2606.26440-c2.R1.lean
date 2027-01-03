import OMAStatements.S_arxiv_2606_26440_c2

-- Reduction arxiv-2606.26440-c2.R1 of Optimal homological vanishing: cancellation of character sums and Patterson's conjecture over $\mathbb{F}_q[t]$
-- Credit: @adavidzh

namespace OMA.R_arxiv_2606_26440_c2_R1
open OMA.S_arxiv_2606_26440_c2
open Polynomial Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F], Nonempty F → Odd p → ∀ (χ : MulChar F ℂ) (ℓ k : ℕ), ℓ.Prime → 0 < k →
    (orderOf χ = ℓ ^ k ∨ Odd ℓ ∧ orderOf χ = 2 * ℓ ^ k) →
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      (Fintype.card F : ℝ) ^ ((1 / 2 + 1 / (ℓ : ℝ) ^ k - δ) * (n : ℝ)) ≤
        ‖primeSum p χ n‖ / (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F], ¬ Nonempty F → Odd p → ∀ (χ : MulChar F ℂ) (ℓ k : ℕ), ℓ.Prime → 0 < k →
    (orderOf χ = ℓ ^ k ∨ Odd ℓ ∧ orderOf χ = 2 * ℓ ^ k) →
    ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop,
      (Fintype.card F : ℝ) ^ ((1 / 2 + 1 / (ℓ : ℝ) ^ k - δ) * (n : ℝ)) ≤
        ‖primeSum p χ n‖ / (Fintype.card F : ℝ) ^ ((n : ℝ) / 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2606_26440_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro F _inst1 _inst2 p _inst4 _inst5
  by_cases hc : Nonempty F
  · exact @h1 F _inst1 _inst2 p _inst4 _inst5 hc
  · exact @h2 F _inst1 _inst2 p _inst4 _inst5 hc

end OMA.R_arxiv_2606_26440_c2_R1
