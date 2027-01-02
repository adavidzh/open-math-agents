import OMAStatements.S_arxiv_2212_12764_c2

-- Reduction arxiv-2212.12764-c2.R1 of A Result on the Small Quasi-Kernel Conjecture
-- Credit: @adavidzh

namespace OMA.R_arxiv_2212_12764_c2_R1
open OMA.S_arxiv_2212_12764_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop), Nonempty V → (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (A : V → V → Prop), ¬ Nonempty V → (∀ v, ¬ A v v) → (∀ v, ∃ u, A u v) →
    ∃ Q : Finset V, IsQuasiKernel A Q ∧ 2 * Q.card ≤ Fintype.card V

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2212_12764_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 A
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 A hc
  · exact @h2 V _inst1 A hc

end OMA.R_arxiv_2212_12764_c2_R1
