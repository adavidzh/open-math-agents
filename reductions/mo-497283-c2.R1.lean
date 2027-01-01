import OMAStatements.S_mo_497283_c2

-- Reduction mo-497283-c2.R1 of $\mathcal{P}$-rook polynomial of a grid
-- Credit: @adavidzh

namespace OMA.R_mo_497283_c2_R1
open OMA.S_mo_497283_c2
open Finset Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (B : Board), Nonempty (Board) → rook B ∅ = 1 ∧
    ∀ S : Board, S ⊆ B → ∀ p ∈ S,
      rook B S = rook B (S.erase p) +
        X * rook B (remaining B (S.erase p) p)

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : Board), ¬ Nonempty (Board) → rook B ∅ = 1 ∧
    ∀ S : Board, S ⊆ B → ∀ p ∈ S,
      rook B S = rook B (S.erase p) +
        X * rook B (remaining B (S.erase p) p)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_497283_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B
  by_cases hc : Nonempty (Board)
  · exact @h1 B hc
  · exact @h2 B hc

end OMA.R_mo_497283_c2_R1
