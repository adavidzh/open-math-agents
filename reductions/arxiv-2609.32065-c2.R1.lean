import OMAStatements.S_arxiv_2609_32065_c2

-- Reduction arxiv-2609.32065-c2.R1 of Recovering curves from isogeny classes of Prym varieties
-- Credit: @adavidzh

namespace OMA.R_arxiv_2609_32065_c2_R1
open OMA.S_arxiv_2609_32065_c2
open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : K), Nonempty K → v ^ 4 ≠ 1 →
    (∀ a : K, a ≠ v ^ 2 → T v a ≠ v ^ 2 ∧ T v (T v a) = a) ∧
    (∀ a : K, a ≠ 0 → R (T v a) = T v (R a)) ∧
    (∀ S : Finset K, (∀ a ∈ S, a ≠ v ^ 2) → S.image (T v) = S → kS' v S = kS S) ∧
    (∀ S : Finset K, (∀ a ∈ S, a ≠ 0 ∧ a ≠ v ^ 2) → S.image (fun a => R (T v a)) = S →
      reflect (2 * S.card) (kS S) = C (∏ a ∈ S, (-a)) * kS' v S)

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (v : K), ¬ Nonempty K → v ^ 4 ≠ 1 →
    (∀ a : K, a ≠ v ^ 2 → T v a ≠ v ^ 2 ∧ T v (T v a) = a) ∧
    (∀ a : K, a ≠ 0 → R (T v a) = T v (R a)) ∧
    (∀ S : Finset K, (∀ a ∈ S, a ≠ v ^ 2) → S.image (T v) = S → kS' v S = kS S) ∧
    (∀ S : Finset K, (∀ a ∈ S, a ≠ 0 ∧ a ≠ v ^ 2) → S.image (fun a => R (T v a)) = S →
      reflect (2 * S.card) (kS S) = C (∏ a ∈ S, (-a)) * kS' v S)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2609_32065_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 v
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 v hc
  · exact @h2 K _inst1 _inst2 v hc

end OMA.R_arxiv_2609_32065_c2_R1
