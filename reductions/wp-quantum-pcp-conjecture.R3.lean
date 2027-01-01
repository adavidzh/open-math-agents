import OMAStatements.S_wp_quantum_pcp_conjecture

-- Reduction wp-quantum-pcp-conjecture.R3 of Quantum PCP conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_quantum_pcp_conjecture_R3
open OMA.S_wp_quantum_pcp_conjecture
open Turing
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ ∃ (eps : ℚ), 0 < k ∧ 0 < eps ∧
      ∀ gapPower : ℕ,
        ∃ (s l q B d : ℕ) (machine : Compiler s l q), 0 < B ∧
          ∀ I : Instance, I.Valid 5 →
            1 / ((I.encode.length + 1 : ℕ) : ℚ) ^ gapPower ≤ I.upper - I.lower →
            (I.Yes ∨ I.No) → ∃ (t : ℕ) (C : Circuit), C.Valid ∧
              t ≤ B * (I.encode.length + 1) ^ d ∧
              let out := compile machine I.encode t
              out.l = none ∧ out.stk 0 = C.encode ∧
                (2 / 3 : ℝ) ≤ C.success (GoodOutcome eps I k)

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ ∃ (eps : ℚ), 0 < k ∧ 0 < eps ∧
      ∀ gapPower : ℕ,
        ∃ (s l q B d : ℕ) (machine : Compiler s l q), 0 < B ∧
          ∀ I : Instance, I.Valid 5 →
            1 / ((I.encode.length + 1 : ℕ) : ℚ) ^ gapPower ≤ I.upper - I.lower →
            (I.Yes ∨ I.No) → ∃ (t : ℕ) (C : Circuit), C.Valid ∧
              t ≤ B * (I.encode.length + 1) ^ d ∧
              let out := compile machine I.encode t
              out.l = none ∧ out.stk 0 = C.encode ∧
                (2 / 3 : ℝ) ≤ C.success (GoodOutcome eps I k)

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_quantum_pcp_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_wp_quantum_pcp_conjecture_R3
