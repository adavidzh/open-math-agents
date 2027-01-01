import OMAStatements.S_mo_132869_c2

-- Reduction mo-132869-c2.R1 of trace-class embeddings
-- Credit: @adavidzh

namespace OMA.R_mo_132869_c2_R1
open OMA.S_mo_132869_c2
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ {𝕜 H Ω : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] (μ : Measure Ω) (J : H →L[𝕜] Lp 𝕜 2 μ), Nonempty 𝕜 → Function.Injective J →
    (TraceClass J ↔
      ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable (fun k => (2 : ℝ)^k * ε k) ∧
        ∀ k : ℕ, ∃ V : Submodule 𝕜 (Lp 𝕜 2 μ), FiniteDimensional 𝕜 V ∧
          Module.finrank 𝕜 V ≤ 2^k ∧
          ∀ x : H, ‖x‖ ≤ 1 → ∃ y : V, ‖J x - (y : Lp 𝕜 2 μ)‖ ≤ ε k)

/-- Second half. -/
def H2 : Prop :=
  ∀ {𝕜 H Ω : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [MeasurableSpace Ω] (μ : Measure Ω) (J : H →L[𝕜] Lp 𝕜 2 μ), ¬ Nonempty 𝕜 → Function.Injective J →
    (TraceClass J ↔
      ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable (fun k => (2 : ℝ)^k * ε k) ∧
        ∀ k : ℕ, ∃ V : Submodule 𝕜 (Lp 𝕜 2 μ), FiniteDimensional 𝕜 V ∧
          Module.finrank 𝕜 V ≤ 2^k ∧
          ∀ x : H, ‖x‖ ≤ 1 → ∃ y : V, ‖J x - (y : Lp 𝕜 2 μ)‖ ≤ ε k)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_132869_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro 𝕜 H Ω _inst1 _inst2 _inst3 _inst4 _inst5 μ J
  by_cases hc : Nonempty 𝕜
  · exact @h1 𝕜 H Ω _inst1 _inst2 _inst3 _inst4 _inst5 μ J hc
  · exact @h2 𝕜 H Ω _inst1 _inst2 _inst3 _inst4 _inst5 μ J hc

end OMA.R_mo_132869_c2_R1
