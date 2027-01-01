import OMAStatements.S_mo_289493_c2

-- Reduction mo-289493-c2.R1 of Stochastic Approximation in Reproducing Kernel Hilbert Space
-- Credit: @adavidzh

namespace OMA.R_mo_289493_c2_R1
open OMA.S_mo_289493_c2
open Filter MeasureTheory
open scoped Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (I H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [m : MeasurableSpace Ω] (ev : I → H →L[ℝ] ℝ) (k : I → H), Nonempty I → (∀ i u, ev i u = inner ℝ (k i) u) →
    Function.Injective (fun u : H => fun i => ev i u) →
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
      (x M : ℕ → Ω → H) (α : ℕ → ℝ) (h : H → H),
    (∃ L, LipschitzWith L h) → h 0 = 0 →
    (∃ (P : H →L[ℝ] H) (c : ℝ), 0 < c ∧
      (∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ (P u) u) ∧
      ∀ u, u ≠ 0 → inner ℝ (P (h u)) u + inner ℝ (P u) (h u) < 0) →
    (∀ t, 0 < α t) → Tendsto α atTop (𝓝 0) →
    Tendsto (fun n => ∑ t ∈ Finset.range n, α t) atTop atTop →
    Summable (fun t => α t ^ 2) →
    StronglyAdapted F x → StronglyAdapted F M →
    (∀ t, Integrable (M t) μ) →
    (∀ t, μ[M (t + 1) | F t] =ᵐ[μ] 0) →
    (∀ t, Integrable (fun ω => ‖M t ω‖ ^ 2) μ) →
    (∃ K : ℝ, 0 < K ∧ ∀ t, ∀ᵐ ω ∂μ,
      μ[fun w => ‖M (t + 1) w‖ ^ 2 | F t] ω ≤ K * (1 + ‖x t ω‖ ^ 2)) →
    (∀ t, ∀ᵐ ω ∂μ, x (t + 1) ω = x t ω + α t • (h (x t ω) + M (t + 1) ω)) →
    (∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ t, ‖x t ω‖ ≤ B) →
    (∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 0))

/-- Second half. -/
def H2 : Prop :=
  ∀ (I H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [m : MeasurableSpace Ω] (ev : I → H →L[ℝ] ℝ) (k : I → H), ¬ Nonempty I → (∀ i u, ev i u = inner ℝ (k i) u) →
    Function.Injective (fun u : H => fun i => ev i u) →
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
      (x M : ℕ → Ω → H) (α : ℕ → ℝ) (h : H → H),
    (∃ L, LipschitzWith L h) → h 0 = 0 →
    (∃ (P : H →L[ℝ] H) (c : ℝ), 0 < c ∧
      (∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ (P u) u) ∧
      ∀ u, u ≠ 0 → inner ℝ (P (h u)) u + inner ℝ (P u) (h u) < 0) →
    (∀ t, 0 < α t) → Tendsto α atTop (𝓝 0) →
    Tendsto (fun n => ∑ t ∈ Finset.range n, α t) atTop atTop →
    Summable (fun t => α t ^ 2) →
    StronglyAdapted F x → StronglyAdapted F M →
    (∀ t, Integrable (M t) μ) →
    (∀ t, μ[M (t + 1) | F t] =ᵐ[μ] 0) →
    (∀ t, Integrable (fun ω => ‖M t ω‖ ^ 2) μ) →
    (∃ K : ℝ, 0 < K ∧ ∀ t, ∀ᵐ ω ∂μ,
      μ[fun w => ‖M (t + 1) w‖ ^ 2 | F t] ω ≤ K * (1 + ‖x t ω‖ ^ 2)) →
    (∀ t, ∀ᵐ ω ∂μ, x (t + 1) ω = x t ω + α t • (h (x t ω) + M (t + 1) ω)) →
    (∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ t, ‖x t ω‖ ≤ B) →
    (∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 0))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_289493_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro I H Ω _inst1 _inst2 _inst3 m ev k
  by_cases hc : Nonempty I
  · exact @h1 I H Ω _inst1 _inst2 _inst3 m ev k hc
  · exact @h2 I H Ω _inst1 _inst2 _inst3 m ev k hc

end OMA.R_mo_289493_c2_R1
