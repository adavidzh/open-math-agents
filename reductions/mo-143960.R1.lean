import OMAStatements.S_mo_143960

-- Reduction mo-143960.R1 of Proving conformal invariance of a field theory by property of its stress energy tensor.
-- Credit: @adavidzh

namespace OMA.R_mo_143960_R1
open OMA.S_mo_143960

/-- First half. -/
def H1 : Prop :=
  ∀ (Txx Txy Tyx Tyy : ℝ × ℝ → ℝ) (x y ux uy vx vy wx wy a b ax ay bx by_ : ℝ), Function.Injective Txx → (HasDerivAt (fun t => Txx (x + t, y)) ux 0 → HasDerivAt (fun t => Txx (x, y + t)) uy 0 → HasDerivAt (fun t => Txy (x + t, y)) vx 0 → HasDerivAt (fun t => Txy (x, y + t)) vy 0 → HasDerivAt (fun t => Tyy (x + t, y)) wx 0 → HasDerivAt (fun t => Tyy (x, y + t)) wy 0 → (∀ p, Txy p = Tyx p) → (∀ p, Txx p + Tyy p = 0) → ux + vy = 0 → vx + wy = 0 → ux = -vy ∧ uy = vx ∧ (⟨ux, -vx⟩ : ℂ) + Complex.I * ⟨uy, -vy⟩ = 0 ∧ Tzz (Txx (x, y)) (Txy (x, y)) (Tyy (x, y)) = ⟨Txx (x, y), -Txy (x, y)⟩) ∧ (Txy (x, y) = Tyx (x, y) → Txx (x, y) + Tyy (x, y) = 0 → ux + vy = 0 → vx + wy = 0 → ax = by_ → ay = -bx → (ax * Txx (x, y) + a * ux + bx * Txy (x, y) + b * vx) + (ay * Tyx (x, y) + a * vy + by_ * Tyy (x, y) + b * wy) = 0) ∧ (HasDerivAt (fun t => (x + t) ^ 2 - y ^ 2) (2 * x) 0 ∧ HasDerivAt (fun t => x ^ 2 - (y + t) ^ 2) (-2 * y) 0 ∧ HasDerivAt (fun t => -2 * (x + t) * y) (-2 * y) 0 ∧ HasDerivAt (fun t => -2 * x * (y + t)) (-2 * x) 0 ∧ (x ^ 2 - y ^ 2) + (y ^ 2 - x ^ 2) = 0 ∧ 2 * x + (-2 * x) = 0 ∧ (-2 * y) + 2 * y = 0) ∧ ((1 : ℝ) + 1 ≠ 0 ∧ (1 : ℝ) * 1 + 0 + 0 * 0 + 0 + (0 * 0 + 0 + 1 * 1 + 0) ≠ 0)

/-- Second half. -/
def H2 : Prop :=
  ∀ (Txx Txy Tyx Tyy : ℝ × ℝ → ℝ) (x y ux uy vx vy wx wy a b ax ay bx by_ : ℝ), ¬ Function.Injective Txx → (HasDerivAt (fun t => Txx (x + t, y)) ux 0 → HasDerivAt (fun t => Txx (x, y + t)) uy 0 → HasDerivAt (fun t => Txy (x + t, y)) vx 0 → HasDerivAt (fun t => Txy (x, y + t)) vy 0 → HasDerivAt (fun t => Tyy (x + t, y)) wx 0 → HasDerivAt (fun t => Tyy (x, y + t)) wy 0 → (∀ p, Txy p = Tyx p) → (∀ p, Txx p + Tyy p = 0) → ux + vy = 0 → vx + wy = 0 → ux = -vy ∧ uy = vx ∧ (⟨ux, -vx⟩ : ℂ) + Complex.I * ⟨uy, -vy⟩ = 0 ∧ Tzz (Txx (x, y)) (Txy (x, y)) (Tyy (x, y)) = ⟨Txx (x, y), -Txy (x, y)⟩) ∧ (Txy (x, y) = Tyx (x, y) → Txx (x, y) + Tyy (x, y) = 0 → ux + vy = 0 → vx + wy = 0 → ax = by_ → ay = -bx → (ax * Txx (x, y) + a * ux + bx * Txy (x, y) + b * vx) + (ay * Tyx (x, y) + a * vy + by_ * Tyy (x, y) + b * wy) = 0) ∧ (HasDerivAt (fun t => (x + t) ^ 2 - y ^ 2) (2 * x) 0 ∧ HasDerivAt (fun t => x ^ 2 - (y + t) ^ 2) (-2 * y) 0 ∧ HasDerivAt (fun t => -2 * (x + t) * y) (-2 * y) 0 ∧ HasDerivAt (fun t => -2 * x * (y + t)) (-2 * x) 0 ∧ (x ^ 2 - y ^ 2) + (y ^ 2 - x ^ 2) = 0 ∧ 2 * x + (-2 * x) = 0 ∧ (-2 * y) + 2 * y = 0) ∧ ((1 : ℝ) + 1 ≠ 0 ∧ (1 : ℝ) * 1 + 0 + 0 * 0 + 0 + (0 * 0 + 0 + 1 * 1 + 0) ≠ 0)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_143960.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro Txx Txy Tyx Tyy x y ux uy vx vy wx wy a b ax ay bx by_
  by_cases hc : Function.Injective Txx
  · exact @h1 Txx Txy Tyx Tyy x y ux uy vx vy wx wy a b ax ay bx by_ hc
  · exact @h2 Txx Txy Tyx Tyy x y ux uy vx vy wx wy a b ax ay bx by_ hc

end OMA.R_mo_143960_R1
