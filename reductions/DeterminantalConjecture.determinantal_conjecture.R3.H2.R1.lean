import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R3

-- Reduction DeterminantalConjecture.determinantal_conjecture.R3.H2.R1 of step DeterminantalConjecture.determinantal_conjecture.R3.H2
-- Credit: @adavidzh

open Matrix Finset

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1

open OMA.R_DeterminantalConjecture_determinantal_conjecture_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ)) (c : ℂ) (x : n ⊕ n → ℂ × ℂ) (d : ℝ), Nonempty n → let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    0 < d → (∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1) →
    (∀ σ, d ≤ (G σ x).re) →
    (fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)) ∉
      convexHull ℝ {v | ∃ σ, (G σ x).re = d ∧
        v = fun i => (G σ (Function.update x i (1,0)), G σ (Function.update x i (0,1)))}

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (U : unitary (Matrix n n ℂ)) (c : ℂ) (x : n ⊕ n → ℂ × ℂ) (d : ℝ), ¬ Nonempty n → let T (y : n ⊕ n → ℂ × ℂ) (i j : n) :=
      (y (.inl i)).1 * (y (.inr j)).1 + (y (.inl i)).2 * (y (.inr j)).2
    let G (σ : Equiv.Perm n) (y : n ⊕ n → ℂ × ℂ) :=
      c * ((Matrix.of fun i j => U.val i j * T y i j).det * (star U.val).det -
        ∏ i, T y i (σ i))
    0 < d → (∀ i, Complex.normSq (x i).1 + Complex.normSq (x i).2 = 1) →
    (∀ σ, d ≤ (G σ x).re) →
    (fun i => ((d : ℂ) * star (x i).1, (d : ℂ) * star (x i).2)) ∉
      convexHull ℝ {v | ∃ σ, (G σ x).re = d ∧
        v = fun i => (G σ (Function.update x i (1,0)), G σ (Function.update x i (0,1)))}

theorem main : H1 → H2 →
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n _inst1 _inst2 U c x d
  by_cases hc : Nonempty n
  · exact @h1 n _inst1 _inst2 U c x d hc
  · exact @h2 n _inst1 _inst2 U c x d hc

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R3_H2_R1
