import OMAReductions.R_Erdos61_erdos_61_R2_H2_R1_H2_R1_H1_R1

namespace OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1_H1_R1_H1_R1

open Filter
open scoped Classical

/-- Bounded order `m ≤ 300` disconnected case at even `m`. -/
def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 4 ≤ m → Even m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    (∃ u v : Fin m, H.Adj u v) →
    (¬ ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ¬ H.Connected →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

/-- Bounded order `m ≤ 300` disconnected case at odd `m`. -/
def H2 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 4 ≤ m → Odd m → ∀ (H : SimpleGraph (Fin m)),
    2 * (Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2).card ≤ m * (m - 1) →
    (∃ u v : Fin m, H.Adj u v) →
    (¬ ∃ c : Fin m, ∀ u v : Fin m, H.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ¬ H.Connected →
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
      (¬ ∃ g : Fin m ↪ Fin n, H = G.comap g) → n ≤ G.indepNum ^ k ∨ n ≤ G.cliqueNum ^ k

theorem main :
    H1 → H2 → OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hle h4 H hdeg hEdge hNotStar hNotConn
  rcases Nat.even_or_odd m with he | ho
  · exact h1 m hle h4 he H hdeg hEdge hNotStar hNotConn
  · exact h2 m hle h4 ho H hdeg hEdge hNotStar hNotConn

end OMA.R_Erdos61_erdos_61_R2_H2_R1_H2_R1_H1_R1_H1_R1
