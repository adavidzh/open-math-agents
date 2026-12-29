import OMAReductions.R_Catalan_pillais_conjecture_R2_H2_R1
import Mathlib

namespace CatalanAux

private lemma aux_pow : ∀ n : ℕ, 5 ≤ n → (2 * n + 1 < 2 ^ n) ∧ n ^ 2 < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hge : 5 ≤ n
    · have ih' := ih hge
      constructor
      · have hle : 2 * (n + 1) + 1 ≤ 2 * (2 * n + 1) := by omega
        have hlt : 2 * (2 * n + 1) < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih'.1 (by decide)
        rw [pow_succ]
        omega
      · calc
          (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
          _ < 2 ^ n + 2 ^ n := Nat.add_lt_add ih'.2 ih'.1
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
    · have hn4 : n = 4 := by omega
      subst hn4
      norm_num

private lemma sq_lt_two_pow {n : ℕ} (hn : 5 ≤ n) : n ^ 2 < 2 ^ n :=
  (aux_pow n hn).2

end CatalanAux

theorem OMA.solution : OMA.R_Catalan_pillais_conjecture_R2_H2_R1.H2 := by
  intro p K d hle
  let N := K + d + 1
  let L := Nat.log 2 p
  by_contra hnot
  have hbig : 16 * N ^ 2 < p := Nat.lt_of_not_ge hnot
  have hp0 : 0 < p := by omega
  have hLbound : p ≤ N * (1 + L) := by
    have hKL : K * L ≤ N * L := Nat.mul_le_mul_right L (by omega)
    have hle' : K * (1 + L) + d ≤ N + N * L := by
      calc
        K * (1 + L) + d = (K + d) + K * L := by ring
        _ ≤ N + N * L := Nat.add_le_add (by omega) hKL
    have hN : N + N * L = N * (1 + L) := by ring
    exact hle.trans (hle' |>.trans_eq hN)
  have hRL : 16 * N ^ 2 < N * (1 + L) := hbig.trans_le hLbound
  have hNpos : 0 < N := by
    by_contra hneg
    have hN0 : N = 0 := by omega
    rw [hN0] at hRL
    simp at hRL
  have hlt : 16 * N < 1 + L := by
    have hmul : N * (16 * N) < N * (1 + L) := by
      calc
        N * (16 * N) = 16 * N ^ 2 := by ring
        _ < N * (1 + L) := hRL
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le N)
  have hLge : 16 * N ≤ L := by omega
  have hL5 : 5 ≤ L := by omega
  have h2L : 2 ^ L ≤ p := Nat.pow_log_le_self 2 (by omega)
  have h2le : 2 ^ L ≤ N * (1 + L) := h2L.trans hLbound
  have hNL : N * (1 + L) < L ^ 2 := by
    nlinarith
  have hsq : L ^ 2 < 2 ^ L := CatalanAux.sq_lt_two_pow hL5
  omega

