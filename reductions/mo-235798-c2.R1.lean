import OMAStatements.S_mo_235798_c2

-- Reduction mo-235798-c2.R1 of Can one divide by the cardinal of an amorphous set?
-- Credit: @adavidzh

namespace OMA.R_mo_235798_c2_R1
open OMA.S_mo_235798_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ) (X Y : Type) (a : FM X) (b : FM Y), k % 2 = 0 → Equipotent (timesAtoms a k) (timesAtoms b k) → Equipotent a.act b.act

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ) (X Y : Type) (a : FM X) (b : FM Y), k % 2 ≠ 0 → Equipotent (timesAtoms a k) (timesAtoms b k) → Equipotent a.act b.act

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_235798_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k X Y a b
  by_cases hc : k % 2 = 0
  · exact @h1 k X Y a b hc
  · exact @h2 k X Y a b hc

end OMA.R_mo_235798_c2_R1
