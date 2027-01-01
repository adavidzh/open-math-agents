import OMAStatements.S_mo_215932_c2

-- Reduction mo-215932-c2.R1 of largest subgroup of $Out(\hat{F_2})$ which preserves the Nielsen invariant
-- Credit: @adavidzh

namespace OMA.R_mo_215932_c2_R1
open OMA.S_mo_215932_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (p q : G × G), Nonempty G → NielsenEquiv p q →
    Subgroup.closure {p.1, p.2} = Subgroup.closure {q.1, q.2} ∧
    (∃ g : G, (Subgroup.zpowers (bracket p.1 p.2)).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (bracket q.1 q.2)) ∧
    orderOf (bracket p.1 p.2) = orderOf (bracket q.1 q.2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (p q : G × G), ¬ Nonempty G → NielsenEquiv p q →
    Subgroup.closure {p.1, p.2} = Subgroup.closure {q.1, q.2} ∧
    (∃ g : G, (Subgroup.zpowers (bracket p.1 p.2)).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (bracket q.1 q.2)) ∧
    orderOf (bracket p.1 p.2) = orderOf (bracket q.1 q.2)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_215932_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 p q
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 p q hc
  · exact @h2 G _inst1 p q hc

end OMA.R_mo_215932_c2_R1
