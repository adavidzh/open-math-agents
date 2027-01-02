import OMAStatements.S_arxiv_2402_10829_c2

-- Reduction arxiv-2402.10829-c2.R1 of Totally ramified subfields of $p$-Algebras
-- Credit: @adavidzh

namespace OMA.R_arxiv_2402_10829_c2_R1
open OMA.S_arxiv_2402_10829_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p] [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] (m : ℕ), p % 2 = 0 → Module.finrank K A = (p ^ m) ^ 2 →
      ((∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
          IsTotallyRamifiedMaximal R K A L ∧ IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L)) ↔
       (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
          IsTotallyRamifiedMaximal R K A L ∧ IsPurelyInseparable K L))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K A : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K] [CharP K p] [Ring A] [Algebra K A] [IsSimpleRing A] [Algebra.IsCentral K A] [FiniteDimensional K A] (m : ℕ), p % 2 ≠ 0 → Module.finrank K A = (p ^ m) ^ 2 →
      ((∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
          IsTotallyRamifiedMaximal R K A L ∧ IsGalois K L ∧ IsCyclic (L ≃ₐ[K] L)) ↔
       (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra R L) (_ : IsScalarTower R K L),
          IsTotallyRamifiedMaximal R K A L ∧ IsPurelyInseparable K L))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2402_10829_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p _inst1 R K A _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 _inst14 _inst15 m
  by_cases hc : p % 2 = 0
  · exact @h1 p _inst1 R K A _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 _inst14 _inst15 m hc
  · exact @h2 p _inst1 R K A _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 _inst9 _inst10 _inst11 _inst12 _inst13 _inst14 _inst15 m hc

end OMA.R_arxiv_2402_10829_c2_R1
