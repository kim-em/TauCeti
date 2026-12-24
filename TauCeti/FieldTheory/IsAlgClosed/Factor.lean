/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Factoring algebra homomorphisms through algebraically closed subfields

Canonical bijections for factoring algebra homomorphisms from algebraic algebras into larger
domains containing an algebraically closed subfield:

* {forward}`TauCeti.IsAlgClosed.isIntegral_iff_mem_range`: an element of a domain $`L` over an
  algebraically closed field $`K` is integral over $`K` iff it lies in the range of
  {name}`algebraMap` from $`K` to $`L`.
* {forward}`TauCeti.IsAlgClosed.algHom_apply_mem_range`: any $`R_0`-algebra homomorphism from an
  algebraic $`R_0`-algebra $`R` into $`L` lands in the {name}`RingHom.range` of {name}`algebraMap`
  from $`K` to $`L`.
* {forward}`TauCeti.IsAlgClosed.algHomEquiv`,
  {forward}`TauCeti.IsAlgClosed.existsUnique_algHom_comp_eq`, and
  {forward}`TauCeti.IsAlgClosed.natCard_algHom_eq`: every $`R_0`-algebra homomorphism
  $`R \to_{R_0\text{-alg}} L` from an algebraic $`R_0`-algebra $`R` into a domain $`L`
  containing an algebraically closed subfield $`K` (faithful over $`R_0`) factors uniquely
  through $`K`, giving an equivalence
  $`\operatorname{Hom}_{R_0\text{-alg}}(R, K) \simeq \operatorname{Hom}_{R_0\text{-alg}}(R, L)`
  between $`R_0`-algebra homomorphisms from $`R` to $`K` and those from $`R` to $`L`.

## References

* Adapted from
  [src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean)
  (the source's lemma lifting algebra homomorphisms) of
  [grh-lean](https://github.com/lsernau/grh-lean) (commit
  [cf8d57980d503952316f62ee86a46790e7d60e8c][grh-lean-commit], Apache 2.0,
  Copyright 2026 Anthropic, PBC).

[grh-lean-commit]: https://github.com/lsernau/grh-lean/commit/cf8d57980d503952316f62ee86a46790e7d60e8c
-/

public section

namespace TauCeti

section Integral

variable {K L : Type*} [Field K] [IsAlgClosed K] [Ring L] [IsDomain L] [Algebra K L]

/-- An element of a domain {lean}`L` over an algebraically closed field {lean}`K` is integral over
{lean}`K` if and only if it lies in the range of {lean}`algebraMap K L`. -/
theorem IsAlgClosed.isIntegral_iff_mem_range {x : L} :
    IsIntegral K x ↔ x ∈ (algebraMap K L).range :=
  ⟨fun hx ↦ minpoly.mem_range_of_degree_eq_one K x
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hx)),
    fun ⟨_, ha⟩ ↦ ha ▸ isIntegral_algebraMap⟩

end Integral

section Factor

variable (R₀ R K L : Type*) [CommRing R₀] [Ring R] [Algebra R₀ R]
  [Field K] [IsAlgClosed K] [Algebra R₀ K] [FaithfulSMul R₀ K]
  [Ring L] [IsDomain L] [Algebra R₀ L] [Algebra K L] [IsScalarTower R₀ K L]
  [Algebra.IsAlgebraic R₀ R]

/-- Every element in the image of an {lean}`R₀`-algebra homomorphism from an algebraic
{lean}`R₀`-algebra into a domain {lean}`L` containing an algebraically closed subfield {lean}`K`
(faithful over {lean}`R₀`) lies in the range of {lean}`algebraMap K L`. -/
theorem IsAlgClosed.algHom_apply_mem_range (γ : R →ₐ[R₀] L) (r : R) :
    γ r ∈ (algebraMap K L).range :=
  IsAlgClosed.isIntegral_iff_mem_range.mp
    (((Algebra.IsAlgebraic.isAlgebraic r).algHom γ).extendScalars
      (FaithfulSMul.algebraMap_injective R₀ K)).isIntegral

/-- Postcomposition with {lean}`algebraMap K L` is a bijection {lean}`(R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L)`
whenever {lean}`R` is algebraic over {lean}`R₀`, {lean}`K` is an algebraically closed field faithful
over {lean}`R₀`, and {lean}`L` is an integral domain containing {lean}`K`. -/
noncomputable def IsAlgClosed.algHomEquiv : (R →ₐ[R₀] K) ≃ (R →ₐ[R₀] L) :=
  let e : K ≃ₐ[R₀] (IsScalarTower.toAlgHom R₀ K L).range :=
    AlgEquiv.ofInjective (IsScalarTower.toAlgHom R₀ K L) (algebraMap K L).injective
  have he : ∀ y, (e y : L) = algebraMap K L y := fun y ↦ by
    simpa using
      AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom R₀ K L) (algebraMap K L).injective y
  { toFun δ := (IsScalarTower.toAlgHom R₀ K L).comp δ
    invFun γ := e.symm.toAlgHom.comp <|
      γ.codRestrict (IsScalarTower.toAlgHom R₀ K L).range
        (IsAlgClosed.algHom_apply_mem_range R₀ R K L γ)
    left_inv δ := by
      ext r
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_eq]
      exact Subtype.ext <| by
        simpa [he] using AlgHom.coe_codRestrict ((IsScalarTower.toAlgHom R₀ K L).comp δ) _ _ r
    right_inv γ := by
      ext r
      simpa [← he] using AlgHom.coe_codRestrict γ _ _ r }

@[simp]
theorem IsAlgClosed.algHomEquiv_apply (δ : R →ₐ[R₀] K) (r : R) :
    IsAlgClosed.algHomEquiv R₀ R K L δ r = algebraMap K L (δ r) := by rfl

@[simp]
theorem IsAlgClosed.algebraMap_algHomEquiv_symm_apply (γ : R →ₐ[R₀] L) (r : R) :
    algebraMap K L ((IsAlgClosed.algHomEquiv R₀ R K L).symm γ r) = γ r :=
  DFunLike.congr_fun ((IsAlgClosed.algHomEquiv R₀ R K L).apply_symm_apply γ) r

/-- Every {lean}`R₀`-algebra homomorphism {lean}`γ : R →ₐ[R₀] L` from an algebraic
{lean}`R₀`-algebra {lean}`R` into a domain {lean}`L` containing an algebraically closed subfield
{lean}`K` (faithful over {lean}`R₀`) factors uniquely through {lean}`K`. -/
theorem IsAlgClosed.existsUnique_algHom_comp_eq (γ : R →ₐ[R₀] L) :
    ∃! δ : R →ₐ[R₀] K, (IsScalarTower.toAlgHom R₀ K L).comp δ = γ :=
  (IsAlgClosed.algHomEquiv R₀ R K L).bijective.existsUnique γ

/-- An algebraic {lean}`R₀`-algebra {lean}`R` has the same number of {lean}`R₀`-algebra
homomorphisms into a domain {lean}`L` as into any algebraically closed subfield $`K \subseteq L`
faithful over {lean}`R₀`. -/
theorem IsAlgClosed.natCard_algHom_eq : Nat.card (R →ₐ[R₀] L) = Nat.card (R →ₐ[R₀] K) :=
  Nat.card_congr (IsAlgClosed.algHomEquiv R₀ R K L).symm

end Factor

end TauCeti
