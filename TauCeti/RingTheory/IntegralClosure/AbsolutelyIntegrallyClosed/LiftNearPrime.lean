/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed

import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Ring.Hom
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom
import TauCeti.RingTheory.Localization.Away.ResidueField
import TauCeti.RingTheory.Localization.FinitePresentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifting integral morphisms near a prime of an absolutely integrally closed ring

Let $`A` be an absolutely integrally closed commutative ring and $`p` a prime ideal of $`A` such
that {name}`Localization.AtPrime` $`p` is an integral domain (in particular any test ring $`A`, or
any absolutely integrally closed domain). Given an integral, finitely presented ring homomorphism
$`f` from $`R` to $`B` and a ring homomorphism $`g` from $`R` to $`A` with $`\ker f \le \ker g`, we
lift $`g` along $`f` to {name}`Localization.Away` $`a` for some $`a \notin p`.

## Main results

* {forward}`TauCeti.IsAbsolutelyIntegrallyClosed.exists_ringHom_lift_away`: lifts a ring
  homomorphism $`g` from $`R` to $`A` along an integral, finitely presented $`f` from $`R` to $`B`
  with $`\ker f \le \ker g` to {name}`Localization.Away` $`a`.
* {forward}`TauCeti.IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away`: the $`k`-algebra version.
* {forward}`TauCeti.IsAbsolutelyIntegrallyClosed.exists_algHom_lift_away_isUnit_coord`: refines
  $`a \notin p` so that each of finitely many tuples $`b \sigma : \iota \to B` mapped by linear
  forms $`\Lambda` to $`f \circ x` (with $`g \circ x` unimodular in $`A`) acquires a unit coordinate
  in {name}`Localization.Away` $`a`.

## References

* B. Bhatt and A. Mathew, _The arc-topology_, Duke Math. J. 170 (2021), §3.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/Cohomology/PointClass/ProjectiveSpace.lean][ProjectiveSpace] (the source's lemma
on geometric points near a prime, its lemma on lifting near a prime, its lemma on a nonzero
coordinate outside a prime, and the algebraic lifting step of its lemma on cover points near a
prime).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ProjectiveSpace]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/PointClass/ProjectiveSpace.lean
-/

public section

namespace TauCeti.IsAbsolutelyIntegrallyClosed

open Ideal

universe u

/-- *Lifting a ring homomorphism along an integral, finitely presented map near a prime.* Let
{lean}`A` be an absolutely integrally closed commutative ring and {lean}`p` a prime ideal of
{lean}`A` such that {lean}`Localization.AtPrime p` is an integral domain. For any integral, finitely
presented ring homomorphism {lean}`f : R →+* B` and any {lean}`g : R →+* A` with
$`\ker f \le \ker g`, there exist $`a \notin p` and a ring homomorphism $`v` from $`B` to
{name}`Localization.Away` $`a` such that $`v \circ f` is the composite of {lean}`g` with the
{name}`algebraMap` from {lean}`A` to {name}`Localization.Away` $`a`.
-/
theorem exists_ringHom_lift_away {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
    [IsAbsolutelyIntegrallyClosed A] (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →+* B) (g : R →+* A) (hf_int : f.IsIntegral) (hf_fp : f.FinitePresentation)
    (hker : RingHom.ker f ≤ RingHom.ker g) :
    ∃ a ∉ p, ∃ v : B →+* Localization.Away a,
      v.comp f = (algebraMap A (Localization.Away a)).comp g := by
  let K := FractionRing (Localization.AtPrime p)
  let κ : A →+* K := algebraMap A K
  let ι : Localization.AtPrime p →+* K := algebraMap (Localization.AtPrime p) K
  obtain ⟨φ, hφ⟩ := f.exists_ringHom_comp_eq_of_isIntegral (κ.comp g) hf_int
    (hker.trans fun _ hx ↦ by simp [RingHom.mem_ker.mp hx])
  have h_mem (b : B) : φ b ∈ ι.range := by
    obtain ⟨q, hq_monic, hq_eval⟩ := (hφ ▸ (hf_int b).map φ).of_comp
    obtain ⟨r, -, hr⟩ := exists_isRoot_of_eval₂_eq_zero κ hq_monic hq_eval
    exact ⟨algebraMap A _ r, by rwa [← IsScalarTower.algebraMap_apply A (Localization.AtPrime p) K]⟩
  let ψ : B →+* Localization.AtPrime p :=
    φ.codRestrictOfInjective ι (IsFractionRing.injective _ K) h_mem
  have hψ_apply (b : B) : ι (ψ b) = φ b :=
    φ.codRestrictOfInjective_comp_apply ι (IsFractionRing.injective _ K) h_mem b
  have hψ : ψ.comp f = (algebraMap A (Localization.AtPrime p)).comp g := RingHom.ext fun x ↦
    IsFractionRing.injective _ K <| by
      simpa [ι, κ, hψ_apply, IsScalarTower.algebraMap_apply A (Localization.AtPrime p) K] using
        RingHom.congr_fun hφ x
  obtain ⟨⟨a, ha⟩, v, hv, -⟩ := f.exists_factorization_localizationAway hf_fp p.primeCompl g ψ hψ
  exact ⟨a, ha, v, hv⟩

/-- *Lifting a {lean}`k`-algebra homomorphism along an integral, finitely presented map near a
prime.* The {lean}`k`-algebra version of {name}`exists_ringHom_lift_away`. -/
theorem exists_algHom_lift_away {k : Type*} {R B A : Type u} [CommSemiring k] [CommRing R]
    [Algebra k R] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    [IsAbsolutelyIntegrallyClosed A] (p : Ideal A) [p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →ₐ[k] B) (g : R →ₐ[k] A) (hf_int : f.toRingHom.IsIntegral)
    (hf_fp : f.toRingHom.FinitePresentation)
    (hker : RingHom.ker (f : R →+* B) ≤ RingHom.ker (g : R →+* A)) :
    ∃ a ∉ p, ∃ v : B →ₐ[k] Localization.Away a,
      v.comp f = (IsScalarTower.toAlgHom k A (Localization.Away a)).comp g := by
  obtain ⟨a, ha, v, hv⟩ := exists_ringHom_lift_away p f.toRingHom g.toRingHom hf_int hf_fp hker
  refine ⟨a, ha, { v with commutes' := fun c ↦ ?_ }, AlgHom.ext (RingHom.congr_fun hv)⟩
  calc v (algebraMap k B c) = v (f (algebraMap k R c)) := congrArg v (f.commutes c).symm
    _ = algebraMap A (Localization.Away a) (g (algebraMap k R c)) :=
      RingHom.congr_fun hv (algebraMap k R c)
    _ = algebraMap k (Localization.Away a) c := by rw [g.commutes, ← IsScalarTower.algebraMap_apply]

/-- *Lifting near a prime with unit coordinates for a finite family of tuples.* Suppose
$`b : G \to \iota \to B` is a finite family of tuples whose images under linear forms
$`\Lambda : \kappa \to \iota \to k` equal $`f \circ x` with $`g \circ x` generating the unit ideal
of {lean}`A`. Under the hypotheses of {name}`exists_algHom_lift_away`, there exist $`a \notin p`,
indices $`i : G \to \iota`, and a {lean}`k`-algebra homomorphism $`v` from $`B` to
{name}`Localization.Away` $`a` lifting {lean}`g` along {lean}`f` with $`v(b(\sigma, i(\sigma)))` a
unit for all $`\sigma`. -/
theorem exists_algHom_lift_away_isUnit_coord {k G ι κ : Type*} {R B A : Type u} [CommSemiring k]
    [CommRing R] [Algebra k R] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    [IsAbsolutelyIntegrallyClosed A] [Finite G] [Fintype ι]
    (p : Ideal A) [hp : p.IsPrime] [IsDomain (Localization.AtPrime p)]
    (f : R →ₐ[k] B) (g : R →ₐ[k] A) (hf_int : f.toRingHom.IsIntegral)
    (hf_fp : f.toRingHom.FinitePresentation)
    (hker : RingHom.ker (f : R →+* B) ≤ RingHom.ker (g : R →+* A))
    (Λ : κ → ι → k) (x : κ → R) (b : G → ι → B)
    (hb : ∀ σ j, ∑ i, Λ j i • b σ i = f (x j)) (hg_top : span (Set.range (g ∘ x)) = ⊤) :
    ∃ a ∉ p, ∃ i : G → ι, ∃ v : B →ₐ[k] Localization.Away a,
      v.comp f = (IsScalarTower.toAlgHom k A (Localization.Away a)).comp g ∧
        ∀ σ : G, IsUnit (v (b σ (i σ))) := by
  obtain ⟨a, ha, v₀, hv₀⟩ := exists_algHom_lift_away p f g hf_int hf_fp hker
  have ha_res : IsUnit (algebraMap A p.ResidueField a) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp ha)
  let φ_res : Localization.Away a →ₐ[A] p.ResidueField :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A p.ResidueField) a ha_res
  have h_ne (σ : G) : ∃ i : ι, φ_res (v₀ (b σ i)) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    refine hp.ne_top (eq_top_mono (span_le.mpr (Set.range_subset_iff.mpr fun j ↦
      Ideal.algebraMap_residueField_eq_zero.mp ?_)) hg_top)
    have h_eq : φ_res (v₀ (f (x j))) = algebraMap A p.ResidueField (g (x j)) := by
      simpa using congrArg φ_res (AlgHom.congr_fun hv₀ (x j))
    rw [Function.comp_apply, ← h_eq, ← hb σ j, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, Algebra.smul_def, map_mul, h_all i, mul_zero]
  choose i hi using h_ne
  obtain ⟨a', ha', ψ, hψ⟩ := Localization.Away.exists_algHom_isUnit_of_residueField_ne_zero
    p φ_res (fun σ ↦ v₀ (b σ (i σ))) hi
  exact ⟨a', ha', i, (ψ.restrictScalars k).comp v₀,
    AlgHom.ext fun c ↦ by simpa using congrArg ψ (AlgHom.congr_fun hv₀ c), hψ⟩

end TauCeti.IsAbsolutelyIntegrallyClosed
