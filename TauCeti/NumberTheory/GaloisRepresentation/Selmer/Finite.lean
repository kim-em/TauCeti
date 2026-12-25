/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.Group
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.ValuationSubring
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Finiteness
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of Selmer groups of a number field

Let $`K` be a number field, $`G_K = \operatorname{Gal}(K^{\mathrm{alg}} / K)` and $`M` a finite
discrete $`G_K`-module. For a finite set $`S` of finite places with local conditions
$`\mathcal{L}_v` at chosen places $`A_v` above them, and a finite set $`P` of finite places, the
Selmer group $`H^1_{\mathcal{L}^P}(K, M)` of {name}`TauCeti.GaloisRep.selmerStructure` is finite
({forward}`TauCeti.GaloisRep.finite_selmerGroup_selmerStructure`). Its classes are unramified at
every place above a finite place outside $`S \cup P`, and only finitely many classes are
({name}`TauCeti.RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero`). No
hypothesis on $`\mathcal{L}_v`, on the ramification of $`M` or on complex conjugations is needed.

## Main results

* {forward}`TauCeti.GaloisRep.finite_selmerGroup_selmerStructure`: $`H^1_{\mathcal{L}^P}(K, M)` is
  finite.

## Provenance

Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6,
[src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean][SelmerLevels] (the source's lemma on the
finiteness of cocycles unramified outside a finite set and its Selmer corollaries; Apache-2.0;
descends from lsernau/grh-lean). Restated for Tau Ceti's Selmer structures on continuous
$`H^1`, whose unramified conditions are taken at valuation subrings of $`K^{\mathrm{alg}}`, and
deduced from the finiteness statement at the primes of the algebraic integers.

[SelmerLevels]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/ClassField/GreenbergWiles/SelmerLevels.lean
-/

public section

open IsDedekindDomain NumberField TauCeti.ContCohomology

namespace TauCeti.GaloisRep

universe u

variable {K : Type u} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {M : Type u} [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M]
  [ContinuousSMul (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M]
  {A : ∀ v : S, {B : ValuationSubring (AlgebraicClosure K) // B.LiesOver v.val}}

/-- *Selmer groups of a number field are finite.* Let {lean}`K` be a number field, {lean}`M` a
finite discrete $`\operatorname{Gal}(K^{\mathrm{alg}} / K)`-module, {lean}`S` a finite set of finite
places of {lean}`K` with local conditions $`\mathcal{L} v` at places $`A(v)` above them, and
{lean}`P` a finite set of finite places. Then the Selmer group $`H^1_{\mathcal{L}^P}(K, M)` is
finite. -/
theorem finite_selmerGroup_selmerStructure (hS : S.Finite)
    (ℒ : ∀ v : S, AddSubgroup (H1 ((A v).val.decompositionSubgroup K) M))
    {P : Set (HeightOneSpectrum (𝓞 K))} (hP : P.Finite) :
    ((selmerStructure M A ℒ P).selmerGroup :
      Set (H1 (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M)).Finite := by
  -- `G_K` is by definition `Gal(K^alg / K)`; transfer the action to the type of the finiteness
  -- statement for classes unramified outside a finite set
  let _ : DistribMulAction (Field.absoluteGaloisGroup K) M :=
    ‹DistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M›
  have : ContinuousSMul (Field.absoluteGaloisGroup K) M :=
    ‹ContinuousSMul (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) M›
  refine (RestrictedRamification.finite_setOf_explicitRes1_inertiaGroup_eq_zero (S ∪ P)
    (hS.union hP) M).subset fun x hx v hv Q hQ hQv ↦ ?_
  have := hQ.isPrime
  -- `B = O_Q`, the valuation subring of `K^alg` at `Q`, lies over `v`, and `I_Q` is the image of
  -- `I_B ≤ D_B` in `G_K`; the Selmer condition at `B` is the vanishing on `I_B` through `D_B`
  let B := Q.valuationSubringAtPrime (AlgebraicClosure K)
  have hB : B.LiesOver v := by
    have h : B.IsCenteredAt (Q.under (𝓞 K)) := Ideal.isCenteredAt_valuationSubringAtPrime.under
    rwa [hQv] at h
  have h := (mem_selmerGroup_selmerStructure_iff.1 hx).2.1 v (fun h ↦ hv (.inl h))
    (fun h ↦ hv (.inr h)) B hB
  rw [inertiaGroup_eq_map_inertiaSubgroup]
  -- the goal is stated over `G_K` and `h` over `Gal(K^alg / K)`, the same group by definition
  exact (Subgroup.explicitRes1_explicitRes1_eq_zero_iff _ _ _).1 h

end TauCeti.GaloisRep
