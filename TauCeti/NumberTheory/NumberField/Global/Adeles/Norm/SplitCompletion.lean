/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Norm.Galois
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite adele norm of a single-place adele at a split place

Let $`L / K` be a Galois extension of number fields and let $`u` be a finite place of $`L` with
trivial decomposition group: the {name}`MulAction.stabilizer` of the prime ideal of $`u` under
the $`K`-algebra automorphisms $`L \simeq_{K} L` is trivial,
$`\operatorname{Stab}_{L \simeq_K L}(u.\operatorname{asIdeal}) = \bot`.

Taking the finite adele norm of the single-place finite adele
{name (full := IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion)}`FiniteAdeleRing.ofAdicCompletion`
applied to $`L`, $`u` and $`y` (equal to $`y` at $`u` and $`1` at all other places) and extending
back to $`L` yields the product of its Galois conjugates
({name}`TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm`). At the place $`u`, the
identity automorphism contributes $`y` and every nontrivial automorphism moves $`u` to a distinct
place where the adele equals $`1`, so the $`u`-component is $`y`
({forward}`TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply`).

The local completion bijectivity, local degree $`1`, and local-integer surjectivity consequences at
a place with trivial decomposition group live in
{module -checked}`TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup`.

## Main results

* {forward}`TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply`:
  extending the finite adele norm of
  {name (full := IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion)}`FiniteAdeleRing.ofAdicCompletion`
  applied to $`L`, $`u` and $`y` back to $`L` recovers $`y` at $`u` when the stabilizer of the prime
  ideal of $`u` under the group of $`K`-algebra automorphisms of $`L` is trivial.

## Provenance

Adapted from the source's lemma New.locMap_surjective_of_comap_ne in
[src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean][StepMatchingPairs] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), isolating the single-place adele norm evaluation via
{name (full := IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion)}`FiniteAdeleRing.ofAdicCompletion`
and {name}`TauCeti.GlobalNumberFields.finiteAdeleExtension_finiteAdeleNorm`.

[StepMatchingPairs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped Pointwise

namespace TauCeti.GlobalNumberFields

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] {u : HeightOneSpectrum (𝓞 L)}

/-- *Norm of a single-place adele at a split place.* If the finite place {lean}`u` of {lean}`L` has
trivial decomposition group in $`\operatorname{Gal}(L / K)`, then extending the finite adele norm of
{lean}`FiniteAdeleRing.ofAdicCompletion L u y` back to {lean}`L` recovers {lean}`y` at the place
{lean}`u`. -/
theorem finiteAdeleExtension_finiteAdeleNorm_ofAdicCompletion_apply
    (hu : MulAction.stabilizer (L ≃ₐ[K] L) u.asIdeal = ⊥)
    (y : u.adicCompletion L) :
    finiteAdeleExtension (𝓞 K) K (𝓞 L) L
      (finiteAdeleNorm K L (FiniteAdeleRing.ofAdicCompletion L u y)) u = y := by
  rw [finiteAdeleExtension_finiteAdeleNorm K L, ← FiniteAdeleRing.proj_apply u, map_prod]
  rw [Finset.prod_eq_single (1 : L ≃ₐ[K] L)]
  · rw [FiniteAdeleRing.proj_apply]
    have h1 : (1 : L ≃ₐ[K] L).toRingEquiv = RingEquiv.refl L := by
      ext x
      simp
    rw [h1, finiteAdeleEquiv_refl, RingEquiv.refl_apply,
      FiniteAdeleRing.ofAdicCompletion_apply_self]
  · intro g _ hg
    rw [FiniteAdeleRing.proj_apply]
    let e := equivOfRingEquiv (RingOfIntegers.mapRingEquiv g.toRingEquiv)
    let v := e.symm u
    have hv : e v = u := e.apply_symm_apply u
    have hgu_ne : e u ≠ u := by
      dsimp only [e]
      rw [equivOfRingEquiv_mapRingEquiv_toRingEquiv]
      intro hfix
      have hmem : g ∈ MulAction.stabilizer (L ≃ₐ[K] L) u.asIdeal := by
        rw [← stabilizer_eq_stabilizer_asIdeal]
        exact hfix
      rw [hu, Subgroup.mem_bot] at hmem
      exact hg hmem
    have hv_ne : v ≠ u := fun hvu ↦ hgu_ne (hvu ▸ hv)
    have hval : ∀ x : L, u.valuation L (g.toRingEquiv x) = v.valuation L x := by
      rw [← hv]
      exact g.toRingEquiv.valuation_equivOfRingEquiv v
    rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr g.toRingEquiv hval,
      FiniteAdeleRing.ofAdicCompletion_apply_of_ne L hv_ne, map_one]
  · intro h1
    exact absurd (Finset.mem_univ (1 : L ≃ₐ[K] L)) h1

end TauCeti.GlobalNumberFields
