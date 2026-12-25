/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Cohomology
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Inertia

set_option doc.verso true

/-!
# Classes of $`G_{K,S}` are unramified outside $`S`

Let $`K` be a number field, $`S` a set of finite places of $`K` and $`G_{K,S}` the Galois group of
the maximal extension $`K_S` unramified outside $`S`. For a finite place $`v \notin S`, the
decomposition map $`G_{K_v} \to G_{K,S}`
({name}`TauCeti.RestrictedRamification.localToGaloisGroupS`) kills the inertia subgroup of
$`G_{K_v}` ({name}`TauCeti.RestrictedRamification.localToGaloisGroupS_eq_one_of_mem_inertia`). So
the localisation at $`v` of every class of $`H^1(G_{K,S}, M)` is unramified: on $`H^1(G_{K,S}, M)`
the unramified local conditions outside $`S` hold automatically, since each cocycle already factors
through $`G_{K,S}`. The local coefficient module and the embedding of separable closures are
arbitrary.

This complements
{name (scope := "TauCeti.NumberTheory.NumberField.GaloisCohomology.FiniteRamification")}`TauCeti.ContCohomology.eventually_explicitMap1_mem_unramifiedH1`,
which says that a class of $`H^1(G_K, M)` with discrete coefficients is unramified at all but
finitely many places.

## Main results

* {forward}`TauCeti.RestrictedRamification.explicitMap1_localToGaloisGroupS_mem_unramifiedH1`:
  the localisation at $`v \notin S` of a class of $`H^1(G_{K,S}, M)` is unramified.
-/

public section

open IsDedekindDomain
open scoped NumberField

open TauCeti.ContCohomology

namespace TauCeti.RestrictedRamification

variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction (galoisGroupS K (SeparableClosure K) S) M]
  [ContinuousSMul (galoisGroupS K (SeparableClosure K) S) M]

/-- *Classes of $`G_{K,S}` are unramified outside {lean}`S`.* For a finite place $`v \notin S`, an
embedding $`\tau`, a $`K`-algebra homomorphism from $`K^{\mathrm{s}}` to $`K_v^{\mathrm{s}}` and a
compatible coefficient map $`f : M \to N`, the localisation along the decomposition map
$`G_{K_v} \to G_{K,S}` of every class of $`H^1(G_{K,S}, M)` is unramified. -/
theorem explicitMap1_localToGaloisGroupS_mem_unramifiedH1 {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ S) (τ : SeparableClosure K →ₐ[K] SeparableClosure (v.adicCompletion K))
    {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction (AbsoluteGaloisGroup (v.adicCompletion K)) N]
    [ContinuousSMul (AbsoluteGaloisGroup (v.adicCompletion K)) N]
    (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (g : AbsoluteGaloisGroup (v.adicCompletion K)) (m : M),
      f (localToGaloisGroupS K S v τ g • m) = g • f m)
    (c : H1 (galoisGroupS K (SeparableClosure K) S) M) :
    explicitMap1 (galoisGroupS K (SeparableClosure K) S) M
      (AbsoluteGaloisGroup (v.adicCompletion K)) N (localToGaloisGroupS K S v τ) f hf hequiv c ∈
        unramifiedH1 (v.adicCompletion K) N := by
  rw [mem_unramifiedH1_iff]
  -- the inertia subgroup maps to the trivial subgroup, on which every class restricts to zero
  refine (localToGaloisGroupS K S v τ).explicitRes1_explicitMap1_eq_zero_of_map_le f hf hequiv
    (S := ⊥) ?_ (Subsingleton.elim _ _)
  rintro _ ⟨g, hg, rfl⟩
  exact (Subgroup.mem_bot).2 (localToGaloisGroupS_eq_one_of_mem_inertia K hv τ hg)

end TauCeti.RestrictedRamification
