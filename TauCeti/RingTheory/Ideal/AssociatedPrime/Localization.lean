/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# Associated primes and localization at a prime

For a module $`M` over a commutative ring $`R` and a finitely generated prime $`p`, this file
characterises when the maximal ideal of a localization $`R_p` of $`R` at $`p` is an associated prime
of a localization $`M_p` of $`M` at $`p`. This is the case of Stacks, Lemma 0310 (1) and (2) at the
maximal ideal of $`R_p`.

## Main results

* {forward}`LinearMap.maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule`: the maximal ideal
  of $`R_p` is associated to $`M_p` exactly when $`p` is an associated prime of $`M`.
-/

public section

open IsLocalRing Module Module.associatedPrimes

namespace LinearMap

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {Rₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ]
  {Mₚ : Type*} [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]

-- `IsLocalRing Rₚ` cannot be found by typeclass search, which does not know `p`, so it is an
-- `optParam`, as in Mathlib's `IsLocalization.AtPrime.under_maximalIdeal`. It is a `Prop`, so any
-- instance a caller has in scope unifies with the default.
/-- Let {lean}`p` be a finitely generated prime of {lean}`R`, let {lean}`Rₚ` be a localization of
{lean}`R` at {lean}`p` and let {lean}`f : M →ₗ[R] Mₚ` be a localization of {lean}`M` at {lean}`p`.
The maximal ideal of {lean}`Rₚ` is an associated prime of {lean}`Mₚ` exactly when {lean}`p` is an
associated prime of {lean}`M`. This is Stacks, Lemma 0310 (1) and (2) at the maximal ideal of
{lean}`Rₚ`: it combines Mathlib's formalizations of those two parts,
{name}`mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule` and
{name}`comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg` in the
namespace Module.associatedPrimes, and upgrades
{name}`Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes` to an iff. The
finite generation of {lean}`p` is automatic when {lean}`R` is Noetherian. -/
@[stacks 0310 "(1) and (2), at the maximal ideal of the localization"]
theorem maximalIdeal_mem_associatedPrimes_iff_of_isLocalizedModule {p : Ideal R} [p.IsPrime]
    [IsLocalization.AtPrime Rₚ p] (f : M →ₗ[R] Mₚ) [IsLocalizedModule p.primeCompl f]
    (hp : p.FG) (hRₚ : IsLocalRing Rₚ := IsLocalization.AtPrime.isLocalRing Rₚ p) :
    maximalIdeal Rₚ ∈ associatedPrimes Rₚ Mₚ ↔ p ∈ associatedPrimes R M := by
  -- `Ideal.under` is an abbreviation for `Ideal.comap` along `algebraMap`.
  have h : (maximalIdeal Rₚ).comap (algebraMap R Rₚ) = p :=
    IsLocalization.AtPrime.under_maximalIdeal Rₚ p hRₚ
  refine ⟨fun hm ↦ h ▸ ?_, fun hm ↦ ?_⟩
  · exact comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
      p.primeCompl f _ hm (h ▸ hp)
  · exact mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      p.primeCompl f _ (h ▸ hm)

end LinearMap
