/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending finite sums linearly to all functions

The finitely supported functions $`\iota \to K` form a subspace of all functions, and the sum
$`\sum^{\mathrm{f}}` is linear on it. A linear functional on a subspace of a vector space extends to
the whole space, so some linear functional on all functions $`\iota \to K` sums the finitely
supported ones ({forward}`TauCeti.exists_linearMap_eq_finsum`). {forward}`TauCeti.finsumExtension`
is a choice of one.

## Formalization source

Generalized from the source's lemma that the sum extends to a linear functional (stated for
$`\mathbb{C}`) in
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
at [commit
bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6),
[src/New/Determinant/Exchange/MatchingPartners.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/New/Determinant/Exchange/MatchingPartners.lean),
Apache 2.0, which descends from [lsernau/grh-lean](https://github.com/lsernau/grh-lean).
-/

public section

namespace TauCeti

variable (K : Type*) [Field K]

/-- Some linear functional on all {lean}`K`-valued functions on {lean}`ι` sums every finitely
supported function. -/
theorem exists_linearMap_eq_finsum (ι : Type*) :
    ∃ ℓ : (ι → K) →ₗ[K] K, ∀ f : ι → K, f.support.Finite → ℓ f = ∑ᶠ i, f i := by
  classical
  -- Extend the sum of the values from the finitely supported functions to all functions.
  obtain ⟨ℓ, hℓ⟩ := Finsupp.lcoeFun.dualMap_surjective_of_injective DFunLike.coe_injective
    (Finsupp.linearCombination K (1 : ι → K))
  refine ⟨ℓ, fun f hf ↦ ?_⟩
  have h := LinearMap.congr_fun hℓ (Finsupp.ofSupportFinite f hf)
  simp only [LinearMap.dualMap_apply, Finsupp.lcoeFun_apply, Finsupp.ofSupportFinite_coe] at h
  rw [h, finsum_eq_sum f hf, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.ofSupportFinite_coe,
    Finsupp.ofSupportFinite_support]

/-- A linear functional on all {lean}`K`-valued functions on {lean}`ι` that is the sum
$`\sum^{\mathrm{f}}` on finitely supported functions ({forward}`TauCeti.finsumExtension_apply`). Off
these functions it is a choice. -/
noncomputable def finsumExtension (ι : Type*) : (ι → K) →ₗ[K] K :=
  (exists_linearMap_eq_finsum K ι).choose

/-- The extension sums every finitely supported function. -/
theorem finsumExtension_apply {K ι : Type*} [Field K] (f : ι → K) (hf : f.support.Finite) :
    finsumExtension K ι f = ∑ᶠ i, f i :=
  (exists_linearMap_eq_finsum K ι).choose_spec f hf

end TauCeti
