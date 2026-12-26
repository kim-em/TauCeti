/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import scripts.DocRoles

set_option doc.verso true

/-!
# Adjacent-swap averaging at pro-$`p` Iwahori level

Let $`K` be a valued field with valuation subring $`\mathcal{O}`, $`m` a finite linear order, and
$`I_1 \subseteq \operatorname{GL}_m(K)` the image of {name}`TauCeti.iwahoriOne` at $`m` and
$`\mathcal{O}`.

## Main results

* {forward}`Representation.map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit`:
  for $`a \lessdot b`, an $`I_1`-invariant $`R`-linear map $`\varphi` from $`V` to $`W`, and $`z`
  fixed by integral $`x_{ab}(r)`, $`e_{I_1}` drops out of
  $`\varphi(\rho(\operatorname{permutationGL}(\operatorname{swap}(a, b)), e_{I_1}(z)))`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of $`p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the source's
  lemma on applying the swap permutation matrix to the compact mean, under invariance by all
  transvections.
-/

public section

open Matrix

namespace Representation

variable {R K Γ₀ V m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [Fintype m] [LinearOrder m]

/-- For adjacent indices {lean}`a ⋖ b`, an $`I_1`-invariant linear map {lean}`φ : V →ₗ[R] W`, and a
vector {lean}`z` fixed by all integral upper transvections $`x_{ab}(r)` ($`r \in \mathcal{O}`), the
pro-$`p` Iwahori average drops out of
$`\varphi(\rho(\operatorname{permutationGL}(\operatorname{swap}(a, b)), e_{I_1}(z)))`. -/
theorem map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit {W : Type*}
    [AddCommMonoid W] [Module R W] (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {a b : m} (hab : a ⋖ b) (φ : V →ₗ[R] W)
    (hφ : ∀ g ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)), ∀ v : V, φ (ρ g v) = φ v)
    {z : V} (hz : ∀ r : (Valued.v (R := K)).valuationSubring,
      ρ (TauCeti.transvectionUnit hab.ne (r : K)) z = z) :
    φ (ρ (TauCeti.permutationGL (Equiv.swap a b))
        (Representation.smoothAverage (σ := ρ.comp
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI z)) =
      φ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  refine map_apply_smoothAverage_of_factor ρ _ hI φ hφ fun k hk ↦ ?_
  obtain ⟨r, hr⟩ := TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne
    (A := (Valued.v (R := K)).valuationSubring) hab hk
  refine ⟨k * TauCeti.transvectionUnit hab.ne (r : K), (TauCeti.transvectionUnit hab.ne (r : K))⁻¹,
    (mul_inv_cancel_right _ _).symm, hr, ?_⟩
  simpa [TauCeti.transvectionUnit_inv] using hz (-r)

end Representation
