/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.LinearAlgebra.Isomorphisms
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie homomorphism induced on the range of a linear map

Let $`\rho : L \to \operatorname{End}_{\Bbbk}(M)`, a Lie algebra homomorphism, be an action of a Lie
algebra on a module $`M`, and let $`\iota`, $`\Bbbk`-linear from $`M` to $`N`, be a linear map whose
kernel is stable under every $`\rho X`. Then the action descends to the range of $`\iota`: $`X`
sends $`\iota x` to $`\iota(\rho(X)(x))`. This is {forward}`LieHom.onRange`, built by transporting
the induced action on $`M / \ker \iota` along
{name}`LinearMap.quotKerEquivRange` applied to $`\iota`.

## Main definitions

* {forward}`LieHom.onRange`: the Lie homomorphism induced on the range of $`\iota`.

## Main results

* {forward}`LieHom.onRange_apply`: on $`\iota x`, the induced action is $`\iota(\rho(X)(x))`.

## Provenance

Adapted from the descent of right derivatives to restrictions in
the file src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 : Type*} [CommRing 𝕜] {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]
  {M : Type*} [AddCommGroup M] [Module 𝕜 M] {N : Type*} [AddCommGroup N] [Module 𝕜 N]

namespace LieHom

/-- The Lie homomorphism induced on the range of a linear map {lean}`ι` whose kernel is stable
under the action: $`X` sends $`\iota x` to $`\iota(\rho(X)(x))`. -/
@[irreducible]
noncomputable def onRange (ρ : L →ₗ⁅𝕜⁆ Module.End 𝕜 M) (ι : M →ₗ[𝕜] N)
    (h_ker : ∀ X : L, ι.ker ≤ ι.ker.comap (ρ X)) :
    L →ₗ⁅𝕜⁆ Module.End 𝕜 ι.range where
  toFun X := ι.quotKerEquivRange.conj (ι.ker.mapQ ι.ker (ρ X) (h_ker X))
  map_add' X Y := by
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp only [LinearMap.add_apply, LinearMap.quotKerEquivRange_conj_mapQ_rangeRestrict, map_add]
  map_smul' c X := by
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp only [LinearMap.smul_apply,
      LinearMap.quotKerEquivRange_conj_mapQ_rangeRestrict, map_smul, RingHom.id_apply]
  map_lie' := by
    intro X Y
    ext y
    obtain ⟨x, rfl⟩ := ι.surjective_rangeRestrict y
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.quotKerEquivRange_conj_mapQ_rangeRestrict, map_sub, LieHom.map_lie]

/-- The homomorphism induced on the range, applied to an element in the range: the induced
action of {lean}`X` sends {lean}`ι x` to {lean}`ι (ρ X x)`. -/
@[simp]
theorem onRange_apply (ρ : L →ₗ⁅𝕜⁆ Module.End 𝕜 M) (ι : M →ₗ[𝕜] N)
    (h_ker : ∀ X : L, ι.ker ≤ ι.ker.comap (ρ X)) (X : L) (x : M) :
    ρ.onRange ι h_ker X (ι.rangeRestrict x) = ι.rangeRestrict (ρ X x) := by
  rw [LieHom.onRange]
  exact LinearMap.quotKerEquivRange_conj_mapQ_rangeRestrict ι (ρ X) (h_ker X) x

end LieHom
