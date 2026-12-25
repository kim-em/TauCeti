/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Exactness of composition with multilinear maps

Postcomposition $`\varphi \mapsto f \circ \varphi` with a linear map $`f` from $`N_1` to $`N_2` over
$`R` sends multilinear maps over $`R` from $`\prod_i M_i` to $`N_1` to multilinear maps over
$`R` from $`\prod_i M_i` to $`N_2`. Through {name}`PiTensorProduct.lift`, these are the linear
maps out of $`\bigotimes[R] i, M i`, and postcomposition is the covariant functor
$`\operatorname{Hom}(\bigotimes[R] i, M i, -)`. This file records its exactness properties:

* it is left exact: an exact sequence $`0 \to N_1 \to N_2 \to N_3` gives an exact sequence
  $`0 \to L_1 \to L_2 \to L_3`, where $`L_j` is the module of $`R`-multilinear maps from
  $`\prod_i M_i` to $`N_j`;
* it preserves surjections when $`\bigotimes[R] i, M i` is a projective $`R`-module.

These are the facts making the Hochschild cochains (the $`k`-multilinear maps from $`A^n` to $`M`)
exact in the coefficients $`M`.

## Main results

* {forward}`LinearMap.compMultilinearMapₗ_comp_compMultilinearMapₗ_eq_zero`: postcomposition sends a
  composite $`g \circ f = 0` to a zero composite.
* {forward}`LinearMap.compMultilinearMap_injective`: postcomposition with an injective linear map is
  injective.
* {forward}`LinearMap.exact_compMultilinearMap`: postcomposition preserves exactness of
  $`0 \to N_1 \to N_2 \to N_3`.
* {forward}`LinearMap.compMultilinearMap_surjective`: postcomposition with a surjective linear map
  is surjective when $`\bigotimes[R] i, M i` is projective.
-/

public section

namespace LinearMap

variable {R ι : Type*} [CommSemiring R] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] {N₁ N₂ N₃ : Type*} [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂]
  [Module R N₂] [AddCommMonoid N₃] [Module R N₃] {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃}

/-- Postcomposition of multilinear maps with an injective linear map is injective. -/
theorem compMultilinearMap_injective (hf : Function.Injective f) :
    Function.Injective (f.compMultilinearMap : ((Π i, M i) →ₘₗ[R] N₁) → (Π i, M i) →ₘₗ[R] N₂) :=
  fun _ _ h ↦ MultilinearMap.ext fun m ↦ hf (MultilinearMap.congr_fun h m)

/-- If $`g \circ f = 0`, then postcomposing a multilinear map with {lean}`f` and then with {lean}`g`
gives $`0`. -/
theorem compMultilinearMapₗ_comp_compMultilinearMapₗ_eq_zero (hfg : g ∘ₗ f = 0) :
    g.compMultilinearMapₗ R ∘ₗ (f.compMultilinearMapₗ R : ((Π i, M i) →ₘₗ[R] N₁) →ₗ[R] _) = 0 :=
  LinearMap.ext fun φ ↦ MultilinearMap.ext fun m ↦ LinearMap.congr_fun hfg (φ m)

/-- Postcomposition of multilinear maps is left exact: if $`0 \to N_1 \to N_2 \to N_3` is exact,
then so is $`0 \to L_1 \to L_2 \to L_3`, where $`L_1`, $`L_2` and $`L_3` are
{lean}`(Π i, M i) →ₘₗ[R] N₁`, {lean}`(Π i, M i) →ₘₗ[R] N₂` and {lean}`(Π i, M i) →ₘₗ[R] N₃`. -/
theorem exact_compMultilinearMap (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (f.compMultilinearMap : ((Π i, M i) →ₘₗ[R] N₁) → (Π i, M i) →ₘₗ[R] N₂)
      g.compMultilinearMap := by
  intro φ
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `φ` takes values in `ker g = range f`, so it factors through the isomorphism of `N₁` onto
    -- the range of `f`.
    have hφ (m : Π i, M i) : φ m ∈ range f := (hfg (φ m)).mp (MultilinearMap.congr_fun h m)
    refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.compMultilinearMap
      (φ.codRestrict (range f) hφ), MultilinearMap.ext fun m ↦ ?_⟩
    exact LinearEquiv.ofInjective_symm_apply f ⟨φ m, hφ m⟩
  · rintro ⟨ψ, rfl⟩
    exact MultilinearMap.ext fun m ↦ hfg.apply_apply_eq_zero (ψ m)

/-- If $`\bigotimes[R] i, M i` is a projective {lean}`R`-module, postcomposition of multilinear maps
with a surjective linear map is surjective: a multilinear map into {lean}`N₃` lifts along {lean}`g`.
-/
theorem compMultilinearMap_surjective [Module.Projective R (PiTensorProduct R M)]
    (hg : Function.Surjective g) :
    Function.Surjective (g.compMultilinearMap : ((Π i, M i) →ₘₗ[R] N₂) → (Π i, M i) →ₘₗ[R] N₃) :=
  fun φ ↦
    -- Lift the linear map `⨂[R] i, M i →ₗ[R] N₃` corresponding to `φ` along `g`.
    have ⟨h, hh⟩ := Module.projective_lifting_property g (PiTensorProduct.lift φ) hg
    ⟨h.compMultilinearMap (PiTensorProduct.tprod R), MultilinearMap.ext fun m ↦ by
      simp [← LinearMap.comp_apply, hh]⟩

end LinearMap
