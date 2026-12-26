/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Intertwining maps out of a tensor product

Let $`\rho`, $`\sigma` and $`\tau` be representations of a monoid $`G` on $`k`-modules $`V`, $`W`
and $`U`. An intertwining map $`\mathcal{l} : \rho \otimes \sigma \to \tau` out of the diagonal
tensor product ({name}`Representation.tprod`) is the same thing as a bilinear map
$`B : V \times W \to U` satisfying $`B(\rho(g)(v), \sigma(g)(w)) = \tau(g)(B(v, w))`. When $`\tau`
is the line of a character $`\nu`, these are the functionals with
$`\ell(\rho(g)(v) \otimes \sigma(g)(w)) = \nu(g) \cdot \ell(v \otimes w)`: the space of such
functionals is the algebraic model space $`\operatorname{Hom}_G(\rho \otimes \sigma, \nu)` of
restriction problems such as the Bessel models of Gan, Gross and Prasad. Note that the equivariance
carries $`\nu g` itself, not $`\nu g^{-1}`.

This file records the elementary interface of that space:

* the evaluation identity $`\ell(\rho(g)(v) \otimes \sigma(g)(w)) = \tau(g)(\ell(v \otimes w))`;
* intertwining maps out of $`\rho \otimes \sigma` are determined by their values on pure tensors;
* an equivariant bilinear map defines an intertwining map out of $`\rho \otimes \sigma`;
* for a group $`G`, currying identifies $`\operatorname{Hom}_G(\rho \otimes \sigma, \tau)` with
  $`\operatorname{Hom}_G(\rho, \operatorname{Hom}(\sigma, \tau))`, where $`G` acts on
  $`\operatorname{Hom}(W, U)` by conjugation ({name}`Representation.linHom`).

Mathlib's
{name (scope := "Mathlib.RepresentationTheory.Rep.Basic")}`Rep.MonoidalClosed.linearHomEquivComm` is
the bundled form of the last statement in the category
{name (scope := "Mathlib.RepresentationTheory.Rep.Basic")}`Rep` of $`k`-linear representations of
$`G`, where $`k` is a commutative ring, the carriers are additive groups and they live in the
universe of $`k`; the version here is stated for the unbundled representations, over a commutative
semiring, with carriers in independent universes.

## Main definitions

* {forward}`Representation.IntertwiningMap.tprodLift`: the intertwining map out of
  $`\rho \otimes \sigma` given by an equivariant bilinear map.
* {forward}`Representation.IntertwiningMap.curryEquiv`:
  $`\operatorname{Hom}_G(\rho \otimes \sigma, \tau) \simeq \operatorname{Hom}_G(\rho, \operatorname{Hom}(\sigma, \tau))`.

## Main results

* {forward}`Representation.IntertwiningMap.isIntertwining_tmul`: the evaluation identity on pure
  tensors.
* {forward}`Representation.IntertwiningMap.ext_tmul`: equality on pure tensors determines an
  intertwining map out of $`\rho \otimes \sigma`.

## References

* W. T. Gan, B. H. Gross and D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §14.
-/

public section

open TensorProduct

namespace Representation.IntertwiningMap

variable {k G V W U : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U]

section Monoid

variable [Monoid G] {ρ : Representation k G V} {σ : Representation k G W}
  {τ : Representation k G U}

/-- *The evaluation identity on pure tensors.* An intertwining map
$`\mathcal{l} : \rho \otimes \sigma \to \tau` satisfies
$`\ell(\rho(g)(v) \otimes \sigma(g)(w)) = \tau(g)(\ell(v \otimes w))`. -/
theorem isIntertwining_tmul (f : IntertwiningMap (ρ.tprod σ) τ) (g : G) (v : V) (w : W) :
    f (ρ g v ⊗ₜ σ g w) = τ g (f (v ⊗ₜ w)) := by
  rw [← TensorProduct.map_tmul, ← tprod_apply, f.isIntertwining]

/-- *Intertwining maps out of a tensor product are determined by their values on pure
tensors.* -/
theorem ext_tmul {f f' : IntertwiningMap (ρ.tprod σ) τ}
    (h : ∀ v w, f (v ⊗ₜ w) = f' (v ⊗ₜ w)) : f = f' :=
  IntertwiningMap.ext (TensorProduct.ext' h)

/-- Two intertwining maps out of $`\rho \otimes \sigma` are equal exactly when they agree on pure
tensors. -/
theorem ext_tmul_iff {f f' : IntertwiningMap (ρ.tprod σ) τ} :
    f = f' ↔ ∀ v w, f (v ⊗ₜ w) = f' (v ⊗ₜ w) :=
  ⟨fun h _ _ ↦ h ▸ rfl, ext_tmul⟩

variable (ρ σ τ) in
/-- *The intertwining map out of a tensor product given by an equivariant bilinear map.* A bilinear
map $`B : V \to W \to U` with $`B(\rho(g)(v), \sigma(g)(w)) = \tau(g)(B(v, w))` induces the
intertwining map $`v \otimes w \mapsto B v w` from $`\rho \otimes \sigma` to {lean}`τ`. -/
noncomputable def tprodLift (B : V →ₗ[k] W →ₗ[k] U)
    (hB : ∀ g v w, B (ρ g v) (σ g w) = τ g (B v w)) : IntertwiningMap (ρ.tprod σ) τ where
  toLinearMap := TensorProduct.lift B
  isIntertwining' g := TensorProduct.ext' fun v w ↦ by simp [hB]

@[simp]
theorem tprodLift_tmul (B : V →ₗ[k] W →ₗ[k] U) (hB : ∀ g v w, B (ρ g v) (σ g w) = τ g (B v w))
    (v : V) (w : W) : tprodLift ρ σ τ B hB (v ⊗ₜ w) = B v w :=
  TensorProduct.lift.tmul v w

@[simp]
theorem toLinearMap_tprodLift (B : V →ₗ[k] W →ₗ[k] U)
    (hB : ∀ g v w, B (ρ g v) (σ g w) = τ g (B v w)) :
    (tprodLift ρ σ τ B hB).toLinearMap = TensorProduct.lift B :=
  (rfl)

end Monoid

section Group

variable [Group G] (ρ : Representation k G V) (σ : Representation k G W)
  (τ : Representation k G U)

/-- *Currying intertwining maps out of a tensor product.* An intertwining map
$`\mathcal{l} : \rho \otimes \sigma \to \tau` is the same as an intertwining map from {lean}`ρ` to
the conjugation representation $`\operatorname{Hom}(\sigma, \tau)`, by
$`\mathcal{l} \mapsto (v \mapsto (w \mapsto \mathcal{l} (v \otimes w)))`. For the trivial line
{lean}`τ`, the group acts on $`\operatorname{Hom}(W, k)` by the contragredient action, so the
invariant functionals on $`\rho \otimes \sigma` are the intertwining maps from {lean}`ρ` to the dual
of {lean}`σ`. -/
noncomputable def curryEquiv :
    IntertwiningMap (ρ.tprod σ) τ ≃ₗ[k] IntertwiningMap ρ (linHom σ τ) where
  toFun f :=
    { toLinearMap := TensorProduct.curry f.toLinearMap
      isIntertwining' g := LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by
        simpa using f.isIntertwining_tmul g v (σ g⁻¹ w) }
  invFun F := tprodLift ρ σ τ F.toLinearMap fun g v w ↦ by
    have hF := IntertwiningMap.isIntertwining _ _ F g v
    simpa using LinearMap.congr_fun hF (σ g w)
  map_add' f f' := rfl
  map_smul' c f := rfl
  left_inv f := ext_tmul fun v w ↦ by simp
  right_inv F := IntertwiningMap.ext (LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ by simp)

@[simp]
theorem curryEquiv_apply_apply (f : IntertwiningMap (ρ.tprod σ) τ) (v : V) (w : W) :
    curryEquiv ρ σ τ f v w = f (v ⊗ₜ w) :=
  (rfl)

@[simp]
theorem curryEquiv_symm_apply_tmul (F : IntertwiningMap ρ (linHom σ τ)) (v : V) (w : W) :
    (curryEquiv ρ σ τ).symm F (v ⊗ₜ w) = F v w :=
  TensorProduct.lift.tmul v w

end Group

end Representation.IntertwiningMap
