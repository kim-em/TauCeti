/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.RCLike.ContinuousMap
import Mathlib.Topology.ContinuousMap.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-adjoint continuous maps into $`\mathbb{R}` or $`\mathbb{C}`

For any topological space $`X` and {name}`RCLike` scalar field $`\mathbb{k}`, a continuous map
$`f : C(X, \mathbb{k})` is self-adjoint ($`\operatorname{star}(f) = f`) precisely when it lies in
the range of {name}`ContinuousMap.realToRCLike` (for $`\mathbb{k}`)
({name}`ContinuousMap.range_realToRCLike_eq_isSelfAdjoint`). Bundling
{name}`ContinuousMap.rclikeToReal` and {name}`ContinuousMap.realToRCLike` gives an
$`\mathbb{R}`-linear equivalence the map {forward}`ContinuousMap.selfAdjointEquiv` (for $`X` and
$`\mathbb{k}`) from $`\operatorname{selfAdjoint}(C(X, \mathbb{k}))` to $`C(X, \mathbb{R})`
preserving $`1` and pointwise multiplication.

When $`X` is compact, {name}`ContinuousMap.isometry_realToRCLike` upgrades this identification to an
$`\mathbb{R}`-linear isometric equivalence the map
{forward}`ContinuousMap.selfAdjointLinearIsometryEquiv` (for $`X` and $`\mathbb{k}`), including when
$`X` is empty.

## Main declarations

* {forward}`ContinuousMap.selfAdjointEquiv`: the $`\mathbb{R}`-linear equivalence
  from $`\operatorname{selfAdjoint}(C(X, \mathbb{k}))` to $`C(X, \mathbb{R})`.
* {forward}`ContinuousMap.selfAdjointLinearIsometryEquiv`: the $`\mathbb{R}`-linear isometric
  equivalence from $`\operatorname{selfAdjoint}(C(X, \mathbb{k}))` to $`C(X, \mathbb{R})` for
  compact $`X`.
* {forward}`ContinuousMap.spectrum_realToRCLike_restrict_id`: for {forward_lean}`(K : Set ℝ)`, the
  coordinate $`x \mapsto x` in $`C(K, \mathbb{k})` has spectrum $`K`.
-/

public section

noncomputable section

namespace ContinuousMap

section TopologicalSpace

variable (X 𝕜 : Type*) [TopologicalSpace X] [RCLike 𝕜]

/-- Pointwise real part ({name}`ContinuousMap.rclikeToReal`) and scalar inclusion
({name}`ContinuousMap.realToRCLike`) identify {lean}`selfAdjoint C(X, 𝕜)` $`\mathbb{R}`-linearly
with $`C(X, \mathbb{R})`. -/
def selfAdjointEquiv : selfAdjoint C(X, 𝕜) ≃ₗ[ℝ] C(X, ℝ) where
  toFun f := f.val.rclikeToReal
  invFun f := ⟨f.realToRCLike 𝕜, isSelfAdjoint_realToRCLike 𝕜⟩
  left_inv f := Subtype.ext (IsSelfAdjoint.realToRCLike_rclikeToReal f.property)
  right_inv := rclikeToReal_realToRCLike 𝕜
  map_add' f g := ContinuousMap.ext fun x ↦ map_add RCLike.re (f.val x) (g.val x)
  map_smul' r f := ContinuousMap.ext fun x ↦ by
    simp only [RingHom.id_apply, selfAdjoint.val_smul, smul_apply,
      rclikeToReal_apply, RCLike.smul_re, smul_eq_mul]

variable {X 𝕜}

/-- {name}`selfAdjointEquiv` sends a self-adjoint map {lean}`f` to {lean}`f.1.rclikeToReal`. -/
theorem selfAdjointEquiv_eq_rclikeToReal (f : selfAdjoint C(X, 𝕜)) :
    selfAdjointEquiv X 𝕜 f = f.val.rclikeToReal :=
  (rfl)

/-- Evaluating {name}`selfAdjointEquiv` takes the real part pointwise. -/
@[simp]
theorem selfAdjointEquiv_apply (f : selfAdjoint C(X, 𝕜)) (x : X) :
    selfAdjointEquiv X 𝕜 f x = RCLike.re (f.val x) :=
  (rfl)

/-- The inverse of {name}`selfAdjointEquiv` embeds $`C(X, \mathbb{R})` via
{name}`ContinuousMap.realToRCLike`. -/
@[simp]
theorem coe_selfAdjointEquiv_symm_apply (f : C(X, ℝ)) :
    ((selfAdjointEquiv X 𝕜).symm f : C(X, 𝕜)) = f.realToRCLike 𝕜 :=
  (rfl)

/-- Embedding {lean}`selfAdjointEquiv X 𝕜 f` via {name}`ContinuousMap.realToRCLike` recovers
{lean}`f.1`. -/
@[simp]
theorem realToRCLike_selfAdjointEquiv (f : selfAdjoint C(X, 𝕜)) :
    (selfAdjointEquiv X 𝕜 f).realToRCLike 𝕜 = f.val := by
  rw [selfAdjointEquiv_eq_rclikeToReal]
  exact IsSelfAdjoint.realToRCLike_rclikeToReal f.property

/-- Casting {lean}`selfAdjointEquiv X 𝕜 f x` back to {lean}`𝕜` recovers {lean}`f.1 x`. -/
theorem ofReal_selfAdjointEquiv_apply (f : selfAdjoint C(X, 𝕜)) (x : X) :
    (selfAdjointEquiv X 𝕜 f x : 𝕜) = f.val x := by
  simpa only [realToRCLike_apply, rclikeToReal_apply, selfAdjointEquiv_apply] using
    congr($(IsSelfAdjoint.realToRCLike_rclikeToReal f.property) x)

/-- {name}`selfAdjointEquiv` preserves the multiplicative identity. -/
@[simp]
theorem selfAdjointEquiv_one : selfAdjointEquiv X 𝕜 1 = 1 :=
  ContinuousMap.ext fun _ ↦ RCLike.one_re

/-- {name}`selfAdjointEquiv` preserves pointwise multiplication. -/
@[simp]
theorem selfAdjointEquiv_mul (f g : selfAdjoint C(X, 𝕜)) :
    selfAdjointEquiv X 𝕜 (f * g) = selfAdjointEquiv X 𝕜 f * selfAdjointEquiv X 𝕜 g := by
  ext x
  rw [selfAdjointEquiv_apply, selfAdjoint.val_mul, mul_apply,
    ← ofReal_selfAdjointEquiv_apply f x, ← ofReal_selfAdjointEquiv_apply g x,
    ← RCLike.ofReal_mul, RCLike.ofReal_re, mul_apply]

/-- The inverse of {name}`selfAdjointEquiv` preserves the multiplicative identity. -/
@[simp]
theorem selfAdjointEquiv_symm_one : (selfAdjointEquiv X 𝕜).symm 1 = 1 :=
  Subtype.ext (map_one (realToRCLikeStarAlgHom X 𝕜))

/-- The inverse of {name}`selfAdjointEquiv` preserves pointwise multiplication. -/
@[simp]
theorem selfAdjointEquiv_symm_mul (f g : C(X, ℝ)) :
    (selfAdjointEquiv X 𝕜).symm (f * g) =
      (selfAdjointEquiv X 𝕜).symm f * (selfAdjointEquiv X 𝕜).symm g :=
  Subtype.ext (realToRCLike_mul 𝕜 f g)

end TopologicalSpace

section CompactSpace

variable (X 𝕜 : Type*) [TopologicalSpace X] [CompactSpace X] [RCLike 𝕜]

/-- On a compact space {lean}`X`, {name}`ContinuousMap.realToRCLike` preserves the uniform norm,
including when {lean}`X` is empty. -/
@[simp]
theorem norm_realToRCLike {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X, ℝ)) :
    ‖f.realToRCLike 𝕜‖ = ‖f‖ :=
  (isometry_realToRCLike X 𝕜).norm_map_of_map_zero (ContinuousMap.ext fun _ ↦ RCLike.ofReal_zero) f

/-- On a compact space {lean}`X`, {lean}`selfAdjoint C(X, 𝕜)` is $`\mathbb{R}`-linearly isometric to
$`C(X, \mathbb{R})`. -/
def selfAdjointLinearIsometryEquiv : selfAdjoint C(X, 𝕜) ≃ₗᵢ[ℝ] C(X, ℝ) where
  toLinearEquiv := selfAdjointEquiv X 𝕜
  norm_map' f := by
    have h := norm_realToRCLike 𝕜 (selfAdjointEquiv X 𝕜 f)
    rw [← coe_selfAdjointEquiv_symm_apply, (selfAdjointEquiv X 𝕜).symm_apply_apply f] at h
    exact h.symm

variable {X 𝕜}

/-- The underlying $`\mathbb{R}`-linear equivalence of {name}`selfAdjointLinearIsometryEquiv` is
{name}`selfAdjointEquiv`. -/
@[simp]
theorem toLinearEquiv_selfAdjointLinearIsometryEquiv :
    (selfAdjointLinearIsometryEquiv X 𝕜).toLinearEquiv = selfAdjointEquiv X 𝕜 :=
  (rfl)

/-- {name}`selfAdjointLinearIsometryEquiv` sends a self-adjoint map {lean}`f` to
{lean}`f.1.rclikeToReal`. -/
theorem selfAdjointLinearIsometryEquiv_eq_rclikeToReal (f : selfAdjoint C(X, 𝕜)) :
    selfAdjointLinearIsometryEquiv X 𝕜 f = f.val.rclikeToReal :=
  (rfl)

/-- Evaluating {name}`selfAdjointLinearIsometryEquiv` takes the real part pointwise. -/
@[simp]
theorem selfAdjointLinearIsometryEquiv_apply (f : selfAdjoint C(X, 𝕜)) (x : X) :
    selfAdjointLinearIsometryEquiv X 𝕜 f x = RCLike.re (f.val x) :=
  (rfl)

/-- The inverse of {name}`selfAdjointLinearIsometryEquiv` embeds $`C(X, \mathbb{R})` via
{name}`ContinuousMap.realToRCLike`. -/
@[simp]
theorem coe_selfAdjointLinearIsometryEquiv_symm_apply (f : C(X, ℝ)) :
    ((selfAdjointLinearIsometryEquiv X 𝕜).symm f : C(X, 𝕜)) = f.realToRCLike 𝕜 :=
  (rfl)

/-- Embedding {lean}`selfAdjointLinearIsometryEquiv X 𝕜 f` via {name}`ContinuousMap.realToRCLike`
recovers {lean}`f.1`. -/
@[simp]
theorem realToRCLike_selfAdjointLinearIsometryEquiv (f : selfAdjoint C(X, 𝕜)) :
    (selfAdjointLinearIsometryEquiv X 𝕜 f).realToRCLike 𝕜 = f.val :=
  realToRCLike_selfAdjointEquiv f

/-- Casting {lean}`selfAdjointLinearIsometryEquiv X 𝕜 f x` back to {lean}`𝕜` recovers {lean}`f.1 x`.
-/
theorem ofReal_selfAdjointLinearIsometryEquiv_apply (f : selfAdjoint C(X, 𝕜)) (x : X) :
    (selfAdjointLinearIsometryEquiv X 𝕜 f x : 𝕜) = f.val x :=
  ofReal_selfAdjointEquiv_apply f x

/-- {name}`selfAdjointLinearIsometryEquiv` preserves the multiplicative identity. -/
@[simp]
theorem selfAdjointLinearIsometryEquiv_one : selfAdjointLinearIsometryEquiv X 𝕜 1 = 1 :=
  selfAdjointEquiv_one

/-- {name}`selfAdjointLinearIsometryEquiv` preserves pointwise multiplication. -/
@[simp]
theorem selfAdjointLinearIsometryEquiv_mul (f g : selfAdjoint C(X, 𝕜)) :
    selfAdjointLinearIsometryEquiv X 𝕜 (f * g) =
      selfAdjointLinearIsometryEquiv X 𝕜 f * selfAdjointLinearIsometryEquiv X 𝕜 g :=
  selfAdjointEquiv_mul f g

/-- The inverse of {name}`selfAdjointLinearIsometryEquiv` preserves the multiplicative identity. -/
@[simp]
theorem selfAdjointLinearIsometryEquiv_symm_one :
    (selfAdjointLinearIsometryEquiv X 𝕜).symm 1 = 1 :=
  selfAdjointEquiv_symm_one

/-- The inverse of {name}`selfAdjointLinearIsometryEquiv` preserves pointwise multiplication. -/
@[simp]
theorem selfAdjointLinearIsometryEquiv_symm_mul (f g : C(X, ℝ)) :
    (selfAdjointLinearIsometryEquiv X 𝕜).symm (f * g) =
      (selfAdjointLinearIsometryEquiv X 𝕜).symm f *
        (selfAdjointLinearIsometryEquiv X 𝕜).symm g :=
  selfAdjointEquiv_symm_mul f g

end CompactSpace

/-- The spectrum of the coordinate function $`x \mapsto x` in $`C(K, \mathbb{k})` is {lean}`K`. -/
theorem spectrum_realToRCLike_restrict_id (𝕜 : Type*) [RCLike 𝕜] (K : Set ℝ) :
    spectrum ℝ ((ContinuousMap.restrict K (ContinuousMap.id ℝ)).realToRCLike 𝕜) = K := by
  ext x
  simp [ContinuousMap.spectrum_eq_preimage_range]

end ContinuousMap
