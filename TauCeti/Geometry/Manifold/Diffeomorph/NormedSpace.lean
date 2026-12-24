/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary diffeomorphisms of a normed space

The map $`x \mapsto a - x` of a normed space $`E` is a diffeomorphism of $`E`, of any smoothness,
which is its own inverse ({forward}`Diffeomorph.subLeft`, the smooth counterpart of
{name}`Equiv.subLeft`). On the real line, {forward}`Diffeomorph.subLeft` applied to $`1` is the
reflection $`t \mapsto 1 - t` exchanging $`0` and $`1`.

A continuous linear equivalence of normed spaces is a diffeomorphism of every smoothness
({forward}`ContinuousLinearEquiv.toContDiffDiffeomorph`). Mathlib's
{name}`ContinuousLinearEquiv.toDiffeomorph` provides only the $`C^{\infty}` one. Its manifold
derivative is $`L` at every point, and that of its inverse is {name}`ContinuousLinearEquiv.symm` of
$`L` ({forward}`ContinuousLinearEquiv.mfderiv_toContDiffDiffeomorph`,
{forward}`ContinuousLinearEquiv.mfderiv_toContDiffDiffeomorph_symm`).

For a nonzero scalar $`a`, the affine map $`x \mapsto a \cdot x + b` is a diffeomorphism of $`E`, of
any smoothness, with inverse $`y \mapsto a^{-1} \cdot (y - b)` ({forward}`Diffeomorph.smulAdd`). On
the real line these are the affine changes of time $`t \mapsto a \cdot t + b`.

A diffeomorphism between normed spaces of nonzero smoothness is differentiable
({forward}`Diffeomorph.differentiable`), and its Fréchet derivative composed with that of its
inverse, in either order, is the identity ({forward}`Diffeomorph.fderiv_apply_fderiv_symm_apply`,
{forward}`Diffeomorph.fderiv_comp_fderiv_symm`, {forward}`Diffeomorph.fderiv_symm_comp_fderiv`), so
it is bijective at every point ({forward}`Diffeomorph.fderiv_bijective`). The derivative of a
composition of diffeomorphisms is given by the chain rule ({forward}`Diffeomorph.fderiv_trans`), and
for a $`C^n` diffeomorphism $`h` and $`m + 1 \le n`, the derivative $`y \mapsto Dh(h^{-1}(y))` is
$`C^m` in the image point ({forward}`Diffeomorph.contDiff_fderiv_comp_symm`).
-/

public section

open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A diffeomorphism between normed spaces of nonzero smoothness is differentiable. -/
protected theorem differentiable (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) :
    Differentiable 𝕜 h :=
  (h.mdifferentiable hn).differentiable

/-- The derivatives of a normed-space diffeomorphism and its inverse compose to the identity. -/
@[simp]
theorem fderiv_apply_fderiv_symm_apply (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0)
    (x v : F) : fderiv 𝕜 h (h.symm x) (fderiv 𝕜 h.symm x v) = v := by
  have hid : (h : E → F) ∘ h.symm = id := funext h.apply_symm_apply
  have hder := fderiv_comp x (h.differentiable hn (h.symm x)) (h.symm.differentiable hn x)
  rw [hid, fderiv_id] at hder
  exact (DFunLike.congr_fun hder v).symm

/-- The derivative of the inverse of a normed-space diffeomorphism is a right inverse of its
derivative. -/
theorem fderiv_comp_fderiv_symm (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (y : F) :
    (fderiv 𝕜 h (h.symm y)).comp (fderiv 𝕜 h.symm y) = ContinuousLinearMap.id 𝕜 F :=
  ContinuousLinearMap.ext (h.fderiv_apply_fderiv_symm_apply hn y)

/-- The derivative of the inverse of a normed-space diffeomorphism is a left inverse of its
derivative. -/
theorem fderiv_symm_comp_fderiv (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (x : E) :
    (fderiv 𝕜 h.symm (h x)).comp (fderiv 𝕜 h x) = ContinuousLinearMap.id 𝕜 E :=
  h.symm.fderiv_comp_fderiv_symm hn x

/-- The derivative of a normed-space diffeomorphism is bijective at every point. -/
theorem fderiv_bijective (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hn : n ≠ 0) (x : E) :
    Function.Bijective (fderiv 𝕜 h x) := by
  refine ⟨Function.LeftInverse.injective (g := fderiv 𝕜 h.symm (h x)) fun v ↦ ?_,
    Function.RightInverse.surjective (g := fderiv 𝕜 h.symm (h x)) fun v ↦ ?_⟩
  · simpa using congr($(h.fderiv_symm_comp_fderiv hn x) v)
  · simpa using h.fderiv_apply_fderiv_symm_apply hn (h x) v

/-- The chain rule for the composition of two normed-space diffeomorphisms. -/
theorem fderiv_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (h₁ : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (h₂ : F ≃ₘ^n⟮𝓘(𝕜, F), 𝓘(𝕜, G)⟯ G) (hn : n ≠ 0) (x : E) :
    fderiv 𝕜 (h₁.trans h₂) x = (fderiv 𝕜 h₂ (h₁ x)).comp (fderiv 𝕜 h₁ x) := by
  rw [coe_trans]
  exact fderiv_comp x (h₂.differentiable hn _) (h₁.differentiable hn x)

/-- The derivative $`y \mapsto Dh(h^{-1}(y))` of a $`C^n` diffeomorphism {lean}`h`, as a function of
the image point $`y`, is $`C^m` for $`m + 1 \le n`. -/
theorem contDiff_fderiv_comp_symm {m : ℕ∞ω} (h : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F) (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m fun y ↦ fderiv 𝕜 h (h.symm y) :=
  (h.contDiff.fderiv_right hmn).comp (h.symm.contDiff.of_le (le_self_add.trans hmn))

variable (𝕜 n) in
/-- The map $`x \mapsto a - x` of a normed space, as a diffeomorphism. It is its own inverse
({forward}`Diffeomorph.symm_subLeft`). -/
def subLeft (a : E) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E where
  toFun x := a - x
  invFun x := a - x
  left_inv x := sub_sub_cancel a x
  right_inv x := sub_sub_cancel a x
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.sub contDiff_id).contMDiff

/-- {lean}`Diffeomorph.subLeft 𝕜 n a` sends {lean}`x` to $`a - x`. -/
@[simp]
theorem subLeft_apply (a x : E) : subLeft 𝕜 n a x = a - x :=
  (rfl)

/-- {lean}`Diffeomorph.subLeft 𝕜 n a` is its own inverse. -/
@[simp]
theorem symm_subLeft (a : E) : (subLeft 𝕜 n a).symm = subLeft 𝕜 n a :=
  (rfl)

variable (n) in
/-- The affine map $`x \mapsto a \cdot x + b` of a normed space, for a nonzero scalar {lean}`a`, as
a diffeomorphism. -/
def smulAdd (a : 𝕜) (b : E) (ha : a ≠ 0) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ E where
  toFun x := a • x + b
  invFun y := a⁻¹ • (y - b)
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ ha]
  right_inv y := by simp [smul_smul, mul_inv_cancel₀ ha]
  contMDiff_toFun := ((contDiff_const_smul a).add contDiff_const).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul a⁻¹).contMDiff

/-- {lean}`Diffeomorph.smulAdd n a b ha` sends {lean}`x` to $`a \cdot x + b`. -/
@[simp]
theorem smulAdd_apply (a : 𝕜) (b : E) (ha : a ≠ 0) (x : E) : smulAdd n a b ha x = a • x + b :=
  (rfl)

/-- The inverse of {lean}`Diffeomorph.smulAdd n a b ha` sends {lean}`y` to $`a^{-1} \cdot (y - b)`.
-/
@[simp]
theorem smulAdd_symm_apply (a : 𝕜) (b : E) (ha : a ≠ 0) (y : E) :
    (smulAdd n a b ha).symm y = a⁻¹ • (y - b) :=
  (rfl)

end Diffeomorph

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear equivalence of normed spaces, as a $`C^n` diffeomorphism for any smoothness
exponent {lean}`n`. Mathlib's {name}`ContinuousLinearEquiv.toDiffeomorph` is the $`C^{\infty}` one.
-/
def toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) : E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, F)⟯ F where
  toEquiv := L.toEquiv
  contMDiff_toFun := L.contDiff.contMDiff
  contMDiff_invFun := L.symm.contDiff.contMDiff

/-- {lean}`L.toContDiffDiffeomorph n` is {lean}`L`. -/
@[simp]
theorem coe_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) :
    ⇑(L.toContDiffDiffeomorph n) = L :=
  (rfl)

/-- The diffeomorphism of {lean}`L.symm` is the inverse of the diffeomorphism of {lean}`L`. -/
@[simp]
theorem symm_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) :
    L.symm.toContDiffDiffeomorph n = (L.toContDiffDiffeomorph n).symm :=
  (rfl)

/-- The inverse of {lean}`L.toContDiffDiffeomorph n` is {lean}`L.symm`. -/
@[simp]
theorem coe_toContDiffDiffeomorph_symm (L : E ≃L[𝕜] F) (n : ℕ∞ω) :
    ⇑(L.toContDiffDiffeomorph n).symm = L.symm :=
  (rfl)

/-- The derivative of the diffeomorphism of a continuous linear equivalence {lean}`L` is {lean}`L`.
-/
theorem mfderiv_toContDiffDiffeomorph (L : E ≃L[𝕜] F) (n : ℕ∞ω) (x : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (L.toContDiffDiffeomorph n) x = (L : E →L[𝕜] F) := by
  rw [coe_toContDiffDiffeomorph]
  exact L.mfderiv_eq

/-- The derivative of the inverse of the diffeomorphism of a continuous linear equivalence {lean}`L`
is {lean}`L.symm`. -/
theorem mfderiv_toContDiffDiffeomorph_symm (L : E ≃L[𝕜] F) (n : ℕ∞ω) (y : F) :
    mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) (L.toContDiffDiffeomorph n).symm y = (L.symm : F →L[𝕜] E) := by
  rw [coe_toContDiffDiffeomorph_symm]
  exact L.symm.mfderiv_eq

end ContinuousLinearEquiv
