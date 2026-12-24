/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.HodgeLaplacian
public import TauCeti.Analysis.InnerProductSpace.Euclidean.VolumeForm
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.DifferentialForm
public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar

import TauCeti.Analysis.Calculus.PeriodicDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Forms depending on one coordinate on the flat torus

On the flat torus $`T^n = \mathbb{R}^n / \mathbb{Z}^n` ({forward_lean}`TauCeti.FlatTorus n`), with
its flat metric and the standard orientation ({name}`TauCeti.FlatTorus.orientation`), with
coordinates $`x_0, \ldots, x_{n-1}` read through the projection $`\pi : \mathbb{R}^n \to T^n`, this
file computes the exterior derivative, codifferential and Hodge Laplacian of some forms which only
depend on one coordinate. For a smooth $`1`-periodic function $`g : \mathbb{R} \to \mathbb{R}` and a
coordinate $`i` let

* $`g(x_i)` be the function {forward_lean}`TauCeti.FlatTorus.funCoord i g`, as a $`0`-form, and
* $`g(x_i) dx_i` the one-form {forward_lean}`TauCeti.FlatTorus.funDx i g`,

and on the two-torus $`T^2` let

* $`g(x_0) dx_0 \land dx_1` be the two-form {forward_lean}`TauCeti.FlatTorus.funVolumeForm g`, and
* $`g(x_0) dx_1` the one-form {forward_lean}`TauCeti.FlatTorus.funDxOne g`,

the descents of the corresponding $`\mathbb{Z}^n`-invariant forms of $`\mathbb{R}^n`
({forward}`TauCeti.FlatTorus.mpullback_mk_funCoord_apply`,
{forward}`TauCeti.FlatTorus.mpullback_mk_funDx_apply`,
{forward}`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`,
{forward}`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). All of them are linear in $`g`. Their
exterior derivatives and codifferentials are

$`d(g(x_i)) = g'(x_i) dx_i`, $`d(g(x_i) dx_i) = 0`, $`d^*(g(x_i) dx_i) = -g'(x_i)`,

$`d(g(x_0) dx_1) = g'(x_0) dx_0 \land dx_1`, $`d^*(g(x_0) dx_0 \land dx_1) = -g'(x_0) dx_1`

({forward}`TauCeti.FlatTorus.mextDerivₗ_funCoord`, {forward}`TauCeti.FlatTorus.mextDerivₗ_funDx`,
{forward}`TauCeti.FlatTorus.codifferential_funDx`, {forward}`TauCeti.FlatTorus.mextDerivₗ_funDxOne`,
{forward}`TauCeti.FlatTorus.codifferential_funVolumeForm`), so the Hodge Laplacian takes $`g(x_i)`,
$`g(x_i) dx_i` and $`g(x_0) dx_0 \land dx_1` to the same forms with coefficient $`-g''`
({forward}`TauCeti.FlatTorus.hodgeLaplacian_funCoord`,
{forward}`TauCeti.FlatTorus.hodgeLaplacian_funDx`,
{forward}`TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`). On the flat circle
$`\mathbb{R} / \mathbb{Z}` the formula for the codifferential reads $`d^*(g dx) = -g'`, so $`g dx`
is coclosed exactly when $`g` is constant
({forward}`TauCeti.FlatTorus.codifferential_funDx_eq_zero_iff`). These are computed on
$`\mathbb{R}^n`, where the codifferential is $`-\sum_j \iota_{e_j} \partial_j`, and transported to
$`T^n` along $`\pi`, which is an orientation-preserving local isometry.

## Main definitions

* {forward}`TauCeti.FlatTorus.funCoord`: the function $`g(x_i)` on $`T^n`, as a $`0`-form.
* {forward}`TauCeti.FlatTorus.funDx`: the one-form $`g(x_i) dx_i` on $`T^n`.
* {forward}`TauCeti.FlatTorus.funVolumeForm`: the two-form $`g(x_0) dx_0 \land dx_1` on $`T^2`.
* {forward}`TauCeti.FlatTorus.funDxOne`: the one-form $`g(x_0) dx_1` on $`T^2`.

## Main results

* {forward}`TauCeti.FlatTorus.mextDerivₗ_funCoord`: $`d(g(x_i)) = g'(x_i) dx_i`.
* {forward}`TauCeti.FlatTorus.codifferential_funDx`: $`d^*(g(x_i) dx_i) = -g'(x_i)`.
* {forward}`TauCeti.FlatTorus.hodgeLaplacian_funCoord`,
  {forward}`TauCeti.FlatTorus.hodgeLaplacian_funDx`: $`\Delta(g(x_i)) = -g''(x_i)` and
  $`\Delta(g(x_i) dx_i) = -g''(x_i) dx_i`.
* {forward}`TauCeti.FlatTorus.mextDerivₗ_funDxOne`: $`d(g(x_0) dx_1) = g'(x_0) dx_0 \land dx_1`.
* {forward}`TauCeti.FlatTorus.codifferential_funVolumeForm`:
  $`d^*(g(x_0) dx_0 \land dx_1) = -g'(x_0) dx_1`.
* {forward}`TauCeti.FlatTorus.hodgeLaplacian_funVolumeForm`:
  $`\Delta(g(x_0) dx_0 \land dx_1) = -g''(x_0) dx_0 \land dx_1`.

## References

* F. W. Warner, _Foundations of Differentiable Manifolds and Lie Groups_, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2 (the codifferential and the Hodge Laplacian).
-/

public section

noncomputable section

open Module TauCeti.Manifold.Orientation
open scoped Manifold ContDiff

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

/-! ### Forms depending on one coordinate -/

variable {n k : ℕ} {g : ℝ → ℝ}

/-- The derivative of $`x \mapsto g(x_i)` on $`\mathbb{R}^n` is $`g'(x_i) dx_i`. -/
private theorem hasFDerivAt_comp_proj (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    HasFDerivAt (fun y : ℝ^n ↦ g (y i))
      (deriv g (x i) • (EuclideanSpace.proj i : (ℝ^n) →L[ℝ] ℝ)) x :=
  (hg (x i)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj i : (ℝ^n) →L[ℝ] ℝ).hasFDerivAt

/-- The function $`x \mapsto g(x_i)` on $`\mathbb{R}^n` is smooth when {lean}`g` is. -/
private theorem contDiff_comp_proj (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    ContDiff ℝ ∞ (fun y : ℝ^n ↦ g (y i)) :=
  hg.comp (EuclideanSpace.proj i : (ℝ^n) →L[ℝ] ℝ).contDiff

/-- The smooth {lean}`k`-form $`g(x_i) \alpha` on $`\mathbb{R}^n`, for a constant {lean}`k`-form
{lean}`α`: the constant form {lean}`α` multiplied by the smooth function $`x \mapsto g(x_i)`. -/
private def euclideanFunSmul (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm 𝓘(ℝ, ℝ^n) (ℝ^n) ℝ k :=
  SmoothForm.funSMulₗ ⟨fun y ↦ g (y i), (contDiff_comp_proj hg i).contMDiff⟩
    (SmoothForm.const α)

/-- The value of $`g(x_i) \alpha` at $`y`, read off {name}`SmoothForm.coe_funSMulₗ` and
{name}`SmoothForm.const_apply`. -/
private theorem coe_euclideanFunSmul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) :
    ((euclideanFunSmul i g hg α).val : (ℝ^n) → (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) = fun y ↦ g (y i) • α :=
  (SmoothForm.coe_funSMulₗ _ (SmoothForm.const α)).trans <| funext fun y ↦
    congrArg (g (y i) • ·) <| ContinuousAlternatingMap.ext fun v ↦
      -- The tangent spaces of `ℝⁿ` are `ℝⁿ`, and `fromTangentSpace` is the identity.
      (SmoothForm.const_apply α y v).trans (congrArg α rfl)

private theorem euclideanFunSmul_apply (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) (y : ℝ^n) (v : Fin k → ℝ^n) :
    (euclideanFunSmul i g hg α).val y v = g (y i) * α v :=
  congrFun (congrArg DFunLike.coe (congrFun (coe_euclideanFunSmul i hg α) y)) v

/-- A $`1`-periodic function of $`x_i` is invariant under the translations by $`\mathbb{Z}^n`. -/
private theorem apply_vadd_apply (hp : ∀ t, g (t + 1) = g t) (i : Fin n) (l : lattice n)
    (x : ℝ^n) : g ((l +ᵥ x) i) = g (x i) := by
  obtain ⟨k, hk⟩ := mem_lattice_iff.1 l.property i
  rw [Submodule.vadd_def, vadd_eq_add, PiLp.add_apply, hk, add_comm, ← mul_one (k : ℝ)]
  exact Function.Periodic.int_mul (c := 1) hp k (x i)

/-- The form $`g(x_i) \alpha` of $`\mathbb{R}^n` is invariant under the translations by
$`\mathbb{Z}^n`. -/
private theorem mpullback_vadd_euclideanFunSmul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) (l : lattice n) :
    SmoothForm.mpullback (l +ᵥ ·) (contMDiff_const_vadd l) (euclideanFunSmul i g hg α) =
      euclideanFunSmul i g hg α :=
  Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [SmoothForm.mpullback_apply, mfderiv_vadd]
    exact (euclideanFunSmul_apply i hg α _ _).trans <|
      (congrArg (· * α v) (apply_vadd_apply hp i l x)).trans
        (euclideanFunSmul_apply i hg α x v).symm

/-- The form $`g(x_i) \alpha` on the flat torus, the descent of the $`\mathbb{Z}^n`-invariant form
$`g(x_i) \alpha` of $`\mathbb{R}^n`. -/
private def funSmul (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) : SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ k :=
  SmoothForm.addDescend (euclideanFunSmul i g hg α) (mpullback_vadd_euclideanFunSmul i hg hp α)

private theorem mpullback_mk_funSmul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) :
    SmoothForm.mpullback mk contMDiff_mk (funSmul i g hg hp α) = euclideanFunSmul i g hg α :=
  mpullback_mk_addDescend _

/-- $`g(x_i) \alpha` is linear in {lean}`g`: two such forms agree when their coefficients are
related linearly. -/
private theorem funSmul_eq_smul_add_smul (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₁ : ∀ t, g₁ (t + 1) = g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t)
    (α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ) (a b : ℝ) (hg₁₂ : ∀ t, g t = a * g₁ t + b * g₂ t) :
    funSmul i g hg hp α = a • funSmul i g₁ hg₁ hp₁ α + b • funSmul i g₂ hg₂ hp₂ α := by
  refine mpullback_mk_injective (Subtype.ext (funext fun x ↦ ?_))
  simp only [map_add, map_smul, mpullback_mk_funSmul, Submodule.coe_add, Submodule.coe_smul,
    Pi.add_apply, coe_euclideanFunSmul]
  -- The forms of `ℝⁿ` take values in the alternating maps on its tangent spaces, which are `ℝⁿ`.
  change g (x i) • α = a • g₁ (x i) • α + b • g₂ (x i) • α
  rw [hg₁₂, add_smul, mul_smul, mul_smul]

/-- The constant $`0`-form $`1` of $`\mathbb{R}^n`. -/
private def euclideanOne : (ℝ^n) [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (ℝ^n) (Fin 0) 1

private theorem euclideanOne_apply (v : Fin 0 → ℝ^n) :
    (euclideanOne : (ℝ^n) [⋀^Fin 0]→L[ℝ] ℝ) v = 1 :=
  (rfl)

/-- The coordinate one-form $`dx_i` of $`\mathbb{R}^n`. -/
private def euclideanDx (i : Fin n) : (ℝ^n) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ^n) ℝ 0 (EuclideanSpace.proj i)

private theorem euclideanDx_apply (i : Fin n) (v : Fin 1 → ℝ^n) : euclideanDx i v = v 0 i :=
  (rfl)

/-- $`d(g(x_i)) = g'(x_i) dx_i` on $`\mathbb{R}^n`. -/
private theorem extDeriv_smul_euclideanOne (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    extDeriv (fun y : ℝ^n ↦ g (y i) • euclideanOne) x = deriv g (x i) • euclideanDx i := by
  have hd := (hasFDerivAt_comp_proj hg i x).smul_const (euclideanOne (n := n))
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv]
  simp [euclideanOne_apply, euclideanDx_apply]

/-- $`d(g(x_i) dx_i) = g'(x_i) dx_i \land dx_i = 0` on $`\mathbb{R}^n`. -/
private theorem extDeriv_smul_euclideanDx (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    extDeriv (fun y : ℝ^n ↦ g (y i) • euclideanDx i) x = 0 := by
  have hd := (hasFDerivAt_comp_proj hg i x).smul_const (euclideanDx i)
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv,
    Fin.sum_univ_two]
  simp [Fin.removeNth, Fin.tail, euclideanDx_apply]
  ring

/-- $`d^*(g(x_i) dx_i) = -g'(x_i)` on $`\mathbb{R}^n`, for either orientation: the codifferential is
$`-\sum_j \iota_{e_j} \partial_j`, and $`\partial_j(g(x_i) dx_i)` is $`g'(x_i) dx_i` for $`j = i`
and zero otherwise, with $`\iota_{e_i} dx_i = 1`. -/
private theorem codifferential_smul_euclideanDx {l : ℕ} [Fact (finrank ℝ (ℝ^n) = n)]
    (o : Orientation ℝ (ℝ^n) (Fin n)) (hl : 0 + 1 + l = finrank ℝ (ℝ^n))
    (hg : Differentiable ℝ g) (i : Fin n) (x : ℝ^n) :
    o.codifferential hl (fun y ↦ g (y i) • euclideanDx i) x =
      -deriv g (x i) • euclideanOne := by
  have hd := (hasFDerivAt_comp_proj hg i x).smul_const (euclideanDx i)
  rw [o.codifferential_eq_neg_sum_curryLeft (EuclideanSpace.basisFun (Fin n) ℝ), hd.fderiv]
  ext v
  simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    PiLp.proj_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul,
    zero_smul, neg_apply, sum_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
    neg_inj, euclideanOne_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp), ite_eq_left rfl,
    smul_apply, euclideanDx_apply]
  simp

/-- If the form $`g(x_i) \alpha` of the torus vanishes, then $`g(y_i) \alpha(v) = 0` for all
{lean}`y` and {lean}`v`. -/
private theorem apply_mul_eq_zero_of_funSmul_eq_zero (i : Fin n) (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) {α : (ℝ^n) [⋀^Fin k]→L[ℝ] ℝ} (h : funSmul i g hg hp α = 0)
    (y : ℝ^n) (v : Fin k → ℝ^n) : g (y i) * α v = 0 := by
  have h₁ := euclideanFunSmul_apply i hg α y v
  rw [← mpullback_mk_funSmul i hg hp, h, map_zero] at h₁
  exact h₁.symm.trans (SmoothBundleForm.val_zero_apply (V := Bundle.Trivial (ℝ^n) ℝ) y v)

/-! ### Functions and one-forms of one coordinate on the flat torus -/

section OneCoordinate

/-- The function $`g(x_i)` on the flat torus $`\mathbb{R}^n / \mathbb{Z}^n`, as a $`0`-form, for a
smooth $`1`-periodic function {lean}`g`: the descent of the function $`x \mapsto g(x_i)` of
$`\mathbb{R}^n` ({forward}`TauCeti.FlatTorus.mpullback_mk_funCoord_apply`). -/
def funCoord (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 0 :=
  funSmul i g hg hp euclideanOne

/-- The one-form $`g(x_i) dx_i` on the flat torus $`\mathbb{R}^n / \mathbb{Z}^n`, for a smooth
$`1`-periodic function {lean}`g`: the descent of the $`\mathbb{Z}^n`-invariant one-form
$`g(x_i) dx_i` of $`\mathbb{R}^n` ({forward}`TauCeti.FlatTorus.mpullback_mk_funDx_apply`). -/
def funDx (i : Fin n) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^n) (FlatTorus n) ℝ 1 :=
  funSmul i g hg hp (euclideanDx i)

variable (i : Fin n) (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)

/-- Read on $`\mathbb{R}^n` along $`\pi`, the function $`g(x_i)` takes the value $`g(x_i)` at
{lean}`x`. -/
@[simp]
theorem mpullback_mk_funCoord_apply (x : ℝ^n) (v : Fin 0 → ℝ^n) :
    mpullback 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) mk (funCoord i g hg hp).val x v = g (x i) := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, funCoord, mpullback_mk_funSmul,
    euclideanFunSmul_apply, euclideanOne_apply, mul_one]

/-- Read on $`\mathbb{R}^n` along $`\pi`, $`g(x_i) dx_i` evaluates on {lean}`v` as $`g(x_i) v_i`. -/
@[simp]
theorem mpullback_mk_funDx_apply (x : ℝ^n) (v : Fin 1 → ℝ^n) :
    mpullback 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) mk (funDx i g hg hp).val x v = g (x i) * v 0 i := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, funDx, mpullback_mk_funSmul,
    euclideanFunSmul_apply, euclideanDx_apply]

/-- $`g(x_i)` is linear in {lean}`g`: if {lean}`g = fun t ↦ c * h t`, it is {lean}`c` times
$`h(x_i)`. -/
theorem funCoord_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funCoord i g hg hp = c • funCoord i h hh hph := by
  rw [funCoord, funSmul_eq_smul_add_smul i hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funCoord]

/-- $`g(x_i)` is additive in {lean}`g`. -/
theorem funCoord_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funCoord i g hg hp = funCoord i g₁ hg₁ hp₁ + funCoord i g₂ hg₂ hp₂ := by
  rw [funCoord, funSmul_eq_smul_add_smul i hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funCoord, funCoord]

/-- $`g(x_i) dx_i` is linear in {lean}`g`: if {lean}`g = fun t ↦ c * h t`, it is {lean}`c` times
$`h(x_i) dx_i`. -/
theorem funDx_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funDx i g hg hp = c • funDx i h hh hph := by
  rw [funDx, funSmul_eq_smul_add_smul i hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funDx]

/-- $`g(x_i) dx_i` is additive in {lean}`g`. -/
theorem funDx_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funDx i g hg hp = funDx i g₁ hg₁ hp₁ + funDx i g₂ hg₂ hp₂ := by
  rw [funDx, funSmul_eq_smul_add_smul i hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funDx, funDx]

/-- The function $`g(x_i)` vanishes exactly when {lean}`g` does. -/
theorem funCoord_eq_zero_iff : funCoord i g hg hp = 0 ↔ ∀ t, g t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · -- Read `g(xᵢ)` on `ℝⁿ` at the point `t eᵢ`.
    rw [funCoord] at h
    simpa [euclideanOne_apply] using
      apply_mul_eq_zero_of_funSmul_eq_zero i hg hp h (EuclideanSpace.single i t) Fin.elim0
  · rw [funCoord_eq_smul i hg hp hg hp 0 fun t ↦ by rw [h, zero_mul], zero_smul]

/-- $`g(x_i) dx_i` vanishes exactly when {lean}`g` does. -/
theorem funDx_eq_zero_iff : funDx i g hg hp = 0 ↔ ∀ t, g t = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · -- Evaluate `g(xᵢ) dxᵢ` on `ℝⁿ` at the point `t eᵢ` on the vector `eᵢ`.
    rw [funDx] at h
    simpa [euclideanDx_apply] using apply_mul_eq_zero_of_funSmul_eq_zero i hg hp h
      (EuclideanSpace.single i t) ![EuclideanSpace.single i 1]
  · rw [funDx_eq_smul i hg hp hg hp 0 fun t ↦ by rw [h, zero_mul], zero_smul]

variable {g' : ℝ → ℝ} (hg' : ContDiff ℝ ∞ g') (hp' : ∀ t, g' (t + 1) = g' t)

/-- *The exterior derivative of $`g(x_i)`* on the flat torus is $`g'(x_i) dx_i`. -/
theorem mextDerivₗ_funCoord (hgg' : deriv g = g') :
    mextDerivₗ 𝓘(ℝ, ℝ^n) 0 (funCoord i g hg hp) = funDx i g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, funCoord, funDx, mpullback_mk_funSmul,
    mpullback_mk_funSmul]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_euclideanFunSmul, coe_euclideanFunSmul]
  exact extDeriv_smul_euclideanOne (hg.differentiable (by simp)) i x

/-- *The one-forms $`g(x_i) dx_i` on the flat torus are closed.* -/
@[simp]
theorem mextDerivₗ_funDx : mextDerivₗ 𝓘(ℝ, ℝ^n) 1 (funDx i g hg hp) = 0 := by
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, funDx, mpullback_mk_funSmul, map_zero]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_euclideanFunSmul,
    extDeriv_smul_euclideanDx (hg.differentiable (by simp)) i x]
  -- The zero rough form is the coercion of the zero smooth form.
  rfl

/-- *The codifferential of $`g(x_i) dx_i`* on the flat torus is $`-g'(x_i)`. On the flat circle
$`\mathbb{R} / \mathbb{Z}` this is $`d^*(g dx) = -g'`. -/
theorem codifferential_funDx {l : ℕ} (hl : 0 + 1 + l = n) (hgg' : deriv g = g') :
    SmoothForm.codifferential (orientation n) hl (funDx i g hg hp) = -funCoord i g' hg' hp' := by
  subst hgg'
  have : Fact (finrank ℝ (ℝ^n) = n) := ⟨finrank_euclideanSpace_fin⟩
  refine mpullback_mk_injective ?_
  rw [← isLocalRiemannianIsometry_mk.codifferential_mpullback isOrientationPreservingAt_mk,
    map_neg, funDx, funCoord, mpullback_mk_funSmul, mpullback_mk_funSmul, euclideanSpace_eq_model]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.codifferential_model_apply (V := ℝ^n) (n := n), coe_euclideanFunSmul,
    Submodule.coe_neg, Pi.neg_apply, coe_euclideanFunSmul,
    codifferential_smul_euclideanDx _ _ (hg.differentiable (by simp))]
  exact neg_smul _ _

/-- *$`g(x_i) dx_i` is coclosed exactly when {lean}`g` is constant*, that is when $`g' = 0`. -/
theorem codifferential_funDx_eq_zero_iff {l : ℕ} (hl : 0 + 1 + l = n) :
    SmoothForm.codifferential (orientation n) hl (funDx i g hg hp) = 0 ↔ ∀ t, deriv g t = 0 := by
  have hp' : ∀ t, deriv g (t + 1) = deriv g t := Function.Periodic.deriv hp
  rw [codifferential_funDx i hg hp (contDiff_infty_iff_deriv.1 hg).2 hp' hl rfl, neg_eq_zero,
    funCoord_eq_zero_iff]

/-- *The Hodge Laplacian of $`g(x_i)`* on the flat torus, $`\Delta = d\cdot d` on functions, is
$`-g''(x_i)`. -/
theorem hodgeLaplacian_funCoord {l : ℕ} (hl : 0 + (l + 1) = n) {g'' : ℝ → ℝ}
    (hg'' : ContDiff ℝ ∞ g'') (hp'' : ∀ t, g'' (t + 1) = g'' t) (hgg' : deriv g = g')
    (hg'g'' : deriv g' = g'') :
    SmoothForm.hodgeLaplacian (orientation n) hl (funCoord i g hg hp) =
      -funCoord i g'' hg'' hp'' := by
  subst hgg'
  have hp' : ∀ t, deriv g (t + 1) = deriv g t := Function.Periodic.deriv hp
  rw [SmoothForm.hodgeLaplacian_zero_add_one _ hl (by omega),
    mextDerivₗ_funCoord i hg hp (contDiff_infty_iff_deriv.1 hg).2 hp' rfl,
    codifferential_funDx i _ _ hg'' hp'' _ hg'g'']

/-- *The Hodge Laplacian of $`g(x_i) dx_i`* on the flat torus is $`-g''(x_i) dx_i`. -/
theorem hodgeLaplacian_funDx {l : ℕ} (hl : 1 + l = n) {g'' : ℝ → ℝ} (hg'' : ContDiff ℝ ∞ g'')
    (hp'' : ∀ t, g'' (t + 1) = g'' t) (hgg' : deriv g = g') (hg'g'' : deriv g' = g'') :
    SmoothForm.hodgeLaplacian (orientation n) hl (funDx i g hg hp) = -funDx i g'' hg'' hp'' := by
  subst hgg'
  have hg' := (contDiff_infty_iff_deriv.1 hg).2
  have hp' : ∀ t, deriv g (t + 1) = deriv g t := Function.Periodic.deriv hp
  have hd := codifferential_funDx i hg hp hg' hp' (by omega) rfl
  have hdd := mextDerivₗ_funCoord i hg' hp' hg'' hp'' hg'g''
  -- `Δ = d*d + dd*`, without the first term in the top degree, and `d(g(xᵢ) dxᵢ) = 0`.
  rcases l with _ | l
  · rw [SmoothForm.hodgeLaplacian_add_one_zero, hd, map_neg, hdd]
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one _ hl (by omega), mextDerivₗ_funDx, map_zero,
      zero_add, hd, map_neg, hdd]

end OneCoordinate

/-! ### Forms on the plane -/

/-- The plane $`\mathbb{R}^2` has dimension two. -/
private theorem fact_finrank_two : Fact (finrank ℝ (ℝ^2) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_two

/-- The standard orientation of $`\mathbb{R}^2`, in which the standard basis is positive. -/
private abbrev planeOrientation : Orientation ℝ (ℝ^2) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- $`d(g(x_0) dx_1) = g'(x_0) dx_0 \land dx_1` on $`\mathbb{R}^2`. -/
private theorem extDeriv_smul_euclideanDx_one (hg : Differentiable ℝ g) (x : ℝ^2) :
    extDeriv (fun y : ℝ^2 ↦ g (y 0) • euclideanDx 1) x =
      deriv g (x 0) • planeOrientation.volumeFormL := by
  have hd := (hasFDerivAt_comp_proj hg 0 x).smul_const (euclideanDx (1 : Fin 2))
  ext v
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hd.fderiv, smul_apply,
    Orientation.volumeFormL_apply, EuclideanSpace.volumeForm_basisFun_orientation_two,
    Fin.sum_univ_two]
  simp [Fin.removeNth, Fin.tail, euclideanDx_apply]
  ring

/-- $`d^*(g(x_0) dx_0 \land dx_1) = -g'(x_0) dx_1` on $`\mathbb{R}^2`: the codifferential is
$`-\sum_i \iota_{e_i} \partial_i`, and only $`\partial_0` is nonzero, with
$`\iota_{e_0}(dx_0 \land dx_1) = dx_1`. -/
private theorem codifferential_smul_volumeFormL (hg : Differentiable ℝ g) (x : ℝ^2) :
    planeOrientation.codifferential (by simp : 1 + 1 + 0 = finrank ℝ (ℝ^2))
      (fun y ↦ g (y 0) • planeOrientation.volumeFormL) x = -deriv g (x 0) • euclideanDx 1 := by
  have hd := (hasFDerivAt_comp_proj hg 0 x).smul_const planeOrientation.volumeFormL
  rw [planeOrientation.codifferential_eq_neg_sum_curryLeft (EuclideanSpace.basisFun (Fin 2) ℝ),
    hd.fderiv]
  ext v
  simp [Fin.sum_univ_two, EuclideanSpace.volumeForm_basisFun_orientation_two, euclideanDx_apply]

variable (g)

/-- The two-form $`g(x_0) dx_0 \land dx_1` on the flat torus $`\mathbb{R}^2 / \mathbb{Z}^2`, for a
smooth $`1`-periodic function {lean}`g`: the descent of the $`\mathbb{Z}^2`-invariant two-form
$`g(x_0) dx_0 \land dx_1` of $`\mathbb{R}^2`
({forward}`TauCeti.FlatTorus.mpullback_mk_funVolumeForm_apply`). -/
def funVolumeForm (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 2 :=
  funSmul 0 g hg hp planeOrientation.volumeFormL

/-- The one-form $`g(x_0) dx_1` on the flat torus $`\mathbb{R}^2 / \mathbb{Z}^2`, for a smooth
$`1`-periodic function {lean}`g`: the descent of the $`\mathbb{Z}^2`-invariant one-form
$`g(x_0) dx_1` of $`\mathbb{R}^2` ({forward}`TauCeti.FlatTorus.mpullback_mk_funDxOne_apply`). -/
def funDxOne (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t) :
    SmoothForm 𝓘(ℝ, ℝ^2) (FlatTorus 2) ℝ 1 :=
  funSmul 0 g hg hp (euclideanDx 1)

variable {g} (hg : ContDiff ℝ ∞ g) (hp : ∀ t, g (t + 1) = g t)

private theorem mpullback_mk_funVolumeForm :
    SmoothForm.mpullback mk contMDiff_mk (funVolumeForm g hg hp) =
      euclideanFunSmul 0 g hg planeOrientation.volumeFormL :=
  mpullback_mk_funSmul 0 hg hp _

private theorem mpullback_mk_funDxOne :
    SmoothForm.mpullback mk contMDiff_mk (funDxOne g hg hp) =
      euclideanFunSmul 0 g hg (euclideanDx 1) :=
  mpullback_mk_funSmul 0 hg hp _

/-- Read on $`\mathbb{R}^2` along $`\pi`, $`g(x_0) dx_0 \land dx_1` evaluates on $`(v, w)` as
$`g(x_0) (v_0 w_1 - w_0 v_1)`. -/
@[simp]
theorem mpullback_mk_funVolumeForm_apply (x : ℝ^2) (v : Fin 2 → ℝ^2) :
    mpullback 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) mk (funVolumeForm g hg hp).val x v =
      g (x 0) * (v 0 0 * v 1 1 - v 1 0 * v 0 1) := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, mpullback_mk_funVolumeForm, euclideanFunSmul_apply]
  exact congrArg (g (x 0) * ·) ((Orientation.volumeFormL_apply _ v).trans
    (EuclideanSpace.volumeForm_basisFun_orientation_two v))

/-- Read on $`\mathbb{R}^2` along $`\pi`, $`g(x_0) dx_1` evaluates on {lean}`v` as $`g(x_0) v_1`. -/
@[simp]
theorem mpullback_mk_funDxOne_apply (x : ℝ^2) (v : Fin 1 → ℝ^2) :
    mpullback 𝓘(ℝ, ℝ^2) 𝓘(ℝ, ℝ^2) mk (funDxOne g hg hp).val x v = g (x 0) * v 0 1 := by
  rw [← SmoothForm.coe_mpullback _ contMDiff_mk, mpullback_mk_funDxOne, euclideanFunSmul_apply,
    euclideanDx_apply]

/-! ### Linearity in the coefficient -/

/-- $`g(x_0) dx_0 \land dx_1` is linear in {lean}`g`: if {lean}`g = fun t ↦ c * h t`, it is
{lean}`c` times $`h(x_0) dx_0 \land dx_1`. -/
theorem funVolumeForm_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funVolumeForm g hg hp = c • funVolumeForm h hh hph := by
  rw [funVolumeForm, funSmul_eq_smul_add_smul 0 hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funVolumeForm]

/-- $`g(x_0) dx_0 \land dx_1` is additive in {lean}`g`. -/
theorem funVolumeForm_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hp₁ : ∀ t, g₁ (t + 1) = g₁ t) (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t)
    (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funVolumeForm g hg hp = funVolumeForm g₁ hg₁ hp₁ + funVolumeForm g₂ hg₂ hp₂ := by
  rw [funVolumeForm, funSmul_eq_smul_add_smul 0 hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funVolumeForm, funVolumeForm]

/-- $`g(x_0) dx_1` is linear in {lean}`g`: if {lean}`g = fun t ↦ c * h t`, it is {lean}`c` times
$`h(x_0) dx_1`. -/
theorem funDxOne_eq_smul {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hph : ∀ t, h (t + 1) = h t)
    (c : ℝ) (hgh : ∀ t, g t = c * h t) :
    funDxOne g hg hp = c • funDxOne h hh hph := by
  rw [funDxOne, funSmul_eq_smul_add_smul 0 hg hp hh hph hh hph _ c 0 (by simpa using hgh),
    zero_smul, add_zero, funDxOne]

/-- $`g(x_0) dx_1` is additive in {lean}`g`. -/
theorem funDxOne_eq_add {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁) (hp₁ : ∀ t, g₁ (t + 1) = g₁ t)
    (hg₂ : ContDiff ℝ ∞ g₂) (hp₂ : ∀ t, g₂ (t + 1) = g₂ t) (hg₁₂ : ∀ t, g t = g₁ t + g₂ t) :
    funDxOne g hg hp = funDxOne g₁ hg₁ hp₁ + funDxOne g₂ hg₂ hp₂ := by
  rw [funDxOne, funSmul_eq_smul_add_smul 0 hg hp hg₁ hp₁ hg₂ hp₂ _ 1 1 (by simpa using hg₁₂),
    one_smul, one_smul, funDxOne, funDxOne]

/-! ### Exterior derivative, codifferential and Hodge Laplacian -/

variable {g' : ℝ → ℝ} (hg' : ContDiff ℝ ∞ g') (hp' : ∀ t, g' (t + 1) = g' t)

/-- *The exterior derivative of $`g(x_0) dx_1`* on the flat torus is $`g'(x_0) dx_0 \land dx_1`. -/
theorem mextDerivₗ_funDxOne (hgg' : deriv g = g') :
    mextDerivₗ 𝓘(ℝ, ℝ^2) 1 (funDxOne g hg hp) = funVolumeForm g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← SmoothForm.mextDerivₗ_mpullback, mpullback_mk_funDxOne, mpullback_mk_funVolumeForm]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv, coe_euclideanFunSmul, coe_euclideanFunSmul]
  exact extDeriv_smul_euclideanDx_one (hg.differentiable (by simp)) x

/-- *The codifferential of $`g(x_0) dx_0 \land dx_1`* on the flat torus is $`-g'(x_0) dx_1`. -/
theorem codifferential_funVolumeForm (hgg' : deriv g = g') :
    SmoothForm.codifferential (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
      (funVolumeForm g hg hp) = -funDxOne g' hg' hp' := by
  subst hgg'
  refine mpullback_mk_injective ?_
  rw [← isLocalRiemannianIsometry_mk.codifferential_mpullback isOrientationPreservingAt_mk,
    map_neg, mpullback_mk_funVolumeForm, mpullback_mk_funDxOne, euclideanSpace_eq_model]
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [SmoothForm.codifferential_model_apply, coe_euclideanFunSmul, Submodule.coe_neg,
    Pi.neg_apply, coe_euclideanFunSmul,
    codifferential_smul_volumeFormL (hg.differentiable (by simp))]
  exact neg_smul _ _

include hg' hp' in
/-- *The Hodge Laplacian of $`g(x_0) dx_0 \land dx_1`* on the flat torus, $`\Delta = dd^*` in the
top degree, is $`-g''(x_0) dx_0 \land dx_1`. -/
theorem hodgeLaplacian_funVolumeForm {g'' : ℝ → ℝ} (hg'' : ContDiff ℝ ∞ g'')
    (hp'' : ∀ t, g'' (t + 1) = g'' t) (hgg' : deriv g = g') (hg'g'' : deriv g' = g'') :
    SmoothForm.hodgeLaplacian (orientation 2) (by norm_num : 1 + 1 + 0 = 2)
      (funVolumeForm g hg hp) = -funVolumeForm g'' hg'' hp'' := by
  rw [SmoothForm.hodgeLaplacian_add_one_zero, codifferential_funVolumeForm hg hp hg' hp' hgg',
    map_neg, mextDerivₗ_funDxOne hg' hp' hg'' hp'' hg'g'']

end FlatTorus

end TauCeti
