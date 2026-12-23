/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Transvection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transvections along an inner product

In a real inner product space $`E`, the transvection $`x \mapsto x + \langle \nu, x \rangle s` is
Mathlib's {name}`LinearMap.transvection` of the functional
{name}`innerₛₗ` $`\langle \nu, \cdot \rangle` and the vector $`s`, as a continuous linear map. When
$`\langle \nu, s \rangle = 0` it is a shear along the hyperplane $`\nu\bot`: it fixes $`\nu\bot`
pointwise, preserves $`\langle \nu, \cdot \rangle`, has determinant one and inverse
$`x \mapsto x - \langle \nu, x \rangle s`.

## Main declarations

* {forward}`TauCeti.transvectionL`: the transvection $`x \mapsto x + \langle \nu, x \rangle s` as a
  continuous linear map.
* {forward}`TauCeti.coe_transvectionL`: its underlying linear map is {name}`LinearMap.transvection`.
* {forward}`TauCeti.transvectionL_neg_left`: negating $`\nu` is negating $`s`.
* {forward}`TauCeti.transvectionL_apply_of_inner_eq_zero` and
  {forward}`TauCeti.inner_transvectionL`: it fixes $`\nu\bot` pointwise and, for
  $`\langle \mu, s \rangle = 0`, preserves $`\langle \mu, \cdot \rangle`.
* {forward}`TauCeti.transvectionL_transvectionL_neg`,
  {forward}`TauCeti.transvectionL_comp_transvectionL_neg`,
  {forward}`TauCeti.transvectionL_neg_comp_transvectionL`,
  {forward}`TauCeti.transvectionL_neg_transvectionL` and {forward}`TauCeti.transvectionEquivL`: for
  $`\langle \nu, s \rangle = 0` its inverse is the transvection along $`-s`, and it is a continuous
  linear equivalence.
* {forward}`TauCeti.transvectionL_injective`: for $`\langle \nu, s \rangle = 0` it is injective.
* {forward}`TauCeti.det_transvectionL`: its determinant is $`1 + \langle \nu, s \rangle`.
* {forward}`TauCeti.abs_det_fderiv_transvectionL`: for $`\langle \nu, s \rangle = 0` its derivative
  has determinant of absolute value one, as the change of variables formula uses it.
* {forward}`TauCeti.adjoint_transvectionL`: its adjoint is the transvection with $`\nu` and $`s`
  exchanged.
* {forward}`TauCeti.norm_transvectionL_comm`: exchanging $`\nu` and $`s` does not change the
  operator norm.
* {forward}`TauCeti.norm_transvectionL_le`: its operator norm is at most $`1 + \|\nu\| \|s\|`.
-/

public section

noncomputable section

open InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The *transvection* $`x \mapsto x + \langle \nu, x \rangle s` as a continuous linear map; its
underlying linear map is {lean}`LinearMap.transvection (innerₛₗ ℝ ν) s`
({forward}`TauCeti.coe_transvectionL`). -/
def transvectionL (ν s : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ ν).smulRight s

/-- The transvection {lean}`TauCeti.transvectionL ν s` sends {lean}`x` to
$`x + \langle \nu, x \rangle s`. -/
@[simp]
theorem transvectionL_apply (ν s x : E) : transvectionL ν s x = x + ⟪ν, x⟫_ℝ • s := by
  rw [transvectionL, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

/-- The transvection along an inner product is Mathlib's {name}`LinearMap.transvection`. -/
theorem coe_transvectionL (ν s : E) :
    (transvectionL ν s : E →ₗ[ℝ] E) = LinearMap.transvection (innerₛₗ ℝ ν) s :=
  LinearMap.ext fun x => by
    rw [ContinuousLinearMap.coe_coe, transvectionL_apply, LinearMap.transvection.apply,
      innerₛₗ_apply_apply]

/-- Negating the covector of a transvection is negating its direction: both are
$`x \mapsto x - \langle \nu, x \rangle s`. -/
theorem transvectionL_neg_left (ν s : E) : transvectionL (-ν) s = transvectionL ν (-s) :=
  ContinuousLinearMap.ext fun x => by
    rw [transvectionL_apply, transvectionL_apply, inner_neg_left, neg_smul, smul_neg]

/-- The transvection $`x \mapsto x + \langle \nu, x \rangle s` fixes every {lean}`x` with
$`\langle \nu, x \rangle = 0`. -/
theorem transvectionL_apply_of_inner_eq_zero (s : E) {ν x : E} (hx : ⟪ν, x⟫_ℝ = 0) :
    transvectionL ν s x = x := by
  rw [transvectionL_apply, hx, zero_smul, add_zero]

/-- For $`\langle \mu, s \rangle = 0`, the transvection $`x \mapsto x + \langle \nu, x \rangle s`
preserves $`\langle \mu, \cdot \rangle`; in particular, for $`\langle \nu, s \rangle = 0` it
preserves $`\langle \nu, \cdot \rangle`. -/
theorem inner_transvectionL {μ ν s : E} (h : ⟪μ, s⟫_ℝ = 0) (x : E) :
    ⟪μ, transvectionL ν s x⟫_ℝ = ⟪μ, x⟫_ℝ := by
  rw [transvectionL_apply, inner_add_right, inner_smul_right, h, mul_zero, add_zero]

/-- For $`\langle \nu, s \rangle = 0`, the transvection along $`-s` inverts the transvection along
{lean}`s`. -/
theorem transvectionL_transvectionL_neg {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) (x : E) :
    transvectionL ν s (transvectionL ν (-s) x) = x := by
  rw [← ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.coe_coe (transvectionL ν (-s)),
    coe_transvectionL, coe_transvectionL,
    LinearMap.transvection.comp_of_left_eq_apply
      (by rw [innerₛₗ_apply_apply, inner_neg_right, h, neg_zero]), add_neg_cancel,
    LinearMap.transvection.of_right_eq_zero, LinearMap.id_apply]

/-- For $`\langle \nu, s \rangle = 0`, the transvection along {lean}`s` composed after the one along
$`-s` is the identity. -/
theorem transvectionL_comp_transvectionL_neg {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) :
    transvectionL ν s ∘L transvectionL ν (-s) = ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext (transvectionL_transvectionL_neg h)

/-- For $`\langle \nu, s \rangle = 0`, the transvection along $`-s` composed after the one along
{lean}`s` is the identity. -/
theorem transvectionL_neg_comp_transvectionL {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) :
    transvectionL ν (-s) ∘L transvectionL ν s = ContinuousLinearMap.id ℝ E := by
  simpa using
    transvectionL_comp_transvectionL_neg (s := -s) (by rw [inner_neg_right, h, neg_zero])

/-- For $`\langle \nu, s \rangle = 0`, the transvection along $`-s` inverts the transvection along
{lean}`s`. -/
theorem transvectionL_neg_transvectionL {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) (x : E) :
    transvectionL ν (-s) (transvectionL ν s x) = x :=
  DFunLike.congr_fun (transvectionL_neg_comp_transvectionL h) x

/-- For $`\langle \nu, s \rangle = 0`, the transvection $`x \mapsto x + \langle \nu, x \rangle s` as
a continuous linear equivalence, with inverse the transvection along $`-s`. -/
def transvectionEquivL {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap (transvectionL ν s) (transvectionL ν (-s))
    (transvectionL_comp_transvectionL_neg h) (transvectionL_neg_comp_transvectionL h)

/-- The equivalence {name}`TauCeti.transvectionEquivL` applies the transvection along {lean}`s`. -/
@[simp]
theorem transvectionEquivL_apply {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) (x : E) :
    transvectionEquivL h x = transvectionL ν s x := by
  rw [transvectionEquivL, ContinuousLinearEquiv.coe_ofContinuousLinearMap]

/-- The inverse of {name}`TauCeti.transvectionEquivL` is the transvection along $`-s`. -/
@[simp]
theorem transvectionEquivL_symm_apply {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) (x : E) :
    (transvectionEquivL h).symm x = transvectionL ν (-s) x := by
  rw [transvectionEquivL, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]

/-- For $`\langle \nu, s \rangle = 0`, the transvection $`x \mapsto x + \langle \nu, x \rangle s` is
injective. -/
theorem transvectionL_injective {ν s : E} (h : ⟪ν, s⟫_ℝ = 0) :
    Function.Injective (transvectionL ν s) := fun x y hxy => by
  rw [← transvectionEquivL_apply h x, ← transvectionEquivL_apply h y] at hxy
  exact (transvectionEquivL h).injective hxy

/-- The transvection $`x \mapsto x + \langle \nu, x \rangle s` has determinant
$`1 + \langle \nu, s \rangle`. -/
@[simp]
theorem det_transvectionL [FiniteDimensional ℝ E] (ν s : E) :
    (transvectionL ν s).det = 1 + ⟪ν, s⟫_ℝ := by
  rw [ContinuousLinearMap.det, coe_transvectionL, LinearMap.transvection.det,
    innerₛₗ_apply_apply]

/-- For $`\langle \nu, s \rangle = 0`, the derivative of the transvection
$`x \mapsto x + \langle \nu, x \rangle s`, which is the transvection itself, has determinant of
absolute value one. -/
theorem abs_det_fderiv_transvectionL [FiniteDimensional ℝ E] {ν s : E} (h : ⟪ν, s⟫_ℝ = 0)
    (x : E) : |(fderiv ℝ (transvectionL ν s) x).det| = 1 := by
  rw [ContinuousLinearMap.fderiv, det_transvectionL, h, add_zero, abs_one]

/-- The adjoint of the transvection $`x \mapsto x + \langle \nu, x \rangle s` is
$`x \mapsto x + \langle s, x \rangle \nu`. -/
theorem adjoint_transvectionL [CompleteSpace E] (ν s : E) :
    ContinuousLinearMap.adjoint (transvectionL ν s) = transvectionL s ν := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  simp only [transvectionL_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm s x]
  ring

/-- The transvections $`x \mapsto x + \langle s, x \rangle \nu` and
$`x \mapsto x + \langle \nu, x \rangle s` are adjoint to each other, so they have the same operator
norm. -/
theorem norm_transvectionL_comm [CompleteSpace E] (ν s : E) :
    ‖transvectionL s ν‖ = ‖transvectionL ν s‖ := by
  rw [← adjoint_transvectionL, LinearIsometryEquiv.norm_map]

/-- The transvection $`x \mapsto x + \langle \nu, x \rangle s` has operator norm at most
$`1 + \|\nu\| \|s\|`. -/
theorem norm_transvectionL_le (ν s : E) : ‖transvectionL ν s‖ ≤ 1 + ‖ν‖ * ‖s‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [transvectionL_apply]
  calc ‖x + ⟪ν, x⟫_ℝ • s‖ ≤ ‖x‖ + ‖ν‖ * ‖x‖ * ‖s‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ν x) (norm_nonneg _)
    _ = (1 + ‖ν‖ * ‖s‖) * ‖x‖ := by ring

end TauCeti
