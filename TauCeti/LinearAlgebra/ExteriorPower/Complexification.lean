/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Complexification
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.LinearAlgebra.ExteriorPower.SesquilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Complexification of exterior-power sesquilinear Gram forms

For any real bilinear form $`B` on $`V` (a {name}`LinearMap.BilinForm` over $`\mathbb{R}`), the
$`n`-th exterior power of the complexification $`\mathbb{C} \otimes_{\mathbb{R}} V` carries two
canonical sesquilinear Gram forms:

* {name}`LinearMap.sesqExteriorPower` (degree $`n`) of
  {name}`LinearMap.BilinForm.sesqComplexification` of $`B` on
  $`\bigwedge_{\mathbb{C}}^n (\mathbb{C} \otimes_{\mathbb{R}} V)`, induced by the sesquilinear
  complexification {name}`LinearMap.BilinForm.sesqComplexification` of $`B`;
* {name}`LinearMap.BilinForm.sesqComplexification` of {name}`LinearMap.sesqExteriorPower` (degree
  $`n`) of $`B` on $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge_{\mathbb{R}}^n V`, the sesquilinear
  complexification of the real $`n`-th exterior Gram form.

This file transports these sesquilinear Gram forms between the two models across
{name}`exteriorPower.baseChangeEquiv` (over $`\mathbb{R}`, for $`V` and $`\mathbb{C}`, in degree
$`n`), without any finiteness, flatness, or basis assumption.
When $`B` is symmetric, both transported forms are Hermitian.

## Main results

* {forward}`LinearMap.BilinForm.sesqExteriorPower_sesqComplexification_baseChangeEquiv` and
  {forward}`LinearMap.BilinForm.sesqComplexification_sesqExteriorPower_baseChangeEquiv_symm`:
  compatibility of {name}`LinearMap.sesqExteriorPower` with
  {name}`LinearMap.BilinForm.sesqComplexification` across
  {name}`exteriorPower.baseChangeEquiv` (over $`\mathbb{R}`, for $`V` and $`\mathbb{C}`, in degree
  $`n`).

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §5.
* L. I. Nicolaescu, _Lectures on the Geometry of Manifolds_, 3rd ed., World Scientific (2020),
  §2.2.4.
-/

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open Matrix

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- *Complexification commutes with exterior Gram forms on exterior powers* (forward comparison
form): pulling {lean}`B.sesqComplexification.sesqExteriorPower n` back along
{lean}`exteriorPower.baseChangeEquiv ℝ V ℂ n` gives the sesquilinear complexification of
{lean}`B.sesqExteriorPower n`. -/
@[simp]
theorem sesqExteriorPower_sesqComplexification_baseChangeEquiv (B : BilinForm ℝ V) (n : ℕ)
    (x y : ℂ ⊗[ℝ] ⋀[ℝ]^n V) :
    B.sesqComplexification.sesqExteriorPower n
        (exteriorPower.baseChangeEquiv ℝ V ℂ n x)
        (exteriorPower.baseChangeEquiv ℝ V ℂ n y) =
      sesqComplexification (B.sesqExteriorPower n) x y := by
  let e := (exteriorPower.baseChangeEquiv ℝ V ℂ n).toLinearMap
  let K := TauCeti.tmulConj (⋀[ℝ]^n V)
  have h : (((B.sesqComplexification.sesqExteriorPower n).comp e).compl₂ e ∘ₛₗ K :
        ℂ ⊗[ℝ] ⋀[ℝ]^n V →ₗ[ℂ] ℂ ⊗[ℝ] ⋀[ℝ]^n V →ₗ[ℂ] ℂ) =
      (sesqComplexification (B.sesqExteriorPower n) ∘ₛₗ K) := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext_ring
    refine LinearMap.ext_on_range (exteriorPower.ιMulti_span ℝ n V) fun u ↦ ?_
    apply TensorProduct.AlgebraTensorModule.curry_injective
    apply LinearMap.ext_ring
    refine LinearMap.ext_on_range (exteriorPower.ιMulti_span ℝ n V) fun v ↦ ?_
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, K, e,
      TauCeti.tmulConj_tmul, map_one, LinearEquiv.coe_toLinearMap,
      exteriorPower.baseChangeEquiv_tmul_ιMulti, one_smul,
      LinearMap.sesqExteriorPower_ιMulti_ιMulti, sesqComplexification_tmul_tmul, one_mul]
    have hmat : (Matrix.of fun i j ↦ ((B (u i) (v j) : ℝ) : ℂ)) =
        (algebraMap ℝ ℂ).mapMatrix (Matrix.of fun i j ↦ B (u i) (v j)) := by
      ext i j
      simp [Complex.coe_algebraMap]
    rw [hmat, ← RingHom.map_det, Complex.coe_algebraMap]
  simpa [K, e, TauCeti.tmulConj_tmulConj] using LinearMap.congr_fun₂ h (K x) y

/-- *Complexification commutes with exterior Gram forms on exterior powers* (inverse cancellation
form): evaluating {lean}`sesqComplexification (B.sesqExteriorPower n)` on
{lean}`(exteriorPower.baseChangeEquiv ℝ V ℂ n).symm` recovers
{lean}`B.sesqComplexification.sesqExteriorPower n`. -/
@[simp]
theorem sesqComplexification_sesqExteriorPower_baseChangeEquiv_symm (B : BilinForm ℝ V) (n : ℕ)
    (x y : ⋀[ℂ]^n (ℂ ⊗[ℝ] V)) :
    sesqComplexification (B.sesqExteriorPower n)
        ((exteriorPower.baseChangeEquiv ℝ V ℂ n).symm x)
        ((exteriorPower.baseChangeEquiv ℝ V ℂ n).symm y) =
      B.sesqComplexification.sesqExteriorPower n x y := by
  rw [← sesqExteriorPower_sesqComplexification_baseChangeEquiv,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end LinearMap.BilinForm
