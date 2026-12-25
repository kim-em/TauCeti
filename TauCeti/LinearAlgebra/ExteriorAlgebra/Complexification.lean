/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.HermitianMetric
public import TauCeti.LinearAlgebra.ExteriorPower.Complexification
import scripts.DocRoles

set_option doc.verso true

/-!
# Complexification of exterior sesquilinear Gram forms

Complex-valued exterior forms on a real module $`V` naturally live in two isomorphic models: the
tensor-product complexification $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge_{\mathbb{R}} V`, which
carries the sesquilinearly complexified real exterior Gram form
{name}`LinearMap.BilinForm.sesqComplexification` of {name}`LinearMap.sesqExteriorAlgebra` of $`B`,
and the complex exterior algebra $`\bigwedge_{\mathbb{C}} (\mathbb{C} \otimes_{\mathbb{R}} V)`, on
which complex Clifford/Chevalley maps and complexified wedge bases act via
{name}`LinearMap.sesqExteriorAlgebra` of {name}`LinearMap.BilinForm.sesqComplexification` of $`B`.
For any real bilinear form $`B` of type {name}`LinearMap.BilinForm` ℝ V, this file transports these
sesquilinear Gram forms between the two models across {name}`ExteriorAlgebra.baseChangeEquiv` ℝ V ℂ
(building on the exterior-power comparison in
{module}`TauCeti.LinearAlgebra.ExteriorPower.Complexification`), and relates
{name}`LinearMap.BilinForm.sesqComplexification` of {name}`LinearMap.sesqExteriorAlgebra` of $`B` to
homogeneous degrees. When $`B` is symmetric, the transported forms are Hermitian, feeding
complexified Euclidean exterior metrics and the basis-free spinor-endomorphism and spinor-tensor
metric comparisons.

Let $`B` of type {name}`LinearMap.BilinForm` ℝ V be a real bilinear form on $`V`, with sesquilinear
complexification {name}`LinearMap.BilinForm.sesqComplexification` of $`B` on
$`\mathbb{C} \otimes_{\mathbb{R}} V`:

* on the exterior algebra, {name}`ExteriorAlgebra.baseChangeEquiv` ℝ V ℂ intertwines
  {name}`LinearMap.sesqExteriorAlgebra` of {name}`LinearMap.BilinForm.sesqComplexification` of $`B`
  on $`\bigwedge_{\mathbb{C}} (\mathbb{C} \otimes_{\mathbb{R}} V)` with
  {name}`LinearMap.BilinForm.sesqComplexification` of {name}`LinearMap.sesqExteriorAlgebra` of $`B`
  on $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge_{\mathbb{R}} V`;
* on $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge_{\mathbb{R}} V`, the complexified Gram form
  restricts in homogeneous degree $`n`, along the {name}`LinearMap.baseChange` to ℂ of the
  inclusion {name}`Submodule.subtype` of $`\bigwedge^n_{\mathbb{R}} V`, to
  {name}`LinearMap.BilinForm.sesqComplexification` of {name}`LinearMap.sesqExteriorPower` B n, and
  makes distinct complexified exterior powers
  $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^p_{\mathbb{R}} V` and
  $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge^q_{\mathbb{R}} V` orthogonal.

No finiteness, flatness, or basis assumption is needed for the comparison theorems.

## Main results

* {forward}`LinearMap.BilinForm.sesqExteriorAlgebra_sesqComplexification_baseChangeEquiv` and
  {forward}`LinearMap.BilinForm.sesqComplexification_sesqExteriorAlgebra_baseChangeEquiv_symm`:
  compatibility of {name}`LinearMap.sesqExteriorAlgebra` with
  {name}`LinearMap.BilinForm.sesqComplexification` across {name}`ExteriorAlgebra.baseChangeEquiv` ℝ
  V ℂ.
* {forward}`LinearMap.BilinForm.sesqComplexification_sesqExteriorAlgebra_subtype_baseChange`,
  {forward}`LinearMap.BilinForm.sesqComplexification_sesqExteriorAlgebra_eq_zero_of_mem_baseChange_of_ne`,
  and
  {forward}`LinearMap.BilinForm.sesqComplexification_sesqExteriorAlgebra_subtype_baseChange_eq_zero_of_ne`:
  degree-$`n` restriction and degree orthogonality on
  $`\mathbb{C} \otimes_{\mathbb{R}} \bigwedge_{\mathbb{R}} V`.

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

/-- *Complexified exterior Gram form in homogeneous degree {lean}`n`*: on
{lean}`ℂ ⊗[ℝ] ExteriorAlgebra ℝ V`, restricting {lean}`sesqComplexification B.sesqExteriorAlgebra`
along {lean}`(⋀[ℝ]^n V).subtype.baseChange ℂ` gives
{lean}`sesqComplexification (B.sesqExteriorPower n)`. -/
@[simp]
theorem sesqComplexification_sesqExteriorAlgebra_subtype_baseChange (B : BilinForm ℝ V) (n : ℕ)
    (x y : ℂ ⊗[ℝ] ⋀[ℝ]^n V) :
    sesqComplexification B.sesqExteriorAlgebra
        ((⋀[ℝ]^n V).subtype.baseChange ℂ x) ((⋀[ℝ]^n V).subtype.baseChange ℂ y) =
      sesqComplexification (B.sesqExteriorPower n) x y :=
  sesqComplexification_baseChange_baseChange
    (B := B.sesqExteriorPower n) (B' := B.sesqExteriorAlgebra)
    (B.sesqExteriorAlgebra_coe_coe) x y

/-- *Distinct complexified exterior powers are orthogonal* (on {name}`LinearMap.baseChange` of
{name}`Submodule.subtype` images): for $`p \ne q`, {lean}`(⋀[ℝ]^p V).subtype.baseChange ℂ x` and
{lean}`(⋀[ℝ]^q V).subtype.baseChange ℂ y` are orthogonal with respect to
{lean}`sesqComplexification B.sesqExteriorAlgebra`. -/
theorem sesqComplexification_sesqExteriorAlgebra_subtype_baseChange_eq_zero_of_ne
    (B : BilinForm ℝ V) {p q : ℕ} (hpq : p ≠ q)
    (x : ℂ ⊗[ℝ] ⋀[ℝ]^p V) (y : ℂ ⊗[ℝ] ⋀[ℝ]^q V) :
    sesqComplexification B.sesqExteriorAlgebra
        ((⋀[ℝ]^p V).subtype.baseChange ℂ x) ((⋀[ℝ]^q V).subtype.baseChange ℂ y) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | tmul d v =>
      simp [B.sesqExteriorAlgebra_eq_zero_of_mem_exteriorPower_of_ne hpq u.property v.property]
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂, add_zero]
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, LinearMap.add_apply, hx₁, hx₂, add_zero]

/-- *Distinct complexified exterior powers are orthogonal*: for $`p \ne q`, the subspaces
{lean}`(⋀[ℝ]^p V).baseChange ℂ` and {lean}`(⋀[ℝ]^q V).baseChange ℂ` of
{lean}`ℂ ⊗[ℝ] ExteriorAlgebra ℝ V` are orthogonal with respect to
{lean}`sesqComplexification B.sesqExteriorAlgebra`. -/
theorem sesqComplexification_sesqExteriorAlgebra_eq_zero_of_mem_baseChange_of_ne
    (B : BilinForm ℝ V) {p q : ℕ} (hpq : p ≠ q) {x y : ℂ ⊗[ℝ] ExteriorAlgebra ℝ V}
    (hx : x ∈ (⋀[ℝ]^p V).baseChange ℂ) (hy : y ∈ (⋀[ℝ]^q V).baseChange ℂ) :
    sesqComplexification B.sesqExteriorAlgebra x y = 0 := by
  have hrange (k : ℕ) :
      LinearMap.range ((⋀[ℝ]^k V).subtype.baseChange ℂ) = (⋀[ℝ]^k V).baseChange ℂ := by
    rw [LinearMap.range_baseChange, Submodule.range_subtype]
  obtain ⟨u, rfl⟩ := (hrange p).symm ▸ hx
  obtain ⟨v, rfl⟩ := (hrange q).symm ▸ hy
  exact B.sesqComplexification_sesqExteriorAlgebra_subtype_baseChange_eq_zero_of_ne hpq u v

/-- *Complexification commutes with exterior Gram forms on the exterior algebra*: under
{lean}`ExteriorAlgebra.baseChangeEquiv ℝ V ℂ`, {lean}`B.sesqComplexification.sesqExteriorAlgebra` on
{lean}`ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)` agrees with {lean}`sesqComplexification B.sesqExteriorAlgebra`
on {lean}`ℂ ⊗[ℝ] ExteriorAlgebra ℝ V`. -/
@[simp]
theorem sesqExteriorAlgebra_sesqComplexification_baseChangeEquiv (B : BilinForm ℝ V)
    (x y : ℂ ⊗[ℝ] ExteriorAlgebra ℝ V) :
    B.sesqComplexification.sesqExteriorAlgebra
        (ExteriorAlgebra.baseChangeEquiv ℝ V ℂ x) (ExteriorAlgebra.baseChangeEquiv ℝ V ℂ y) =
      sesqComplexification B.sesqExteriorAlgebra x y := by
  let e := (ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm.toLinearMap
  have h : ((sesqComplexification B.sesqExteriorAlgebra).comp e).compl₂ e =
      B.sesqComplexification.sesqExteriorAlgebra := by
    rw [LinearMap.eq_sesqExteriorAlgebra_iff]
    refine ⟨fun n u v ↦ ?_, fun hpq u v ↦ ?_⟩
    · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, e,
        ← TauCeti.exteriorPower.subtype_baseChange_baseChangeEquiv_symm,
        sesqComplexification_sesqExteriorAlgebra_subtype_baseChange,
        sesqComplexification_sesqExteriorPower_baseChangeEquiv_symm]
    · simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, e,
        ← TauCeti.exteriorPower.subtype_baseChange_baseChangeEquiv_symm]
      exact B.sesqComplexification_sesqExteriorAlgebra_subtype_baseChange_eq_zero_of_ne hpq _ _
  simpa [e] using
    (LinearMap.congr_fun₂ h (ExteriorAlgebra.baseChangeEquiv ℝ V ℂ x)
      (ExteriorAlgebra.baseChangeEquiv ℝ V ℂ y)).symm

/-- Inverse form of {name}`sesqExteriorAlgebra_sesqComplexification_baseChangeEquiv`. -/
@[simp]
theorem sesqComplexification_sesqExteriorAlgebra_baseChangeEquiv_symm (B : BilinForm ℝ V)
    (x y : ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) :
    sesqComplexification B.sesqExteriorAlgebra
        ((ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm x)
        ((ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm y) =
      B.sesqComplexification.sesqExteriorAlgebra x y := by
  rw [← sesqExteriorAlgebra_sesqComplexification_baseChangeEquiv,
    AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

end LinearMap.BilinForm
