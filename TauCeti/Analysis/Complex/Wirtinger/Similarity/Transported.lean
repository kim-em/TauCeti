/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Conformal
import scripts.DocRoles

set_option doc.verso true

/-!
# A non-constant complex structure for the similarity principle

For a family $`\Phi`, a map from $`\mathbb{C}` to the continuous real-linear equivalences
$`V \to V`, of real-linear automorphisms of a complex normed space, $`J = \Phi i \Phi^{-1}` is a
complex structure with $`J \Phi = \Phi i`, and with
$`C = -(\partial_s \Phi + J \partial_t \Phi) \Phi^{-1}` every $`\xi = \Phi \sigma` with $`\sigma`
holomorphic solves $`\partial_s \xi + J \partial_t \xi + C \xi = 0`. So the similarity principle for
$`\partial_s \xi + J \partial_t \xi + C \xi = 0` must allow a non-constant $`J`. For families $`C^1`
on an open set with continuous inverse there, $`C` is continuous on that set, hence locally $`L^p`.
The opposite normalization is excluded: if $`J' \Phi = -\Phi i` at $`z_0`, then
$`\xi w = \Phi w ((w - z_0) v)`, $`v \ne 0`, fails
$`\partial_s \xi + J' \partial_t \xi + C' \xi = 0` at $`z_0` for every $`C'`.

## Main declarations

* {forward}`TauCeti.transportedComplexStructure`: the complex structure $`J = \Phi i \Phi^{-1}`.
* {forward}`TauCeti.transportedCoeff`: the coefficient
  $`C = -(\partial_s \Phi + J \partial_t \Phi) \Phi^{-1}`, for a field of derivatives of $`\Phi`.
* {forward}`TauCeti.add_transportedComplexStructure_add_transportedCoeff_eq_zero`: the pointwise
  identity behind the transport, shared with the Sobolev version.
* {forward}`TauCeti.fderiv_apply_add_transportedComplexStructure_add_eq_zero`: $`\Phi \sigma` solves
  the equation for $`J = \Phi i \Phi^{-1}`.
* {forward}`TauCeti.fderiv_apply_smul_add_ne_zero`: the normalization $`J' \Phi = -\Phi i` fails.
* {forward}`TauCeti.memLpLoc_transportedCoeff`: the coefficient is locally $`L^p` for a $`C^1`
  family.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 2.3 (Theorem 2.3.5, the Carleman similarity principle).
-/

public noncomputable section

open Complex ContinuousLinearMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The complex structure $`J = \Phi i \Phi^{-1}` transported from multiplication by $`i` along
real-linear automorphisms {lean}`Φ z`. -/
def transportedComplexStructure (Φ : ℂ → V ≃L[ℝ] V) (z : ℂ) : V →L[ℝ] V :=
  (Φ z).conjContinuousAlgEquiv (I • ContinuousLinearMap.id ℝ V)

/-- The coefficient $`C = -(\partial_s \Phi + J \partial_t \Phi) \Phi^{-1}` that absorbs the
derivative of {lean}`Φ`, for a field {lean}`DΦ` of derivatives of {lean}`Φ`, with
$`\partial_s \Phi = D\Phi \cdot 1` and $`\partial_t \Phi = D\Phi \cdot I`. For $`C^1` families
{lean}`DΦ` is {name}`fderiv`; for Sobolev families it is a weak derivative. -/
def transportedCoeff (Φ : ℂ → V ≃L[ℝ] V) (DΦ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (z : ℂ) : V →L[ℝ] V :=
  -((DΦ z 1 + transportedComplexStructure Φ z ∘L DΦ z I) ∘L ((Φ z).symm : V →L[ℝ] V))

variable {Φ : ℂ → V ≃L[ℝ] V} {DΦ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

/-- $`J v = \Phi(i \Phi^{-1} v)`. -/
theorem transportedComplexStructure_apply (z : ℂ) (v : V) :
    transportedComplexStructure Φ z v = Φ z (I • (Φ z).symm v) := (rfl)

/-- $`C v = -(\partial_s \Phi(\Phi^{-1} v) + J \partial_t \Phi(\Phi^{-1} v))`. -/
theorem transportedCoeff_apply (z : ℂ) (v : V) :
    transportedCoeff Φ DΦ z v =
      -(DΦ z 1 ((Φ z).symm v) + transportedComplexStructure Φ z (DΦ z I ((Φ z).symm v))) :=
  (rfl)

/-- $`J \Phi = \Phi i`. -/
@[simp]
theorem transportedComplexStructure_apply_apply (z : ℂ) (v : V) :
    transportedComplexStructure Φ z (Φ z v) = Φ z (I • v) := by
  rw [transportedComplexStructure_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- $`J^2 = -1`. -/
theorem transportedComplexStructure_comp_self (z : ℂ) :
    transportedComplexStructure Φ z ∘L transportedComplexStructure Φ z =
      -ContinuousLinearMap.id ℝ V := by
  rw [transportedComplexStructure, ← ContinuousLinearMap.mul_def, ← map_mul,
    ContinuousLinearMap.mul_def]
  ext v
  simp [smul_smul]

/-- For {lean}`Φ` and $`\Phi^{-1}` continuous on {lean}`U`, the structure $`J = \Phi i \Phi^{-1}` is
continuous on {lean}`U`. -/
theorem continuousOn_transportedComplexStructure {U : Set ℂ}
    (hΦ : ContinuousOn (fun w ↦ (Φ w : V →L[ℝ] V)) U)
    (hΨ : ContinuousOn (fun w ↦ ((Φ w).symm : V →L[ℝ] V)) U) :
    ContinuousOn (transportedComplexStructure Φ) U :=
  hΦ.clm_comp (continuousOn_const.clm_comp hΨ)

/-- *The pointwise identity behind the transport.* For a value $`\sigma z = v`, a complex-linear
derivative {lean}`σ'` of $`\sigma` (so {lean}`σ' I = I • σ' 1`) and the Leibniz derivative
$`D(\Phi \sigma) = D\Phi \cdot \sigma + \Phi \sigma'`, the expression
$`\partial_s(\Phi \sigma) + J \partial_t(\Phi \sigma) + C (\Phi \sigma)` vanishes, because
$`J \Phi = \Phi i`. -/
theorem add_transportedComplexStructure_add_transportedCoeff_eq_zero (z : ℂ) (v : V)
    {σ' : ℂ →L[ℝ] V} (hσ' : σ' I = I • σ' 1) :
    DΦ z 1 v + Φ z (σ' 1) + transportedComplexStructure Φ z (DΦ z I v + Φ z (σ' I)) +
      transportedCoeff Φ DΦ z (Φ z v) = 0 := by
  simp only [hσ', transportedComplexStructure_apply, transportedCoeff_apply, map_add,
    ContinuousLinearEquiv.symm_apply_apply, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  abel

/-- For $`J = \Phi i \Phi^{-1}` and $`C = -(\partial_s \Phi + J \partial_t \Phi) \Phi^{-1}`, every
$`\xi = \Phi \sigma` with {lean}`σ` holomorphic solves
$`\partial_s \xi + J \partial_t \xi + C \xi = 0`. -/
theorem fderiv_apply_add_transportedComplexStructure_add_eq_zero {σ : ℂ → V} {z : ℂ}
    (hΦ : DifferentiableAt ℝ (fun w ↦ (Φ w : V →L[ℝ] V)) z) (hσ : DifferentiableAt ℂ σ z) :
    fderiv ℝ (fun w ↦ Φ w (σ w)) z 1 +
        transportedComplexStructure Φ z (fderiv ℝ (fun w ↦ Φ w (σ w)) z I) +
      transportedCoeff Φ (fderiv ℝ fun w ↦ (Φ w : V →L[ℝ] V)) z (Φ z (σ z)) = 0 := by
  have hD := hΦ.hasFDerivAt.clm_apply (hσ.restrictScalars ℝ).hasFDerivAt
  simp only [ContinuousLinearEquiv.coe_coe] at hD
  rw [hD.fderiv]
  simpa only [add_apply, comp_apply, ContinuousLinearEquiv.coe_coe, flip_apply, add_comm] using
    add_transportedComplexStructure_add_transportedCoeff_eq_zero
      (DΦ := fderiv ℝ fun w ↦ (Φ w : V →L[ℝ] V)) z (σ z)
      (differentiableAt_complex_iff_differentiableAt_real.1 hσ).2

/-- The normalization $`\Phi^{-1} J' \Phi = -i` is wrong: if $`J' \Phi = -\Phi i` at {lean}`z₀` and
$`v \ne 0`, then $`\xi w = \Phi w ((w - z_0) v)` fails
$`\partial_s \xi + J' \partial_t \xi + C' \xi = 0` at its zero {lean}`z₀`, whatever {lean}`C'`. -/
theorem fderiv_apply_smul_add_ne_zero {z₀ : ℂ}
    (hΦ : DifferentiableAt ℝ (fun w ↦ (Φ w : V →L[ℝ] V)) z₀) {J' C' : V →L[ℝ] V}
    (hJ' : ∀ v, J' (Φ z₀ v) = -Φ z₀ (I • v)) {v : V} (hv : v ≠ 0) :
    fderiv ℝ (fun w ↦ Φ w ((w - z₀) • v)) z₀ 1 +
        J' (fderiv ℝ (fun w ↦ Φ w ((w - z₀) • v)) z₀ I) +
      C' (Φ z₀ ((z₀ - z₀) • v)) ≠ 0 := by
  have hσ : HasFDerivAt (fun w : ℂ ↦ (w - z₀) • v) ((ContinuousLinearMap.id ℝ ℂ).smulRight v) z₀ :=
    ((hasFDerivAt_id z₀).sub_const z₀).smul_const v
  have hD := hΦ.hasFDerivAt.clm_apply hσ
  simp only [ContinuousLinearEquiv.coe_coe] at hD
  rw [hD.fderiv]
  simp only [sub_self, zero_smul, map_zero, add_zero, comp_apply, smulRight_apply, id_apply,
    one_smul, ContinuousLinearEquiv.coe_coe, hJ', smul_smul, I_mul_I, neg_smul, map_neg, neg_neg,
    ne_eq]
  rw [← two_smul ℝ]
  exact smul_ne_zero two_ne_zero ((Φ z₀).map_ne_zero_iff.mpr hv)

/-- For a family {lean}`Φ` and its inverse continuous on {lean}`U` and a derivative field {lean}`DΦ`
continuous on {lean}`U`, the coefficient $`C` is continuous on {lean}`U`. -/
theorem continuousOn_transportedCoeff {U : Set ℂ}
    (hΦ : ContinuousOn (fun w ↦ (Φ w : V →L[ℝ] V)) U)
    (hΨ : ContinuousOn (fun w ↦ ((Φ w).symm : V →L[ℝ] V)) U) (hD : ContinuousOn DΦ U) :
    ContinuousOn (transportedCoeff Φ DΦ) U :=
  (((hD.clm_apply continuousOn_const).add ((continuousOn_transportedComplexStructure hΦ hΨ).clm_comp
    (hD.clm_apply continuousOn_const))).clm_comp hΨ).neg

/-- For a family $`C^1` on an open set {lean}`U` with inverse continuous on {lean}`U`, the
coefficient $`C` for the derivative {name}`fderiv` is locally $`L^p` on {lean}`U`. -/
theorem memLpLoc_transportedCoeff {U : Set ℂ} (hU : IsOpen U)
    (hΦ : ContDiffOn ℝ 1 (fun w ↦ (Φ w : V →L[ℝ] V)) U)
    (hΨ : ContinuousOn (fun w ↦ ((Φ w).symm : V →L[ℝ] V)) U) (p : ENNReal) :
    MemLpLoc p U (transportedCoeff Φ (fderiv ℝ fun w ↦ (Φ w : V →L[ℝ] V))) :=
  (continuousOn_transportedCoeff hΦ.continuousOn hΨ
    (hΦ.continuousOn_fderiv_of_isOpen hU le_rfl)).memLpLoc

end TauCeti
