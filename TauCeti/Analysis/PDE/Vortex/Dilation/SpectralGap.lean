/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.GaugeAdjoint
public import TauCeti.Analysis.PDE.Vortex.SpectralGap
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral gap of the coupled adjoint at a dilated vortex

A field $`x = (b_1, b_2, p, q)` represents the connection $`a = i (b_1 \, ds + b_2 \, dt)` and the
section $`\alpha = 2 (p + i q)`. On the normal plane of a pseudoholomorphic curve the plane vortex
equation arises at coupling $`c = 2 r`, $`*iF_a = c (1 - |\alpha|^2) / 8`
({forward_lean}`TauCeti.Vortex.coupledEquation c`), and the dilation $`z \mapsto t z` with
$`t^2 = c` carries a plane vortex $`x` in the coordinate $`w = t z` to the solution
{forward_lean (ns := TauCeti.Vortex)}`dilateField t x` at coupling $`t^2`
({name}`TauCeti.Vortex.coupledEquation_dilateField`). Its gauge-fixed operator is
$`L_{t^2} = \operatorname{coupledGaugeFixedOperator}(t^2, \operatorname{dilateField}(t, x))`, with
formal adjoint $`L_{t^2}^\dagger` ({name}`TauCeti.Vortex.coupledGaugeFixedAdjoint`) for the
coefficient metric $`|\delta b|^2 + t^2 |\delta\alpha|^2 / 4`
({name}`TauCeti.Vortex.coupledMetric`).

At coupling one, $`L_x L_x^*` has a spectral gap at a vortex:
$`\kappa \int |\eta|^2 \le \int |L_x^* \eta|^2` for compactly supported $`C^2` fields $`\eta`, with
$`\kappa > 0` depending on the vortex
({name}`TauCeti.Vortex.exists_pos_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`), or
only on its degree $`m`
({name}`TauCeti.Vortex.exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint`).
This file shows that at the dilated vortex the gap is multiplied by the coupling:

$`\kappa t^2 \int \langle \eta, \eta \rangle_{t^2} \le \int \langle L_{t^2}^\dagger \eta, L_{t^2}^\dagger \eta \rangle_{t^2}`

for every $`t` and every compactly supported $`C^2` field $`\eta`
({forward (full := TauCeti.Vortex.mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField)}`mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField`).
A dilated field has $`L^2` pairing at coupling $`t^2` equal to the pairing of the original field at
coupling one ({name}`TauCeti.Vortex.integral_coupledMetric_dilateField`), while the adjoint scales
by $`t^2` in $`L^2`
({name}`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedAdjoint_dilateField`). So the lower
bound of the quadratic form
$`\eta \mapsto \int \langle L_{t^2}^\dagger \eta, L_{t^2}^\dagger \eta \rangle_{t^2}` relative to
$`\int \langle \eta, \eta \rangle_{t^2}` grows like the coupling $`t^2 = c`, with a constant
$`\kappa` that does not depend on $`t`, and that serves all vortices of degree $`m` when $`\kappa`
is the uniform gap.

## Main results

* {forward (full := TauCeti.Vortex.mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField)}`mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField`:
  a spectral gap $`\kappa` of $`L_x L_x^*` gives the gap $`\kappa t^2` of the coupled operators at
  the dilated field.
* {forward (full := TauCeti.Vortex.exists_pos_mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField)}`exists_pos_mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField`:
  at a vortex with $`|\alpha| \to 1`, one $`\kappa > 0` serves every dilation.
* {forward (full := TauCeti.Vortex.exists_pos_forall_mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField)}`exists_pos_forall_mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField`:
  one $`\kappa > 0`, depending only on $`m`, serves every dilation of every smooth vortex of degree
  $`m`.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- *The spectral gap of the coupled adjoint at a dilated field.* If
$`\kappa \int |\eta|^2 \le \int |L_x^* \eta|^2` for every compactly supported $`C^2` field
{lean}`η`, then for every {lean}`t`, at the dilated field {lean}`dilateField t x` and coupling
$`t^2`,
$`\kappa t^2 \int \langle \eta, \eta \rangle_{t^2} \le \int \langle L_{t^2}^\dagger \eta, L_{t^2}^\dagger \eta \rangle_{t^2}`
for every compactly supported $`C^2` field {lean}`η`. -/
theorem mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {κ : ℝ}
    (hgap : ∀ η : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 η → HasCompactSupport η →
      κ * ∫ z, ‖η z‖ ^ 2 ∂μ ≤ ∫ z, ‖gaugeFixedAdjoint x η z‖ ^ 2 ∂μ)
    (t : ℝ) {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    κ * t ^ 2 * ∫ z, coupledMetric (t ^ 2) (η z) (η z) ∂μ ≤
      ∫ z, coupledMetric (t ^ 2) (coupledGaugeFixedAdjoint (t ^ 2) (dilateField t x) η z)
        (coupledGaugeFixedAdjoint (t ^ 2) (dilateField t x) η z) ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht
  · -- At `t = 0` the metric only sees the connection components, so the right side is
    -- nonnegative.
    rw [zero_pow two_ne_zero, mul_zero, zero_mul]
    exact integral_nonneg fun z ↦ by
      simp only [coupledMetric_apply, zero_mul, add_zero]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  -- Write `η` as the dilate of `η' = dilateField t⁻¹ η` and pull both sides back to coupling one.
  set η' := dilateField t⁻¹ η
  have hη' : dilateField t η' = η := by
    rw [dilateField_dilateField, mul_inv_cancel₀ ht, dilateField_one]
  have h₁ := integral_coupledMetric_dilateField (μ := μ) 1 ht η' η'
  have h₂ := integral_coupledMetric_coupledGaugeFixedAdjoint_dilateField (μ := μ) 1 t x η' η'
  simp only [mul_one, coupledGaugeFixedAdjoint_one, coupledMetric_one, real_inner_self_eq_norm_sq,
    hη'] at h₁ h₂
  rw [h₁, h₂, mul_comm κ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hgap η' (contDiff_dilateField hη t⁻¹) (hηc.dilateField (inv_ne_zero ht))) (sq_nonneg t)

/-- *The spectral gap of the coupled adjoint at a dilated vortex.* For a $`C^1` plane vortex
{lean}`x` with $`|\alpha| \to 1` at infinity there is $`\kappa > 0` such that for every $`t`, at
coupling $`t^2`,
$`\kappa t^2 \int \langle \eta, \eta \rangle_{t^2} \le \int \langle L_{t^2}^\dagger \eta, L_{t^2}^\dagger \eta \rangle_{t^2}`
at the dilated vortex {forward_lean}`dilateField t x`, for every compactly supported $`C^2` field
$`\eta`. -/
theorem exists_pos_mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} (hx : ContDiff ℝ 1 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1)) :
    ∃ κ > 0, ∀ (t : ℝ) (η : ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ 2 η →
      HasCompactSupport η →
      κ * t ^ 2 * ∫ z, coupledMetric (t ^ 2) (η z) (η z) ∂μ ≤
        ∫ z, coupledMetric (t ^ 2) (coupledGaugeFixedAdjoint (t ^ 2) (dilateField t x) η z)
          (coupledGaugeFixedAdjoint (t ^ 2) (dilateField t x) η z) ∂μ := by
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint (μ := μ) hx hsol hlim
  exact ⟨κ, hκ, fun t η hη hηc ↦
    mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField
      hgap t hη hηc⟩

/-- *The uniform spectral gap of the coupled adjoint at dilated vortices of degree {lean}`m`.* There
is $`\kappa > 0`, depending only on {lean}`m`, such that for every smooth plane vortex $`x` with the
degree-{lean}`m` end framing and every $`t`, at coupling $`t^2`,
$`\kappa t^2 \int \langle \eta, \eta \rangle_{t^2} \le \int \langle L_{t^2}^\dagger \eta, L_{t^2}^\dagger \eta \rangle_{t^2}`
at the dilated vortex {forward_lean}`dilateField t x`, for every compactly supported $`C^2` field
$`\eta`. The constant is uniform over the whole moduli space $`\operatorname{Sym}^m \mathbb{C}` and
over all couplings. -/
theorem exists_pos_forall_mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField
    (m : ℕ) :
    ∃ κ > 0, ∀ (x : ℂ → EuclideanSpace ℝ (Fin 4)) (D : Multiset ℂ), ContDiff ℝ ∞ x →
      (∀ z, equation x z = 0) →
      Tendsto (fun z ↦ sectionValue x z * ((z / (‖z‖ : ℂ)) ^ m)⁻¹) (cocompact ℂ) (𝓝 1) →
      IsZeroMultiplicity (sectionValue x) (fun z ↦ D.count z) →
      ∀ (t : ℝ) (η : ℂ → EuclideanSpace ℝ (Fin 4)), ContDiff ℝ 2 η → HasCompactSupport η →
        κ * t ^ 2 * ∫ z, coupledMetric (t ^ 2) (η z) (η z) ∂μ ≤
          ∫ z, coupledMetric (t ^ 2) (coupledGaugeFixedAdjoint (t ^ 2) (dilateField t x) η z)
            (coupledGaugeFixedAdjoint (t ^ 2) (dilateField t x) η z) ∂μ := by
  obtain ⟨κ, hκ, hgap⟩ :=
    exists_pos_forall_mul_integral_norm_sq_le_integral_norm_sq_gaugeFixedAdjoint (μ := μ) m
  exact ⟨κ, hκ, fun x D hx hsol hlim hD t η hη hηc ↦
    mul_sq_mul_integral_coupledMetric_le_coupledGaugeFixedAdjoint_dilateField
      (hgap x D hx hsol hlim hD) t hη hηc⟩

end TauCeti.Vortex
