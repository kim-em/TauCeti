/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.RealDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Kolosov's formulas

Identify $`\mathbb{R}^2` with $`\mathbb{C}` and a plane displacement field $`u = (u_1, u_2)` with
$`u_1 + iu_2 : \mathbb{C} \to \mathbb{C}`. Its divergence is
$`\operatorname{planeDiv}(u) = \partial_1 u_1 + \partial_2 u_2`, and the plane Lamé operator with
Lamé constants $`\lambda`, $`\mu` is
$`\operatorname{planeLameOperator}(\lambda, \mu, u) = \mu\Delta u + (\lambda + \mu)\nabla \operatorname{div} u`,
with the Laplacian $`\Delta u = \partial_{11} u + \partial_{22} u` and the gradient
$`\nabla \operatorname{div} u = \partial_1 \operatorname{div} u + i\, \partial_2 \operatorname{div} u`
written through real derivatives.

*Kolosov's formulas* ({forward}`TauCeti.planeLameOperator_kolosov`): for $`\lambda + \mu \ne 0` (in
elasticity $`\mu > 0` and $`\lambda + \mu > 0`), $`\kappa = (\lambda + 3\mu)/(\lambda + \mu)` and
holomorphic $`\varphi`, $`\psi` on an open set $`\Omega`, the displacement
$`2\mu(u_1 + iu_2) = \kappa\varphi(z) - z\,\overline{\varphi'(z)} - \overline{\psi(z)}` solves the
homogeneous plane Lamé system on $`\Omega`.

The proof goes through the Wirtinger form of the operator
({forward}`TauCeti.planeLameOperator_eq_of_fderiv_eq`): if near $`z` the real derivative of $`u` is
$`v \mapsto A v + B \overline{v}`, and $`DA(z) v = a_1 v + a_2 \overline{v}`,
$`DB(z) v = b_1 v + b_2 \overline{v}`, then $`\Delta u(z) = 2a_2 + 2b_1` and
$`\nabla \operatorname{div} u(z) = 2\overline{a_1} + 2a_2`, since
$`\operatorname{div} u = 2 \operatorname{Re} A` near $`z`. For Kolosov's displacement
$`2\mu A = \kappa\varphi' - \overline{\varphi'}` and
$`2\mu B = -(z\,\overline{\varphi''} + \overline{\psi'})`, so $`2\mu a_1 = \kappa\varphi''` and
$`2\mu a_2 = 2\mu b_1 = -\overline{\varphi''}`, and the operator is
$`-2\overline{\varphi''} + (\lambda + \mu)(\kappa - 1)\overline{\varphi''} / \mu = 0`.

## Main definitions

* {forward_lean}`TauCeti.planeDiv u`: the divergence of a plane vector field.
* $`\operatorname{planeLameOperator}(\lambda, \mu, u)`: the plane Lamé operator
  $`\mu\Delta u + (\lambda + \mu)\nabla \operatorname{div} u`.

Their defining formulas are {forward}`TauCeti.planeDiv_def` and
{forward}`TauCeti.planeLameOperator_def`.

## Main statements

* {forward}`TauCeti.planeLameOperator_eq_of_fderiv_eq`: the Lamé operator in Wirtinger form.
* {forward}`TauCeti.planeLameOperator_kolosov`: Kolosov's formulas solve the plane Lamé system.

## References

* N. I. Muskhelishvili, _Some Basic Problems of the Mathematical Theory of Elasticity_,
  Noordhoff, 1953, Chapter 5, §§ 32–33.
-/

public section

noncomputable section

open Complex ComplexConjugate Filter Topology

namespace TauCeti

/-- The divergence $`\partial_1 u_1 + \partial_2 u_2` of a plane vector field
$`u = u_1 + iu_2 : \mathbb{C} \to \mathbb{C}`. -/
def planeDiv (u : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ u z 1).re + (fderiv ℝ u z I).im

/-- The defining formula of the divergence of a plane vector field. -/
theorem planeDiv_def (u : ℂ → ℂ) (z : ℂ) :
    planeDiv u z = (fderiv ℝ u z 1).re + (fderiv ℝ u z I).im := (rfl)

/-- The plane Lamé operator $`\mu\Delta u + (\lambda + \mu)\nabla \operatorname{div} u` of
$`u = u_1 + iu_2 : \mathbb{C} \to \mathbb{C}`, with values in $`\mathbb{C} = \mathbb{R}^2`. -/
def planeLameOperator (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  mu * (iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I]) +
    (lam + mu) * ((fderiv ℝ (planeDiv u) z 1 : ℂ) + I * (fderiv ℝ (planeDiv u) z I : ℂ))

/-- The defining formula of the plane Lamé operator. -/
theorem planeLameOperator_def (lam mu : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    planeLameOperator lam mu u z =
      mu * (iteratedFDeriv ℝ 2 u z ![1, 1] + iteratedFDeriv ℝ 2 u z ![I, I]) +
        (lam + mu) * ((fderiv ℝ (planeDiv u) z 1 : ℂ) + I * (fderiv ℝ (planeDiv u) z I : ℂ)) :=
  (rfl)

/-- *The plane Lamé operator in Wirtinger form.* Suppose that near {lean}`z` the real derivative of
{lean}`u` is $`v \mapsto A(w) v + B(w) \overline{v}`, where {lean}`A` and {lean}`B` are real
differentiable at {lean}`z` with $`DA(z) v = a_1 v + a_2 \overline{v}` and
$`DB(z) v = b_1 v + b_2 \overline{v}`. Then $`\Delta u(z) = 2 a_2 + 2 b_1`,
$`\partial_1 \operatorname{div} u + i\, \partial_2 \operatorname{div} u = 2 \overline{a_1} + 2 a_2`,
and the plane Lamé operator is $`\mu (2 a_2 + 2 b_1) + (\lambda + \mu) (2 \overline{a_1} + 2 a_2)`.
-/
theorem planeLameOperator_eq_of_fderiv_eq (lam mu : ℝ) {u A B : ℂ → ℂ} {z a₁ a₂ b₁ b₂ : ℂ}
    (hAB : ∀ᶠ w in 𝓝 z, ∀ v, fderiv ℝ u w v = A w * v + B w * conj v)
    (hA : HasFDerivAt A ((a₁ • ContinuousLinearMap.id ℝ ℂ) +
      a₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z)
    (hB : HasFDerivAt B ((b₁ • ContinuousLinearMap.id ℝ ℂ) +
      b₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z) :
    planeLameOperator lam mu u z =
      mu * (2 * a₂ + 2 * b₁) + (lam + mu) * (2 * conj a₁ + 2 * a₂) := by
  -- near `z`, `Du(w) = A w • id + B w • conj`, which is differentiable at `z`
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hA.differentiableAt.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
      (hB.differentiableAt.smul_const (Complex.conjCLE : ℂ →L[ℝ] ℂ)) |>.congr_of_eventuallyEq
        (hAB.mono fun w hw ↦ ContinuousLinearMap.ext fun v ↦ by simp [hw v])
  -- second derivatives along `v`
  have h2 (v : ℂ) : iteratedFDeriv ℝ 2 u z ![v, v] =
      (a₁ * v + a₂ * conj v) * v + (b₁ * v + b₂ * conj v) * conj v := by
    have e₁ := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
    have e₂ : HasFDerivAt (fun w ↦ fderiv ℝ u w v) _ z :=
      ((hA.mul_const v).add (hB.mul_const (conj v))).congr_of_eventuallyEq
        (hAB.mono fun w hw ↦ hw v)
    have h : fderiv ℝ (fderiv ℝ u) z v v =
        v * (a₁ * v + a₂ * conj v) + conj v * (b₁ * v + b₂ * conj v) := by
      simpa [mul_add] using congrArg (fun L ↦ L v) (e₁.unique e₂)
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h]
    ring
  -- the divergence is `2 Re A` near `z`
  have hdiv : HasFDerivAt (planeDiv u) ((2 : ℝ) • (reCLM.comp ((a₁ • ContinuousLinearMap.id ℝ ℂ) +
      a₂ • (Complex.conjCLE : ℂ →L[ℝ] ℂ)))) z := by
    refine ((reCLM.hasFDerivAt.comp z hA).const_smul (2 : ℝ)).congr_of_eventuallyEq
      (hAB.mono fun w hw ↦ ?_)
    simp only [planeDiv_def, hw]
    simp
    ring
  -- `∂₁ div u = 2 Re (a₁ + a₂)` and `∂₂ div u = -2 Im a₁ + 2 Im a₂`
  have hd1 : fderiv ℝ (planeDiv u) z 1 = 2 * (a₁.re + a₂.re) := by
    simp [hdiv.fderiv, mul_add]
  have hdI : fderiv ℝ (planeDiv u) z I = 2 * (a₂.im - a₁.im) := by
    simp [hdiv.fderiv]
    ring
  have hgrad : ((2 * (a₁.re + a₂.re) : ℝ) : ℂ) + I * ((2 * (a₂.im - a₁.im) : ℝ) : ℂ) =
      2 * conj a₁ + 2 * a₂ := by
    apply Complex.ext <;> simp <;> ring
  rw [planeLameOperator_def, h2, h2, hd1, hdI, hgrad, map_one, conj_I]
  linear_combination (mu : ℂ) * (a₁ - a₂ - b₁ + b₂) * I_mul_I

/-- *Kolosov's formulas.* For $`\lambda + \mu \ne 0` (in elasticity $`\mu > 0` and
$`\lambda + \mu > 0`), $`\kappa = (\lambda + 3\mu)/(\lambda + \mu)` and holomorphic {lean}`φ`,
{lean}`ψ` on an open set $`\Omega \subseteq \mathbb{C}`, the displacement $`u` with
$`2\mu(u_1 + iu_2) = \kappa\varphi(z) - z\,\overline{\varphi'(z)} - \overline{\psi(z)}` solves the
homogeneous plane Lamé system $`\mu\Delta u + (\lambda + \mu)\nabla \operatorname{div} u = 0` on
{lean}`Ω`. For $`\mu = 0` the displacement is $`0` with Lean's division. -/
theorem planeLameOperator_kolosov {Ω : Set ℂ} (hΩ : IsOpen Ω) {lam mu : ℝ}
    (hlam : lam + mu ≠ 0) {φ ψ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω)
    (hψ : DifferentiableOn ℂ ψ Ω) {z : ℂ} (hz : z ∈ Ω) :
    planeLameOperator lam mu (fun w => (((lam + 3 * mu) / (lam + mu) : ℝ) * φ w -
      w * conj (deriv φ w) - conj (ψ w)) / (2 * (mu : ℂ))) z = 0 := by
  set κ : ℂ := (((lam + 3 * mu) / (lam + mu) : ℝ) : ℂ) with hκ
  have hφ1 := hφ.deriv hΩ
  have hφ2 := hφ1.deriv hΩ
  have hψ1 := hψ.deriv hΩ
  have hd {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) {w : ℂ} (hw : w ∈ Ω) :
      HasDerivAt f (deriv f w) w :=
    hf.hasDerivAt (hΩ.mem_nhds hw)
  simp only [div_eq_inv_mul]
  set c : ℂ := (2 * (mu : ℂ))⁻¹
  rw [planeLameOperator_eq_of_fderiv_eq lam mu
    (A := fun w ↦ c * (κ * deriv φ w - conj (deriv φ w)))
    (B := fun w ↦ c * -(w * conj (deriv (deriv φ) w) + conj (deriv ψ w)))
    (a₁ := c * (κ * deriv (deriv φ) z)) (a₂ := c * -conj (deriv (deriv φ) z))
    (b₁ := c * -conj (deriv (deriv φ) z))
    (b₂ := c * -(z * conj (deriv (deriv (deriv φ)) z) + conj (deriv (deriv ψ) z)))]
  · have h2 : (lam : ℂ) + mu ≠ 0 := by exact_mod_cast hlam
    simp only [c, hκ, map_mul, map_inv₀, map_ofNat, conj_ofReal]
    simp only [ofReal_div, ofReal_add, ofReal_mul, ofReal_ofNat]
    rcases eq_or_ne (mu : ℂ) 0 with h1 | h1
    · simp [h1]
    field_simp
    ring
  · filter_upwards [hΩ.mem_nhds hz] with w hw v
    have H : HasFDerivAt (fun w ↦ c * (κ * φ w - w * conj (deriv φ w) - conj (ψ w))) _ w :=
      ((hd hφ hw).complexToReal_fderiv.const_mul κ |>.fun_sub
        ((hasFDerivAt_id (𝕜 := ℝ) w).fun_mul (hd hφ1 hw).complexToReal_fderiv_conj) |>.fun_sub
          (hd hψ hw).complexToReal_fderiv_conj).const_mul c
    rw [H.fderiv]
    simp
    ring
  · convert ((hd hφ1 hz).complexToReal_fderiv.const_mul κ |>.fun_sub
      (hd hφ1 hz).complexToReal_fderiv_conj).const_mul c using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  · have H : HasFDerivAt (fun w ↦ c * -(w * conj (deriv (deriv φ) w) + conj (deriv ψ w))) _ z :=
      (((hasFDerivAt_id (𝕜 := ℝ) z).fun_mul (hd hφ2 hz).complexToReal_fderiv_conj).fun_add
        (hd hψ1 hz).complexToReal_fderiv_conj).fun_neg.const_mul c
    convert H using 1
    exact ContinuousLinearMap.ext fun v ↦ by simp; ring

end TauCeti
