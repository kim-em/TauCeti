/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Exact
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.ReInner
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinitesimal gauge action of the flat limiting equations

Taubes's large-parameter Seiberg–Witten solutions near a pseudoholomorphic curve are modelled on the
flat limiting equations on $`V = \mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}`,
whose linearization with its gauge-fixing row is the eight-component operator of
{module}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.Basic`
({name}`TauCeti.SeibergWitten.flatDeformationGauge`,
{name}`TauCeti.SeibergWitten.flatDeformationCurvature`,
{name}`TauCeti.SeibergWitten.flatDeformationDirac`). The gauge-fixing row is the formal adjoint of
the charge-one infinitesimal gauge action of a real phase $`f`,

$`d_0 f = (-df, i f \psi)`,

at the spinor $`\psi`: the connection $`a = i b` moves by $`-i\, df` and the spinor by $`i f \psi`,
the derivative at $`t = 0` of the gauge transformation $`\exp(i(t, f))`. Here $`df` is the
differential one-form {name}`TauCeti.differentialOneForm` of $`f` over $`\mathbb{R}`
and $`i f \psi` is
$`\operatorname{flatGaugeSpinor}(f, \psi)`. This file proves that $`d_0` and the rows of the
linearization form a complex, with the gauge-fixing row as adjoint:

* *The complex.* The curvature row vanishes on $`d_0 f` wherever $`f` has symmetric second
  derivative
  ({forward (full := TauCeti.SeibergWitten.flatDeformationCurvature_neg_differentialOneForm_flatGaugeSpinor)}`flatDeformationCurvature_neg_differentialOneForm_flatGaugeSpinor`),
  because $`d\, d f = 0` and the polarization of $`q` vanishes along the phase direction $`i \psi`;
  the Dirac row of $`d_0 f` at $`(b, \psi)` is $`i f D_b \psi`
  ({forward (full := TauCeti.SeibergWitten.flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor)}`flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor`),
  so it vanishes when $`\psi` solves the Dirac equation
  ({forward (full := TauCeti.SeibergWitten.flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor_eq_zero)}`flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor_eq_zero`).
  This is $`d_1 d_0 = 0` at a solution.
* *The gauge Laplacian.* The gauge-fixing row of $`d_0 f` is
  $`d_0^* d_0 f = -\Delta f + |\psi|^2 f / 4`
  ({forward (full := TauCeti.SeibergWitten.flatDeformationGauge_neg_differentialOneForm_flatGaugeSpinor)}`flatDeformationGauge_neg_differentialOneForm_flatGaugeSpinor`).
* *The adjoint.* For a compactly supported $`C^1` phase $`f` and a $`C^1` connection variation
  $`b'`, $`\int f\, d_0^*(b', \zeta) = \int \langle d_0 f, (b', \zeta)\rangle` for the coefficient
  metric $`|b'|^2 + |\zeta|^2 / 4`, against any additive Haar measure
  ({forward (full := TauCeti.SeibergWitten.integral_mul_flatDeformationGauge)}`integral_mul_flatDeformationGauge`).
* *The row at coupling $`c`.* In Taubes's normalization the spinor carries the weight
  $`\lambda^2 = 2 r` of the rescaled Hilbert norms. For a coupling $`c` the row
  $`d_{0,c}^*(b', \zeta) = \operatorname{div} b' + c \operatorname{Re}\langle i \psi, \zeta\rangle / 4`
  ({forward (full := TauCeti.SeibergWitten.flatCoupledDeformationGauge)}`flatCoupledDeformationGauge`)
  is the row above with the spinor variation multiplied by $`c`
  ({forward (full := TauCeti.SeibergWitten.flatCoupledDeformationGauge_eq_flatDeformationGauge_smul)}`flatCoupledDeformationGauge_eq_flatDeformationGauge_smul`),
  so it is that row at $`c = 1`. It is the formal adjoint of $`d_0` for the metric
  $`|b'|^2 + c |\zeta|^2 / 4`
  ({forward (full := TauCeti.SeibergWitten.integral_mul_flatCoupledDeformationGauge)}`integral_mul_flatCoupledDeformationGauge`),
  its gauge Laplacian is $`d_{0,c}^* d_0 f = -\Delta f + c |\psi|^2 f / 4`
  ({forward (full := TauCeti.SeibergWitten.flatCoupledDeformationGauge_neg_differentialOneForm_flatGaugeSpinor)}`flatCoupledDeformationGauge_neg_differentialOneForm_flatGaugeSpinor`),
  and under the dilation $`z \mapsto x_0 + t \cdot z` the row at coupling $`t^2 c` of the
  pulled-back fields is $`t^2` times the row at coupling $`c`
  ({forward (full := TauCeti.SeibergWitten.flatCoupledDeformationGauge_comp_add_smul)}`flatCoupledDeformationGauge_comp_add_smul`).
  It is linear in the variation
  ({forward (full := TauCeti.SeibergWitten.flatCoupledDeformationGauge_smul)}`flatCoupledDeformationGauge_smul`,
  {forward (full := TauCeti.SeibergWitten.flatCoupledDeformationGauge_add)}`flatCoupledDeformationGauge_add`).
* *Comparison with the plane.* At the pullback $`(b_x, \alpha_x u_0)` of a plane field $`x`, the
  gauge action of a phase $`\varphi` pulled back along the normal coordinate $`z` is the normal
  model of the plane gauge direction {forward_lean}`TauCeti.Vortex.gaugeDirection x φ`, the
  infinitesimal gauge action of the plane vortex equations: $`-d (\varphi \circ z)` is its normal
  connection
  ({forward (full := TauCeti.SeibergWitten.neg_differentialOneForm_comp_normalCoord)}`neg_differentialOneForm_comp_normalCoord`)
  and $`i (\varphi \circ z) \alpha_x u_0` its normal spinor
  ({forward (full := TauCeti.SeibergWitten.flatGaugeSpinor_comp_normalCoord)}`flatGaugeSpinor_comp_normalCoord`).
  With {name}`TauCeti.SeibergWitten.flatDeformationGauge_normalModel`, the gauge-fixing row of the
  four-dimensional gauge action is the plane gauge Laplacian
  {forward_lean (ns := TauCeti.Vortex)}`TauCeti.Vortex.gaugeAdjoint x (gaugeDirection x φ)`
  ({forward (full := TauCeti.SeibergWitten.flatDeformationGauge_neg_differentialOneForm_comp_normalCoord)}`flatDeformationGauge_neg_differentialOneForm_comp_normalCoord`).

These are the flat-chart identities behind the gauge slice of Taubes's gluing construction, in the
normalization of the flat limiting equations, where the coefficient metric of the spinor is
$`|\zeta|^2 / 4`. The proofs of the complex, of the gauge Laplacian and of the adjointness adapt to
four dimensions those of the plane versions
{name}`TauCeti.Vortex.linearizedEquation_gaugeDirection`,
{name}`TauCeti.Vortex.gaugeAdjoint_gaugeDirection`,
{name (scope := "TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts")}`TauCeti.Vortex.integral_mul_gaugeAdjoint_of_integrable`
and
{name (scope := "TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts")}`TauCeti.Vortex.mul_gaugeAdjoint_eq`.

## Main definitions

* {forward}`TauCeti.SeibergWitten.flatGaugeSpinor`: the spinor part $`i f \psi` of the infinitesimal
  gauge action.
* {forward}`TauCeti.SeibergWitten.flatCoupledDeformationGauge`: the gauge-fixing row at coupling
  $`c`.

## Main results

* {forward}`TauCeti.SeibergWitten.flatDeformationCurvature_neg_differentialOneForm_flatGaugeSpinor`,
  {forward}`TauCeti.SeibergWitten.flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor`: the
  linearized equations on the infinitesimal gauge directions.
* {forward}`TauCeti.SeibergWitten.flatDeformationGauge_neg_differentialOneForm_flatGaugeSpinor`: the
  gauge Laplacian $`d_0^* d_0 f = -\Delta f + |\psi|^2 f / 4`.
* {forward}`TauCeti.SeibergWitten.integral_mul_flatDeformationGauge`: the gauge-fixing row is the
  formal adjoint of $`d_0`.
* {forward}`TauCeti.SeibergWitten.integral_mul_flatCoupledDeformationGauge`: the row at coupling
  $`c` is the formal adjoint of $`d_0` for the coupled coefficient metric.
* {forward}`TauCeti.SeibergWitten.flatCoupledDeformationGauge_comp_add_smul`: the dilation law of
  the row at coupling $`c`.
* {forward}`TauCeti.SeibergWitten.flatDeformationGauge_neg_differentialOneForm_comp_normalCoord`: at
  a pulled-back plane field, the gauge-fixing row of $`d_0 (\varphi \circ z)` is the plane gauge
  Laplacian.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §4.
-/

public section

noncomputable section

open exteriorPower

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace Laplacian Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {f : V → ℝ} {y : V}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable [Fact (finrank ℝ V = 4)]

/-! ### The spinor part of the infinitesimal gauge action -/

/-- The *spinor part of the infinitesimal gauge action* of a real phase {lean}`f` at a spinor field
{lean}`ψ`: the variation $`i f \psi`, the derivative at $`t = 0` of $`\exp(i(t, f), \psi)`. Together
with the connection variation $`-df` it is the charge-one infinitesimal gauge action $`d_0 f`. -/
def flatGaugeSpinor (f : V → ℝ) (ψ : V → positiveHalfSpinors o ρ) (y : V) :
    positiveHalfSpinors o ρ :=
  ((f y : ℂ) * I) • ψ y

@[simp]
theorem flatGaugeSpinor_apply (f : V → ℝ) (ψ : V → positiveHalfSpinors o ρ) (y : V) :
    flatGaugeSpinor f ψ y = ((f y : ℂ) * I) • ψ y :=
  (rfl)

/-- The spinor part of the gauge action as a spinor of {lean}`W`. -/
theorem coe_flatGaugeSpinor (f : V → ℝ) (ψ : V → positiveHalfSpinors o ρ) (y : V) :
    (flatGaugeSpinor f ψ y : W) = ((f y : ℂ) * I) • (ψ y : W) :=
  (rfl)

/-! ### The gauge-fixing row and the gauge Laplacian -/

/-- Pairing $`i \psi` with the spinor part $`i f \psi` of the gauge action gives $`|\psi|^2 f`. -/
private theorem re_inner_I_smul_coe_flatGaugeSpinor (f : V → ℝ) (ψ : V → positiveHalfSpinors o ρ)
    (y : V) : (⟪I • (ψ y : W), (flatGaugeSpinor f ψ y : W)⟫_ℂ).re = ‖(ψ y : W)‖ ^ 2 * f y := by
  rw [coe_flatGaugeSpinor, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, conj_I]
  simp [mul_re, mul_im, sq]
  ring

variable (e) in
/-- *The gauge Laplacian*: the gauge-fixing row of the infinitesimal gauge action $`d_0 f` at the
spinor {lean}`ψ` is $`d_0^* d_0 f = -\Delta f + |\psi|^2 f / 4`, wherever $`df` is differentiable.
-/
theorem flatDeformationGauge_neg_differentialOneForm_flatGaugeSpinor
    (ψ : V → positiveHalfSpinors o ρ) (hf : DifferentiableAt ℝ (fderiv ℝ f) y) :
    flatDeformationGauge e (-differentialOneForm ℝ f) ψ (flatGaugeSpinor f ψ) y =
      -Δ f y + ‖(ψ y : W)‖ ^ 2 * f y / 4 := by
  have hk (k : Fin 4) : (fun y' ↦ (-differentialOneForm ℝ f) y' (fun _ ↦ e k)) =
      fun y' ↦ -fderiv ℝ f y' (e k) := by
    funext y'
    simp
  rw [flatDeformationGauge_def, re_inner_I_smul_coe_flatGaugeSpinor,
    laplacian_eq_sum_fderiv_fderiv_apply e hf]
  simp only [hk, fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib]

/-! ### The gauge-fixing row at coupling $`c` -/

variable (e) in
/-- The *gauge-fixing row at coupling {lean}`c`* of the linearized large-parameter equations at a
spinor {lean}`ψ`, applied to a variation $`(b', \zeta)`: the formal $`L^2` adjoint
$`d_{0,c}^*(b', \zeta) = \operatorname{div} b' + c \operatorname{Re}\langle i \psi, \zeta\rangle / 4`
of the charge-one infinitesimal gauge action $`d_0 f = (-df, i f \psi)` for the coefficient metric
$`|b'|^2 + c |\zeta|^2 / 4` ({forward}`integral_mul_flatCoupledDeformationGauge`). At
$`c = \lambda^2 = 2 r` it is Taubes's gauge-fixing row $`d_0,r^*`; at $`c = 1` it is the gauge row
{name}`flatDeformationGauge` of the flat normal model. -/
def flatCoupledDeformationGauge (c : ℝ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) : ℝ :=
  ∑ k, fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ e k)) y (e k) +
    c * (⟪I • (ψ y : W), (ζ y : W)⟫_ℂ).re / 4

theorem flatCoupledDeformationGauge_def (c : ℝ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c b' ψ ζ y =
      ∑ k, fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ e k)) y (e k) +
        c * (⟪I • (ψ y : W), (ζ y : W)⟫_ℂ).re / 4 :=
  (rfl)

/-- The gauge-fixing row at coupling {lean}`c` is the row of the flat normal model with the spinor
variation multiplied by {lean}`c`. -/
theorem flatCoupledDeformationGauge_eq_flatDeformationGauge_smul (c : ℝ)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c b' ψ ζ y = flatDeformationGauge e b' ψ (c • ζ) y := by
  rw [flatCoupledDeformationGauge_def, flatDeformationGauge_def, Pi.smul_apply,
    Submodule.coe_smul_of_tower, re_inner_real_smul_right, mul_div_assoc]

/-- At coupling one, the gauge-fixing row is the gauge row of the flat normal model. -/
@[simp]
theorem flatCoupledDeformationGauge_one :
    flatCoupledDeformationGauge e 1 = flatDeformationGauge (o := o) (ρ := ρ) e := by
  ext b' ψ ζ y
  rw [flatCoupledDeformationGauge_def, flatDeformationGauge_def, one_mul]

/-- The gauge-fixing row at coupling {lean}`c` is linear in the variation $`(b', \zeta)`: scaling
both by {lean}`t` scales the row by {lean}`t`. No differentiability is needed. -/
theorem flatCoupledDeformationGauge_smul (c t : ℝ) (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ)
    (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c (t • b') ψ (t • ζ) y =
      t * flatCoupledDeformationGauge e c b' ψ ζ y := by
  have hk (k : Fin 4) : fderiv ℝ (fun y' ↦ (t • b') y' (fun _ ↦ e k)) y (e k) =
      t * fderiv ℝ (fun y' ↦ b' y' (fun _ ↦ e k)) y (e k) := by
    have hfun : (fun y' ↦ (t • b') y' (fun _ ↦ e k)) = t • fun y' ↦ b' y' (fun _ ↦ e k) := by
      ext y'
      simp
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  simp only [flatCoupledDeformationGauge_def, hk, ← Finset.mul_sum]
  rw [Pi.smul_apply, Submodule.coe_smul_of_tower, re_inner_real_smul_right]
  ring

/-- The gauge-fixing row at coupling {lean}`c` is additive in the variation $`(b', \zeta)`, for
connection variations differentiable at the point. -/
theorem flatCoupledDeformationGauge_add (c : ℝ) {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    (ψ : V → positiveHalfSpinors o ρ) {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ} {y : V}
    (hb₁ : DifferentiableAt ℝ b₁ y) (hb₂ : DifferentiableAt ℝ b₂ y) :
    flatCoupledDeformationGauge e c (b₁ + b₂) ψ (ζ₁ + ζ₂) y =
      flatCoupledDeformationGauge e c b₁ ψ ζ₁ y + flatCoupledDeformationGauge e c b₂ ψ ζ₂ y := by
  have hk (k : Fin 4) : fderiv ℝ (fun y' ↦ (b₁ + b₂) y' (fun _ ↦ e k)) y (e k) =
      fderiv ℝ (fun y' ↦ b₁ y' (fun _ ↦ e k)) y (e k) +
        fderiv ℝ (fun y' ↦ b₂ y' (fun _ ↦ e k)) y (e k) := by
    rw [fderiv_continuousAlternatingMap_apply_const_apply (hb₁.add hb₂),
      fderiv_continuousAlternatingMap_apply_const_apply hb₁,
      fderiv_continuousAlternatingMap_apply_const_apply hb₂, fderiv_add hb₁ hb₂,
      add_apply, add_apply]
  rw [flatCoupledDeformationGauge_def, flatCoupledDeformationGauge_def,
    flatCoupledDeformationGauge_def, Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_add_distrib]
  simp only [Pi.add_apply, Submodule.coe_add, inner_add_right, Complex.add_re]
  ring

/-- The gauge-fixing row at coupling {lean}`c` vanishes on the zero variation. -/
@[simp]
theorem flatCoupledDeformationGauge_zero (c : ℝ) (ψ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e c 0 ψ 0 y = 0 := by
  simpa using flatCoupledDeformationGauge_smul (e := e) c 0 0 ψ 0 y

variable (e) in
/-- *The gauge Laplacian at coupling {lean}`c`*: the gauge-fixing row at coupling {lean}`c` of the
infinitesimal gauge action $`d_0 f` at the spinor {lean}`ψ` is
$`d_{0,c}^* d_0 f = -\Delta f + c |\psi|^2 f / 4`, wherever $`df` is differentiable. -/
theorem flatCoupledDeformationGauge_neg_differentialOneForm_flatGaugeSpinor (c : ℝ)
    (ψ : V → positiveHalfSpinors o ρ) (hf : DifferentiableAt ℝ (fderiv ℝ f) y) :
    flatCoupledDeformationGauge e c (-differentialOneForm ℝ f) ψ (flatGaugeSpinor f ψ) y =
      -Δ f y + c * ‖(ψ y : W)‖ ^ 2 * f y / 4 := by
  have h₁ := flatDeformationGauge_neg_differentialOneForm_flatGaugeSpinor e ψ hf
  rw [flatDeformationGauge_def, re_inner_I_smul_coe_flatGaugeSpinor] at h₁
  rw [flatCoupledDeformationGauge_def, re_inner_I_smul_coe_flatGaugeSpinor]
  linear_combination h₁

/-- *The dilation of the gauge-fixing row.* Pulling a variation $`(b', \zeta)` and a spinor
{lean}`ψ` back along $`z \mapsto x_0 + t \cdot z`, which turns the connection form into
$`z \mapsto t \cdot b' (x_0 + t \cdot z)`, multiplies the divergence by $`t^2`: the row at coupling
$`t^2 c` of the pulled-back fields at {lean}`y` is $`t^2` times the row at coupling {lean}`c` at
$`x_0 + t \cdot y`. No differentiability is needed. -/
theorem flatCoupledDeformationGauge_comp_add_smul (x₀ : V) (t c : ℝ)
    (b' : V → V [⋀^Fin 1]→L[ℝ] ℝ) (ψ ζ : V → positiveHalfSpinors o ρ) (y : V) :
    flatCoupledDeformationGauge e (t ^ 2 * c) (fun z ↦ t • b' (x₀ + t • z))
        (fun z ↦ ψ (x₀ + t • z)) (fun z ↦ ζ (x₀ + t • z)) y =
      t ^ 2 * flatCoupledDeformationGauge e c b' ψ ζ (x₀ + t • y) := by
  have hk (k : Fin 4) :
      fderiv ℝ (fun y' ↦ (t • b' (x₀ + t • y')) (fun _ ↦ e k)) y (e k) =
        t ^ 2 * fderiv ℝ (fun w ↦ b' w (fun _ ↦ e k)) (x₀ + t • y) (e k) := by
    have hfun : (fun y' ↦ (t • b' (x₀ + t • y')) (fun _ ↦ e k)) =
        t • fun y' ↦ (fun w ↦ b' w (fun _ ↦ e k)) (x₀ + t • y') := by
      ext y'
      simp
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply,
      fderiv_comp_add_smul (fun w ↦ b' w (fun _ ↦ e k)) x₀ t y]
    simp only [smul_apply, smul_eq_mul]
    ring
  simp only [flatCoupledDeformationGauge_def, hk, ← Finset.mul_sum]
  ring

/-! ### The curvature and Dirac rows on the gauge directions -/

section Complex

variable [FiniteDimensional ℂ W] (hkl : 2 + 2 = finrank ℝ V)

variable (o ρ) in
/-- *The curvature row vanishes on the gauge directions*: wherever {lean}`f` has symmetric second
derivative, in particular wherever it is $`C^2`, the linearized curvature equation at {lean}`ψ`
vanishes on $`d_0 f = (-df, i f \psi)`, since $`d\, d f = 0` and $`q'(\psi, i f \psi) = 0`. -/
theorem flatDeformationCurvature_neg_differentialOneForm_flatGaugeSpinor
    (ψ : V → positiveHalfSpinors o ρ) (hf : IsSymmSndFDerivAt ℝ f y) :
    flatDeformationCurvature o ρ hkl (-differentialOneForm ℝ f) ψ (flatGaugeSpinor f ψ) y = 0 := by
  rw [flatDeformationCurvature_def, extDeriv_neg, extDeriv_differentialOneForm_apply_eq_zero hf,
    flatGaugeSpinor_apply, quadraticTwoFormPolar_smul_self]
  simp

end Complex

/-- The derivative of the spinor field $`i f \psi` along {lean}`v`:
$`i(df(v)\, \psi + f\, d\psi(v))`. -/
private theorem fderiv_coe_flatGaugeSpinor_apply {ψ : V → positiveHalfSpinors o ρ}
    (hf : DifferentiableAt ℝ f y) (hψ : DifferentiableAt ℝ (fun y' ↦ (ψ y' : W)) y) (v : V) :
    fderiv ℝ (fun y' ↦ (flatGaugeSpinor f ψ y' : W)) y v =
      ((fderiv ℝ f y v : ℂ) * I) • (ψ y : W) +
        ((f y : ℂ) * I) • fderiv ℝ (fun y' ↦ (ψ y' : W)) y v := by
  have hc : HasFDerivAt (fun y' ↦ (f y' : ℂ) * I)
      ((ofRealCLM.comp (fderiv ℝ f y)).smulRight I) y := by
    refine ((ofRealCLM.hasFDerivAt.comp y hf.hasFDerivAt).mul_const I).congr_fderiv ?_
    ext v
    simp [mul_comm]
  have hfun : (fun y' ↦ (flatGaugeSpinor f ψ y' : W)) =
      (fun y' ↦ (f y' : ℂ) * I) • fun y' ↦ (ψ y' : W) :=
    funext fun y' ↦ by rw [coe_flatGaugeSpinor, Pi.smul_apply']
  rw [hfun, (hc.smul hψ.hasFDerivAt).fderiv]
  simp [add_comm]

variable (e) in
/-- *The Dirac row on the gauge directions*: at a pair $`(b, \psi)`, the linearized Dirac equation
applied to $`d_0 f = (-df, i f \psi)` is $`i f D_b \psi`, wherever {lean}`f` and {lean}`ψ` are
differentiable. The derivatives of {lean}`f` cancel between the two variations. -/
theorem flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor
    (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) {ψ : V → positiveHalfSpinors o ρ} (hf : DifferentiableAt ℝ f y)
    (hψ : DifferentiableAt ℝ (fun y' ↦ (ψ y' : W)) y) :
    flatDeformationDirac e b (-differentialOneForm ℝ f) ψ (flatGaugeSpinor f ψ) y =
      ((f y : ℂ) * I) • flatDirac ρ b (fun y' ↦ (ψ y' : W)) y := by
  rw [flatDeformationDirac_def, flatDirac_eq_sum ρ e, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fderiv_coe_flatGaugeSpinor_apply hf hψ, coe_flatGaugeSpinor, covariantDeriv_apply,
    ← LinearMap.map_smul (ρ (ι Q (e k)))]
  congr 1
  simp only [Pi.neg_apply, neg_apply, differentialOneForm_apply,
    ofReal_neg, smul_add, smul_smul, ← Complex.coe_smul]
  module

variable (e) in
/-- *$`d_1 d_0 = 0` in the Dirac row*: at a solution $`D_b \psi = 0` of the flat Dirac equation, the
linearized Dirac equation vanishes on the infinitesimal gauge directions. -/
theorem flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor_eq_zero
    (b : V → V [⋀^Fin 1]→L[ℝ] ℝ) {ψ : V → positiveHalfSpinors o ρ} (hf : DifferentiableAt ℝ f y)
    (hψ : DifferentiableAt ℝ (fun y' ↦ (ψ y' : W)) y)
    (hD : flatDirac ρ b (fun y' ↦ (ψ y' : W)) y = 0) :
    flatDeformationDirac e b (-differentialOneForm ℝ f) ψ (flatGaugeSpinor f ψ) y = 0 := by
  rw [flatDeformationDirac_neg_differentialOneForm_flatGaugeSpinor e b hf hψ, hD, smul_zero]

/-! ### The gauge-fixing row is the formal adjoint of the gauge action -/

section Adjoint

/-- $`f(d_0)\cdot(b', \zeta)` is the coefficient pairing of $`d_0 f` with $`(b', \zeta)` plus the
divergence $`\sum_k \partial_k (f\, b'(e_k))`. -/
private theorem mul_flatDeformationGauge_eq {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {ψ ζ : V → positiveHalfSpinors o ρ} (hf : DifferentiableAt ℝ f y)
    (hb' : DifferentiableAt ℝ b' y) :
    f y * flatDeformationGauge e b' ψ ζ y =
      ∑ k, (-differentialOneForm ℝ f) y (fun _ ↦ e k) * b' y (fun _ ↦ e k) +
        (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re / 4 +
        ∑ k, fderiv ℝ (fun w ↦ f w * b' w (fun _ ↦ e k)) y (e k) := by
  have hbk (k : Fin 4) : DifferentiableAt ℝ (fun w ↦ b' w (fun _ ↦ e k)) y :=
    ((ContinuousAlternatingMap.apply ℝ V ℝ fun _ ↦ e k).differentiableAt.comp y hb' :)
  have hinner : (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re =
      f y * (⟪I • (ψ y : W), (ζ y : W)⟫_ℂ).re := by
    rw [coe_flatGaugeSpinor, mul_smul, inner_smul_left, conj_ofReal, re_ofReal_mul]
  simp only [flatDeformationGauge_def, hinner, Pi.neg_apply, neg_apply,
    differentialOneForm_apply, fderiv_fun_mul hf (hbk _), add_apply,
    smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    neg_mul, Finset.sum_neg_distrib]
  have hcomm : ∑ k, b' y (fun _ ↦ e k) * fderiv ℝ f y (e k) =
      ∑ k, fderiv ℝ f y (e k) * b' y (fun _ ↦ e k) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, mul_add, Finset.mul_sum]
  ring

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

/-- *The gauge-fixing row is the formal adjoint of the infinitesimal gauge action*:
$`\int f\, d_0^*(b', \zeta) = \int \langle d_0 f, (b', \zeta)\rangle` for a compactly supported
$`C^1` phase {lean}`f` and a $`C^1` connection variation {lean}`b'`, where
$`d_0 f = (-df, i f \psi)` and the pairing is the coefficient metric
$`\sum_k b_1(e_k)\, b_2(e_k) + \operatorname{Re}\langle \zeta_1, \zeta_2\rangle / 4`. When
$`f(d_0)\cdot(b', \zeta)` is not integrable, both integrals vanish. -/
theorem integral_mul_flatDeformationGauge {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    (ψ ζ : V → positiveHalfSpinors o ρ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hb' : ContDiff ℝ 1 b') :
    ∫ y, f y * flatDeformationGauge e b' ψ ζ y ∂μ =
      ∫ y, (∑ k, (-differentialOneForm ℝ f) y (fun _ ↦ e k) * b' y (fun _ ↦ e k) +
        (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re / 4) ∂μ := by
  have hg (k : Fin 4) : ContDiff ℝ 1 fun w ↦ f w * b' w (fun _ ↦ e k) :=
    hf.mul ((ContinuousAlternatingMap.apply ℝ V ℝ fun _ ↦ e k).contDiff.comp hb' :)
  have hgc (k : Fin 4) : HasCompactSupport fun w ↦ f w * b' w (fun _ ↦ e k) := hfc.mul_right
  have hdiv : Integrable (fun y ↦ ∑ k, fderiv ℝ (fun w ↦ f w * b' w (fun _ ↦ e k)) y (e k)) μ :=
    integrable_finsetSum _ fun k _ ↦
      integrable_fderiv_apply_of_hasCompactSupport (hg k) (hgc k) (e k)
  have hdiv₀ : ∫ y, ∑ k, fderiv ℝ (fun w ↦ f w * b' w (fun _ ↦ e k)) y (e k) ∂μ = 0 := by
    rw [integral_finsetSum _ fun k _ ↦
      integrable_fderiv_apply_of_hasCompactSupport (hg k) (hgc k) (e k)]
    exact Finset.sum_eq_zero fun k _ ↦
      integral_fderiv_apply_eq_zero_of_hasCompactSupport (hg k) (hgc k) (e k)
  have h (y : V) : f y * flatDeformationGauge e b' ψ ζ y =
      (∑ k, (-differentialOneForm ℝ f) y (fun _ ↦ e k) * b' y (fun _ ↦ e k) +
        (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re / 4) +
        ∑ k, fderiv ℝ (fun w ↦ f w * b' w (fun _ ↦ e k)) y (e k) :=
    mul_flatDeformationGauge_eq (hf.differentiable one_ne_zero y)
      (hb'.differentiable one_ne_zero y)
  simp_rw [h]
  by_cases hmain : Integrable (fun y ↦ ∑ k, (-differentialOneForm ℝ f) y (fun _ ↦ e k) *
      b' y (fun _ ↦ e k) + (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re / 4) μ
  · rw [integral_add hmain hdiv, hdiv₀, add_zero]
  · rw [integral_undef hmain, integral_undef]
    intro hn
    exact hmain ((hn.sub hdiv).congr (ae_of_all _ fun y ↦ by simp))

/-- *The gauge-fixing row at coupling {lean}`c` is the formal adjoint of the infinitesimal gauge
action* for the coefficient metric $`|b'|^2 + c |\zeta|^2 / 4`: for a compactly supported $`C^1`
phase {lean}`f` and a $`C^1` connection variation {lean}`b'`,
$`\int f\, d_{0,c}^*(b', \zeta) = \int \left(\sum_k (-df)(e_k)\, b'(e_k) + c \operatorname{Re}\langle i f \psi, \zeta\rangle / 4\right)`,
where $`d_0 f = (-df, i f \psi)`. When $`f(d_0),c\cdot(b', \zeta)` is not integrable, both integrals
vanish. -/
theorem integral_mul_flatCoupledDeformationGauge (c : ℝ) {b' : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    (ψ ζ : V → positiveHalfSpinors o ρ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hb' : ContDiff ℝ 1 b') :
    ∫ y, f y * flatCoupledDeformationGauge e c b' ψ ζ y ∂μ =
      ∫ y, (∑ k, (-differentialOneForm ℝ f) y (fun _ ↦ e k) * b' y (fun _ ↦ e k) +
        c * (⟪(flatGaugeSpinor f ψ y : W), (ζ y : W)⟫_ℂ).re / 4) ∂μ := by
  simp_rw [flatCoupledDeformationGauge_eq_flatDeformationGauge_smul]
  rw [integral_mul_flatDeformationGauge ψ (c • ζ) hf hfc hb']
  simp_rw [Pi.smul_apply, Submodule.coe_smul_of_tower, re_inner_real_smul_right]

end Adjoint

/-! ### Comparison with the infinitesimal gauge action on the plane -/

section Plane

omit [Fact (finrank ℝ V = 4)] in
/-- *The connection part of a pulled-back gauge action*: for a phase {lean}`φ` on the plane,
differentiable at the normal coordinate of {lean}`y`, the connection variation
$`-d (\varphi \circ z)` of the pulled-back phase is the normal connection of the plane gauge
direction {lean}`TauCeti.Vortex.gaugeDirection x φ`, whose connection part $`-d\varphi` does not
depend on {lean}`x`. -/
theorem neg_differentialOneForm_comp_normalCoord (x : ℂ → EuclideanSpace ℝ (Fin 4)) {φ : ℂ → ℝ}
    (hφ : DifferentiableAt ℝ φ (normalCoord e y)) :
    -differentialOneForm ℝ (φ ∘ normalCoord e) y =
      normalConnection e (Vortex.gaugeDirection x φ) y := by
  ext v
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hz : normalCoord e (v 0) = ⟪e 2, v 0⟫ • (1 : ℂ) + ⟪e 3, v 0⟫ • I := by
    apply Complex.ext <;> simp
  rw [hv, normalConnection_apply, normalCoord_re, normalCoord_im,
    Vortex.gaugeDirection_apply_zero, Vortex.gaugeDirection_apply_one,
    neg_apply, differentialOneForm_apply, Function.comp_def,
    fderiv_comp_normalCoord_apply hφ, hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- *The spinor part of a pulled-back gauge action*: at the pullback $`\alpha_x u_0` of the section
of a plane field {lean}`x`, the spinor variation $`i (\varphi \circ z) \alpha_x u_0` of the
pulled-back phase is the normal spinor of the plane gauge direction
{lean}`TauCeti.Vortex.gaugeDirection x φ`, whose section is $`i \varphi \alpha_x`. -/
theorem flatGaugeSpinor_comp_normalCoord (u₀ : positiveHalfSpinors o ρ)
    (x : ℂ → EuclideanSpace ℝ (Fin 4)) (φ : ℂ → ℝ) (y : V) :
    flatGaugeSpinor (φ ∘ normalCoord e) (normalModelSpinor e u₀ x 0) y =
      normalModelSpinor e u₀ (Vortex.gaugeDirection x φ) 0 y := by
  have hα (z : ℂ) : Vortex.sectionValue (Vortex.gaugeDirection x φ) z =
      ((φ z : ℂ) * I) * Vortex.sectionValue x z := by
    simp only [Vortex.sectionValue_apply, Vortex.gaugeDirection_apply_two,
      Vortex.gaugeDirection_apply_three]
    push_cast
    linear_combination (-2 * (φ z : ℂ) * (x z 3 : ℂ)) * I_sq
  rw [flatGaugeSpinor_apply, normalModelSpinor_zero_right, normalModelSpinor_zero_right, smul_smul,
    hα, Function.comp_apply]

/-- *The gauge Laplacian of a pulled-back phase is the plane gauge Laplacian*: at the pullback
$`(b_x, \alpha_x u_0)` of a plane field {lean}`x`, the gauge-fixing row of the infinitesimal gauge
action of a phase {lean}`φ` pulled back along the normal coordinate $`z` is the gauge-fixing row
{lean}`TauCeti.Vortex.gaugeAdjoint x` of the plane gauge direction
{lean}`TauCeti.Vortex.gaugeDirection x φ`, at $`z`. -/
theorem flatDeformationGauge_neg_differentialOneForm_comp_normalCoord [FiniteDimensional ℂ W]
    {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1)
    (h₂ : J (e 2) = e 3) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
    (hu₀₁ : ‖u₀‖ = 1) (x : ℂ → EuclideanSpace ℝ (Fin 4)) {φ : ℂ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 (normalCoord e y), DifferentiableAt ℝ φ z)
    (hd : DifferentiableAt ℝ (Vortex.gaugeDirection x φ) (normalCoord e y)) :
    flatDeformationGauge e (-differentialOneForm ℝ (φ ∘ normalCoord e))
        (normalModelSpinor e u₀ x 0)
        (flatGaugeSpinor (φ ∘ normalCoord e) (normalModelSpinor e u₀ x 0)) y =
      Vortex.gaugeAdjoint x (Vortex.gaugeDirection x φ) (normalCoord e y) := by
  have hb : -differentialOneForm ℝ (φ ∘ normalCoord e) =ᶠ[𝓝 y]
      normalModelConnection e (Vortex.gaugeDirection x φ) 0 := by
    filter_upwards [(normalCoord e).continuous.tendsto y |>.eventually hφ] with y' hy'
    rw [Pi.neg_apply, normalModelConnection_zero_right,
      neg_differentialOneForm_comp_normalCoord x hy']
  have hζ : flatGaugeSpinor (φ ∘ normalCoord e) (normalModelSpinor e u₀ x 0) =
      normalModelSpinor e u₀ (Vortex.gaugeDirection x φ) 0 :=
    funext (flatGaugeSpinor_comp_normalCoord u₀ x φ)
  rw [← flatDeformationGauge_normalModel (η := 0) hQ h₀ h₂ hρ hu₀ x hu₀₁ hd
      (differentiableAt_const 0),
    flatDeformationGauge_def, flatDeformationGauge_def, hζ]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbk : (fun y' ↦ (-differentialOneForm ℝ (φ ∘ normalCoord e)) y' (fun _ ↦ e k)) =ᶠ[𝓝 y]
      fun y' ↦ normalModelConnection e (Vortex.gaugeDirection x φ) 0 y' (fun _ ↦ e k) :=
    hb.mono fun _ h ↦ congrArg (fun b : V [⋀^Fin 1]→L[ℝ] ℝ ↦ b fun _ ↦ e k) h
  rw [hbk.fderiv_eq]

end Plane

end TauCeti.SeibergWitten
