/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Dilation.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.PDE.Vortex.Gauge.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Dilation
import scripts.DocRoles

set_option doc.verso true

/-!
# The deformation complex of the plane vortex equation at every coupling

A field $`x = (b_1, b_2, p, q)` represents the connection $`a = i (b_1 \, ds + b_2 \, dt)` and the
section $`\alpha = 2 (p + i q)`. The plane vortex equation with coupling $`c` is
$`\bar\partial_a \alpha = 0`, $`* i F_a = c (1 - |\alpha|^2) / 8`
({forward_lean}`TauCeti.Vortex.coupledEquation c`). It arises at $`c = 2 r` on the normal plane of a
pseudoholomorphic curve, before the dilation $`w = \sqrt{2 r} z` normalizes the coupling to one. At
coupling $`c` the natural metric on variations $`(\delta b, \delta\alpha)` is the coefficient metric
$`|\delta b|^2 + c |\delta\alpha|^2 / 4` ({forward_lean}`TauCeti.Vortex.coupledMetric c`), which at
$`c = 2 r = \lambda^2` is the metric $`|b|^2 + \lambda^2 |\zeta|^2 / 4` of the gauge slice of
Taubes's gluing construction. For $`c = 1` it is the Euclidean metric of the field coordinates.

The gauge-fixed linearization at coupling $`c`
({forward_lean}`TauCeti.Vortex.coupledGaugeFixedOperator c`) has gauge-fixing row
$`d_0^{*_c} y = \partial_1 y_0 + \partial_2 y_1 + c (p y_3 - q y_2)` and the three rows of the
linearized coupled equation. This file proves that it is the gauge-fixed operator of a deformation
complex for that metric:

* $`d_0^{*_c}` is the formal $`L^2` adjoint of the infinitesimal gauge action
  $`d_0 f = (-\partial_1 f, -\partial_2 f, -q f, p f)` ({name}`TauCeti.Vortex.gaugeDirection`) for
  the coefficient metric at coupling $`c`: $`\int f \, d_0^{*_c} y = \int \langle d_0 f, y\rangle_c`
  ({forward}`TauCeti.Vortex.integral_mul_coupledGaugeFixedOperator_apply_zero`), from the pointwise
  Green identity {forward}`TauCeti.Vortex.mul_coupledGaugeFixedOperator_apply_zero_eq`;
* the linearized coupled equation kills the gauge directions at a solution, $`d_1 d_0 = 0`, and
  $`d_0^{*_c} d_0` is the gauge Laplacian $`-\Delta + c |\alpha|^2 / 4`
  ({forward}`TauCeti.Vortex.coupledGaugeFixedOperator_gaugeDirection`,
  {forward}`TauCeti.Vortex.coupledGaugeFixedOperator_gaugeDirection_of_coupledEquation_eq_zero`).

Under the dilation $`z \mapsto t z` ({name}`TauCeti.Vortex.dilateField`) the coefficient metric at
coupling $`t^2 c` of two pulled-back variations is $`t^2` times the metric at coupling $`c`
({forward}`TauCeti.Vortex.coupledMetric_dilateField`). This is the same factor $`t^2` by which the
gauge row scales ({name}`TauCeti.Vortex.coupledGaugeFixedOperator_dilateField`), so the adjoint
identities at the couplings $`c` and $`t^2 c` correspond under the dilation. For $`c = 1` these are
the identities {name}`TauCeti.Vortex.integral_mul_gaugeAdjoint`,
{name}`TauCeti.Vortex.linearizedEquation_gaugeDirection` and
{name}`TauCeti.Vortex.gaugeAdjoint_gaugeDirection` of the normalized equation.

*The formal adjoint.* For the coefficient metric at coupling $`c` on the variations and on the
target $`\mathbb{R} \oplus \mathbb{R} \oplus \mathbb{C}` alike, the whole operator $`L_c` has the
formal adjoint $`L_c^\dagger` ({forward_lean}`TauCeti.Vortex.coupledGaugeFixedAdjoint c`):
$`\int \langle L_c y, \eta\rangle_c = \int \langle y, L_c^\dagger \eta\rangle_c`
({forward}`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedOperator`), from the pointwise
Green identity {forward}`TauCeti.Vortex.coupledMetric_coupledGaugeFixedOperator_eq`. It is the
normalized adjoint $`L_x^*` ({name}`TauCeti.Vortex.gaugeFixedAdjoint`) with the factor $`c` on the
section values in its two connection rows, and it is $`L_x^*` at $`c = 1`. These are the metrics for
which the dilation acts by constant factors: the adjoint at the dilated field and coupling $`t^2 c`
has the row weights $`(t^2, t^2, t, t)` of the operator
({forward}`TauCeti.Vortex.coupledGaugeFixedAdjoint_dilateField`). With the change of area $`t^{-2}`
of the plane, the $`L^2` pairing of dilated variations for the metric at coupling $`t^2 c` is the
pairing before dilation at coupling $`c`
({forward}`TauCeti.Vortex.integral_coupledMetric_dilateField`), while the $`L^2` pairings of the
images under $`L_c` and $`L_c^\dagger` acquire the factor $`t^2`
({forward}`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedOperator_dilateField`,
{forward}`TauCeti.Vortex.integral_coupledMetric_coupledGaugeFixedAdjoint_dilateField`). At $`c = 1`
and $`t^2 = 2 r` these compare the gauge-fixed operator of the coupled equation and its adjoint in
the physical coordinate, in the $`L^2` norms of the gauge slice, with those of the plane vortex.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory
open scoped Laplacian RealInnerProductSpace

/-! ### The coefficient metric at coupling $`c` -/

/-- *The coefficient metric at coupling {lean}`c`* on variations
$`u = (\delta b_1, \delta b_2, \delta p, \delta q)` of a vortex field:
$`\langle u, v\rangle_c = u_0 v_0 + u_1 v_1 + c (u_2 v_2 + u_3 v_3)`, that is
$`|\delta b|^2 + c |\delta\alpha|^2 / 4` for the section $`\alpha = 2 (p + i q)`. For $`c = 1` it is
the Euclidean inner product ({forward}`coupledMetric_one`), and for $`c > 0` it is positive definite
({forward}`coupledMetric_apply_self_pos`). The gauge-fixing row of
{lean}`coupledGaugeFixedOperator c` is the formal adjoint of the gauge action for this metric
({forward}`integral_mul_coupledGaugeFixedOperator_apply_zero`). -/
def coupledMetric (c : ℝ) : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 0 + u 1 * v 1 + c * (u 2 * v 2 + u 3 * v 3))
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

/-- The defining formula of {name}`coupledMetric`. -/
@[simp]
theorem coupledMetric_apply (c : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    coupledMetric c u v = u 0 * v 0 + u 1 * v 1 + c * (u 2 * v 2 + u 3 * v 3) :=
  (rfl)

/-- The coefficient metric at coupling {lean}`c` is the Euclidean inner product corrected on the
section components. -/
theorem coupledMetric_apply_eq_inner_add (c : ℝ) (u v : EuclideanSpace ℝ (Fin 4)) :
    coupledMetric c u v = ⟪u, v⟫ + (c - 1) * (u 2 * v 2 + u 3 * v 3) := by
  simp only [coupledMetric_apply, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply,
    conj_trivial]
  ring

/-- At coupling one the coefficient metric is the Euclidean inner product. -/
theorem coupledMetric_one (u v : EuclideanSpace ℝ (Fin 4)) : coupledMetric 1 u v = ⟪u, v⟫ := by
  rw [coupledMetric_apply_eq_inner_add, sub_self, zero_mul, add_zero]

/-- The coefficient metric is symmetric. -/
theorem coupledMetric_isSymm (c : ℝ) : (coupledMetric c).IsSymm :=
  ⟨fun u v ↦ by simp only [coupledMetric_apply]; ring⟩

/-- The coefficient metric at coupling {lean}`c` dominates {lean}`min 1 c` times the squared
Euclidean norm. -/
theorem min_mul_norm_sq_le_coupledMetric_apply_self (c : ℝ) (u : EuclideanSpace ℝ (Fin 4)) :
    min 1 c * ‖u‖ ^ 2 ≤ coupledMetric c u u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, coupledMetric_apply]
  have h₁ : min 1 c ≤ 1 := min_le_left 1 c
  have h₂ : min 1 c ≤ c := min_le_right 1 c
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 0)),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (u 1)),
    mul_le_mul_of_nonneg_right h₂ (add_nonneg (sq_nonneg (u 2)) (sq_nonneg (u 3)))]

/-- For positive coupling the coefficient metric is positive definite. -/
theorem coupledMetric_apply_self_pos {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ≠ 0) : 0 < coupledMetric c u u :=
  (mul_pos (lt_min one_pos hc) (pow_pos (norm_pos_iff.2 hu) 2)).trans_le
    (min_mul_norm_sq_le_coupledMetric_apply_self c u)

/-- *The dilation factor of the coefficient metric.* For variations pulled back by the dilation
$`z \mapsto t z`, the coefficient metric at coupling $`t^2 c` is $`t^2` times the coefficient metric
at coupling {lean}`c` at the dilated point: the connection components acquire the factor {lean}`t`
and the section components the coupling factor $`t^2`. -/
theorem coupledMetric_dilateField (c t : ℝ) (u v : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    coupledMetric (t ^ 2 * c) (dilateField t u z) (dilateField t v z) =
      t ^ 2 * coupledMetric c (u (t • z)) (v (t • z)) := by
  simp only [coupledMetric_apply, dilateField_apply, real_smul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-! ### The gauge-fixing row is the adjoint of the gauge action -/

/-- The gauge-fixing row of the coupled gauge-fixed operator:
$`d_0^{*_c} y = \partial_1 y_0 + \partial_2 y_1 + c (p y_3 - q y_2)`. -/
theorem coupledGaugeFixedOperator_apply_zero (c : ℝ) (x y : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : coupledGaugeFixedOperator c x y z 0 =
      fderiv ℝ (fun w ↦ y w 0) z 1 + fderiv ℝ (fun w ↦ y w 1) z I +
        c * (x z 2 * y z 3 - x z 3 * y z 2) := by
  simp only [coupledGaugeFixedOperator_apply, PiLp.add_apply, gaugeFixedOperator_apply_zero,
    gaugeAdjoint_def, Matrix.cons_val_zero]
  ring

/-- *The pointwise Green identity for the coupled gauge-fixing row*: $`f \, d_0^{*_c} y` is the
coefficient metric $`\langle d_0 f, y\rangle_c` plus the divergence
$`\partial_1 (f y_0) + \partial_2 (f y_1)`. -/
theorem mul_coupledGaugeFixedOperator_apply_zero_eq (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hf : DifferentiableAt ℝ f z) :
    f z * coupledGaugeFixedOperator c x y z 0 = coupledMetric c (gaugeDirection x f z) (y z) +
      fderiv ℝ (fun w ↦ f w * y w 0) z 1 + fderiv ℝ (fun w ↦ f w * y w 1) z I := by
  have h := mul_gaugeAdjoint_eq (x := x) hy hf
  rw [gaugeAdjoint_def] at h
  rw [coupledGaugeFixedOperator_apply_zero, coupledMetric_apply_eq_inner_add]
  simp only [gaugeDirection_apply_two, gaugeDirection_apply_three]
  linear_combination h

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- *$`d_0^{*_c}` is the formal adjoint of the gauge action for the coefficient metric at coupling
{lean}`c`, for integrable data*: $`\int f \, d_0^{*_c} y = \int \langle d_0 f, y\rangle_c` for a
field {lean}`x`, a differentiable variation {lean}`y` and a differentiable phase {lean}`f` such that
the currents $`f y_0`, $`f y_1` and their derivatives $`\partial_1 (f y_0)`, $`\partial_2 (f y_1)`
are integrable. When $`f \, d_0^{*_c} y` is not integrable, both integrals are zero. -/
theorem integral_mul_coupledGaugeFixedOperator_apply_zero_of_integrable (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : Differentiable ℝ y) (hf : Differentiable ℝ f)
    (h₀ : Integrable (fun z ↦ f z * y z 0) μ) (h₁ : Integrable (fun z ↦ f z * y z 1) μ)
    (h₀' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 0) z 1) μ)
    (h₁' : Integrable (fun z ↦ fderiv ℝ (fun w ↦ f w * y w 1) z I) μ) :
    ∫ z, f z * coupledGaugeFixedOperator c x y z 0 ∂μ =
      ∫ z, coupledMetric c (gaugeDirection x f z) (y z) ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_integrable hy hf h₀ h₁ h₀' h₁' fun z ↦
    mul_coupledGaugeFixedOperator_apply_zero_eq c (hy z) (hf z)

/-- *$`d_0^{*_c}` is the formal adjoint of the gauge action for the coefficient metric at coupling
{lean}`c`*: $`\int f \, d_0^{*_c} y = \int \langle d_0 f, y\rangle_c` for a field {lean}`x`, a
$`C^1` variation {lean}`y` and a compactly supported $`C^1` phase {lean}`f`. At $`c = 1` this is
{name}`integral_mul_gaugeAdjoint`.
-/
theorem integral_mul_coupledGaugeFixedOperator_apply_zero (c : ℝ)
    {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ}
    (hy : ContDiff ℝ 1 y) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∫ z, f z * coupledGaugeFixedOperator c x y z 0 ∂μ =
      ∫ z, coupledMetric c (gaugeDirection x f z) (y z) ∂μ :=
  integral_eq_of_eq_add_fderiv_mul_of_hasCompactSupport hy hf hfc fun z ↦
    mul_coupledGaugeFixedOperator_apply_zero_eq c (hy.differentiable one_ne_zero z)
      (hf.differentiable one_ne_zero z)

/-! ### The deformation complex -/

/-- *The coupled gauge-fixed operator on gauge directions.* At a field {lean}`x` with differentiable
section components, the gauge-fixing row of $`d_0 f` is the gauge Laplacian
$`-\Delta f + c (p^2 + q^2) f = -\Delta f + c |\alpha|^2 f / 4`, the curvature row vanishes, and the
two $`\bar\partial` rows are {lean}`f` times the $`\bar\partial` defects of the coupled equation. -/
theorem coupledGaugeFixedOperator_gaugeDirection (c : ℝ) {x : ℂ → EuclideanSpace ℝ (Fin 4)}
    {f : ℂ → ℝ} {z : ℂ} (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z)
    (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z) (hf : ContDiffAt ℝ 2 f z) :
    coupledGaugeFixedOperator c x (gaugeDirection x f) z =
      !₂[-Δ f z + c * (x z 2 ^ 2 + x z 3 ^ 2) * f z, 0, -f z * coupledEquation c x z 2,
        f z * coupledEquation c x z 1] := by
  have hΔ := gaugeAdjoint_gaugeDirection x hf
  have hL := linearizedEquation_gaugeDirection hp hq hf
  have hL₀ := congrArg (· 0) hL
  have hL₁ := congrArg (· 1) hL
  have hL₂ := congrArg (· 2) hL
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hL₀ hL₁ hL₂
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, coupledGaugeFixedOperator_apply,
      PiLp.add_apply, gaugeFixedOperator_apply_zero, gaugeFixedOperator_apply_one,
      gaugeFixedOperator_apply_two, gaugeFixedOperator_apply_three, hΔ, hL₀, hL₁, hL₂,
      gaugeDirection_apply_two, gaugeDirection_apply_three, coupledEquation_apply_one,
      coupledEquation_apply_two, equation_apply_one, equation_apply_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- *$`d_1 d_0 = 0` at a solution of the coupled equation.* At a point where the coupled vortex
equation holds, the coupled gauge-fixed operator sends the gauge direction $`d_0 f` to the gauge
Laplacian $`(-\Delta f + c (p^2 + q^2) f, 0, 0, 0)`: the gauge directions lie in the kernel of the
linearized coupled equation. -/
theorem coupledGaugeFixedOperator_gaugeDirection_of_coupledEquation_eq_zero (c : ℝ)
    {x : ℂ → EuclideanSpace ℝ (Fin 4)} {f : ℂ → ℝ} {z : ℂ}
    (hp : DifferentiableAt ℝ (fun w ↦ x w 2) z) (hq : DifferentiableAt ℝ (fun w ↦ x w 3) z)
    (hf : ContDiffAt ℝ 2 f z) (hsol : coupledEquation c x z = 0) :
    coupledGaugeFixedOperator c x (gaugeDirection x f) z =
      !₂[-Δ f z + c * (x z 2 ^ 2 + x z 3 ^ 2) * f z, 0, 0, 0] := by
  rw [coupledGaugeFixedOperator_gaugeDirection c hp hq hf, hsol]
  simp

/-! ### The formal adjoint of the coupled gauge-fixed operator -/

/-- *The formal adjoint of the coupled gauge-fixed operator.* At coupling {lean}`c` the gauge-fixed
operator $`L_c = \operatorname{coupledGaugeFixedOperator}(c, x)` is formally adjoint to
$`L_c^\dagger` for the coefficient metric at coupling {lean}`c` ({lean}`coupledMetric c`) on the
variations and on the target $`\mathbb{R} \oplus \mathbb{R} \oplus \mathbb{C}` alike:
$`\int \langle L_c y, \eta\rangle_c = \int \langle y, L_c^\dagger \eta\rangle_c`
({forward}`integral_coupledMetric_coupledGaugeFixedOperator`). It is the adjoint $`L_x^*` of the
normalized operator ({name}`gaugeFixedAdjoint`) with the coupling factor {lean}`c` on the section
values in its two connection rows:

$`L_c^\dagger \eta = (-\partial_1\eta_0 - \partial_2\eta_1 + c (p \eta_3 - q \eta_2), \partial_1\eta_1 - \partial_2\eta_0 - c (p \eta_2 + q \eta_3), (L_x^* \eta)_2, (L_x^* \eta)_3)`.

These metrics are the ones that the dilation $`z \mapsto t z` scales by the constant $`t^2`
({name}`coupledMetric_dilateField`), so that the adjoints at the couplings {lean}`c` and $`t^2 c`
correspond ({forward}`coupledGaugeFixedAdjoint_dilateField`). -/
def coupledGaugeFixedAdjoint (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  gaugeFixedAdjoint x η z +
    !₂[(c - 1) * (x z 2 * η z 3 - x z 3 * η z 2),
      -((c - 1) * (x z 2 * η z 2 + x z 3 * η z 3)), 0, 0]

/-- The correction to the normalized adjoint consists of the coupling-dependent zeroth-order terms
of its two connection rows. -/
@[simp]
theorem coupledGaugeFixedAdjoint_apply (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    coupledGaugeFixedAdjoint c x η z = gaugeFixedAdjoint x η z +
      !₂[(c - 1) * (x z 2 * η z 3 - x z 3 * η z 2),
        -((c - 1) * (x z 2 * η z 2 + x z 3 * η z 3)), 0, 0] :=
  (rfl)

/-- At coupling one the formal adjoint is that of the normalized operator. -/
@[simp]
theorem coupledGaugeFixedAdjoint_one (x η : ℂ → EuclideanSpace ℝ (Fin 4)) :
    coupledGaugeFixedAdjoint 1 x η = gaugeFixedAdjoint x η := by
  ext z i
  fin_cases i <;> simp [coupledGaugeFixedAdjoint]

/-- The first connection row of the coupled adjoint:
$`(L_c^\dagger \eta)_0 = -\partial_1 \eta_0 - \partial_2 \eta_1 + c (p \eta_3 - q \eta_2)`. -/
theorem coupledGaugeFixedAdjoint_apply_zero (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : coupledGaugeFixedAdjoint c x η z 0 =
      -fderiv ℝ (fun w ↦ η w 0) z 1 - fderiv ℝ (fun w ↦ η w 1) z I +
        c * (x z 2 * η z 3 - x z 3 * η z 2) := by
  simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_zero,
    Matrix.cons_val_zero]
  ring

/-- The second connection row of the coupled adjoint:
$`(L_c^\dagger \eta)_1 = \partial_1 \eta_1 - \partial_2 \eta_0 - c (p \eta_2 + q \eta_3)`. -/
theorem coupledGaugeFixedAdjoint_apply_one (c : ℝ) (x η : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) : coupledGaugeFixedAdjoint c x η z 1 =
      -fderiv ℝ (fun w ↦ η w 0) z I + fderiv ℝ (fun w ↦ η w 1) z 1 -
        c * (x z 2 * η z 2 + x z 3 * η z 3) := by
  simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- *The pointwise Green identity for the coupled gauge-fixed operator*:
$`\langle L_c y, \eta\rangle_c - \langle y, L_c^\dagger \eta\rangle_c` is the divergence
$`\partial_1 V_1 + \partial_2 V_2` of the currents of the normalized Green identity, paired with
$`(\eta_0, \eta_1, c \eta_2, c \eta_3)`. -/
theorem coupledMetric_coupledGaugeFixedOperator_eq (c : ℝ)
    {x y η : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}
    (hy : DifferentiableAt ℝ y z) (hη : DifferentiableAt ℝ η z) :
    coupledMetric c (coupledGaugeFixedOperator c x y z) (η z) =
      coupledMetric c (y z) (coupledGaugeFixedAdjoint c x η z) +
      fderiv ℝ (fun w ↦ y w 0 * η w 0 - y w 1 * η w 1 + y w 2 * (c * η w 2) +
        y w 3 * (c * η w 3)) z 1 +
      fderiv ℝ (fun w ↦ y w 1 * η w 0 + y w 0 * η w 1 - y w 3 * (c * η w 2) +
        y w 2 * (c * η w 3)) z I := by
  have hyi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ y w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hy :)
  have hηi (i : Fin 4) : DifferentiableAt ℝ (fun w ↦ η w i) z :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z hη :)
  simp (disch := fun_prop) [coupledMetric_apply, fderiv_fun_mul, fderiv_fun_add,
    fderiv_fun_sub]
  ring

/-- *$`L_c^\dagger` is the formal adjoint of the coupled gauge-fixed operator* for the coefficient
metric at coupling {lean}`c`:
$`\int \langle L_c y, \eta\rangle_c = \int \langle y, L_c^\dagger \eta\rangle_c` for a field
{lean}`x` and $`C^1` fields {lean}`y`, {lean}`η`, one of which is compactly supported. At $`c = 1`
this is {name}`integral_inner_gaugeFixedOperator`.
-/
theorem integral_coupledMetric_coupledGaugeFixedOperator (c : ℝ)
    {x y η : ℂ → EuclideanSpace ℝ (Fin 4)} (hy : ContDiff ℝ 1 y) (hη : ContDiff ℝ 1 η)
    (hc : HasCompactSupport y ∨ HasCompactSupport η) :
    ∫ z, coupledMetric c (coupledGaugeFixedOperator c x y z) (η z) ∂μ =
      ∫ z, coupledMetric c (y z) (coupledGaugeFixedAdjoint c x η z) ∂μ := by
  -- The Green identity at coupling `c` is the normalized one for `y` and `(η₀, η₁, c η₂, c η₃)`.
  set ηc : ℂ → EuclideanSpace ℝ (Fin 4) := fun w ↦ !₂[η w 0, η w 1, c * η w 2, c * η w 3]
  have hηi (i : Fin 4) : ContDiff ℝ 1 fun w ↦ η w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη :)
  have hηc : ContDiff ℝ 1 ηc := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_
    fin_cases i
    · simpa [ηc] using hηi 0
    · simpa [ηc] using hηi 1
    · simpa [ηc] using (hηi 2).const_smul c
    · simpa [ηc] using (hηi 3).const_smul c
  have hc' : HasCompactSupport y ∨ HasCompactSupport ηc :=
    hc.imp_right fun h ↦ h.mono fun w hw h0 ↦ hw (by simp [ηc, h0])
  refine integral_eq_of_eq_add_fderiv_pair_of_hasCompactSupport hy hηc hc' fun z ↦ ?_
  simpa [ηc] using coupledMetric_coupledGaugeFixedOperator_eq c (x := x)
    (hy.differentiable one_ne_zero z) (hη.differentiable one_ne_zero z)

/-! ### Dilation of the formal adjoint -/

/-- *The dilation law of the coupled adjoint.* Changing the coupling from {lean}`c` to $`t^2 c`, the
formal adjoint at the dilated field, applied to the dilated variation, has the row weights
$`(t^2, t^2, t, t)` of the operator itself ({name}`coupledGaugeFixedOperator_dilateField`). -/
theorem coupledGaugeFixedAdjoint_dilateField (c t : ℝ)
    (x η : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    coupledGaugeFixedAdjoint (t ^ 2 * c) (dilateField t x) (dilateField t η) z =
      !₂[t ^ 2 * coupledGaugeFixedAdjoint c x η (t • z) 0,
        t ^ 2 * coupledGaugeFixedAdjoint c x η (t • z) 1,
        t * coupledGaugeFixedAdjoint c x η (t • z) 2,
        t * coupledGaugeFixedAdjoint c x η (t • z) 3] := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp only [coupledGaugeFixedAdjoint_apply, PiLp.add_apply, gaugeFixedAdjoint_apply_zero,
      gaugeFixedAdjoint_apply_one, gaugeFixedAdjoint_apply_two, gaugeFixedAdjoint_apply_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    simp only [fderiv_dilateField_apply] <;>
    simp [dilateField_apply] <;> ring

/-- *The $`L^2` pullback factor of the coefficient metric.* For $`t \ne 0` the $`L^2` pairing of two
dilated variations for the coefficient metric at coupling $`t^2 c` equals the pairing of the
original variations at coupling {lean}`c`: the factor $`t^2` of {name}`coupledMetric_dilateField`
cancels the change of area $`t^{-2}` of the plane. -/
theorem integral_coupledMetric_dilateField (c : ℝ) {t : ℝ} (ht : t ≠ 0)
    (u v : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c) (dilateField t u z) (dilateField t v z) ∂μ =
      ∫ z, coupledMetric c (u z) (v z) ∂μ := by
  simp_rw [coupledMetric_dilateField]
  rw [integral_const_mul,
    Measure.integral_comp_real_smul_complex μ (fun z ↦ coupledMetric c (u z) (v z)) t, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 ht), one_mul]

/-- *The $`L^2` pullback factor in row-weight form.* Scaling both dilated variations by {lean}`t`
(the row weights $`(t^2, t^2, t, t)` of {name}`smul_dilateField_apply`) multiplies the pairing of
{name}`integral_coupledMetric_dilateField` by $`t^2`; at $`t = 0` both sides vanish. -/
theorem integral_coupledMetric_smul_dilateField (c t : ℝ) (u v : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c) (t • dilateField t u z) (t • dilateField t v z) ∂μ =
      t ^ 2 * ∫ z, coupledMetric c (u z) (v z) ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  simp_rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
  rw [integral_const_mul, integral_coupledMetric_dilateField c ht]

/-- *The $`L^2` pullback factor of the coupled gauge-fixed operator.* The $`L^2` pairing for the
coefficient metric at coupling $`t^2 c` of the coupled operator at the dilated field, applied to
dilated variations, is $`t^2` times the pairing at coupling {lean}`c` before dilation. -/
theorem integral_coupledMetric_coupledGaugeFixedOperator_dilateField (c t : ℝ)
    (x y w : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c)
        (coupledGaugeFixedOperator (t ^ 2 * c) (dilateField t x) (dilateField t y) z)
        (coupledGaugeFixedOperator (t ^ 2 * c) (dilateField t x) (dilateField t w) z) ∂μ =
      t ^ 2 * ∫ z, coupledMetric c (coupledGaugeFixedOperator c x y z)
        (coupledGaugeFixedOperator c x w z) ∂μ := by
  -- Fold the row weights `(t², t², t, t)` of the dilation law back into `t • dilateField t _ z`.
  simp_rw [coupledGaugeFixedOperator_dilateField, ← smul_dilateField_apply]
  exact integral_coupledMetric_smul_dilateField c t _ _

/-- *The $`L^2` pullback factor of the coupled adjoint.* The $`L^2` pairing for the coefficient
metric at coupling $`t^2 c` of the coupled adjoint at the dilated field, applied to dilated
variations, is $`t^2` times the pairing at coupling {lean}`c` before dilation. -/
theorem integral_coupledMetric_coupledGaugeFixedAdjoint_dilateField (c t : ℝ)
    (x η ζ : ℂ → EuclideanSpace ℝ (Fin 4)) :
    ∫ z, coupledMetric (t ^ 2 * c)
        (coupledGaugeFixedAdjoint (t ^ 2 * c) (dilateField t x) (dilateField t η) z)
        (coupledGaugeFixedAdjoint (t ^ 2 * c) (dilateField t x) (dilateField t ζ) z) ∂μ =
      t ^ 2 * ∫ z, coupledMetric c (coupledGaugeFixedAdjoint c x η z)
        (coupledGaugeFixedAdjoint c x ζ z) ∂μ := by
  -- Fold the row weights `(t², t², t, t)` of the dilation law back into `t • dilateField t _ z`.
  simp_rw [coupledGaugeFixedAdjoint_dilateField, ← smul_dilateField_apply]
  exact integral_coupledMetric_smul_dilateField c t _ _

end TauCeti.Vortex
