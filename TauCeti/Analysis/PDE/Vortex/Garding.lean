/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.Fixed
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy identity and Gårding inequality for the gauge-fixed vortex operator

In the coordinates of {name}`TauCeti.Vortex.gaugeFixedOperator`, a field $`x = (A_1, A_2, P, Q)` has
connection $`a = i (A_1 \, ds + A_2 \, dt)` and section $`\alpha = 2 (P + i Q)`, and a variation
$`y = (b_1, b_2, p, q)` has connection part $`b = b_1 ds + b_2 dt` and section part
$`\delta\alpha = 2 (p + i q)`. Write $`\varphi = \alpha / 2` and
$`\psi = \delta\alpha / 2 = p + i q`. In complex notation the gauge-fixed operator
$`L_x = d_0^* \oplus d_1` has its four rows, paired as two complex numbers, equal to

$`((\partial_1 + i \partial_2) \beta + i \varphi \operatorname{conj}(\psi), (\nabla_1 + i \nabla_2) \psi + i \operatorname{conj}(\beta) \varphi)`,
$`\beta = b_1 - i b_2`,

where $`\nabla = d + a` acts on $`\psi`.

This file proves the integrated Weitzenböck formula for $`L_x^* L_x` at an arbitrary $`C^1` field
({forward}`TauCeti.Vortex.integral_norm_sq_gaugeFixedOperator`): for a compactly supported $`C^2`
variation $`y`,

$`\int |L_x y|^2 = \int (|\nabla b|^2 + |\nabla_a \psi|^2) + \int V_x(y)`,

where the covariant gradient density is {forward}`TauCeti.Vortex.gaugeFixedGradientDensity` and the
zeroth-order potential ({forward}`TauCeti.Vortex.gaugeFixedPotential`) is

$`V_x(y) = |\varphi|^2 |y|^2 + \kappa |\psi|^2 + \operatorname{Im}((b_1 + i b_2) \operatorname{conj}(\psi) \partial_a \alpha)`,
$`\partial_a \alpha = \nabla_1 \alpha - i \nabla_2 \alpha`,

with $`\kappa = \partial_1 A_2 - \partial_2 A_1` the curvature coefficient
{name}`TauCeti.Vortex.curvature`. Pointwise, $`|L_x y|^2` differs from the integrand on the right by
two Jacobian determinants, of $`(b_1, b_2)` and of $`(q, p)`, and by the divergence of a current
linear in $`x` and quadratic in $`y`; both integrate to zero. The curvature and $`\partial_a \alpha`
enter when derivatives of $`y` are moved onto the field. At the vacuum the identity reduces to
$`\|L_0 y\|^2 = \|\nabla y\|^2 + \|y\|^2 / 4`
({name}`TauCeti.Vortex.integral_norm_sq_vacuumOperator`). It does not assume the vortex equation;
where the vortex equation holds the potential simplifies
({forward}`TauCeti.Vortex.gaugeFixedPotential_eq_of_equation_eq_zero`), which gives the energy
identity
{name (scope := "TauCeti.Analysis.PDE.Vortex.ExteriorEstimate")}`TauCeti.Vortex.integral_norm_sq_gaugeFixedOperator_of_equation_eq_zero`.

At the zero field the potential vanishes, and changing the sign of the last coordinate turns the
formal adjoint into the operator up to the signs of the coordinates, so their pointwise norms agree,
and $`\int \sum_j |\nabla \eta_j|^2 = \int |L_0^* \eta|^2` for the adjoint $`L_0^*` at the zero
field
({forward}`TauCeti.Vortex.integral_sum_norm_gradient_sq_eq_integral_norm_sq_gaugeFixedAdjoint_zero`):
the first-order part of $`L_x^*` controls the gradient.

At a vortex $`\kappa = -(1 - |\alpha|^2) / 8` and $`\bar\partial_a \alpha = 0`, so the potential is
$`|\varphi|^2 |b|^2 + ((12 |\varphi|^2 - 1) / 8) |\psi|^2` up to a cross term bounded by
$`|\nabla_1 \alpha| \, |y|^2`. When $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0` at infinity, the
potential therefore tends to the vacuum mass $`1 / 4`. For every $`a < 1 / 4` this gives a Gårding
inequality with a compact remainder
({forward}`TauCeti.Vortex.exists_integral_gaugeFixedGradientDensity_add_mul_integral_norm_sq_le`):

$`\int (|\nabla b|^2 + |\nabla_a \psi|^2) + a \int |y|^2 \le \int |L_x y|^2 + K \int_{|z| \le R} |y|^2`.

Without asymptotic hypotheses, the same pointwise bound for the potential gives a Gårding inequality
on a disc ({forward}`TauCeti.Vortex.exists_integral_norm_fderiv_sq_le`): for variations $`u`
supported in a fixed closed disc, on whose support the vortex equation holds,
$`\int |Du|^2 \le C \left(\int |L_x u|^2 + \int |u|^2\right)`.

For variations vanishing on the disc of radius $`R` it gives the exterior bound
{name (scope := "TauCeti.Analysis.PDE.Vortex.ExteriorEstimate")}`TauCeti.Vortex.exists_exterior_integral_norm_sq_gaugeFixedOperator_ge`,
and in addition it controls the covariant gradient of the variation, which bounds the flat gradient
up to the term $`2 (A_1^2 + A_2^2) \|y\|^2` given by the connection coefficients of the field
({forward}`TauCeti.Vortex.sum_norm_gradient_sq_le`). Combined with the compactness of $`H^1 \to L^2`
on the disc, an estimate of this form gives finite-dimensionality of the kernel and closedness of
the range of $`L_x` on the completed spaces. The radius and the constant depend on the vortex and on
$`a`. These are classical test-field estimates; no completed Fredholm realization is constructed
here.

## References

* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980.
* E. J. Weinberg, _Multivortex solutions of the Ginzburg–Landau equations_, Phys. Rev. D 19
  (1979), 3008–3012.
* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Filter Metric
open scoped Topology Gradient

/-- The covariant gradient density $`|\nabla b|^2 + |\nabla_a \psi|^2` of a variation
$`y = (b_1, b_2, p, q)` at the field {lean}`x`, where $`\psi = p + i q` is differentiated with the
connection $`a = i (A_1 \, ds + A_2 \, dt)` of {lean}`x`: along the coordinate frame
$`(\partial_1, \partial_2) = (1, i)`,
$`\nabla_j \psi = (\partial_j p - A_j q) + i (\partial_j q + A_j p)`. Since
$`\psi = \delta\alpha / 2`, this is $`|\nabla b|^2 + |\nabla_a \delta\alpha|^2 / 4`, the gradient
for the coefficient metric of variations. -/
def gaugeFixedGradientDensity (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w ↦ y w 0) z 1 ^ 2 + fderiv ℝ (fun w ↦ y w 0) z I ^ 2 +
    fderiv ℝ (fun w ↦ y w 1) z 1 ^ 2 + fderiv ℝ (fun w ↦ y w 1) z I ^ 2 +
    (fderiv ℝ (fun w ↦ y w 2) z 1 - x z 0 * y z 3) ^ 2 +
    (fderiv ℝ (fun w ↦ y w 3) z 1 + x z 0 * y z 2) ^ 2 +
    (fderiv ℝ (fun w ↦ y w 2) z I - x z 1 * y z 3) ^ 2 +
    (fderiv ℝ (fun w ↦ y w 3) z I + x z 1 * y z 2) ^ 2

/-- The zeroth-order potential of $`L_x^* L_x` at the field {lean}`x`, evaluated on the value
$`v = (b_1, b_2, p, q)` of a variation: with $`\varphi = \alpha / 2`, $`\psi = p + i q`, the
curvature coefficient {forward_lean}`κ = curvature x z` and
$`\partial_a \alpha = \nabla_1 \alpha - i \nabla_2 \alpha`,

$`V_x(v) = |\varphi|^2 |v|^2 + \kappa |\psi|^2 + \operatorname{Im}((b_1 + i b_2) \operatorname{conj}(\psi) \partial_a \alpha)`.

See {forward}`integral_norm_sq_gaugeFixedOperator`. -/
def gaugeFixedPotential (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (x z 2 ^ 2 + x z 3 ^ 2) * ‖v‖ ^ 2 + curvature x z * (v 2 ^ 2 + v 3 ^ 2) +
    (((v 0 : ℂ) + v 1 * I) * ((v 2 : ℂ) - v 3 * I) *
      (covariantDerivative x z 1 - I * covariantDerivative x z I)).im

/-- The defining formula of the covariant gradient density. -/
theorem gaugeFixedGradientDensity_def (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    gaugeFixedGradientDensity x y z =
      fderiv ℝ (fun w ↦ y w 0) z 1 ^ 2 + fderiv ℝ (fun w ↦ y w 0) z I ^ 2 +
        fderiv ℝ (fun w ↦ y w 1) z 1 ^ 2 + fderiv ℝ (fun w ↦ y w 1) z I ^ 2 +
        (fderiv ℝ (fun w ↦ y w 2) z 1 - x z 0 * y z 3) ^ 2 +
        (fderiv ℝ (fun w ↦ y w 3) z 1 + x z 0 * y z 2) ^ 2 +
        (fderiv ℝ (fun w ↦ y w 2) z I - x z 1 * y z 3) ^ 2 +
        (fderiv ℝ (fun w ↦ y w 3) z I + x z 1 * y z 2) ^ 2 :=
  (rfl)

/-- The defining formula of the potential. -/
theorem gaugeFixedPotential_def (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedPotential x z v =
      (x z 2 ^ 2 + x z 3 ^ 2) * ‖v‖ ^ 2 + curvature x z * (v 2 ^ 2 + v 3 ^ 2) +
        (((v 0 : ℂ) + v 1 * I) * ((v 2 : ℂ) - v 3 * I) *
          (covariantDerivative x z 1 - I * covariantDerivative x z I)).im :=
  (rfl)

/-- The covariant gradient density is nonnegative. -/
theorem gaugeFixedGradientDensity_nonneg (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    0 ≤ gaugeFixedGradientDensity x y z := by
  rw [gaugeFixedGradientDensity_def]
  positivity

/-- The covariant gradient density controls the flat gradient of a variation {lean}`y`, up to the
term $`2 (A_1^2 + A_2^2) \|y(z)\|^2` given by the connection coefficients of the field, where
$`a = i (A_1 \, ds + A_2 \, dt)`. -/
theorem sum_norm_gradient_sq_le (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    ∑ j : Fin 4, ‖∇ (fun w ↦ y w j) z‖ ^ 2 ≤
      2 * gaugeFixedGradientDensity x y z + 2 * (x z 0 ^ 2 + x z 1 ^ 2) * ‖y z‖ ^ 2 := by
  simp only [Fin.sum_univ_four, norm_gradient_sq_eq_fderiv_one_sq_add_fderiv_I_sq,
    gaugeFixedGradientDensity_def, EuclideanSpace.real_norm_sq_eq]
  nlinarith [sq_nonneg (fderiv ℝ (fun w ↦ y w 2) z 1 - 2 * x z 0 * y z 3),
    sq_nonneg (fderiv ℝ (fun w ↦ y w 3) z 1 + 2 * x z 0 * y z 2),
    sq_nonneg (fderiv ℝ (fun w ↦ y w 2) z I - 2 * x z 1 * y z 3),
    sq_nonneg (fderiv ℝ (fun w ↦ y w 3) z I + 2 * x z 1 * y z 2),
    mul_nonneg (add_nonneg (sq_nonneg (x z 0)) (sq_nonneg (x z 1)))
      (add_nonneg (sq_nonneg (y z 0)) (sq_nonneg (y z 1)))]

/-- The squared derivative of a variation is controlled by its covariant gradient density and the
connection coefficients of the field:
$`|Dy|^2 \le 4 (|\nabla b|^2 + |\nabla_a \psi|^2) + 4 (A_1^2 + A_2^2) |y|^2`, where
$`a = i (A_1 \, ds + A_2 \, dt)`. -/
theorem norm_fderiv_sq_le_gaugeFixedGradientDensity_add (x y : ℂ → EuclideanSpace ℝ (Fin 4))
    (z : ℂ) :
    ‖fderiv ℝ y z‖ ^ 2 ≤
      4 * gaugeFixedGradientDensity x y z + 4 * (x z 0 ^ 2 + x z 1 ^ 2) * ‖y z‖ ^ 2 := by
  have h := sum_norm_gradient_sq_le x y z
  have hD := norm_fderiv_sq_le_two_mul_sum_sq y z
  simp only [Fin.sum_univ_four, norm_gradient_sq_eq_fderiv_one_sq_add_fderiv_I_sq] at h hD
  linarith

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)}

/-! ### The pointwise identity -/

/-- The potential in the real field coordinates, for a field differentiable at the point. -/
private theorem gaugeFixedPotential_eq {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedPotential x z v =
      (x z 2 ^ 2 + x z 3 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
        (fderiv ℝ (fun w ↦ x w 1) z 1 - fderiv ℝ (fun w ↦ x w 0) z I) *
          (v 2 ^ 2 + v 3 ^ 2) +
        2 * (v 0 * (v 2 * (fderiv ℝ (fun w ↦ x w 3) z 1 + x z 0 * x z 2 -
              fderiv ℝ (fun w ↦ x w 2) z I + x z 1 * x z 3) -
            v 3 * (fderiv ℝ (fun w ↦ x w 2) z 1 - x z 0 * x z 3 +
              fderiv ℝ (fun w ↦ x w 3) z I + x z 1 * x z 2)) +
          v 1 * (v 2 * (fderiv ℝ (fun w ↦ x w 2) z 1 - x z 0 * x z 3 +
              fderiv ℝ (fun w ↦ x w 3) z I + x z 1 * x z 2) +
            v 3 * (fderiv ℝ (fun w ↦ x w 3) z 1 + x z 0 * x z 2 -
              fderiv ℝ (fun w ↦ x w 2) z I + x z 1 * x z 3))) := by
  have hp := (differentiableAt_piLp 2).1 hx 2
  have hq := (differentiableAt_piLp 2).1 hx 3
  have h1r := covariantDerivative_re hp hq 1
  have h1i := covariantDerivative_im hp hq 1
  have hIr := covariantDerivative_re hp hq I
  have hIi := covariantDerivative_im hp hq I
  simp only [one_re, one_im, I_re, I_im] at h1r h1i hIr hIi
  rw [gaugeFixedPotential_def, curvature_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp only [mul_im, mul_re, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    h1r, h1i, hIr, hIi]
  ring

/-- The remainder in the pointwise Weitzenböck identity: twice the sum of the Jacobian determinants
of $`(b_1, b_2)` and of $`(q, p)`, plus the divergence $`\partial_1 W_1 + \partial_2 W_2` of a
current that is linear in the field and quadratic in the variation. It integrates to zero against
compactly supported variations ({forward}`TauCeti.Vortex.integral_weitzenbockRemainder`). -/
private def weitzenbockRemainder (x y : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  2 * (fderiv ℝ (fun w ↦ y w 0) z 1 * fderiv ℝ (fun w ↦ y w 1) z I -
      fderiv ℝ (fun w ↦ y w 1) z 1 * fderiv ℝ (fun w ↦ y w 0) z I +
    fderiv ℝ (fun w ↦ y w 3) z 1 * fderiv ℝ (fun w ↦ y w 2) z I -
      fderiv ℝ (fun w ↦ y w 2) z 1 * fderiv ℝ (fun w ↦ y w 3) z I) +
  fderiv ℝ (fun w ↦ 2 * y w 0 * (x w 2 * y w 3 - x w 3 * y w 2) -
      2 * y w 1 * (x w 2 * y w 2 + x w 3 * y w 3) - x w 1 * (y w 2 ^ 2 + y w 3 ^ 2)) z 1 +
  fderiv ℝ (fun w ↦ 2 * y w 1 * (x w 2 * y w 3 - x w 3 * y w 2) +
      2 * y w 0 * (x w 2 * y w 2 + x w 3 * y w 3) + x w 0 * (y w 2 ^ 2 + y w 3 ^ 2)) z I

/-- *The pointwise Weitzenböck identity for $`L_x^* L_x`.* The squared norm of $`L_x y` is the
covariant gradient density plus the potential, up to the remainder {name}`weitzenbockRemainder`. -/
private theorem norm_sq_gaugeFixedOperator_eq {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (hy : DifferentiableAt ℝ y z) :
    ‖gaugeFixedOperator x y z‖ ^ 2 = gaugeFixedGradientDensity x y z +
      gaugeFixedPotential x z (y z) + weitzenbockRemainder x y z := by
  have hxi := (differentiableAt_piLp 2).1 hx
  have hyi := (differentiableAt_piLp 2).1 hy
  rw [gaugeFixedPotential_eq hx, gaugeFixedGradientDensity_def, weitzenbockRemainder,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  simp (disch := fun_prop) [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_pow]
  ring

/-! ### The integrated identity -/

/-- The alternating form $`(u, v) \mapsto u_0 v_1 - u_1 v_0 + u_3 v_2 - u_2 v_3`. Its values on the
two partial derivatives of a variation are the Jacobian determinants of $`(b_1, b_2)` and of
$`(q, p)`. -/
private def jacobianForm : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.mk₂ ℝ (fun u v ↦ u 0 * v 1 - u 1 * v 0 + u 3 * v 2 - u 2 * v 3)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring)

private theorem jacobianForm_isAlt : jacobianForm.IsAlt := fun u ↦ by
  simp only [jacobianForm, LinearMap.mk₂_apply]
  ring

variable {μ : Measure ℂ} [μ.IsAddHaarMeasure]

/-- The potential along a compactly supported continuous variation is integrable. -/
theorem integrable_gaugeFixedPotential (hx : ContDiff ℝ 1 x) (hy : Continuous y)
    (hyc : HasCompactSupport y) : Integrable (fun z ↦ gaugeFixedPotential x z (y z)) μ := by
  have := hx.continuous
  rw [funext fun z ↦ gaugeFixedPotential_eq (hx.differentiable one_ne_zero z) (y z)]
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (hyc.mono' <| Function.support_subset_iff'.2 fun z hz ↦ ?_)
  simp [image_eq_zero_of_notMem_tsupport hz]

/-- The covariant gradient density of a compactly supported $`C^1` variation is integrable. -/
theorem integrable_gaugeFixedGradientDensity (hx : Continuous x) (hy : ContDiff ℝ 1 y)
    (hyc : HasCompactSupport y) : Integrable (gaugeFixedGradientDensity x y) μ := by
  have := hy.continuous
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hyc.mono' <| Function.support_subset_iff'.2 fun z hz ↦ ?_)
  · simp only [funext (gaugeFixedGradientDensity_def x y)]
    fun_prop
  · simp [gaugeFixedGradientDensity_def, (hy.differentiable one_ne_zero z).fderiv_piLp_apply,
      fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

/-- The integrated form of {name}`norm_fderiv_sq_le_gaugeFixedGradientDensity_add`: if the
connection coefficients of {lean}`x` satisfy $`A_1^2 + A_2^2 \le M` wherever the compactly supported
$`C^1` variation {lean}`y` is nonzero, then
$`\int |Dy|^2 \le 4 \int (|\nabla b|^2 + |\nabla_a \psi|^2) + 4 M \int |y|^2`. -/
theorem integral_norm_fderiv_sq_le_gaugeFixedGradientDensity_add (hx : Continuous x)
    (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y) {M : ℝ}
    (hM : ∀ z, y z ≠ 0 → x z 0 ^ 2 + x z 1 ^ 2 ≤ M) :
    ∫ z, ‖fderiv ℝ y z‖ ^ 2 ∂μ ≤
      4 * (∫ z, gaugeFixedGradientDensity x y z ∂μ) + 4 * M * ∫ z, ‖y z‖ ^ 2 ∂μ := by
  have hG := integrable_gaugeFixedGradientDensity (μ := μ) hx hy hyc
  have hn := hy.continuous.integrable_norm_sq_of_hasCompactSupport (μ := μ) hyc
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hG.const_mul _)
    (hn.const_mul _)]
  refine integral_mono ((hy.continuous_fderiv one_ne_zero).integrable_norm_sq_of_hasCompactSupport
    (hyc.fderiv (𝕜 := ℝ))) ((hG.const_mul _).add (hn.const_mul _)) fun z ↦
      (norm_fderiv_sq_le_gaugeFixedGradientDensity_add x y z).trans ?_
  by_cases hz : y z = 0
  · simp [hz]
  · gcongr
    exact hM z hz

/-- The Jacobian form of the two partial derivatives of a compactly supported $`C^1` variation is
integrable. -/
private theorem integrable_jacobianForm_fderiv (hy : ContDiff ℝ 1 y) (hyc : HasCompactSupport y) :
    Integrable (fun z ↦ jacobianForm (fderiv ℝ y z 1) (fderiv ℝ y z I)) μ := by
  have hdi (z : ℂ) := (hy.differentiable one_ne_zero z).fderiv_piLp_apply
  refine Continuous.integrable_of_hasCompactSupport ?_
    (hyc.mono' <| Function.support_subset_iff'.2 fun z hz ↦ ?_)
  · simp only [jacobianForm, LinearMap.mk₂_apply, ← hdi]
    fun_prop
  · simp [jacobianForm, fderiv_of_notMem_tsupport ℝ hz]

/-- The remainder of the pointwise Weitzenböck identity is integrable and integrates to zero: the
Jacobian determinants by {name}`integral_bilinForm_fderiv_apply_eq_zero_of_isAlt`, the divergence
because its current is compactly supported. -/
private theorem integral_weitzenbockRemainder (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 2 y)
    (hyc : HasCompactSupport y) :
    Integrable (weitzenbockRemainder x y) μ ∧ ∫ z, weitzenbockRemainder x y z ∂μ = 0 := by
  have hy₁ : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hxi := (contDiff_piLp 2).1 hx
  have hyi := (contDiff_piLp 2).1 hy₁
  have hy0 {z : ℂ} (hz : z ∉ tsupport y) (i : Fin 4) : y z i = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hdi (z : ℂ) := (hy₁.differentiable one_ne_zero z).fderiv_piLp_apply
  set J : ℂ → ℝ := fun z ↦ 2 * jacobianForm (fderiv ℝ y z 1) (fderiv ℝ y z I) with hJ
  set W₁ : ℂ → ℝ := fun w ↦ 2 * y w 0 * (x w 2 * y w 3 - x w 3 * y w 2) -
      2 * y w 1 * (x w 2 * y w 2 + x w 3 * y w 3) - x w 1 * (y w 2 ^ 2 + y w 3 ^ 2) with hW₁
  set W₂ : ℂ → ℝ := fun w ↦ 2 * y w 1 * (x w 2 * y w 3 - x w 3 * y w 2) +
      2 * y w 0 * (x w 2 * y w 2 + x w 3 * y w 3) + x w 0 * (y w 2 ^ 2 + y w 3 ^ 2) with hW₂
  have hR : weitzenbockRemainder x y = fun z ↦ J z + fderiv ℝ W₁ z 1 + fderiv ℝ W₂ z I := by
    funext z
    simp only [weitzenbockRemainder, hJ, hW₁, hW₂, jacobianForm, LinearMap.mk₂_apply, hdi z]
  -- The Jacobian term is integrable and integrates to zero.
  have hJi : Integrable J μ := (integrable_jacobianForm_fderiv hy₁ hyc).const_mul 2
  have hJ0 : ∫ z, J z ∂μ = 0 := by
    rw [integral_const_mul,
      integral_bilinForm_fderiv_apply_eq_zero_of_isAlt jacobianForm_isAlt hy hyc 1 I, mul_zero]
  -- The two currents are compactly supported and `C¹`, so their divergences integrate to zero.
  have hint (W : ℂ → ℝ) (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) (v : ℂ) :
      Integrable (fun z ↦ fderiv ℝ W z v) μ :=
    ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hWc.fderiv_apply (𝕜 := ℝ) v)
  have hW₁d : ContDiff ℝ 1 W₁ := by
    have := hxi; have := hyi
    fun_prop
  have hW₂d : ContDiff ℝ 1 W₂ := by
    have := hxi; have := hyi
    fun_prop
  have hW₁c : HasCompactSupport W₁ :=
    hyc.mono' <| Function.support_subset_iff'.2 fun z hz ↦ by simp [hW₁, hy0 hz]
  have hW₂c : HasCompactSupport W₂ :=
    hyc.mono' <| Function.support_subset_iff'.2 fun z hz ↦ by simp [hW₂, hy0 hz]
  have h₁ : Integrable (fun z ↦ J z + fderiv ℝ W₁ z 1) μ := hJi.add (hint W₁ hW₁d hW₁c 1)
  rw [hR]
  refine ⟨h₁.add (hint W₂ hW₂d hW₂c I), ?_⟩
  rw [integral_add h₁ (hint W₂ hW₂d hW₂c I), integral_add hJi (hint W₁ hW₁d hW₁c 1), hJ0,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hW₁d hW₁c,
    integral_fderiv_apply_eq_zero_of_hasCompactSupport hW₂d hW₂c]
  simp

/-- *The Weitzenböck formula for $`L_x^* L_x`.* For a $`C^1` field {lean}`x` and a compactly
supported $`C^2` variation {lean}`y`,
$`\int |L_x y|^2 = \int (|\nabla b|^2 + |\nabla_a \psi|^2) + \int V_x(y)`, with the covariant
gradient density {name}`gaugeFixedGradientDensity` and the potential {name}`gaugeFixedPotential`. No
vortex equation is assumed. -/
theorem integral_norm_sq_gaugeFixedOperator (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 2 y)
    (hyc : HasCompactSupport y) :
    ∫ z, ‖gaugeFixedOperator x y z‖ ^ 2 ∂μ =
      (∫ z, gaugeFixedGradientDensity x y z ∂μ) + ∫ z, gaugeFixedPotential x z (y z) ∂μ := by
  have hy₁ : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hG := integrable_gaugeFixedGradientDensity (μ := μ) hx.continuous hy₁ hyc
  have hP := integrable_gaugeFixedPotential (μ := μ) hx hy.continuous hyc
  obtain ⟨hRi, hR0⟩ := integral_weitzenbockRemainder (μ := μ) hx hy hyc
  have h₁ : Integrable (fun z ↦ gaugeFixedGradientDensity x y z +
      gaugeFixedPotential x z (y z)) μ := hG.add hP
  simp_rw [fun z ↦ norm_sq_gaugeFixedOperator_eq (hx.differentiable one_ne_zero z)
    (hy₁.differentiable one_ne_zero z)]
  rw [integral_add h₁ hRi, integral_add hG hP, hR0, add_zero]

/-! ### The potential at a vortex -/

/-- The elementary inequality behind the lower bound for the potential at a vortex: with
$`s = |\varphi|^2`, $`n = |c|` and $`B = |b|^2`, $`P = |\psi|^2`, the potential
$`s (B + P) - (1 - 4 s) P / 8 + 2 \operatorname{Im}((b_1 + i b_2) \operatorname{conj}(\psi) c)` is
at least $`(\min(s, (12 s - 1) / 8) - n) (B + P)`. -/
private theorem min_sub_mul_le_potential {s cr ci n v₀ v₁ v₂ v₃ : ℝ} (hn : 0 ≤ n)
    (hn' : n ^ 2 = cr ^ 2 + ci ^ 2) :
    (min s ((12 * s - 1) / 8) - n) * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) ≤
      s * (v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) - (1 - 4 * s) / 8 * (v₂ ^ 2 + v₃ ^ 2) +
        2 * (v₀ * (v₂ * ci - v₃ * cr) + v₁ * (v₂ * cr + v₃ * ci)) := by
  set B := v₀ ^ 2 + v₁ ^ 2
  set P := v₂ ^ 2 + v₃ ^ 2
  set S := v₀ * (v₂ * ci - v₃ * cr) + v₁ * (v₂ * cr + v₃ * ci)
  -- Cauchy–Schwarz and the arithmetic-geometric mean bound the cross term by `n (B + P)`.
  have hsq : (2 * S) ^ 2 ≤ (n * (B + P)) ^ 2 := by
    have hcs : S ^ 2 ≤ B * (P * n ^ 2) := by
      rw [hn']
      nlinarith [sq_nonneg (v₀ * (v₂ * cr + v₃ * ci) - v₁ * (v₂ * ci - v₃ * cr))]
    have hB : 0 ≤ B := by positivity
    have hP : 0 ≤ P := by positivity
    nlinarith [sq_nonneg (B - P), sq_nonneg n, mul_nonneg hB hP]
  have hcross := (abs_le_of_sq_le_sq' hsq (by positivity)).1
  have h₁ : min s ((12 * s - 1) / 8) * B ≤ s * B :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have h₂ : min s ((12 * s - 1) / 8) * P ≤ (12 * s - 1) / 8 * P :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have hBP : v₀ ^ 2 + v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = B + P := by ring
  rw [hBP]
  nlinarith

/-- *The first-order part of $`L_x^*` controls the gradient.* For a compactly supported $`C^2` field
{lean}`η`, $`\int \sum_j |\nabla \eta_j|^2 = \int |L_0^* \eta|^2`, where $`L_0^*` is the formal
adjoint at the zero field, which has no zeroth-order part. -/
theorem integral_sum_norm_gradient_sq_eq_integral_norm_sq_gaugeFixedAdjoint_zero
    {η : ℂ → EuclideanSpace ℝ (Fin 4)} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    ∫ z, ∑ j : Fin 4, ‖∇ (fun w ↦ η w j) z‖ ^ 2 ∂μ = ∫ z, ‖gaugeFixedAdjoint 0 η z‖ ^ 2 ∂μ := by
  -- Changing the sign of the last coordinate of `η` turns `L₀* η` into `L₀` of the changed field,
  -- up to the signs of the coordinates, and the Weitzenböck formula for `L₀` at the zero field
  -- has no potential.
  set T : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun v ↦ WithLp.toLp 2 ![v 0, v 1, v 2, -v 3]
  set y : ℂ → EuclideanSpace ℝ (Fin 4) := fun z ↦ T (η z)
  have hη' (j : Fin 4) : ContDiff ℝ 2 fun z ↦ η z j := (contDiff_piLp 2).1 hη j
  have hy : ContDiff ℝ 2 y := (contDiff_piLp 2).2 fun j ↦ by
    fin_cases j
    exacts [hη' 0, hη' 1, hη' 2, (hη' 3).neg]
  have hyc : HasCompactSupport y := hηc.comp_left (g := T) (by ext j; fin_cases j <;> simp [T])
  have h := integral_norm_sq_gaugeFixedOperator (μ := μ) (x := 0) contDiff_const hy hyc
  have hs : sectionValue (0 : ℂ → EuclideanSpace ℝ (Fin 4)) = 0 :=
    funext fun z ↦ by simp [sectionValue_apply]
  have hP (z : ℂ) : gaugeFixedPotential 0 z (y z) = 0 := by
    have hk : curvature 0 z = 0 := by simp [curvature_apply]
    have hc (v : ℂ) : covariantDerivative 0 z v = 0 := by simp [covariantDerivative_apply, hs]
    simp [gaugeFixedPotential_def, hk, hc]
  have hG (z : ℂ) : gaugeFixedGradientDensity 0 y z = ∑ j : Fin 4, ‖∇ (fun w ↦ η w j) z‖ ^ 2 := by
    simp [gaugeFixedGradientDensity_def, Fin.sum_univ_four,
      norm_gradient_sq_eq_fderiv_one_sq_add_fderiv_I_sq, y, T, fderiv_fun_neg]
    ring
  have hL (z : ℂ) : ‖gaugeFixedOperator 0 y z‖ ^ 2 = ‖gaugeFixedAdjoint 0 η z‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, y, T, fderiv_fun_neg]
    ring
  simp only [hP, integral_zero, add_zero, hG, hL] at h
  exact h.symm

/-- The coefficient $`\min(|\varphi|^2, (12 |\varphi|^2 - 1) / 8) - |\nabla_1 \alpha|` bounding the
potential from below at a vortex ({forward}`vortexMass_mul_norm_sq_le_gaugeFixedPotential`). -/
def vortexMass (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  min (x z 2 ^ 2 + x z 3 ^ 2) ((12 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 8) -
    ‖covariantDerivative x z 1‖

/-- The defining formula of {name}`vortexMass`. -/
theorem vortexMass_def (x : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) :
    vortexMass x z =
      min (x z 2 ^ 2 + x z 3 ^ 2) ((12 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 8) -
        ‖covariantDerivative x z 1‖ :=
  (rfl)

/-- At a point where the vortex equation holds, $`\kappa = -(1 - |\alpha|^2) / 8` and
$`\bar\partial_a \alpha = 0`, so the potential is
$`|\varphi|^2 |b|^2 + (3 |\varphi|^2 / 2 - 1 / 8) |\psi|^2` plus a coupling through
$`\nabla_1 \alpha` alone. -/
theorem gaugeFixedPotential_eq_of_equation_eq_zero {z : ℂ} (hx : DifferentiableAt ℝ x z)
    (hsol : equation x z = 0) (v : EuclideanSpace ℝ (Fin 4)) :
    gaugeFixedPotential x z v =
      (x z 2 ^ 2 + x z 3 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) +
        (3 * (x z 2 ^ 2 + x z 3 ^ 2) / 2 - 1 / 8) * (v 2 ^ 2 + v 3 ^ 2) +
        2 * ((covariantDerivative x z 1).im * (v 0 * v 2 + v 1 * v 3) +
          (covariantDerivative x z 1).re * (v 1 * v 2 - v 0 * v 3)) := by
  have hcurv := curvature_eq_of_equation_eq_zero hsol
  have he1 := congrArg (fun e : EuclideanSpace ℝ (Fin 3) ↦ e 1) hsol
  have he2 := congrArg (fun e : EuclideanSpace ℝ (Fin 3) ↦ e 2) hsol
  simp only [equation_apply_one, equation_apply_two, PiLp.zero_apply] at he1 he2
  have hp := (differentiableAt_piLp 2).1 hx 2
  have hq := (differentiableAt_piLp 2).1 hx 3
  have hcr := covariantDerivative_re hp hq 1
  have hci := covariantDerivative_im hp hq 1
  simp only [one_re, one_im, mul_one, mul_zero, add_zero] at hcr hci
  rw [gaugeFixedPotential_eq hx, hcr, hci]
  -- By the holomorphicity rows, the cross term only involves `∇₁ α`.
  linear_combination (v 2 ^ 2 + v 3 ^ 2) * hcurv + 2 * (v 0 * v 3 - v 1 * v 2) * he1 -
    2 * (v 0 * v 2 + v 1 * v 3) * he2

/-- At a point where the vortex equation holds, the potential is bounded below by
$`\min(|\varphi|^2, (12 |\varphi|^2 - 1) / 8) - |\nabla_1 \alpha|` times $`|v|^2`. -/
theorem vortexMass_mul_norm_sq_le_gaugeFixedPotential {z : ℂ}
    (hx : DifferentiableAt ℝ x z) (hsol : equation x z = 0) (v : EuclideanSpace ℝ (Fin 4)) :
    vortexMass x z * ‖v‖ ^ 2 ≤ gaugeFixedPotential x z v := by
  have hn : ‖covariantDerivative x z 1‖ ^ 2 =
      (covariantDerivative x z 1).re ^ 2 + (covariantDerivative x z 1).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [vortexMass, gaugeFixedPotential_eq_of_equation_eq_zero hx hsol,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  convert min_sub_mul_le_potential (norm_nonneg _) hn using 1
  ring

/-! ### The Gårding inequality at a vortex -/

/-- When $`|\alpha| \to 1` and $`\nabla_1 \alpha \to 0`, the coefficient {name}`vortexMass` exceeds
any $`a < 1 / 4` off a closed disc, on which it is bounded below. -/
private theorem exists_lt_vortexMass (hx : ContDiff ℝ 1 x)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    {a : ℝ} (ha : a < 1 / 4) :
    ∃ R > 0, ∃ b : ℝ, ∀ z, (z ∈ closedBall 0 R → b ≤ vortexMass x z) ∧
      (z ∉ closedBall 0 R → a < vortexMass x z) := by
  have := hx.continuous
  have hmc : Continuous (vortexMass x) := by
    have := continuous_covariantDerivative hx 1
    unfold vortexMass
    fun_prop
  have hs : Tendsto (fun z ↦ x z 2 ^ 2 + x z 3 ^ 2) (cocompact ℂ) (𝓝 (1 / 4)) := by
    convert hlim.const_mul (1 / 4 : ℝ) using 1
    · funext z
      ring
    · norm_num
  -- The coefficient tends to the vacuum mass `1 / 4` at infinity.
  have hml : Tendsto (vortexMass x) (cocompact ℂ) (𝓝 (1 / 4)) := by
    unfold vortexMass
    convert (hs.min (((hs.const_mul 12).sub_const 1).div_const 8)).sub hcov.norm using 2
    norm_num
  obtain ⟨R, _, hR⟩ := hasBasis_cobounded_norm.mem_iff.mp
    ((Metric.cobounded_eq_cocompact (α := ℂ)).symm ▸ hml.eventually (lt_mem_nhds ha))
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) (max R 1)).bddBelow_image hmc.continuousOn
  refine ⟨max R 1, by positivity, b, fun z ↦ ⟨fun hz ↦ hb ⟨z, hz, rfl⟩, fun hz ↦ hR ?_⟩⟩
  simp only [mem_closedBall, dist_zero_right, not_le] at hz
  exact (le_max_left R 1).trans hz.le

/-- *The Gårding inequality for the gauge-fixed operator at a vortex.* Let {lean}`x` be a $`C^1`
solution of the vortex equation on the whole plane with $`|\alpha| \to 1` and
$`\nabla_1 \alpha \to 0` at infinity. For every $`a < 1 / 4` there are a radius $`R > 0` and a
constant $`K`, depending only on the vortex and on {lean}`a`, such that every compactly supported
$`C^2` variation $`y` satisfies
$`\int (|\nabla b|^2 + |\nabla_a \psi|^2) + a \int |y|^2 \le \int |L_x y|^2 + K \int_{|z| \le R} |y|^2`.
-/
theorem exists_integral_gaugeFixedGradientDensity_add_mul_integral_norm_sq_le
    (hx : ContDiff ℝ 1 x) (hsol : ∀ z, equation x z = 0)
    (hlim : Tendsto (fun z ↦ 4 * (x z 2 ^ 2 + x z 3 ^ 2)) (cocompact ℂ) (𝓝 1))
    (hcov : Tendsto (fun z ↦ covariantDerivative x z 1) (cocompact ℂ) (𝓝 0))
    {a : ℝ} (ha : a < 1 / 4) :
    ∃ R > 0, ∃ K : ℝ, ∀ y : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 y →
      HasCompactSupport y →
      (∫ z, gaugeFixedGradientDensity x y z ∂μ) + a * ∫ z, ‖y z‖ ^ 2 ∂μ ≤
        ∫ z, ‖gaugeFixedOperator x y z‖ ^ 2 ∂μ + K * ∫ z in closedBall 0 R, ‖y z‖ ^ 2 ∂μ := by
  obtain ⟨R, hR, b, hb⟩ := exists_lt_vortexMass hx hlim hcov ha
  refine ⟨R, hR, a - b, fun y hy hyc ↦ ?_⟩
  have hn : Integrable (fun z ↦ ‖y z‖ ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (f := fun z ↦ ‖y z‖ ^ 2)
      (hy.continuous.norm.pow 2) (hyc.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp))
  have hnB := (hn.indicator (measurableSet_closedBall (x := (0 : ℂ)) (ε := R))).const_mul (a - b)
  -- Pointwise, the potential is at least `a |y|²` off the disc and `b |y|²` on it.
  have hpt (z : ℂ) : a * ‖y z‖ ^ 2 - (a - b) * (closedBall 0 R).indicator
      (fun z ↦ ‖y z‖ ^ 2) z ≤ gaugeFixedPotential x z (y z) := by
    refine le_trans ?_ (vortexMass_mul_norm_sq_le_gaugeFixedPotential
      (hx.differentiable one_ne_zero z) (hsol z) (y z))
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [Set.indicator_of_mem hz]
      nlinarith [mul_le_mul_of_nonneg_right ((hb z).1 hz) (sq_nonneg ‖y z‖)]
    · rw [Set.indicator_of_notMem hz, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right ((hb z).2 hz).le (sq_nonneg _)
  have hlow : ∫ z, (a * ‖y z‖ ^ 2 - (a - b) * (closedBall 0 R).indicator
      (fun z ↦ ‖y z‖ ^ 2) z) ∂μ ≤ ∫ z, gaugeFixedPotential x z (y z) ∂μ :=
    integral_mono ((hn.const_mul a).sub hnB)
      (integrable_gaugeFixedPotential hx hy.continuous hyc) hpt
  rw [integral_sub (hn.const_mul a) hnB, integral_const_mul, integral_const_mul,
    integral_indicator measurableSet_closedBall] at hlow
  rw [integral_norm_sq_gaugeFixedOperator hx hy hyc]
  linarith

/-! ### The Gårding inequality on a disc -/

/-- The integrand of the energy identity {name}`integral_norm_sq_gaugeFixedOperator`: the covariant
gradient density of {lean}`u` plus the zeroth-order potential. -/
private def energyIntegrand (x u : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : ℝ :=
  gaugeFixedGradientDensity x u z + gaugeFixedPotential x z (u z)

/-- Where the vortex equation holds or the value {lean}`v` of a variation vanishes, the potential is
at least $`-(1 / 8 + |\nabla_1 \alpha|) |v|^2`. -/
theorem neg_mul_norm_sq_le_gaugeFixedPotential {z : ℂ} (hx : DifferentiableAt ℝ x z)
    {v : EuclideanSpace ℝ (Fin 4)} (hsol : v ≠ 0 → equation x z = 0) :
    -(1 / 8 + ‖covariantDerivative x z 1‖) * ‖v‖ ^ 2 ≤ gaugeFixedPotential x z v := by
  by_cases hv : v = 0
  · simp [gaugeFixedPotential_def, hv]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (vortexMass_mul_norm_sq_le_gaugeFixedPotential hx (hsol hv) v)
  have hs : 0 ≤ x z 2 ^ 2 + x z 3 ^ 2 := by positivity
  have hm : -(1 / 8) ≤ min (x z 2 ^ 2 + x z 3 ^ 2) ((12 * (x z 2 ^ 2 + x z 3 ^ 2) - 1) / 8) :=
    le_min (by linarith) (by linarith)
  rw [vortexMass_def]
  linarith

/-- *The Gårding inequality for the gauge-fixed vortex operator on a disc.* For a $`C^1` field
{lean}`x` and a radius {lean}`r`, there is a constant $`C` such that every $`C^2` variation $`u`
vanishing outside the closed disc of radius {lean}`r`, on whose support the vortex equation holds,
satisfies $`\int |Du|^2 \le C \left(\int |L_x u|^2 + \int |u|^2\right)`. -/
theorem exists_integral_norm_fderiv_sq_le (hx : ContDiff ℝ 1 x) (r : ℝ) :
    ∃ C, ∀ u : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ 2 u → (∀ z, r < ‖z‖ → u z = 0) →
      (∀ z, u z ≠ 0 → equation x z = 0) →
      ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤
        C * ((∫ z, ‖gaugeFixedOperator x u z‖ ^ 2) + ∫ z, ‖u z‖ ^ 2) := by
  have hxi (i : Fin 4) : Continuous fun z ↦ x z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hx.continuous
  -- Bound the coefficient of the zeroth-order term on the disc.
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (f := fun z ↦ x z 0 ^ 2 + x z 1 ^ 2 + ‖covariantDerivative x z 1‖ + 2)
    (((((hxi 0).pow 2).add ((hxi 1).pow 2)).add
      (continuous_covariantDerivative hx 1).norm).add continuous_const).continuousOn
  refine ⟨4 * max M 1, fun u hu hr hsol ↦ ?_⟩
  have hc : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall 0 r) fun z hz ↦ hr z (by simpa using hz)
  have hG := integrable_gaugeFixedGradientDensity (μ := volume) hx.continuous
    (hu.of_le one_le_two) hc
  have hV := integrable_gaugeFixedPotential (μ := volume) hx hu.continuous hc
  have hQi : Integrable (energyIntegrand x u) := hG.add hV
  have hE : ∫ z, ‖gaugeFixedOperator x u z‖ ^ 2 = ∫ z, energyIntegrand x u z := by
    rw [integral_norm_sq_gaugeFixedOperator hx hu hc, ← integral_add hG hV]
    rfl
  have hn : Integrable fun z ↦ ‖u z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun z ↦ ‖u z‖ ^ 2)
      (hu.continuous.norm.pow 2) (hc.comp_left (g := fun v ↦ ‖v‖ ^ 2) (by simp))
  have hfi : Integrable fun z ↦ ‖fderiv ℝ u z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (f := fun z ↦ ‖fderiv ℝ u z‖ ^ 2)
      ((hu.continuous_fderiv two_ne_zero).norm.pow 2)
      ((hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L ↦ ‖L‖ ^ 2) (by simp))
  -- Pointwise, `|Du|² ≤ 4 G(u) + 4 (A₁² + A₂²) |u|² ≤ 4 E + 4 M |u|²` for the energy integrand
  -- `E = G(u) + V_x(u)`.
  have hpt (z : ℂ) :
      ‖fderiv ℝ u z‖ ^ 2 ≤ 4 * energyIntegrand x u z + 4 * max M 1 * ‖u z‖ ^ 2 := by
    have hD := norm_fderiv_sq_le_gaugeFixedGradientDensity_add x u z
    have hV := neg_mul_norm_sq_le_gaugeFixedPotential (hx.differentiable one_ne_zero z) (hsol z)
    have hMu : (x z 0 ^ 2 + x z 1 ^ 2 + ‖covariantDerivative x z 1‖ + 2) * ‖u z‖ ^ 2 ≤
        max M 1 * ‖u z‖ ^ 2 := by
      by_cases hz : r < ‖z‖
      · simp [hr z hz]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact (le_abs_self _).trans ((hM z (by simpa using hz)).trans (le_max_left _ _))
    rw [energyIntegrand]
    linarith [sq_nonneg ‖u z‖]
  have hE0 : 0 ≤ ∫ z, energyIntegrand x u z := hE ▸ integral_nonneg fun z ↦ sq_nonneg _
  rw [hE]
  calc ∫ z, ‖fderiv ℝ u z‖ ^ 2
      ≤ ∫ z, (4 * energyIntegrand x u z + 4 * max M 1 * ‖u z‖ ^ 2) :=
        integral_mono hfi ((hQi.const_mul 4).add (hn.const_mul _)) hpt
    _ = 4 * (∫ z, energyIntegrand x u z) + 4 * max M 1 * ∫ z, ‖u z‖ ^ 2 := by
        rw [integral_add (hQi.const_mul 4) (hn.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ 4 * max M 1 * ((∫ z, energyIntegrand x u z) + ∫ z, ‖u z‖ ^ 2) := by
        have : 1 ≤ max M 1 := le_max_right _ _
        nlinarith

end TauCeti.Vortex
