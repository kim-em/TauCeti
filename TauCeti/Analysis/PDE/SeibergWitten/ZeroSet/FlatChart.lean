/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Covering
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Energy
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Monotonicity
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Mass
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Monotonicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Density of the defect energy for large-parameter solutions in a flat chart

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \varphi + \beta`, with
$`\varphi = \alpha u_0` in the canonical line and $`\beta` in its complement, and the real curvature
form $`F = i F_a` of the connection on the twisting line satisfies

$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta`

(see {module}`TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.Curvature`). Its defect energy is
the measure $`E_r = \delta \, d\mu` with density $`\delta = (r / 4) |1 - |\varphi|^2 - |\beta|^2|`
({name}`TauCeti.SeibergWitten.defectMeasure`). This file works in a flat chart: the four-dimensional
real inner product space $`E` with an orthogonal complex structure $`J` and a positively oriented
unitary frame $`e` ($`J e_0 = e_1`, $`J e_2 = e_3`), whose Kähler form is
$`\omega = e^0 \land e^1 + e^2 \land e^3`. The curvature $`F` is a closed two-form field, and the
curvature equation is read through the identification of two-forms with $`\bigwedge^2 E`
({name}`TauCeti.alternatingFormEquiv`).

Taubes's monotonicity inequality in a flat chart
({name}`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add`) takes two pointwise inequalities
as hypotheses: the bound $`\delta \le F(e_0, e_1) + F(e_2, e_3) + K` of the defect density by the
Kähler component of $`F`, and the bound $`F(v, J v) \le ((1 + \kappa) \delta + K) \|v\|^2` of the
Hermitian part of $`F`. Both follow from the curvature equation together with Taubes's coarse bounds

$`|\varphi|^2 + |\beta|^2 \le 1 + K / r`,  $`|\beta|^2 \le (K / r) w_+ + K / r^2`,
$`|F^-| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C`,

where $`w_+ = \max(1 - |\varphi|^2, 0)` and $`F^- = (F - \star F) / 2`, and a bound $`|\eta| \le H`
on the forcing, with $`\kappa = C / \sqrt{r}`
({name}`TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_inner_add`,
{name}`TauCeti.SeibergWitten.hermitianForm_apply_self_le_of_add_hodgeStar_eq`, read on two-forms as
{forward}`TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_apply_add_apply_add` and
{forward}`TauCeti.SeibergWitten.apply_apply_le_of_add_hodgeStar_eq`). So the defect energy of a
solution satisfies the monotonicity inequality

$`E_r(B_{\sigma}) \le (\sigma / 2) (1 + C r^{-1/2}) E_r'(\sigma) + K' (|S| / 2 + |B_1|) \sigma^4`,
$`K' = (1 + C) K + \sqrt{2} H / 2 + C`

({forward}`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add_of_add_hodgeStar_eq`), with
$`C` and $`K'` independent of $`r` and of the solution. Only the $`\omega`-component of the
curvature equation enters, so this is the case of the spinor-free inequality
{name}`TauCeti.SeibergWitten.toReal_defectMeasure_closedBall_le_mul_deriv_add` with
$`|\langle \omega, F \rangle / 2 - (r / 8) (1 - |\varphi|^2 + |\beta|^2)| \le \sqrt{2} H / 4` and
$`r |\beta|^2 \le 2 K`.

Fix a threshold $`s_0 < 1`. At a point where $`|\alpha|^2 \le s_0`, for instance a zero of
$`\alpha`, Taubes's gradient bound $`|\nabla_a \alpha|^2 \le K r w_+ + K` gives the smallest-scale
lower bound $`E_r(B_{c_0 / \sqrt{r}}) \ge c_1 / r`
({name}`TauCeti.SeibergWitten.ofReal_div_le_setLIntegral_of_norm_sq_le`), and integrating the
monotonicity inequality propagates it to Taubes's quadratic lower bound

$`E_r(B_{\sigma}) \ge c \sigma^2`  for $`c_0 / \sqrt{r} \le \sigma \le \rho_0`

({forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_add_hodgeStar_eq`).
By the maximal disjoint half-ball argument a set $`Z` of points where $`|\alpha|^2 \le s_0`, in a
region where the equations hold, is then covered by
$`N(\sigma) \le 4 E_r(Z_{\sigma/2}) / (c \sigma^2)` balls of radius $`\sigma` centred in $`Z`, for
$`r \ge (2 c_0 / \sigma)^2`
({forward}`TauCeti.SeibergWitten.exists_forall_coveringNumber_le_of_add_hodgeStar_eq`). With
$`s_0 = 0` this covers the zeros of $`\alpha`. With $`s_0 = c` for a threshold $`0 \le c < 1` it
covers the set $`\{|\alpha|^2 \le c\}`, which contains the support of a cutoff current built with a
cutoff $`\chi` equal to $`1` on $`(c, \infty)`
({name}`TauCeti.SeibergWitten.tsupport_cutoffCurrent_subset`). The constants $`c_0`, $`c` and
$`\rho_0` depend only on $`K`, $`C`, $`H`, $`s_0`, the radius $`R` of the balls on which the
equations hold, and the volume of the unit ball; they depend neither on $`r` nor on the solution.
The factor $`1 + C r^{-1/2}` is absorbed into the constants, since it is integrated only over the
range $`\sigma \ge c_0 r^{-1/2}`
({name}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_withDensity_closedBall_of_norm_sq_le`).

The curvature geometry of the manifold, which turns the factor $`1` in front of $`E_r'(\sigma)` into
$`1 + C \sigma` in Darboux coordinates, is treated in
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.DarbouxChart`.

## Main results

* {forward}`TauCeti.SeibergWitten.measure_closedBall_le_mul_deriv_add_of_add_hodgeStar_eq`: Taubes's
  monotonicity inequality for the defect energy of a solution.
* {forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_add_hodgeStar_eq`:
  the quadratic lower bound for the defect energy of balls centred where $`|\alpha|^2 \le s_0 < 1`.
* {forward}`TauCeti.SeibergWitten.exists_forall_coveringNumber_le_of_add_hodgeStar_eq`: the covering
  bound $`N(\sigma) \le 4 E_r(Z_{\sigma/2}) / (c \sigma^2)` for a set $`Z` where
  $`|\alpha|^2 \le s_0`, where $`Z_{\sigma/2}` is the closed $`\sigma / 2`-thickening of $`Z`; it
  becomes $`N(\sigma) \le C \sigma^{-2}` once the defect energy is bounded.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Metric MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 4)]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Q : QuadraticForm ℝ E} {o : Orientation ℝ E (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ E} {J : AlmostComplexStructure E}
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hkl : 2 + 2 = finrank ℝ E) (he : e.toBasis.orientation = o)

attribute [local instance] finiteDimensional_of_finrank_four

include h₀ h₂₃ hQ he

omit [MeasurableSpace E] [BorelSpace E] in
/-- *The defect density is bounded by the Kähler component of a two-form.* If the two-vector of the
two-form {lean}`G` satisfies the curvature equation
$`G + \star G = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` with $`r > 0`, $`K \ge 0` and
$`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r`, then the defect density
$`\delta = (r / 4) |1 - \|\varphi\|^2 - \|\beta\|^2|` satisfies
$`\delta \le G(e_0, e_1) + G(e_2, e_3) + K / 2 + \sqrt{2} \|\eta\| / 2`
({name}`TauCeti.SeibergWitten.div_mul_abs_one_sub_sub_le_inner_add`). -/
theorem div_mul_abs_one_sub_sub_le_apply_add_apply_add {G : E [⋀^Fin 2]→L[ℝ] ℝ}
    {φ β : positiveHalfSpinors o ρ} {η : ⋀[ℝ]^2 E} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hφ : cliffordProjection o ρ J.kahlerForm φ = φ)
    (hβ : cliffordProjection o ρ J.kahlerForm β = 0) (hφβ : ‖φ‖ ^ 2 + ‖β‖ ^ 2 ≤ 1 + K / r)
    (hGeq : (alternatingFormEquiv E 2).symm G +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm G) = (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 E) - η) :
    r / 4 * |1 - ‖φ‖ ^ 2 - ‖β‖ ^ 2| ≤ G ![e 0, e 1] + G ![e 2, e 3] + K / 2 + √2 * ‖η‖ / 2 := by
  have h := div_mul_abs_one_sub_sub_le_inner_add hQ hkl
    (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he)
    (AlmostComplexStructure.norm_kahlerForm_sq_eq_two
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃)) hφ hβ hr hK hφβ hGeq
  rwa [AlmostComplexStructure.inner_kahlerForm_alternatingFormEquiv_symm h₀ h₂₃] at h

omit [MeasurableSpace E] [BorelSpace E] in
/-- *The Hermitian part of a two-form is bounded by the defect density.* If the two-vector of the
two-form {lean}`G` satisfies the curvature equation
$`G + \star G = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` with $`r \ge 1`, Taubes's
coarse bounds $`\|\beta\|^2 \le (K / r) w_+ + K / r^2` and
$`\|G^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C` with $`C \ge 0`, where
$`w_+ = \max(1 - \|\varphi\|^2, 0)` and $`G^- = (G - \star G) / 2`, then
$`G(v, J v) \le ((1 + C / \sqrt{r}) \delta + (1 + C) K + \sqrt{2} \|\eta\| / 2 + C) \|v\|^2`,
$`\delta = (r / 4) |1 - \|\varphi\|^2 - \|\beta\|^2|`
({name}`TauCeti.SeibergWitten.hermitianForm_apply_self_le_of_add_hodgeStar_eq`). -/
theorem apply_apply_le_of_add_hodgeStar_eq {G : E [⋀^Fin 2]→L[ℝ] ℝ}
    {φ β : positiveHalfSpinors o ρ} {η : ⋀[ℝ]^2 E} {r K C : ℝ} (hr : 1 ≤ r)
    (hφ : cliffordProjection o ρ J.kahlerForm φ = φ)
    (hβ : cliffordProjection o ρ J.kahlerForm β = 0)
    (hβK : ‖β‖ ^ 2 ≤ K / r * max (1 - ‖φ‖ ^ 2) 0 + K / r ^ 2)
    (hGeq : (alternatingFormEquiv E 2).symm G +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm G) = (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ + β)) : ⋀[ℝ]^2 E) - η) (hC : 0 ≤ C)
    (hGm : ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv E 2).symm G -
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm G))‖ ≤
        r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ‖ ^ 2) 0 + C) (v : E) :
    G ![v, J v] ≤
      ((1 + C / √r) * (r / 4 * |1 - ‖φ‖ ^ 2 - ‖β‖ ^ 2|) + (1 + C) * K + √2 * ‖η‖ / 2 + C) *
        ‖v‖ ^ 2 := by
  have h := hermitianForm_apply_self_le_of_add_hodgeStar_eq h₀ h₂₃ hQ hkl he hφ hβ hr hβK hGeq hC
    hGm v
  rwa [J.hermitianForm_alternatingFormEquiv_symm_apply_self] at h

/-- *Taubes's monotonicity inequality for large-parameter solutions in a flat chart.* Let {lean}`F`
be a closed $`C^1` two-form field on the ball {lean}`ball c R`, and let {lean}`φ`, {lean}`β` be
continuous fields of positive half-spinors in the canonical line of {lean}`J` and in its complement.
Suppose that on the ball the curvature equation
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` holds, with $`r \ge 1`,
Taubes's coarse bounds $`\|\varphi\|^2 + \|\beta\|^2 \le 1 + K / r`,
$`\|\beta\|^2 \le (K / r) w_+ + K / r^2` and
$`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C`, where
$`w_+ = \max(1 - \|\varphi\|^2, 0)` and $`F^- = (F - \star F) / 2`, and a forcing bound
$`\|\eta\| \le H`, where $`K, C \ge 0`. Then the defect energy $`\nu = \delta \, d\mu`,
$`\delta = (r / 4) |1 - \|\varphi\|^2 - \|\beta\|^2|`, satisfies at every radius $`0 < \sigma < R`

$`\nu(B_\sigma) \le (\sigma / 2) (1 + C / \sqrt{r}) \frac{d}{d\sigma} \nu(B_\sigma) + ((1 + C) K + \sqrt{2} H / 2 + C) (|S| / 2 + |B_1|) \sigma^4`

for the closed balls $`B_{\sigma} = \operatorname{closedBall}(c, \sigma)`. -/
theorem measure_closedBall_le_mul_deriv_add_of_add_hodgeStar_eq
    {F : E → E [⋀^Fin 2]→L[ℝ] ℝ} {φ β : E → positiveHalfSpinors o ρ} {η : E → ⋀[ℝ]^2 E}
    {c : E} {R r K C H σ : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K) (hC₀ : 0 ≤ C)
    (hF : ∀ x ∈ ball c R, ContDiffAt ℝ 1 F x) (hdF : ∀ x ∈ ball c R, extDeriv F x = 0)
    (hφc : ContinuousOn φ (ball c R)) (hβc : ContinuousOn β (ball c R))
    (hφ : ∀ x ∈ ball c R, cliffordProjection o ρ J.kahlerForm (φ x) = φ x)
    (hβ : ∀ x ∈ ball c R, cliffordProjection o ρ J.kahlerForm (β x) = 0)
    (hφβ : ∀ x ∈ ball c R, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r)
    (hβK : ∀ x ∈ ball c R, ‖β x‖ ^ 2 ≤ K / r * max (1 - ‖φ x‖ ^ 2) 0 + K / r ^ 2)
    (hη : ∀ x ∈ ball c R, ‖η x‖ ≤ H)
    (hFeq : ∀ x ∈ ball c R, (alternatingFormEquiv E 2).symm (F x) +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (F x)) = (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 E) - η x)
    (hFm : ∀ x ∈ ball c R, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv E 2).symm (F x) -
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (F x)))‖ ≤
        r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C) (hσ : σ ∈ Ioo 0 R) :
    (defectMeasure μ r φ β (closedBall c σ)).toReal ≤
      σ / 2 * (1 + C / √r) * deriv (fun s ↦ (defectMeasure μ r φ β (closedBall c s)).toReal) σ +
        ((1 + C) * K + √2 * H / 2 + C) * (μ.toSphere.real univ / 2 + μ.real (ball (0 : E) 1)) *
          σ ^ 4 := by
  have hr0 : 0 < r := by linarith
  have hH : 0 ≤ H := (norm_nonneg _).trans (hη c (mem_ball_self (hσ.1.trans hσ.2)))
  -- The `ω`-component of the curvature equation, up to the forcing.
  have hcurv : ∀ x ∈ ball c R, |⟪J.kahlerForm, (alternatingFormEquiv E 2).symm (F x)⟫ / 2 -
      r / 8 * (1 - ‖φ x‖ ^ 2 + ‖β x‖ ^ 2)| ≤ √2 * H / 4 := fun x hx ↦
    (abs_inner_div_two_sub_le_of_add_hodgeStar_eq hQ hkl
      (AlmostComplexStructure.hodgeStar_kahlerForm h₀ h₂₃ hkl he)
      (AlmostComplexStructure.norm_kahlerForm_sq_eq_two
        (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃))
      (hφ x hx) (hβ x hx) hr0.le (hFeq x hx)).trans (by gcongr; exact hη x hx)
  -- The coarse bound on `|β|²` gives `r |β|² ≤ 2 K`, since `w₊ ≤ 1`.
  have hβB : ∀ x ∈ ball c R, r * ‖β x‖ ^ 2 ≤ 2 * K := fun x hx ↦
    mul_le_two_mul_of_le_div_mul_add_div (sq_nonneg _) (sq_nonneg _) hr (hβK x hx)
  have hmax : max (K / 2 + 2 * (√2 * H / 4)) ((1 + C) * (2 * K) / 4 + 2 * K / 8 + √2 * H / 4 +
      C / √2) ≤ (1 + C) * K + √2 * H / 2 + C := by
    have hC2 : C / √2 ≤ C := div_le_self hC₀ (Real.one_le_sqrt.2 one_le_two)
    have hsH : 0 ≤ √2 * H := by positivity
    exact max_le (by nlinarith [mul_nonneg hC₀ hK]) (by nlinarith [mul_nonneg hC₀ hK])
  refine (toReal_defectMeasure_closedBall_le_mul_deriv_add (μ := μ) h₀ h₂₃ hkl he hr hK hC₀ hF
    hdF hφc hβc hcurv hφβ hβB hFm hσ).trans ?_
  gcongr

/-- *Quadratic lower bound for the defect energy where $`\alpha` is small.* Fix constants
$`K, C, H \ge 0`, a radius $`R > 0` and a threshold $`s_0 < 1`. There are constants
$`c_0, c, \rho_0 > 0` with the following property. Let $`r \ge 1` with $`8 K \le (1 - s_0) r`. On
the ball $`\operatorname{ball}(x_0, R)` let $`F` be a closed $`C^1` two-form field, let $`\varphi`,
$`\beta` be continuous fields of positive half-spinors in the canonical line of {lean}`J` and in its
complement, and let $`\alpha` be a differentiable function with $`|\alpha| = |\varphi|` (the
coefficient of $`\varphi = \alpha u_0`), whose covariant derivative for the connection form $`b` is
$`\nabla_a \alpha`. Suppose that on the ball the curvature equation
$`F + \star F = (r / 4) \omega - q(\sqrt{r} (\varphi + \beta)) - \eta` holds, with Taubes's coarse
bounds $`|\varphi|^2 + |\beta|^2 \le 1 + K / r`, $`|\beta|^2 \le (K / r) w_+ + K / r^2`,
$`|\nabla_a \alpha|^2 \le K r w_+ + K` and
$`\|F^-\| \le (r / (4 \sqrt{2})) (1 + C / \sqrt{r}) w_+ + C`, where
$`w_+ = \max(1 - |\varphi|^2, 0)` and $`F^- = (F - \star F) / 2`, and the forcing bound
$`\|\eta\| \le H`. If $`|\alpha(x_0)|^2 \le s_0`, for instance if $`x_0` is a zero of $`\alpha`
($`s_0 = 0`), then the defect energy $`\nu = \delta \, d\mu`,
$`\delta = (r / 4) |1 - |\varphi|^2 - |\beta|^2|`, satisfies $`\nu(B_{\sigma}) \ge c \sigma^2` for
every $`c_0 / \sqrt{r} \le \sigma \le \rho_0`. -/
theorem exists_forall_ofReal_mul_sq_le_measure_closedBall_of_add_hodgeStar_eq {K C H R s₀ : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hH : 0 ≤ H) (hR : 0 < R) (hs₀ : s₀ < 1) :
    ∃ c₀ > 0, ∃ c > 0, ∃ ρ₀ > 0, ∀ r, 1 ≤ r → 8 * K ≤ (1 - s₀) * r →
      ∀ (F : E → E [⋀^Fin 2]→L[ℝ] ℝ) (φ β : E → positiveHalfSpinors o ρ) (α : E → ℂ)
        (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (η : E → ⋀[ℝ]^2 E) (x₀ : E),
      (∀ x ∈ ball x₀ R, ContDiffAt ℝ 1 F x) → (∀ x ∈ ball x₀ R, extDeriv F x = 0) →
      ContinuousOn φ (ball x₀ R) → ContinuousOn β (ball x₀ R) →
      (∀ x ∈ ball x₀ R, DifferentiableAt ℝ α x) → (∀ x ∈ ball x₀ R, ‖φ x‖ = ‖α x‖) →
      (∀ x ∈ ball x₀ R, cliffordProjection o ρ J.kahlerForm (φ x) = φ x) →
      (∀ x ∈ ball x₀ R, cliffordProjection o ρ J.kahlerForm (β x) = 0) →
      (∀ x ∈ ball x₀ R, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r) →
      (∀ x ∈ ball x₀ R, ‖β x‖ ^ 2 ≤ K / r * max (1 - ‖φ x‖ ^ 2) 0 + K / r ^ 2) →
      (∀ x ∈ ball x₀ R, ‖covariantDeriv b α x‖ ^ 2 ≤ K * r * max (1 - ‖φ x‖ ^ 2) 0 + K) →
      (∀ x ∈ ball x₀ R, ‖η x‖ ≤ H) →
      (∀ x ∈ ball x₀ R, (alternatingFormEquiv E 2).symm (F x) +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (F x)) = (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 E) - η x) →
      (∀ x ∈ ball x₀ R, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv E 2).symm (F x) -
          o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (F x)))‖ ≤
          r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C) →
      ‖α x₀‖ ^ 2 ≤ s₀ →
      ∀ σ, c₀ / √r ≤ σ → σ ≤ ρ₀ →
        ENNReal.ofReal (c * σ ^ 2) ≤ defectMeasure μ r φ β (closedBall x₀ σ) := by
  obtain ⟨c₀, hc₀, c, hc, ρ₀, hρ₀, hdens⟩ :=
    exists_forall_ofReal_mul_sq_le_withDensity_closedBall_of_norm_sq_le
      (G := positiveHalfSpinors o ρ) (F := positiveHalfSpinors o ρ) (μ := μ) Fact.out hK le_rfl hC
      (K' := ((1 + C) * K + √2 * H / 2 + C) * (μ.toSphere.real univ / 2 + μ.real (ball (0 : E) 1)))
      (by positivity) hR hs₀
  refine ⟨c₀, hc₀, c, hc, ρ₀, hρ₀, fun r hr hrK F φ β α b η x₀ hF hdF hφc hβc hα hφα hφ hβ
    hφβ hβK hgrad hη hFeq hFm hx₀ ↦ ?_⟩
  rw [defectMeasure_def]
  refine hdens r hr hrK φ β α b x₀ hφc hβc hα hφα hφβ hβK hgrad (fun s hs ↦ ?_) hx₀
  -- Taubes's monotonicity inequality holds at every radius below `R`.
  rw [← defectMeasure_def μ r φ β, zero_mul, add_zero, mul_one]
  exact (measure_closedBall_le_mul_deriv_add_of_add_hodgeStar_eq (μ := μ) h₀ h₂₃ hQ hkl he hr hK
    hC hF hdF hφc hβc hφ hβ hφβ hβK hη hFeq hFm hs).trans_eq (by ring)

/-- *Covering the set where $`\alpha` is small.* Fix constants $`K, C, H \ge 0`, a radius $`R > 0`
and a threshold $`s_0 < 1`. There are constants $`c_0, c, \rho_0 > 0` with the following property.
Let $`r \ge 1` with $`8 K \le (1 - s_0) r`, and let the fields $`F`, $`\varphi`, $`\beta`,
$`\alpha`, $`b`, $`\eta` satisfy the hypotheses of
{name}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_add_hodgeStar_eq`
on a set $`U`. Let $`Z` be a set of points with $`|\alpha|^2 \le s_0`, such as zeros of $`\alpha`
($`s_0 = 0`) or points of a set $`\{|\alpha|^2 \le c\}`, $`0 \le c < 1`, containing the support of a
cutoff current whose cutoff $`\chi` equals $`1` on $`(c, \infty)` ($`s_0 = c`), with
$`\operatorname{ball}(x, R) \subseteq U` for every $`x \in Z`. Then for every $`\sigma > 0` with
$`\sigma \le 2 \rho_0`, as soon as $`r \ge (2 c_0 / \sigma)^2`, the set $`Z` is covered by at most
$`4 \nu(Z_{\sigma/2}) / (c \sigma^2)` closed balls of radius $`\sigma` centred in $`Z`, where
$`\nu = \delta \, d\mu` is the defect energy, $`\delta = (r / 4) |1 - |\varphi|^2 - |\beta|^2|`, and
$`Z_{\sigma/2}` is the closed $`\sigma / 2`-thickening of $`Z`. -/
theorem exists_forall_coveringNumber_le_of_add_hodgeStar_eq {K C H R s₀ : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hR : 0 < R) (hs₀ : s₀ < 1) :
    ∃ c₀ > 0, ∃ c > 0, ∃ ρ₀ > 0, ∀ r, 1 ≤ r → 8 * K ≤ (1 - s₀) * r →
      ∀ (F : E → E [⋀^Fin 2]→L[ℝ] ℝ) (φ β : E → positiveHalfSpinors o ρ) (α : E → ℂ)
        (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (η : E → ⋀[ℝ]^2 E) (U Z : Set E),
      (∀ x ∈ U, ContDiffAt ℝ 1 F x) → (∀ x ∈ U, extDeriv F x = 0) →
      ContinuousOn φ U → ContinuousOn β U →
      (∀ x ∈ U, DifferentiableAt ℝ α x) → (∀ x ∈ U, ‖φ x‖ = ‖α x‖) →
      (∀ x ∈ U, cliffordProjection o ρ J.kahlerForm (φ x) = φ x) →
      (∀ x ∈ U, cliffordProjection o ρ J.kahlerForm (β x) = 0) →
      (∀ x ∈ U, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r) →
      (∀ x ∈ U, ‖β x‖ ^ 2 ≤ K / r * max (1 - ‖φ x‖ ^ 2) 0 + K / r ^ 2) →
      (∀ x ∈ U, ‖covariantDeriv b α x‖ ^ 2 ≤ K * r * max (1 - ‖φ x‖ ^ 2) 0 + K) →
      (∀ x ∈ U, ‖η x‖ ≤ H) →
      (∀ x ∈ U, (alternatingFormEquiv E 2).symm (F x) +
        o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (F x)) = (r / 4) • J.kahlerForm -
          (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (φ x + β x)) : ⋀[ℝ]^2 E) - η x) →
      (∀ x ∈ U, ‖(2⁻¹ : ℝ) • ((alternatingFormEquiv E 2).symm (F x) -
          o.hodgeStar hkl ((alternatingFormEquiv E 2).symm (F x)))‖ ≤
          r / (4 * √2) * (1 + C / √r) * max (1 - ‖φ x‖ ^ 2) 0 + C) →
      (∀ x ∈ Z, ‖α x‖ ^ 2 ≤ s₀ ∧ ball x R ⊆ U) →
      ∀ σ : ℝ≥0, σ ≠ 0 → (σ : ℝ) ≤ 2 * ρ₀ → (2 * c₀ / σ) ^ 2 ≤ r →
        (coveringNumber σ Z : ℝ≥0∞) ≤ ENNReal.ofReal (4 / (c * σ ^ 2)) *
          defectMeasure μ r φ β (cthickening (σ / 2) Z) := by
  obtain ⟨c₀, hc₀, c, hc, ρ₀, hρ₀, hdens⟩ :=
    exists_forall_ofReal_mul_sq_le_measure_closedBall_of_add_hodgeStar_eq (μ := μ) (ρ := ρ) h₀ h₂₃
      hQ hkl he hK hC hH hR hs₀
  refine ⟨c₀, hc₀, c, hc, ρ₀, hρ₀, fun r hr hrK F φ β α b η U Z hF hdF hφc hβc hα hφα hφ hβ hφβ
    hβK hgrad hη hFeq hFm hZ σ hσ hσρ₀ hrσ ↦ ?_⟩
  refine TauCeti.coveringNumber_le_of_mul_sq_le_measure_closedBall_of_sq_le hc
    (fun x hx ↦ ?_) hσ hσρ₀ hrσ
  obtain ⟨hx₀, hU⟩ := hZ x hx
  exact hdens r hr hrK F φ β α b η x (fun y hy ↦ hF y (hU hy)) (fun y hy ↦ hdF y (hU hy))
    (hφc.mono hU) (hβc.mono hU) (fun y hy ↦ hα y (hU hy)) (fun y hy ↦ hφα y (hU hy))
    (fun y hy ↦ hφ y (hU hy)) (fun y hy ↦ hβ y (hU hy)) (fun y hy ↦ hφβ y (hU hy))
    (fun y hy ↦ hβK y (hU hy)) (fun y hy ↦ hgrad y (hU hy)) (fun y hy ↦ hη y (hU hy))
    (fun y hy ↦ hFeq y (hU hy)) (fun y hy ↦ hFm y (hU hy)) hx₀

end TauCeti.SeibergWitten
