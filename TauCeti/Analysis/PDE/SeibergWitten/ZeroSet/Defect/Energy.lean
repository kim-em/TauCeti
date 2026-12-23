/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Covering
import scripts.DocRoles

set_option doc.verso true

/-!
# The defect energy of a ball centred where the spinor component is small

In the large-parameter analysis of the Seiberg–Witten equations on a symplectic four-manifold, a
solution at parameter $`r` has normalized spinor $`\chi = \alpha u_0 + \beta`, and its *defect
energy* on a set $`B` is

$`E_r(B) = (r / 4) \int_B |1 - |\chi|^2| = (r / 4) \int_B |1 - |\alpha|^2 - |\beta|^2|`.

Write $`w_+ = \max(1 - |\alpha|^2, 0)`. Among Taubes's coarse a priori estimates, which hold with a
constant $`C` independent of $`r` and of the solution, are

* $`|\alpha|^2 + |\beta|^2 \le 1 + C / r`, of which only $`|\alpha|^2 \le 1 + C / r` is used here,
* $`|\beta|^2 \le (C / r) w_+ + C / r^2`,
* $`|\nabla_a \alpha|^2 \le C r w_+ + C`.

Since $`w_+ \le 1`, the last bound gives $`|\nabla_a \alpha| = O(\sqrt{r})`. By the gauge-invariant
inequality $`|d |\alpha|^2| \le 2 |\alpha| |\nabla_a \alpha|`
({name}`TauCeti.SeibergWitten.norm_fderiv_norm_sq_le_mul_norm_covariantDeriv`) and the mean value
inequality, $`|\alpha|^2` therefore grows at most linearly, at rate $`O(\sqrt{r})`
({forward}`TauCeti.SeibergWitten.norm_sq_le_norm_sq_add_mul_dist`). Fix a threshold $`s_0 < 1` and a
centre $`x_0` with $`|\alpha(x_0)|^2 \le s_0`: a zero of $`\alpha` ($`s_0 = 0`), a point where
$`|\alpha| \le 1 / 2` as in Taubes's monotonicity argument ($`s_0 = 1 / 4`), or a point of a set
$`\{|\alpha|^2 \le c\}`, $`0 \le c < 1`, containing the support of a cutoff current whose cutoff
$`\chi` equals $`1` on $`(c, \infty)` ($`s_0 = c`,
{name}`TauCeti.SeibergWitten.tsupport_cutoffCurrent_subset`). On the ball of radius
$`\rho = c_0 / \sqrt{r}` about $`x_0`, with $`256 C c_0^2 \le (1 - s_0)^2`, the growth bound keeps
$`|\alpha|^2 \le s_0 + (1 - s_0) / 4`, while $`|\beta|^2 \le (1 - s_0) / 4` once
$`8 C \le (1 - s_0) r`, so the defect density is at least $`(1 - s_0) / 2` there
({forward}`TauCeti.SeibergWitten.one_sub_div_two_le_one_sub_norm_sq_sub_norm_sq_of_norm_sq_le`).
Hence

$`E_r(B_{\rho}) \ge (r (1 - s_0) / 8) \operatorname{Vol}(B_{\rho})`

({forward}`TauCeti.SeibergWitten.ofReal_mul_measure_le_setLIntegral_of_norm_sq_le`). For an additive
Haar measure on a space of dimension four,
$`\operatorname{Vol}(B_{\rho}) = \operatorname{Vol}(B_1) \rho^4`, and the radius
$`\rho = c_0 / \sqrt{r}` gives

$`E_r(B_{c_0 / \sqrt{r}}) \ge c_1 / r`,  $`c_1 = (1 - s_0) c_0^4 \operatorname{Vol}(B_1) / 8`

({forward}`TauCeti.SeibergWitten.ofReal_div_le_setLIntegral_of_norm_sq_le`). This is the lower bound
at the smallest scale which Taubes's monotonicity inequality for the defect energy propagates to the
quadratic lower bound $`E_r(B_{\sigma}) + A \sigma^4 \ge c' \sigma^2` for all radii
$`c_0 / \sqrt{r} \le \sigma \le 1`
({name (scope := "TauCeti.Analysis.Calculus.PowerGrowth")}`TauCeti.mul_sq_le_add_of_le_mul_deriv_add`).
The constants $`c_0` and $`c_1` depend only on $`C`, on $`s_0` and on the measure of the unit ball,
not on $`r` or on the solution. Stated for the measure $`E_r = \delta \, d\mu`, with the
monotonicity inequality
$`E_r(B_{\sigma}) \le (\sigma / 2) (1 + C \sigma) (1 + C_1 r^{-1/2}) E_r'(\sigma) + K' \sigma^4` as
a hypothesis, the propagation gives $`E_r(B_{\sigma}) \ge c \sigma^2` for
$`c_0 / \sqrt{r} \le \sigma \le \rho_0`
({forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_withDensity_closedBall_of_norm_sq_le`);
this is the step shared by the flat chart and the Darboux chart.

The statements are local: the hypotheses are only required on the ball itself. As in
{module}`TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent`, the space $`E` plays the role of a
coordinate chart, $`\alpha` is a section of the trivial line with connection form $`a = i b`, and
$`\beta` takes values in an arbitrary normed group. The measure in the integral is arbitrary; the
volume of the ball is computed only for an additive Haar measure.

## Main definitions

* {forward}`TauCeti.SeibergWitten.defectMeasure`: the defect measure
  $`(r / 4) |1 - |\alpha|^2 - |\beta|^2| \mu`, whose value on a set is its defect energy.

## Main results

* {forward}`TauCeti.SeibergWitten.toReal_defectMeasure_apply`:
  $`E_r(B) = (r / 4) \int_B |1 - |\alpha|^2 - |\beta|^2|` as real numbers, and
  {forward}`TauCeti.SeibergWitten.mul_setIntegral_abs_le_four_mul_toReal`: a bound $`E_r(B) \le A`
  gives the $`L^1` defect bound $`r \int_B |1 - |\alpha|^2 - |\beta|^2| \le 4 A`.
* {forward}`TauCeti.SeibergWitten.norm_sq_le_norm_sq_add_mul_dist`:
  $`|\alpha(y)|^2 \le |\alpha(x_0)|^2 + 2 A G |y - x_0|` on a convex set containing $`x_0`, if
  $`|\alpha| \le A` and $`|\nabla_a \alpha| \le G` there.
* {forward}`TauCeti.SeibergWitten.one_sub_div_two_le_one_sub_norm_sq_sub_norm_sq_of_norm_sq_le`:
  under the coarse bounds, $`1 - |\alpha|^2 - |\beta|^2 \ge (1 - s_0) / 2` on the ball of radius
  $`\rho` about a point with $`|\alpha|^2 \le s_0`, when $`256 C r \rho^2 \le (1 - s_0)^2`.
* {forward}`TauCeti.SeibergWitten.ofReal_mul_measure_le_setLIntegral_of_norm_sq_le`:
  $`E_r(B_{\rho}) \ge (r (1 - s_0) / 8) \mu(B_{\rho})`.
* {forward}`TauCeti.SeibergWitten.ofReal_mul_measure_ball_le_setLIntegral_of_norm_sq_le`: the Haar
  measure form $`E_r(B_{\rho}) \ge (r (1 - s_0) / 8) \rho^n \mu(B_1)` in dimension $`n`.
* {forward}`TauCeti.SeibergWitten.ofReal_div_le_setLIntegral_of_norm_sq_le`: in dimension four,
  $`E_r(B_{c_0 / \sqrt{r}}) \ge c_1 / r`.
* {forward}`TauCeti.SeibergWitten.ofReal_div_le_withDensity_closedBall_of_norm_sq_le`: the same
  bound for the measure $`\delta \, d\mu`, with $`|\varphi| = |\alpha|`.
* {forward}`TauCeti.SeibergWitten.exists_forall_ofReal_mul_sq_le_withDensity_closedBall_of_norm_sq_le`:
  the quadratic lower bound $`E_r(B_{\sigma}) \ge c \sigma^2` from Taubes's monotonicity inequality.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 3 (Propositions 3.1 and 3.2).
-/

public section

open Metric MeasureTheory Module

namespace TauCeti.SeibergWitten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  {α : E → ℂ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {β : E → F} {x₀ : E}

/-- *Linear growth of $`|\alpha|^2`.* Let {lean}`s` be a convex set containing {lean}`x₀`. If
$`|\alpha| \le A` and $`|\nabla_a \alpha| \le G` on {lean}`s`, then
$`|\alpha(y)|^2 \le |\alpha(x_0)|^2 + 2 A G |y - x_0|` on {lean}`s`. -/
theorem norm_sq_le_norm_sq_add_mul_dist {s : Set E} {A G : ℝ} (hs : Convex ℝ s) (hx₀ : x₀ ∈ s)
    (hα : ∀ y ∈ s, DifferentiableAt ℝ α y) (hA : ∀ y ∈ s, ‖α y‖ ≤ A)
    (hG : ∀ y ∈ s, ‖covariantDeriv b α y‖ ≤ G) {y : E} (hy : y ∈ s) :
    ‖α y‖ ^ 2 ≤ ‖α x₀‖ ^ 2 + 2 * A * G * dist y x₀ := by
  have hd : ∀ z ∈ s, DifferentiableAt ℝ (fun y ↦ ‖α y‖ ^ 2) z := fun z hz ↦
    (hα z hz).hasFDerivAt.norm_sq.differentiableAt
  have hbound : ∀ z ∈ s, ‖fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) z‖ ≤ 2 * A * G := by
    intro z hz
    refine (norm_fderiv_norm_sq_le_mul_norm_covariantDeriv (b := b) (hα z hz)).trans ?_
    have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA z hz)
    gcongr
    exacts [hA z hz, hG z hz]
  have := hs.norm_image_sub_le_of_norm_fderiv_le hd hbound hx₀ hy
  rw [Real.norm_eq_abs, ← dist_eq_norm] at this
  linarith [le_abs_self (‖α y‖ ^ 2 - ‖α x₀‖ ^ 2)]

/-- *The spinor is small near a point where {lean}`α` is small.* Let $`s_0 \ge |\alpha(x_0)|^2`.
Suppose that, on the closed ball of radius {lean}`ρ` about {lean}`x₀`, the coarse large-parameter
bounds $`|\alpha|^2 \le 1 + C / r` (a consequence of $`|\alpha|^2 + |\beta|^2 \le 1 + C / r`),
$`|\beta|^2 \le (C / r) w_+ + C / r^2` and $`|\nabla_a \alpha|^2 \le C r w_+ + C` hold, where
$`w_+ = \max(1 - |\alpha|^2, 0)`. If $`r \ge 1`, $`8 C \le (1 - s_0) r` and
$`256 C r \rho^2 \le (1 - s_0)^2`, then $`1 - |\alpha|^2 - |\beta|^2 \ge (1 - s_0) / 2` on that
ball. At a zero of {lean}`α`, with $`s_0 = 0`, the bound is $`1 / 2`. -/
theorem one_sub_div_two_le_one_sub_norm_sq_sub_norm_sq_of_norm_sq_le {C r ρ s₀ : ℝ} (hC : 0 ≤ C)
    (hr : 1 ≤ r) (hrC : 8 * C ≤ (1 - s₀) * r) (hρ : 256 * C * r * ρ ^ 2 ≤ (1 - s₀) ^ 2)
    (hα : ∀ y ∈ closedBall x₀ ρ, DifferentiableAt ℝ α y)
    (hmod : ∀ y ∈ closedBall x₀ ρ, ‖α y‖ ^ 2 ≤ 1 + C / r)
    (hβ : ∀ y ∈ closedBall x₀ ρ, ‖β y‖ ^ 2 ≤ C / r * max (1 - ‖α y‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ closedBall x₀ ρ,
      ‖covariantDeriv b α y‖ ^ 2 ≤ C * r * max (1 - ‖α y‖ ^ 2) 0 + C)
    (hx₀ : ‖α x₀‖ ^ 2 ≤ s₀) {y : E} (hy : y ∈ closedBall x₀ ρ) :
    (1 - s₀) / 2 ≤ 1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2 := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  -- The margin `1 - s₀` is nonnegative, since `0 ≤ 8 C ≤ (1 - s₀) r`.
  have hs₀ : 0 ≤ 1 - s₀ := nonneg_of_mul_nonneg_left (by linarith) hr₀
  -- The vacuum defect `w₊ = max (1 - |α|²) 0` is at most one.
  have hw : ∀ z, max (1 - ‖α z‖ ^ 2) 0 ≤ 1 := fun z ↦ max_le (by nlinarith [norm_nonneg (α z)])
    zero_le_one
  have hw₀ : ∀ z, 0 ≤ max (1 - ‖α z‖ ^ 2) 0 := fun z ↦ le_max_right _ _
  -- The bounds `|α| ≤ √2` and `|∇_a α| ≤ √(2 C r)` on the ball.
  have hCr : C / r ≤ 1 := (div_le_one hr₀).2 (by nlinarith)
  have hA : ∀ z ∈ closedBall x₀ ρ, ‖α z‖ ≤ √2 := fun z hz ↦
    Real.le_sqrt_of_sq_le (by linarith [hmod z hz])
  have hG : ∀ z ∈ closedBall x₀ ρ, ‖covariantDeriv b α z‖ ≤ √(2 * C * r) := fun z hz ↦
    Real.le_sqrt_of_sq_le (by nlinarith [hgrad z hz, hw z, hw₀ z, mul_nonneg hC hr₀.le])
  have hgrowth := norm_sq_le_norm_sq_add_mul_dist (convex_closedBall x₀ ρ)
    (mem_closedBall_self (dist_nonneg.trans hy)) hα hA hG hy
  -- On the ball, `2 √2 √(2 C r) |y - x₀| ≤ (1 - s₀) / 4`, since its square is
  -- `16 C r |y - x₀|² ≤ (1 - s₀)² / 16`.
  have hdist : dist y x₀ ≤ ρ := hy
  have hd₀ : 0 ≤ dist y x₀ := dist_nonneg
  have hsq : (2 * √2 * √(2 * C * r) * dist y x₀) ^ 2 = 16 * (C * r) * dist y x₀ ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by positivity)]
    ring
  have hsmall : 2 * √2 * √(2 * C * r) * dist y x₀ ≤ (1 - s₀) / 4 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [hsq]
    have : dist y x₀ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hd₀ hdist 2
    nlinarith [mul_nonneg hC hr₀.le]
  -- `|β|² ≤ C / r + C / r² ≤ 2 C / r ≤ (1 - s₀) / 4`.
  have hβsmall : ‖β y‖ ^ 2 ≤ (1 - s₀) / 4 := by
    have hCr' : C / r ^ 2 ≤ C / r :=
      div_le_div_of_nonneg_left hC hr₀ (by nlinarith)
    have h8 : C / r ≤ (1 - s₀) / 8 := by
      rw [div_le_iff₀ hr₀]
      linarith
    have := hβ y hy
    nlinarith [hw y, mul_le_mul_of_nonneg_left (hw y) (div_nonneg hC hr₀.le)]
  linarith

/-- For $`\varepsilon > 0`, every $`c_0 > 0` dominates a radius $`c > 0` with
$`256 C c^2 \le \varepsilon`, the smallness condition under which the coarse bounds control the
defect energy at the smallest scale ({forward}`ofReal_div_le_setLIntegral_of_norm_sq_le`, with
$`\varepsilon = (1 - s_0)^2`). -/
theorem exists_le_and_mul_sq_le {C c₀ ε : ℝ} (hc₀ : 0 < c₀) (hε : 0 < ε) :
    ∃ c, 0 < c ∧ c ≤ c₀ ∧ 256 * C * c ^ 2 ≤ ε := by
  set t := min 1 ε
  have ht : 0 < t := lt_min one_pos hε
  -- Only the positive part `D = max C 0` of `C` matters.
  set D := max C 0
  set c := min c₀ (t * (16 * (D + 1))⁻¹)
  have h₁ : c * (16 * (D + 1)) ≤ t :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
      (inv_mul_cancel_right₀ (by positivity) t)
  have hc : 0 < c := lt_min hc₀ (by positivity)
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  have ht₁ : t ≤ 1 := min_le_left _ _
  have htε : t ≤ ε := min_le_right _ _
  have hCD : 256 * C * c ^ 2 ≤ 256 * D * c ^ 2 := by
    gcongr
    exact le_max_left _ _
  nlinarith [mul_le_mul h₁ h₁ (by positivity) ht.le,
    mul_nonneg (sq_nonneg c) (by positivity : (0 : ℝ) ≤ D ^ 2 + D + 1)]

variable [MeasurableSpace E]

/-- The *defect measure* $`(r / 4) |1 - |\alpha|^2 - |\beta|^2| \mu` of the normalized spinor
$`\chi = \alpha u_0 + \beta` at parameter {lean}`r`. Its value on a set $`B` is the defect energy
$`E_r(B)` ({forward}`defectMeasure_apply`). Only the norm of {lean}`α` enters, so {lean}`α` may take
values in any normed group; for instance it may be the canonical-line component
$`\varphi = \alpha u_0` itself. -/
noncomputable def defectMeasure {G : Type*} [NormedAddCommGroup G] (μ : Measure E) (r : ℝ)
    (α : E → G) (β : E → F) : Measure E :=
  μ.withDensity fun y ↦ ENNReal.ofReal (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The defect measure is the measure with density $`(r / 4) |1 - |\alpha|^2 - |\beta|^2|` against
{lean}`μ`. -/
theorem defectMeasure_def {G : Type*} [NormedAddCommGroup G] (μ : Measure E) (r : ℝ)
    (α : E → G) (β : E → F) :
    defectMeasure μ r α β =
      μ.withDensity fun y ↦ ENNReal.ofReal (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) :=
  (rfl)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The defect measure of a set $`B` is the defect energy
$`E_r(B) = (r / 4) \int_B |1 - |\alpha|^2 - |\beta|^2|`. -/
theorem defectMeasure_apply {G : Type*} [NormedAddCommGroup G] (μ : Measure E) [SFinite μ]
    (r : ℝ) (α : E → G) (β : E → F) (s : Set E) :
    defectMeasure μ r α β s = ∫⁻ y in s, ENNReal.ofReal (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) ∂μ :=
  withDensity_apply' _ s

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- For $`r \ge 0`, the real value of the defect measure of a set $`B` is the Bochner integral
$`(r / 4) \int_B |1 - |\alpha|^2 - |\beta|^2|`. If the density is not integrable on $`B`, both sides
are $`0`. -/
theorem toReal_defectMeasure_apply {G : Type*} [NormedAddCommGroup G] {μ : Measure E}
    [SFinite μ] {r : ℝ} {α : E → G} {β : E → F} {s : Set E} (hr : 0 ≤ r)
    (hm : AEStronglyMeasurable (fun y ↦ 1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2) (μ.restrict s)) :
    (defectMeasure μ r α β s).toReal = r / 4 * ∫ y in s, |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2| ∂μ := by
  have hm' :
      AEStronglyMeasurable (fun y ↦ r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) (μ.restrict s) := by
    simpa only [Real.norm_eq_abs] using hm.norm.const_mul (r / 4)
  rw [defectMeasure_apply, ← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ by positivity) hm']

open scoped ENNReal in
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A bound $`E_r(B) \le A` on the defect energy gives the $`L^1` defect bound
$`r \int_B |1 - |\alpha|^2 - |\beta|^2| \le 4 A`. -/
theorem mul_setIntegral_abs_le_four_mul_toReal {G : Type*} [NormedAddCommGroup G]
    {μ : Measure E} [SFinite μ] {r : ℝ} {α : E → G} {β : E → F} {s : Set E} {A : ℝ≥0∞}
    (hr : 0 ≤ r) (hA : A ≠ ∞) (hle : defectMeasure μ r α β s ≤ A)
    (hm : AEStronglyMeasurable (fun y ↦ 1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2) (μ.restrict s)) :
    r * ∫ y in s, |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2| ∂μ ≤ 4 * A.toReal := by
  have h := ENNReal.toReal_mono hA hle
  rw [toReal_defectMeasure_apply hr hm] at h
  linarith

section OpensMeasurable

variable [OpensMeasurableSpace E]

/-- *The defect energy of a small ball about a point where {lean}`α` is small.* Let
$`s_0 \ge |\alpha(x_0)|^2`. Under the coarse large-parameter bounds on the closed ball of radius
{lean}`ρ` about {lean}`x₀`, with $`r \ge 1`, $`8 C \le (1 - s_0) r` and
$`256 C r \rho^2 \le (1 - s_0)^2`, the defect energy
$`E_r = (r / 4) \int |1 - |\alpha|^2 - |\beta|^2|` of that ball is at least $`r (1 - s_0) / 8` times
its measure, for every measure {lean}`μ`. -/
theorem ofReal_mul_measure_le_setLIntegral_of_norm_sq_le {μ : Measure E} {C r ρ s₀ : ℝ}
    (hC : 0 ≤ C) (hr : 1 ≤ r) (hrC : 8 * C ≤ (1 - s₀) * r)
    (hρ : 256 * C * r * ρ ^ 2 ≤ (1 - s₀) ^ 2)
    (hα : ∀ y ∈ closedBall x₀ ρ, DifferentiableAt ℝ α y)
    (hmod : ∀ y ∈ closedBall x₀ ρ, ‖α y‖ ^ 2 ≤ 1 + C / r)
    (hβ : ∀ y ∈ closedBall x₀ ρ, ‖β y‖ ^ 2 ≤ C / r * max (1 - ‖α y‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ closedBall x₀ ρ,
      ‖covariantDeriv b α y‖ ^ 2 ≤ C * r * max (1 - ‖α y‖ ^ 2) 0 + C)
    (hx₀ : ‖α x₀‖ ^ 2 ≤ s₀) :
    ENNReal.ofReal (r * (1 - s₀) / 8) * μ (closedBall x₀ ρ) ≤
      ∫⁻ y in closedBall x₀ ρ, ENNReal.ofReal (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) ∂μ := by
  rw [← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
  have := one_sub_div_two_le_one_sub_norm_sq_sub_norm_sq_of_norm_sq_le hC hr hrC hρ hα hmod hβ
    hgrad hx₀ hy
  calc r * (1 - s₀) / 8 = r / 4 * ((1 - s₀) / 2) := by ring
    _ ≤ r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2| := by
      gcongr
      exact this.trans (le_abs_self _)

end OpensMeasurable

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- *The defect energy of a small ball about a point where {lean}`α` is small, for a Haar measure.*
For an additive Haar measure {lean}`μ` on a space of dimension $`n`, under the hypotheses of
{name}`ofReal_mul_measure_le_setLIntegral_of_norm_sq_le` and $`\rho \ge 0`, the defect energy of the
closed ball of radius {lean}`ρ` about {lean}`x₀` is at least $`(r (1 - s_0) / 8) \rho^n \mu(B_1)`,
where $`B_1` is the unit ball. -/
theorem ofReal_mul_measure_ball_le_setLIntegral_of_norm_sq_le {μ : Measure E}
    [μ.IsAddHaarMeasure] {C r ρ s₀ : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) (hrC : 8 * C ≤ (1 - s₀) * r)
    (hρ₀ : 0 ≤ ρ) (hρ : 256 * C * r * ρ ^ 2 ≤ (1 - s₀) ^ 2)
    (hα : ∀ y ∈ closedBall x₀ ρ, DifferentiableAt ℝ α y)
    (hmod : ∀ y ∈ closedBall x₀ ρ, ‖α y‖ ^ 2 ≤ 1 + C / r)
    (hβ : ∀ y ∈ closedBall x₀ ρ, ‖β y‖ ^ 2 ≤ C / r * max (1 - ‖α y‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ closedBall x₀ ρ,
      ‖covariantDeriv b α y‖ ^ 2 ≤ C * r * max (1 - ‖α y‖ ^ 2) 0 + C)
    (hx₀ : ‖α x₀‖ ^ 2 ≤ s₀) :
    ENNReal.ofReal (r * (1 - s₀) / 8 * ρ ^ finrank ℝ E) * μ (ball 0 1) ≤
      ∫⁻ y in closedBall x₀ ρ, ENNReal.ofReal (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) ∂μ := by
  refine le_of_eq_of_le ?_
    (ofReal_mul_measure_le_setLIntegral_of_norm_sq_le (μ := μ) hC hr hrC hρ hα hmod hβ hgrad hx₀)
  have hs₀ : 0 ≤ 1 - s₀ := nonneg_of_mul_nonneg_left (by linarith) (zero_lt_one.trans_le hr)
  rw [Measure.addHaar_closedBall μ x₀ hρ₀, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

/-- *The defect energy at the smallest scale.* Let {lean}`μ` be an additive Haar measure on a space
of dimension four, let $`s_0 \ge |\alpha(x_0)|^2` and let $`c_0 \ge 0` with
$`256 C c_0^2 \le (1 - s_0)^2`. Under the coarse large-parameter bounds on the closed ball of radius
$`c_0 / \sqrt{r}` about {lean}`x₀`, with $`r \ge 1` and $`8 C \le (1 - s_0) r`, the defect energy of
that ball satisfies

$`E_r(B_{c_0 / \sqrt{r}}) \ge c_1 / r`,  $`c_1 = (1 - s_0) c_0^4 \mu(B_1) / 8`.

The constant $`c_1` does not depend on {lean}`r` or on the fields. At a zero of {lean}`α`, with
$`s_0 = 0`, it is $`c_0^4 \mu(B_1) / 8`. -/
theorem ofReal_div_le_setLIntegral_of_norm_sq_le {μ : Measure E} [μ.IsAddHaarMeasure]
    (hE : finrank ℝ E = 4) {C r c₀ s₀ : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hrC : 8 * C ≤ (1 - s₀) * r) (hc₀ : 0 ≤ c₀) (hc₀C : 256 * C * c₀ ^ 2 ≤ (1 - s₀) ^ 2)
    (hα : ∀ y ∈ closedBall x₀ (c₀ / √r), DifferentiableAt ℝ α y)
    (hmod : ∀ y ∈ closedBall x₀ (c₀ / √r), ‖α y‖ ^ 2 ≤ 1 + C / r)
    (hβ : ∀ y ∈ closedBall x₀ (c₀ / √r),
      ‖β y‖ ^ 2 ≤ C / r * max (1 - ‖α y‖ ^ 2) 0 + C / r ^ 2)
    (hgrad : ∀ y ∈ closedBall x₀ (c₀ / √r),
      ‖covariantDeriv b α y‖ ^ 2 ≤ C * r * max (1 - ‖α y‖ ^ 2) 0 + C)
    (hx₀ : ‖α x₀‖ ^ 2 ≤ s₀) :
    ENNReal.ofReal ((1 - s₀) * c₀ ^ 4 * μ.real (ball 0 1) / 8 / r) ≤
      ∫⁻ y in closedBall x₀ (c₀ / √r),
        ENNReal.ofReal (r / 4 * |1 - ‖α y‖ ^ 2 - ‖β y‖ ^ 2|) ∂μ := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hs₀ : 0 ≤ 1 - s₀ := nonneg_of_mul_nonneg_left (by linarith) hr₀
  have hsq : √r ^ 2 = r := Real.sq_sqrt hr₀.le
  have hsqrt : 0 < √r := Real.sqrt_pos.2 hr₀
  -- At the radius `ρ = c₀ / √r`, `256 C r ρ² = 256 C c₀²` and
  -- `(r (1 - s₀) / 8) ρ⁴ = (1 - s₀) c₀⁴ / (8 r)`.
  have hρ : 256 * C * r * (c₀ / √r) ^ 2 ≤ (1 - s₀) ^ 2 := by
    rw [div_pow, hsq, mul_div_assoc', mul_div_right_comm, mul_div_cancel_right₀ _ hr₀.ne']
    linarith
  have hρ4 : r * (1 - s₀) / 8 * (c₀ / √r) ^ 4 = (1 - s₀) * c₀ ^ 4 / 8 / r := by
    rw [div_pow, show √r ^ 4 = (√r ^ 2) ^ 2 by ring, hsq]
    field_simp
  refine le_of_eq_of_le ?_ (ofReal_mul_measure_ball_le_setLIntegral_of_norm_sq_le (μ := μ) hC hr
    hrC (div_nonneg hc₀ hsqrt.le) hρ hα hmod hβ hgrad hx₀)
  rw [hE, hρ4, ← ofReal_measureReal (measure_ball_lt_top (μ := μ)).ne,
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

/-- The smallest-scale lower bound $`E_r(B_{c_0 / \sqrt{r}}) \ge c_1 / r`,
$`c_1 = (1 - s_0) c_0^4 |B_1| / 8`, for the defect energy $`\delta \, d\mu`,
$`\delta = (r / 4) |1 - |\varphi|^2 - |\beta|^2|`, at a point {lean}`x₀` with
$`|\alpha(x_0)|^2 \le s_0`, when $`|\varphi| = |\alpha|`
({name}`TauCeti.SeibergWitten.ofReal_div_le_setLIntegral_of_norm_sq_le`). -/
theorem ofReal_div_le_withDensity_closedBall_of_norm_sq_le {G : Type*} [NormedAddCommGroup G]
    {φ : E → G} {μ : Measure E} [μ.IsAddHaarMeasure] (hE : finrank ℝ E = 4) {K r c₀ s₀ : ℝ}
    (hK : 0 ≤ K) (hr : 1 ≤ r) (hrK : 8 * K ≤ (1 - s₀) * r) (hc₀ : 0 ≤ c₀)
    (hc₀K : 256 * K * c₀ ^ 2 ≤ (1 - s₀) ^ 2)
    (hα : ∀ y ∈ closedBall x₀ (c₀ / √r), DifferentiableAt ℝ α y)
    (hφα : ∀ y ∈ closedBall x₀ (c₀ / √r), ‖φ y‖ = ‖α y‖)
    (hφβ : ∀ y ∈ closedBall x₀ (c₀ / √r), ‖φ y‖ ^ 2 + ‖β y‖ ^ 2 ≤ 1 + K / r)
    (hβK : ∀ y ∈ closedBall x₀ (c₀ / √r),
      ‖β y‖ ^ 2 ≤ K / r * max (1 - ‖φ y‖ ^ 2) 0 + K / r ^ 2)
    (hgrad : ∀ y ∈ closedBall x₀ (c₀ / √r),
      ‖covariantDeriv b α y‖ ^ 2 ≤ K * r * max (1 - ‖φ y‖ ^ 2) 0 + K)
    (hx₀ : ‖α x₀‖ ^ 2 ≤ s₀) :
    ENNReal.ofReal ((1 - s₀) * c₀ ^ 4 * μ.real (ball (0 : E) 1) / 8 / r) ≤
      (μ.withDensity fun x ↦ ENNReal.ofReal (r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|))
        (closedBall x₀ (c₀ / √r)) := by
  have h := ofReal_div_le_setLIntegral_of_norm_sq_le (μ := μ) (b := b) (β := β) hE hK hr hrK hc₀
    hc₀K hα (fun y hy ↦ by rw [← hφα y hy]; linarith [hφβ y hy, sq_nonneg ‖β y‖])
    (fun y hy ↦ by rw [← hφα y hy]; exact hβK y hy)
    (fun y hy ↦ by rw [← hφα y hy]; exact hgrad y hy) hx₀
  rw [withDensity_apply _ measurableSet_closedBall]
  refine h.trans_eq (setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_)
  rw [hφα y hy]

/-- *Quadratic lower bound for the defect energy from the monotonicity inequality.* Let {lean}`μ` be
an additive Haar measure on a space of dimension four, and fix constants $`K, C, C_1, K' \ge 0`, a
radius $`R > 0` and a threshold $`s_0 < 1`. There are constants $`c_0, c, \rho_0 > 0` with the
following property. Let $`r \ge 1` with $`8 K \le (1 - s_0) r`, and let $`x_0` be a point with
$`|\alpha(x_0)|^2 \le s_0`, such as a zero of $`\alpha` ($`s_0 = 0`) or a point of a set
$`\{|\alpha|^2 \le c\}`, $`0 \le c < 1`, containing the support of a cutoff current whose cutoff
$`\chi` equals $`1` on $`(c, \infty)` ($`s_0 = c`). Suppose that on the ball
$`\operatorname{ball}(x_0, R)` the fields $`\varphi` and $`\beta` are continuous, $`\alpha` is
differentiable with $`|\alpha| = |\varphi|`, and Taubes's coarse bounds
$`|\varphi|^2 + |\beta|^2 \le 1 + K / r`, $`|\beta|^2 \le (K / r) w_+ + K / r^2` and
$`|\nabla_a \alpha|^2 \le K r w_+ + K` hold, where $`w_+ = \max(1 - |\varphi|^2, 0)`. If the defect
energy $`\nu = \delta \, d\mu`, $`\delta = (r / 4) |1 - |\varphi|^2 - |\beta|^2|`, satisfies
Taubes's monotonicity inequality

$`\nu(B_{\sigma}) \le (\sigma / 2) (1 + C \sigma) (1 + C_1 / \sqrt{r}) \frac{d}{d\sigma} \nu(B_{\sigma}) + K' \sigma^4`

at every radius $`0 < \sigma < R`, then $`\nu(B_{\sigma}) \ge c \sigma^2` for every
$`c_0 / \sqrt{r} \le \sigma \le \rho_0`. The integration
({name}`TauCeti.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_ae_le`) propagates the
smallest-scale bound {name}`ofReal_div_le_withDensity_closedBall_of_norm_sq_le`. -/
theorem exists_forall_ofReal_mul_sq_le_withDensity_closedBall_of_norm_sq_le {G : Type*}
    [NormedAddCommGroup G] {μ : Measure E} [μ.IsAddHaarMeasure] (hE : finrank ℝ E = 4)
    {K C C₁ K' R s₀ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hK' : 0 ≤ K') (hR : 0 < R)
    (hs₀ : s₀ < 1) :
    ∃ c₀ > 0, ∃ c > 0, ∃ ρ₀ > 0, ∀ r, 1 ≤ r → 8 * K ≤ (1 - s₀) * r →
      ∀ (φ : E → G) (β : E → F) (α : E → ℂ) (b : E → E [⋀^Fin 1]→L[ℝ] ℝ) (x₀ : E),
      ContinuousOn φ (ball x₀ R) → ContinuousOn β (ball x₀ R) →
      (∀ x ∈ ball x₀ R, DifferentiableAt ℝ α x) → (∀ x ∈ ball x₀ R, ‖φ x‖ = ‖α x‖) →
      (∀ x ∈ ball x₀ R, ‖φ x‖ ^ 2 + ‖β x‖ ^ 2 ≤ 1 + K / r) →
      (∀ x ∈ ball x₀ R, ‖β x‖ ^ 2 ≤ K / r * max (1 - ‖φ x‖ ^ 2) 0 + K / r ^ 2) →
      (∀ x ∈ ball x₀ R, ‖covariantDeriv b α x‖ ^ 2 ≤ K * r * max (1 - ‖φ x‖ ^ 2) 0 + K) →
      (∀ σ ∈ Set.Ioo 0 R,
        ((μ.withDensity fun x ↦ ENNReal.ofReal (r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|))
            (closedBall x₀ σ)).toReal ≤
          σ / 2 * (1 + C * σ) * (1 + C₁ / √r) * deriv (fun s ↦ ((μ.withDensity fun x ↦
              ENNReal.ofReal (r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|)) (closedBall x₀ s)).toReal) σ +
            K' * σ ^ 4) →
      ‖α x₀‖ ^ 2 ≤ s₀ →
      ∀ σ, c₀ / √r ≤ σ → σ ≤ ρ₀ →
        ENNReal.ofReal (c * σ ^ 2) ≤ (μ.withDensity fun x ↦
          ENNReal.ofReal (r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|)) (closedBall x₀ σ) := by
  have hB₁ : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  have hs₀' : 0 < 1 - s₀ := sub_pos.2 hs₀
  -- The smallest scale `c₀ / √r` is at most `R / 2` and keeps `|α|²` below `s₀ + (1 - s₀) / 4`.
  obtain ⟨c₀, hc₀, hc₀R, hc₀K⟩ := exists_le_and_mul_sq_le (C := K) (half_pos hR) (pow_pos hs₀' 2)
  obtain ⟨c, hc, ρ₀, hρ₀, hdens⟩ :=
    TauCeti.exists_forall_ofReal_mul_sq_le_measure_closedBall_of_ae_le (X := E) hC hC₁ hK' hc₀
      (by positivity : 0 < (1 - s₀) * c₀ ^ 4 * μ.real (ball (0 : E) 1) / 8) (half_pos hR)
  refine ⟨c₀, hc₀, c, hc, ρ₀, hρ₀, fun r hr hrK φ β α b x₀ hφc hβc hα hφα hφβ hβK hgrad hmono hx₀
    σ hσ hσρ₀ ↦ ?_⟩
  have hδ : ContinuousOn (fun x ↦ r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|) (ball x₀ R) :=
    continuousOn_const.mul ((continuousOn_const.sub (hφc.norm.pow 2)).sub (hβc.norm.pow 2)).abs
  have hfin : ∀ s < R, (μ.withDensity fun x ↦
      ENNReal.ofReal (r / 4 * |1 - ‖φ x‖ ^ 2 - ‖β x‖ ^ 2|)) (closedBall x₀ s) ≠ ⊤ := by
    intro s hs
    rw [withDensity_apply _ measurableSet_closedBall]
    exact ((hδ.mono (closedBall_subset_ball hs)).integrableOn_compact
      (isCompact_closedBall x₀ s)).setLIntegral_lt_top.ne
  refine hdens r hr _ x₀ (hfin _ (half_lt_self hR))
    (Filter.Eventually.of_forall fun s hs ↦ ?_) ?_ σ hσ hσρ₀
  · -- The monotonicity inequality holds at every radius below `R`.
    exact hmono s ⟨(by positivity : 0 ≤ c₀ / √r).trans_lt hs.1, hs.2.trans (half_lt_self hR)⟩
  · -- The defect energy at the smallest scale.
    have hsR : c₀ / √r < R :=
      (div_le_self hc₀.le (Real.one_le_sqrt.2 hr)).trans_lt
        (hc₀R.trans_lt (half_lt_self hR))
    have hsub : closedBall x₀ (c₀ / √r) ⊆ ball x₀ R := closedBall_subset_ball hsR
    rw [← ENNReal.ofReal_le_iff_le_toReal (hfin _ hsR)]
    exact ofReal_div_le_withDensity_closedBall_of_norm_sq_le hE hK hr hrK hc₀.le hc₀K
      (fun y hy ↦ hα y (hsub hy)) (fun y hy ↦ hφα y (hsub hy)) (fun y hy ↦ hφβ y (hsub hy))
      (fun y hy ↦ hβK y (hsub hy)) (fun y hy ↦ hgrad y (hsub hy)) hx₀

end TauCeti.SeibergWitten
