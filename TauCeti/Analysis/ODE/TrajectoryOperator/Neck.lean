/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.FourierMode
public import TauCeti.Analysis.ODE.TrajectoryOperator.Kernel
public import TauCeti.Analysis.ODE.TrajectoryOperator.ScalarGreen
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.Topology.MetricSpace.Pseudo.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernel and cokernel cancellation on a neck

The operators $`D_1 = d/ds + \operatorname{tanh}(s)` and $`D_2 = d/ds - \operatorname{tanh}(s)` from
$`W^{1,2}(\mathbb{R})` to $`L^2(\mathbb{R})` have kernel and cokernel of dimensions $`(1, 0)` and
$`(0, 1)`, the nonzero space spanned by $`\operatorname{sech}(s)` in each case. Gluing the positive
end of $`D_1` to the negative end of $`D_2` along a neck of length $`2R` gives the operator

$`D_R = d/ds - a_R(s)`, $`a_R(s) = 1 - \operatorname{tanh}(s + R) + \operatorname{tanh}(s - R)`

({forward}`TauCeti.neckCoeff`), which is $`D_1` near $`s = -R` and $`D_2` near $`s = R`, and whose
coefficient tends to $`1` at both ends. Both statements hold in every $`C^k` norm with exponential
rates. The $`k`-th derivative of $`a_R` at $`s - R` differs from that of
-{name (full := Real.tanh)}`tanh` at $`s` by at most $`C \exp (2 (s - 2 R))`, and at $`s + R` from
that of {name (full := Real.tanh)}`tanh` at $`s` by at most $`C \exp (-2 (s + 2 R))`, so the
translated operators converge to $`D_1` and $`D_2` locally in $`C^k` as $`R \to \infty`; for each
$`R` the $`k`-th derivative of $`a_R - 1` is at most $`C \exp (2 (|R| - |s|))`. All of this follows
from the exponential decay of the derivatives of {name (full := Real.tanh)}`tanh`
({name}`Real.exists_abs_iteratedDeriv_succ_tanh_le`), since
$`a_R(s) - 1 = \operatorname{tanh}(s - R) - \operatorname{tanh}(s + R)`.

This file shows that $`D_R` is invertible, for every $`R`: the kernel of $`D_1` cancels against the
cokernel of $`D_2`, so the index $`0 = 1 + (-1)` is additive under gluing while the kernel and the
cokernel separately are not. It also shows that the inverse is not uniformly bounded as the neck
grows: as a map into $`W^{1,2}` its norm is at least $`\exp (2 R) / 2`, while its values satisfy the
$`L^p` bound $`\|u\|_{L^p} \le 2 \exp (4 |R|) \|D_R u\|_{L^p}`, which gives the graph-norm bound
$`\|u\| \le (1 + (1 + \|a_R\|_{L^{\infty}}) 2 \exp (4 |R|)) \|D_R u\|`. These are the two phenomena
that the stabilized linear gluing theorem for Cauchy–Riemann operators accounts for: an obstruction
map from $`\ker D_1 \oplus \ker D_2` to stabilizing cokernel representatives, here a nonzero map
$`\mathbb{R} \to \mathbb{R}`, and inverse bounds that are uniform only after stabilization.

The equation $`v' = a_R v` has the explicit positive solution

$`F_R(s) = \exp s \cdot \operatorname{cosh}(s - R) / \operatorname{cosh}(s + R)`

({forward}`TauCeti.neckSolution`), with $`F_R(s) / \exp s \to \exp (\mp 2 R)` as $`s \to \pm\infty`,
and the adjoint equation $`v' = -a_R v` has the solution $`1 / F_R`. Neither is square integrable,
so neither equation has a nonzero square-integrable solution. More precisely $`F_R` grows like
$`\exp s` at $`+\infty`, so $`D_R` is injective on $`W^{1,p}(\mathbb{R}, E)` for every real Banach
space $`E` and every $`1 \le p \le \infty`
({name}`TauCeti.WeakDerivStep.injective_trajectoryOperator_of_scalarGrowth`).

The inverse of $`D_R` is explicit. Since
$`F_R(s) = \exp s \cdot \operatorname{cosh}(s - R) / \operatorname{cosh}(s + R)` and the second
factor lies between $`\exp (-2 |R|)` and $`\exp (2 |R|)`, the solution grows at rate $`1` up to a
factor: $`F_R(s) \le \exp (4 |R|) \exp (-(t - s)) F_R(t)` for all $`s` and $`t`. So the Green
integral of {module}`TauCeti.Analysis.ODE.TrajectoryOperator.ScalarGreen` applies: for a real Banach
space $`E` and $`1 \le p < \infty`, $`D_R` is a bijection from $`W^{1,p}(\mathbb{R}, E)` onto
$`L^p(\mathbb{R}, E)` with $`\|u\|_{L^p} \le 2 \exp (4 |R|) \|D_R u\|_{L^p}`, and its inverse sends
every $`f \in L^p(\mathbb{R}, E)` to

$`u(s) = -F_R(s) \int_{t > s} f(t) / F_R(t) dt`.

For the lower bound on the inverse, the translated kernel element
$`\xi_R(s) = \operatorname{sech}(s + R)` of $`D_1` satisfies
$`D_R \xi_R = -\exp (s - R) / (\operatorname{cosh}(s - R) \operatorname{cosh}(s + R))`, and
pointwise
$`|D_R \xi_R (s)| \le 2 \exp (-2 R) \operatorname{sech}(s - R) = 2 \exp (-2 R) \xi_R (-s)`, so
$`\|D_R \xi_R\| \le 2 \exp (-2 R) \|\xi_R\|` in $`L^2`.

The operator is written in the convention $`D_A u = u' + A u` of
{name}`TauCeti.WeakDerivStep.trajectoryOperator`, with the coefficient $`A(s) = -a_R(s) \cdot id`
acting on a real Banach space $`E`. The scalar example is $`E = \mathbb{R}`; $`E = \mathbb{C}` is
its complexification, the zero Fourier mode of the cylinder operator
$`\partial_s + i \partial_t - a_R(s)`. The other Fourier modes $`d/ds - (a_R + 2\pi k)`, $`k \ne 0`,
are invertible with inverse of norm at most $`1` for every $`R \ge 0`
({module}`TauCeti.Analysis.ODE.TrajectoryOperator.FourierMode`, which applies because $`|a_R| \le 1`
and $`|a_R'| \le 1`), so on the cylinder the cancellation and the growth of the inverse are carried
by the zero mode alone.

## Main declarations

* {forward}`TauCeti.neckCoeff`: the coefficient
  $`a_R(s) = 1 - \operatorname{tanh}(s + R) + \operatorname{tanh}(s - R)`, with the closed form
  {forward}`TauCeti.neckCoeff_eq`, the bounds $`-1 < a_R \le 1` for $`R \ge 0` and $`|a_R'| \le 1`,
  the limits $`1` at both ends, and the exponential comparisons with
  -{name (full := Real.tanh)}`tanh` and {name (full := Real.tanh)}`tanh` after translation by
  $`\mp R`.
* {forward}`TauCeti.exists_abs_iteratedDeriv_neckCoeff_sub_add_iteratedDeriv_tanh_le` and
  {forward}`TauCeti.exists_abs_iteratedDeriv_neckCoeff_add_sub_iteratedDeriv_tanh_le`: the
  exponential $`C^k` comparisons of the translated coefficients with
  -{name (full := Real.tanh)}`tanh` and {name (full := Real.tanh)}`tanh`, with the resulting local
  $`C^k` convergence {forward}`TauCeti.tendstoUniformlyOn_iteratedDeriv_neckCoeff_sub` and
  {forward}`TauCeti.tendstoUniformlyOn_iteratedDeriv_neckCoeff_add` as $`R \to \infty`.
* {forward}`TauCeti.exists_abs_iteratedDeriv_neckCoeff_sub_one_le`: the exponential $`C^k`
  convergence of the coefficient to $`1` at both ends.
* {forward}`TauCeti.neckSolution`: the positive solution $`F_R` of $`v' = a_R v`, with its
  asymptotics and the growth bound {forward}`TauCeti.neckSolution_le_mul_exp_mul_neckSolution`.
* {forward}`TauCeti.squareIntegrableSolutions_neg_neckCoeff_smul_id` and
  {forward}`TauCeti.squareIntegrableSolutions_neckCoeff_smul_id`: neither $`v' = a_R v` nor
  $`v' = -a_R v` has a nonzero square-integrable solution.
* {forward}`TauCeti.WeakDerivStep.ker_trajectoryOperator_neg_neckCoeff_smul_id`,
  {forward}`TauCeti.WeakDerivStep.range_trajectoryOperator_neg_neckCoeff_smul_id` and
  {forward}`TauCeti.WeakDerivStep.bijective_trajectoryOperator_neg_neckCoeff_smul_id`: $`D_R` has
  zero kernel and is surjective.
* {forward}`TauCeti.WeakDerivStep.norm_prev_le_mul_norm_trajectoryOperator_neg_neckCoeff_smul_id`:
  the $`L^p` value bound $`\|u\|_{L^p} \le 2 \exp (4 |R|) \|D_R u\|_{L^p}` (not a graph-norm bound;
  with {name}`TauCeti.WeakDerivStep.norm_le_mul_norm_trajectoryOperator_of_scalarGrowth` the
  graph-norm constant is $`1 + (1 + \|a_R\|_{L^{\infty}}) 2 \exp (4 |R|)`).
* {forward}`TauCeti.WeakDerivStep.prev_ae_eq_scalarGreenIntegral_neckSolution_of_trajectoryOperator_ae_eq`:
  the inverse of $`D_R` is the integral $`-F_R(s) \int_{t > s} f(t) / F_R(t) dt` on all of $`L^p`.
* {forward}`TauCeti.WeakDerivStep.exists_norm_trajectoryOperator_neg_neckCoeff_smul_id_le`: the test
  path $`\operatorname{sech}(s + R)` has $`\|D_R u\| \le 2 \exp (-2 R) \|u\|`.
* {forward}`TauCeti.WeakDerivStep.exp_div_two_le_of_forall_norm_le_mul_norm_trajectoryOperator_neckCoeff`:
  hence every bound $`\|u\| \le C \|D_R u\|` has $`C \ge \exp (2 R) / 2`; so does every bound
  $`\|u\|_{L^2} \le C \|D_R u\|` on the values alone
  ({forward (full := TauCeti.WeakDerivStep.exp_div_two_le_of_forall_norm_prev_le_mul_norm_trajectoryOperator_neckCoeff)}`exp_div_two_le_of_forall_norm_prev_le_mul_norm_trajectoryOperator_neckCoeff`).
* {forward}`TauCeti.WeakDerivStep.norm_le_norm_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id`,
  {forward}`TauCeti.WeakDerivStep.ker_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id` and
  {forward}`TauCeti.WeakDerivStep.range_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id`:
  for $`R \ge 0` and $`k \ne 0`, the $`k`-th Fourier mode $`d/ds - (a_R + 2\pi k)` of the cylinder
  operator has zero kernel, is onto, and satisfies $`\|u\| \le \|D u\|`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Chapter 10 (gluing, including the linear gluing of
  Cauchy–Riemann operators).
* M. Schwarz, _Morse Homology_, Birkhäuser, 1993, Chapter 2 (the linearized trajectory operator
  and the additivity of its index under gluing).
* W. A. Coppel, _Dichotomies in Stability Theory_, Lecture Notes in Mathematics *629*,
  Springer (1978) (the Green function of $`u' = a(t) u + f` under an exponential dichotomy).
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace Set Real
open scoped ENNReal Topology

namespace TauCeti

/-! ### The coefficient $`a_R` -/

/-- The coefficient $`a_R(s) = 1 - \operatorname{tanh}(s + R) + \operatorname{tanh}(s - R)` of the
operator $`d/ds - a_R` on a neck of length $`2 R`, obtained by gluing
$`d/ds + \operatorname{tanh}(s + R)` to $`d/ds - \operatorname{tanh}(s - R)`. -/
def neckCoeff (R s : ℝ) : ℝ := 1 - tanh (s + R) + tanh (s - R)

theorem neckCoeff_def (R s : ℝ) : neckCoeff R s = 1 - tanh (s + R) + tanh (s - R) := (rfl)

/-- The closed form
$`a_R(s) = 1 - 2 \operatorname{sinh}(2 R) / (\operatorname{cosh}(2 s) + \operatorname{cosh}(2 R))`
of the neck coefficient. -/
theorem neckCoeff_eq (R s : ℝ) :
    neckCoeff R s = 1 - 2 * sinh (2 * R) / (cosh (2 * s) + cosh (2 * R)) := by
  have h₁ := (cosh_pos (s + R)).ne'
  have h₂ := (cosh_pos (s - R)).ne'
  have hc : cosh (2 * s) + cosh (2 * R) = 2 * cosh (s + R) * cosh (s - R) := by
    rw [show 2 * s = (s + R) + (s - R) by ring, show 2 * R = (s + R) - (s - R) by ring,
      cosh_add (s + R) (s - R), cosh_sub (s + R) (s - R)]
    ring
  have hs : sinh (2 * R) = sinh (s + R) * cosh (s - R) - cosh (s + R) * sinh (s - R) := by
    rw [show 2 * R = (s + R) - (s - R) by ring, sinh_sub (s + R) (s - R)]
  rw [neckCoeff_def, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, hc, hs]
  field_simp
  ring

@[fun_prop]
theorem continuous_neckCoeff (R : ℝ) : Continuous (neckCoeff R) := by
  unfold neckCoeff
  fun_prop

@[fun_prop]
theorem contDiff_neckCoeff (R : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (neckCoeff R) := by
  unfold neckCoeff
  fun_prop

/-- The neck coefficient is greater than $`-1`. -/
theorem neg_one_lt_neckCoeff (R s : ℝ) : -1 < neckCoeff R s := by
  rw [neckCoeff_def]
  linarith [tanh_lt_one (s + R), neg_one_lt_tanh (s - R)]

/-- For $`R \ge 0` the neck coefficient is at most $`1`. -/
theorem neckCoeff_le_one {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : neckCoeff R s ≤ 1 := by
  rw [neckCoeff_def]
  linarith [tanh_strictMono.monotone (by linarith : s - R ≤ s + R)]

/-- For $`R \ge 0` the neck coefficient satisfies $`|a_R| \le 1`. -/
theorem abs_neckCoeff_le_one {R : ℝ} (hR : 0 ≤ R) (s : ℝ) : |neckCoeff R s| ≤ 1 :=
  abs_le.2 ⟨(neg_one_lt_neckCoeff R s).le, neckCoeff_le_one hR s⟩

/-- The neck coefficient satisfies $`|a_R| \le 3` for every {lean}`R`. -/
theorem abs_neckCoeff_le_three (R s : ℝ) : |neckCoeff R s| ≤ 3 := by
  refine abs_le.2 ⟨by linarith [neg_one_lt_neckCoeff R s], ?_⟩
  rw [neckCoeff_def]
  linarith [tanh_lt_one (s - R), neg_one_lt_tanh (s + R)]

/-- Since
$`a_R = 1 - 2 \operatorname{sinh}(2 R) / (\operatorname{cosh}(2 s) + \operatorname{cosh}(2 R))`, the
coefficient tends to $`1` along any filter on which $`\operatorname{cosh}(2 s)` tends to infinity.
-/
private theorem tendsto_neckCoeff_of_tendsto {l : Filter ℝ} (R : ℝ)
    (h : Tendsto (fun s ↦ cosh (2 * s)) l atTop) :
    Tendsto (neckCoeff R) l (𝓝 1) := by
  have := (tendsto_const_nhds (x := 1)).sub ((tendsto_const_nhds (x := 2 * sinh (2 * R))).mul
    (tendsto_atTop_add_const_right _ (cosh (2 * R)) h).inv_tendsto_atTop)
  simpa [funext (neckCoeff_eq R), div_eq_mul_inv] using this

/-- The neck coefficient tends to $`1` at $`+\infty`. -/
theorem tendsto_neckCoeff_atTop (R : ℝ) : Tendsto (neckCoeff R) atTop (𝓝 1) :=
  tendsto_neckCoeff_of_tendsto R (tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop two_pos))

/-- The neck coefficient tends to $`1` at $`-\infty`. -/
theorem tendsto_neckCoeff_atBot (R : ℝ) : Tendsto (neckCoeff R) atBot (𝓝 1) :=
  tendsto_neckCoeff_of_tendsto R (tendsto_cosh_atBot.comp (tendsto_id.const_mul_atBot two_pos))

/-- The derivative of the neck coefficient,
$`a_R'(s) = 4 \operatorname{sinh}(2 R) \operatorname{sinh}(2 s) / (\operatorname{cosh}(2 s) + \operatorname{cosh}(2 R))^2`.
-/
theorem hasDerivAt_neckCoeff (R s : ℝ) :
    HasDerivAt (neckCoeff R)
      (4 * sinh (2 * R) * sinh (2 * s) / (cosh (2 * s) + cosh (2 * R)) ^ 2) s := by
  have hD : 0 < cosh (2 * s) + cosh (2 * R) := add_pos (cosh_pos _) (cosh_pos _)
  have h := ((((hasDerivAt_id' s).const_mul 2).cosh.add_const (cosh (2 * R))).inv
    hD.ne').const_mul (2 * sinh (2 * R)) |>.const_sub 1
  convert h using 1
  · funext x
    rw [neckCoeff_eq, div_eq_mul_inv, Pi.inv_apply]
  · field_simp
    ring

/-- The derivative of the neck coefficient as a difference of two squared hyperbolic secants,
$`a_R'(s) = \operatorname{sech}^2(s - R) - \operatorname{sech}^2(s + R)`, from differentiating
{lean}`1 - tanh (s + R) + tanh (s - R)` term by term. -/
theorem hasDerivAt_neckCoeff_one_div_cosh_sq (R s : ℝ) :
    HasDerivAt (neckCoeff R) (1 / cosh (s - R) ^ 2 - 1 / cosh (s + R) ^ 2) s := by
  have h₁ := (hasDerivAt_tanh (s + R)).comp s ((hasDerivAt_id' s).add_const R)
  have h₂ := (hasDerivAt_tanh (s - R)).comp s ((hasDerivAt_id' s).sub_const R)
  convert (h₁.const_sub 1).add h₂ using 1
  · funext x
    simp [neckCoeff_def]
  · ring

/-- The derivative of the neck coefficient,
$`a_R'(s) = \operatorname{sech}^2(s - R) - \operatorname{sech}^2(s + R)`, is a difference of two
numbers in $`(0, 1]`, so $`|a_R'| \le 1`. -/
theorem abs_deriv_neckCoeff_le_one (R s : ℝ) : |deriv (neckCoeff R) s| ≤ 1 := by
  have hb (x : ℝ) : 0 ≤ 1 / cosh x ^ 2 ∧ 1 / cosh x ^ 2 ≤ 1 := by
    have hx := one_le_cosh x
    exact ⟨by positivity, div_le_one_of_le₀ (by nlinarith) (by positivity)⟩
  rw [(hasDerivAt_neckCoeff_one_div_cosh_sq R s).deriv, abs_le]
  constructor <;> linarith [hb (s + R), hb (s - R)]

/-- The derivative of the neck coefficient is bounded by $`4 |\operatorname{sinh}(2 R)| / D`. -/
private theorem norm_deriv_neckCoeff_le (R s : ℝ) :
    ‖deriv (neckCoeff R) s‖ ≤ 4 * |sinh (2 * R)| * (cosh (2 * s) + cosh (2 * R))⁻¹ := by
  have hD : 0 < cosh (2 * s) + cosh (2 * R) := add_pos (cosh_pos _) (cosh_pos _)
  have hs : |sinh (2 * s)| ≤ cosh (2 * s) + cosh (2 * R) := by
    rw [abs_le]
    constructor <;> linarith [sinh_lt_cosh (x := 2 * s), sinh_lt_cosh (x := -(2 * s)),
      sinh_neg (2 * s), cosh_neg (2 * s), cosh_pos (2 * R)]
  calc ‖deriv (neckCoeff R) s‖
      = 4 * |sinh (2 * R)| * |sinh (2 * s)| / (cosh (2 * s) + cosh (2 * R)) ^ 2 := by
        simp [(hasDerivAt_neckCoeff R s).deriv, abs_of_pos hD]
    _ ≤ 4 * |sinh (2 * R)| * (cosh (2 * s) + cosh (2 * R)) /
        (cosh (2 * s) + cosh (2 * R)) ^ 2 := by gcongr
    _ = _ := by field_simp

private theorem tendsto_deriv_neckCoeff_of_tendsto {l : Filter ℝ} (R : ℝ)
    (h : Tendsto (fun s ↦ cosh (2 * s)) l atTop) :
    Tendsto (deriv (neckCoeff R)) l (𝓝 0) := by
  refine squeeze_zero_norm (norm_deriv_neckCoeff_le R) ?_
  simpa using (tendsto_const_nhds (x := 4 * |sinh (2 * R)|)).mul
    (tendsto_atTop_add_const_right _ (cosh (2 * R)) h).inv_tendsto_atTop

/-- The derivative of the neck coefficient tends to $`0` at $`+\infty`. -/
theorem tendsto_deriv_neckCoeff_atTop (R : ℝ) : Tendsto (deriv (neckCoeff R)) atTop (𝓝 0) :=
  tendsto_deriv_neckCoeff_of_tendsto R
    (tendsto_cosh_atTop.comp (tendsto_id.const_mul_atTop two_pos))

/-- The derivative of the neck coefficient tends to $`0` at $`-\infty`. -/
theorem tendsto_deriv_neckCoeff_atBot (R : ℝ) : Tendsto (deriv (neckCoeff R)) atBot (𝓝 0) :=
  tendsto_deriv_neckCoeff_of_tendsto R
    (tendsto_cosh_atBot.comp (tendsto_id.const_mul_atBot two_pos))

/-- *The neck near $`-R` is $`d/ds + \operatorname{tanh}(s)`.* After translation by $`-R`, the neck
coefficient differs from {lean}`-tanh` by at most $`2 \exp (2 (s - 2 R))`; so
$`a_R(s - R) \to -\operatorname{tanh}(s)` uniformly on every half-line $`s \le c`, exponentially
fast as $`R \to \infty`. -/
theorem abs_neckCoeff_sub_add_tanh_le (R s : ℝ) :
    |neckCoeff R (s - R) + tanh s| ≤ 2 * exp (2 * (s - 2 * R)) := by
  have h : neckCoeff R (s - R) + tanh s = 1 + tanh (s - 2 * R) := by
    rw [neckCoeff_def, sub_add_cancel, show s - R - R = s - 2 * R by ring]
    ring
  rw [h, abs_of_pos (by linarith [neg_one_lt_tanh (s - 2 * R)])]
  exact one_add_tanh_le _

/-- *The neck near {lean}`R` is $`d/ds - \operatorname{tanh}(s)`.* After translation by {lean}`R`,
the neck coefficient differs from {name}`tanh` by at most $`2 \exp (-2 (s + 2 R))`; so
$`a_R(s + R) \to \operatorname{tanh}(s)` uniformly on every half-line $`s \ge c`, exponentially fast
as $`R \to \infty`. -/
theorem abs_neckCoeff_add_sub_tanh_le (R s : ℝ) :
    |neckCoeff R (s + R) - tanh s| ≤ 2 * exp (-(2 * (s + 2 * R))) := by
  have h : neckCoeff R (s + R) - tanh s = 1 - tanh (s + 2 * R) := by
    rw [neckCoeff_def, add_sub_cancel_right, show s + R + R = s + 2 * R by ring]
    ring
  rw [h, abs_of_pos (by linarith [tanh_lt_one (s + 2 * R)])]
  exact one_sub_tanh_le _

/-! ### Convergence of the coefficient in every $`C^k` norm -/

/-- Every derivative of positive order of the neck coefficient is the difference
$`\operatorname{tanh}^{(n+1)}(s - R) - \operatorname{tanh}^{(n+1)}(s + R)` of two translated
derivatives of {name}`tanh`. -/
theorem iteratedDeriv_succ_neckCoeff (n : ℕ) (R s : ℝ) :
    iteratedDeriv (n + 1) (neckCoeff R) s =
      iteratedDeriv (n + 1) tanh (s - R) - iteratedDeriv (n + 1) tanh (s + R) := by
  have h₁ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ 1 - tanh (x + R)) s := by fun_prop
  have h₂ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun x ↦ tanh (x - R)) s := by fun_prop
  rw [show neckCoeff R = fun x ↦ (1 - tanh (x + R)) + tanh (x - R) from
      funext (neckCoeff_def R), iteratedDeriv_fun_add h₁ h₂, iteratedDeriv_const_sub n.succ_pos,
    iteratedDeriv_neg, iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]
  ring

/-- *The neck near $`-R` is $`d/ds + \operatorname{tanh}(s)` in every $`C^k` norm.* For each order
{lean}`k` there is a constant $`C` such that, for every $`R` and $`s`, the {lean}`k`-th derivative
of the neck coefficient at $`s - R` differs from that of {lean}`-tanh` at $`s` by at most
$`C \exp (2 (s - 2 R))`. So the translated coefficients $`a_R(\cdot - R)` converge to {lean}`-tanh`
in $`C^k` on every half-line $`s \le c`, exponentially fast as $`R \to \infty`. At order $`0` this
is {name}`TauCeti.abs_neckCoeff_sub_add_tanh_le`. -/
theorem exists_abs_iteratedDeriv_neckCoeff_sub_add_iteratedDeriv_tanh_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R s, |iteratedDeriv k (neckCoeff R) (s - R) + iteratedDeriv k tanh s| ≤
      C * exp (2 * (s - 2 * R)) := by
  cases k with
  | zero => exact ⟨2, zero_le_two, fun R s ↦ by simpa using abs_neckCoeff_sub_add_tanh_le R s⟩
  | succ n =>
    -- `a_R(s - R) = 1 + tanh (s - 2 R) - tanh s`, so only `tanh⁽ⁿ⁺¹⁾ (s - 2 R)` remains.
    obtain ⟨C, hC₀, hC⟩ := exists_abs_iteratedDeriv_succ_tanh_le n
    refine ⟨C, hC₀, fun R s ↦ ?_⟩
    rw [iteratedDeriv_succ_neckCoeff, sub_add_cancel, show s - R - R = s - 2 * R by ring,
      sub_add_cancel]
    refine (hC _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₀)
    linarith [neg_abs_le (s - 2 * R)]

/-- *The neck near $`R` is $`d/ds - \operatorname{tanh}(s)` in every $`C^k` norm.* For each order
{lean}`k` there is a constant $`C` such that, for every $`R` and $`s`, the {lean}`k`-th derivative
of the neck coefficient at $`s + R` differs from that of {name}`tanh` at $`s` by at most
$`C \exp (-2 (s + 2 R))`. So the translated coefficients $`a_R(\cdot + R)` converge to {name}`tanh`
in $`C^k` on every half-line $`s \ge c`, exponentially fast as $`R \to \infty`. At order $`0` this
is {name}`TauCeti.abs_neckCoeff_add_sub_tanh_le`. -/
theorem exists_abs_iteratedDeriv_neckCoeff_add_sub_iteratedDeriv_tanh_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R s, |iteratedDeriv k (neckCoeff R) (s + R) - iteratedDeriv k tanh s| ≤
      C * exp (-(2 * (s + 2 * R))) := by
  cases k with
  | zero => exact ⟨2, zero_le_two, fun R s ↦ by simpa using abs_neckCoeff_add_sub_tanh_le R s⟩
  | succ n =>
    -- `a_R(s + R) = 1 - tanh (s + 2 R) + tanh s`, so only `-tanh⁽ⁿ⁺¹⁾ (s + 2 R)` remains.
    obtain ⟨C, hC₀, hC⟩ := exists_abs_iteratedDeriv_succ_tanh_le n
    refine ⟨C, hC₀, fun R s ↦ ?_⟩
    rw [iteratedDeriv_succ_neckCoeff, add_sub_cancel_right, show s + R + R = s + 2 * R by ring,
      sub_sub_cancel_left, abs_neg]
    refine (hC _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₀)
    linarith [le_abs_self (s + 2 * R)]

/-- The translated neck coefficients $`a_R(\cdot - R)` converge to {lean}`-tanh` as $`R \to \infty`
in every $`C^k` norm, uniformly on every half-line $`s \le c`: the neck operator $`d/ds - a_R`, read
near $`-R`, converges to $`d/ds + \operatorname{tanh}(s)`. -/
theorem tendstoUniformlyOn_iteratedDeriv_neckCoeff_sub (k : ℕ) (c : ℝ) :
    TendstoUniformlyOn (fun R s ↦ iteratedDeriv k (neckCoeff R) (s - R))
      (fun s ↦ -iteratedDeriv k tanh s) atTop (Iic c) := by
  obtain ⟨C, hC₀, hC⟩ := exists_abs_iteratedDeriv_neckCoeff_sub_add_iteratedDeriv_tanh_le k
  -- On `s ≤ c` the bound is at most `C exp (2 c - 4 R)`.
  refine tendstoUniformlyOn_of_dist_le (u := fun R ↦ C * exp (2 * c + -4 * R)) ?_
    (Eventually.of_forall fun R s hs ↦ ?_)
  · simpa using (tendsto_exp_comp_nhds_zero.2 <| tendsto_atBot_add_const_left _ _ <|
      tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0)).const_mul C
  rw [Real.dist_eq, sub_neg_eq_add]
  refine (hC R s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₀)
  linarith [mem_Iic.1 hs]

/-- The translated neck coefficients $`a_R(\cdot + R)` converge to {name}`tanh` as $`R \to \infty`
in every $`C^k` norm, uniformly on every half-line $`s \ge c`: the neck operator $`d/ds - a_R`, read
near $`R`, converges to $`d/ds - \operatorname{tanh}(s)`. -/
theorem tendstoUniformlyOn_iteratedDeriv_neckCoeff_add (k : ℕ) (c : ℝ) :
    TendstoUniformlyOn (fun R s ↦ iteratedDeriv k (neckCoeff R) (s + R))
      (iteratedDeriv k tanh) atTop (Ici c) := by
  obtain ⟨C, hC₀, hC⟩ := exists_abs_iteratedDeriv_neckCoeff_add_sub_iteratedDeriv_tanh_le k
  -- On `s ≥ c` the bound is at most `C exp (-2 c - 4 R)`.
  refine tendstoUniformlyOn_of_dist_le (u := fun R ↦ C * exp (-(2 * c) + -4 * R)) ?_
    (Eventually.of_forall fun R s hs ↦ ?_)
  · simpa using (tendsto_exp_comp_nhds_zero.2 <| tendsto_atBot_add_const_left _ _ <|
      tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0)).const_mul C
  rw [Real.dist_eq]
  refine (hC R s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC₀)
  linarith [mem_Ici.1 hs]

/-- $`a_R(s) - 1 = \operatorname{tanh}(s - R) - \operatorname{tanh}(s + R)`. -/
theorem neckCoeff_sub_one (R s : ℝ) : neckCoeff R s - 1 = tanh (s - R) - tanh (s + R) := by
  rw [neckCoeff_def]
  ring

/-- *The neck coefficient converges to $`1` at both ends in every $`C^k` norm.* For each order
{lean}`k` there is a constant $`C` such that, for every $`R` and $`s`, the {lean}`k`-th derivative
of $`a_R - 1` at $`s` is at most $`C \exp (2 (|R| - |s|))` in absolute value. So for each fixed neck
length the coefficient of $`d/ds - a_R` converges to its limit $`1` at both ends exponentially in
$`C^k`, at the rate $`\exp (-2 |s|)` set by the ends of the two pieces
$`d/ds \pm \operatorname{tanh}(s)`. -/
theorem exists_abs_iteratedDeriv_neckCoeff_sub_one_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ R s,
      |iteratedDeriv k (fun s ↦ neckCoeff R s - 1) s| ≤ C * exp (2 * (|R| - |s|)) := by
  cases k with
  | zero =>
    -- Compare both terms of `tanh (s - R) - tanh (s + R)` with `1` at `+∞` and with `-1` at `-∞`.
    refine ⟨4, zero_le_four, fun R s ↦ ?_⟩
    rw [iteratedDeriv_zero, neckCoeff_sub_one, abs_le]
    have hR₁ := neg_abs_le R
    have hR₂ := le_abs_self R
    rcases le_total 0 s with hs | hs
    · have h₁ := one_sub_tanh_le (s - R)
      have h₂ := one_sub_tanh_le (s + R)
      have e₁ : exp (-(2 * (s - R))) ≤ exp (2 * (|R| - |s|)) :=
        exp_le_exp.2 (by rw [abs_of_nonneg hs]; linarith)
      have e₂ : exp (-(2 * (s + R))) ≤ exp (2 * (|R| - |s|)) :=
        exp_le_exp.2 (by rw [abs_of_nonneg hs]; linarith)
      constructor <;> linarith [tanh_lt_one (s - R), tanh_lt_one (s + R)]
    · have h₁ := one_add_tanh_le (s - R)
      have h₂ := one_add_tanh_le (s + R)
      have e₁ : exp (2 * (s - R)) ≤ exp (2 * (|R| - |s|)) :=
        exp_le_exp.2 (by rw [abs_of_nonpos hs]; linarith)
      have e₂ : exp (2 * (s + R)) ≤ exp (2 * (|R| - |s|)) :=
        exp_le_exp.2 (by rw [abs_of_nonpos hs]; linarith)
      constructor <;> linarith [neg_one_lt_tanh (s - R), neg_one_lt_tanh (s + R)]
  | succ n =>
    obtain ⟨C, hC₀, hC⟩ := exists_abs_iteratedDeriv_succ_tanh_le n
    refine ⟨2 * C, by positivity, fun R s ↦ ?_⟩
    rw [iteratedDeriv_fun_sub ((contDiff_neckCoeff R).contDiffAt) contDiffAt_const]
    simp only [iteratedDeriv_const, Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
    rw [iteratedDeriv_succ_neckCoeff]
    -- Each term is at most `C exp (-2 |s ∓ R|) ≤ C exp (2 (|R| - |s|))`.
    have hb (y : ℝ) (hy : |s| ≤ |y| + |R|) :
        |iteratedDeriv (n + 1) tanh y| ≤ C * exp (2 * (|R| - |s|)) :=
      (hC y).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) hC₀)
    have hy₁ : |s| ≤ |s - R| + |R| := by
      simpa using abs_add_le (s - R) R
    have hy₂ : |s| ≤ |s + R| + |R| := by
      simpa [abs_neg] using abs_add_le (s + R) (-R)
    calc _ ≤ |iteratedDeriv (n + 1) tanh (s - R)| + |iteratedDeriv (n + 1) tanh (s + R)| :=
          abs_sub _ _
      _ ≤ _ := by linarith [hb _ hy₁, hb _ hy₂]

/-! ### The solution $`F_R` of $`v' = a_R v` -/

/-- The positive solution
$`F_R(s) = \exp s \cdot \operatorname{cosh}(s - R) / \operatorname{cosh}(s + R)` of
$`v' = a_R(s) v`, normalized by $`F_R(0) = 1`. -/
def neckSolution (R s : ℝ) : ℝ := exp s * cosh (s - R) / cosh (s + R)

theorem neckSolution_def (R s : ℝ) :
    neckSolution R s = exp s * cosh (s - R) / cosh (s + R) := (rfl)

theorem neckSolution_pos (R s : ℝ) : 0 < neckSolution R s := by
  rw [neckSolution_def]
  have := cosh_pos (s - R)
  have := cosh_pos (s + R)
  positivity

@[simp]
theorem neckSolution_zero (R : ℝ) : neckSolution R 0 = 1 := by
  rw [neckSolution_def, zero_sub, zero_add, cosh_neg, exp_zero, one_mul,
    div_self (cosh_pos R).ne']

/-- $`F_R` solves $`F_R' = a_R F_R`. -/
theorem hasDerivAt_neckSolution (R s : ℝ) :
    HasDerivAt (neckSolution R) (neckCoeff R s * neckSolution R s) s := by
  have h₁ := (cosh_pos (s + R)).ne'
  have h₂ := (cosh_pos (s - R)).ne'
  have h := ((hasDerivAt_exp s).mul ((hasDerivAt_id' s).sub_const R).cosh).div
    ((hasDerivAt_id' s).add_const R).cosh h₁
  convert h using 1
  · funext x
    simp [neckSolution_def]
  · simp only [Pi.mul_apply]
    rw [neckCoeff_def, neckSolution_def, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
    ring

/-- $`1 / F_R` solves the adjoint equation $`v' = -a_R v`. -/
theorem hasDerivAt_inv_neckSolution (R s : ℝ) :
    HasDerivAt (fun s ↦ (neckSolution R s)⁻¹) (-neckCoeff R s * (neckSolution R s)⁻¹) s := by
  have h := (neckSolution_pos R s).ne'
  convert (hasDerivAt_neckSolution R s).inv h using 1
  field_simp

/-- $`F_R(s) / \exp s \to \exp (-2 R)` as $`s \to \infty`. -/
theorem tendsto_neckSolution_div_exp_atTop (R : ℝ) :
    Tendsto (fun s ↦ neckSolution R s / exp s) atTop (𝓝 (exp (-(2 * R)))) := by
  refine (tendsto_cosh_sub_div_cosh_add_atTop R).congr fun s ↦ ?_
  rw [neckSolution_def, mul_div_assoc, mul_div_cancel_left₀ _ (exp_pos s).ne']

/-- $`F_R(s) / \exp s \to \exp (2 R)` as $`s \to -\infty`. -/
theorem tendsto_neckSolution_div_exp_atBot (R : ℝ) :
    Tendsto (fun s ↦ neckSolution R s / exp s) atBot (𝓝 (exp (2 * R))) := by
  have h := ((tendsto_cosh_sub_div_cosh_add_atTop R).inv₀ (exp_pos _).ne').comp
    tendsto_neg_atBot_atTop
  rw [exp_neg, inv_inv] at h
  refine h.congr fun s ↦ ?_
  rw [Function.comp_apply, neckSolution_def, mul_div_assoc, mul_div_cancel_left₀ _ (exp_pos s).ne',
    show -s - R = -(s + R) by ring, show -s + R = -(s - R) by ring, cosh_neg, cosh_neg, inv_div]

/-- $`F_R` tends to infinity at $`+\infty`. -/
theorem tendsto_neckSolution_atTop (R : ℝ) : Tendsto (neckSolution R) atTop atTop := by
  refine (tendsto_exp_atTop.atTop_mul_pos (exp_pos _)
    (tendsto_neckSolution_div_exp_atTop R)).congr fun s ↦ ?_
  rw [mul_div_cancel₀ _ (exp_pos s).ne']

/-- $`1 / F_R` tends to infinity at $`-\infty`. -/
theorem tendsto_inv_neckSolution_atBot (R : ℝ) :
    Tendsto (fun s ↦ (neckSolution R s)⁻¹) atBot atTop := by
  have h := (tendsto_neckSolution_div_exp_atBot R).inv₀ (exp_pos _).ne'
  refine ((tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_pos (inv_pos.2 (exp_pos _))
    h).congr fun s ↦ ?_
  rw [Function.comp_apply, exp_neg, inv_div, ← mul_div_assoc, inv_mul_cancel₀ (exp_pos s).ne',
    one_div]

/-- *$`F_R` grows at rate $`1` up to the factor $`\exp (4 |R|)`:*
$`F_R(s) \le \exp (4 |R|) \exp (-(t - s)) F_R(t)` for all {lean}`s` and {lean}`t`. Indeed
$`F_R(s) = \exp s \cdot c(s)`, and the factor
$`c(s) = \operatorname{cosh}(s - R) / \operatorname{cosh}(s + R)` lies between $`\exp (-2 |R|)` and
$`\exp (2 |R|)`. -/
theorem neckSolution_le_mul_exp_mul_neckSolution (R s t : ℝ) :
    neckSolution R s ≤ exp (4 * |R|) * exp (-(t - s)) * neckSolution R t := by
  have hshift (x y : ℝ) : cosh (x - y) ≤ exp (2 * |y|) * cosh (x + y) := by
    calc cosh (x - y) ≤ exp |y| * cosh x := by
          simpa [sub_eq_add_neg] using cosh_add_le_exp_abs_mul_cosh x (-y)
      _ ≤ exp |y| * (exp |y| * cosh (x + y)) := by
          gcongr
          simpa using cosh_add_le_exp_abs_mul_cosh (x + y) (-y)
      _ = exp (2 * |y|) * cosh (x + y) := by rw [← mul_assoc, ← exp_add, two_mul]
  have h₂ : cosh (t + R) ≤ exp (2 * |R|) * cosh (t - R) := by
    simpa [sub_eq_add_neg, add_comm] using hshift t (-R)
  have key : cosh (s - R) * cosh (t + R) ≤ exp (4 * |R|) * (cosh (s + R) * cosh (t - R)) := by
    calc cosh (s - R) * cosh (t + R)
        ≤ (exp (2 * |R|) * cosh (s + R)) * (exp (2 * |R|) * cosh (t - R)) :=
          mul_le_mul (hshift s R) h₂ (cosh_pos _).le (by positivity)
      _ = exp (4 * |R|) * (cosh (s + R) * cosh (t - R)) := by
          rw [show 4 * |R| = 2 * |R| + 2 * |R| by ring, exp_add]
          ring
  have hexp : exp (-(t - s)) * exp t = exp s := by rw [← exp_add]; ring_nf
  have h₁ := cosh_pos (s + R)
  rw [neckSolution_def, neckSolution_def, div_le_iff₀ h₁]
  calc exp s * cosh (s - R) = exp s * (cosh (s - R) * cosh (t + R)) / cosh (t + R) := by
        field_simp
    _ ≤ exp s * (exp (4 * |R|) * (cosh (s + R) * cosh (t - R))) / cosh (t + R) := by gcongr
    _ = exp (4 * |R|) * exp (-(t - s)) * (exp t * cosh (t - R) / cosh (t + R)) *
          cosh (s + R) := by
        rw [← hexp]
        field_simp

/-- The growth bound of $`F_R`, in the form taken by the Green integral of
{module}`TauCeti.Analysis.ODE.TrajectoryOperator.ScalarGreen`. -/
private theorem neckSolution_growth (R : ℝ) :
    ∀ s t, s ≤ t → neckSolution R s ≤ exp (4 * |R|) * exp (-1 * (t - s)) * neckSolution R t :=
  fun s t _ ↦ by simpa using neckSolution_le_mul_exp_mul_neckSolution R s t

/-! ### Neither $`F_R` nor $`1 / F_R` is square integrable -/

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- *$`v' = a_R v` has no nonzero square-integrable solution.* Every solution is
$`F_R(s) \cdot v 0`, which grows like $`\exp s` at $`+\infty`. In the convention $`v' + A v = 0` of
{name}`TauCeti.squareIntegrableSolutions`, the coefficient is $`A(s) = -a_R(s) \cdot id`. -/
theorem squareIntegrableSolutions_neg_neckCoeff_smul_id (R : ℝ) :
    squareIntegrableSolutions (fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ F) = ⊥ :=
  squareIntegrableSolutions_neg_smul_id_eq_bot (continuous_neckCoeff R) (hasDerivAt_neckSolution R)
    (neckSolution_zero R) (MeasureTheory.not_memLp_of_tendsto_norm_atTop two_ne_zero
      (tendsto_norm_atTop_atTop.comp (tendsto_neckSolution_atTop R)))

/-- *The adjoint equation $`v' = -a_R v` has no nonzero square-integrable solution.* Every
solution is $`F_R(s)^{-1} \cdot v 0`, which grows like $`\exp (-s)` at $`-\infty`. -/
theorem squareIntegrableSolutions_neckCoeff_smul_id (R : ℝ) :
    squareIntegrableSolutions (fun s ↦ neckCoeff R s • ContinuousLinearMap.id ℝ F) = ⊥ := by
  simpa using squareIntegrableSolutions_neg_smul_id_eq_bot (F := F) (continuous_neckCoeff R).neg
    (hasDerivAt_inv_neckSolution R) (by simp)
    (MeasureTheory.not_memLp_of_tendsto_norm_atBot two_ne_zero
      (tendsto_norm_atTop_atTop.comp (tendsto_inv_neckSolution_atBot R)))

end Banach

end TauCeti

/-! ### Invertibility of the glued operator -/

namespace TauCeti.WeakDerivStep

section TestPath

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The value $`\xi_R(s) = \operatorname{sech}(s + R) \cdot e` of the test path, the kernel element
of $`d/ds + \operatorname{tanh}` translated to the left end of the neck. -/
private def neckTestPath (R : ℝ) (e : F) (s : ℝ) : F := (cosh (s + R))⁻¹ • e

/-- The image
$`D_R \xi_R = -\exp (s - R) / (\operatorname{cosh}(s - R) \operatorname{cosh}(s + R)) \cdot e` of
the test path. -/
private def neckTestImage (R : ℝ) (e : F) (s : ℝ) : F :=
  -(exp (s - R) / (cosh (s - R) * cosh (s + R))) • e

private theorem continuous_neckTestPath (R : ℝ) (e : F) : Continuous (neckTestPath R e) :=
  ((continuous_cosh.comp (continuous_id.add continuous_const : Continuous fun s : ℝ ↦ s + R)).inv₀
    fun _ ↦ (cosh_pos _).ne').smul continuous_const

private theorem continuous_neckTestImage (R : ℝ) (e : F) : Continuous (neckTestImage R e) :=
  have hsub : Continuous fun s : ℝ ↦ s - R := continuous_id.sub continuous_const
  have hadd : Continuous fun s : ℝ ↦ s + R := continuous_id.add continuous_const
  (((continuous_exp.comp hsub).div ((continuous_cosh.comp hsub).mul (continuous_cosh.comp hadd))
    fun _ ↦ (mul_pos (cosh_pos _) (cosh_pos _)).ne').neg).smul continuous_const

private theorem memLp_neckTestPath (R : ℝ) (e : F) : MemLp (neckTestPath R e) 2 :=
  (memLp_inv_cosh.comp_measurePreserving (measurePreserving_add_right volume R)).of_le_mul
    (c := ‖e‖) (continuous_neckTestPath R e).aestronglyMeasurable
    (ae_of_all _ fun s ↦ by simp [neckTestPath, norm_smul, mul_comm])

/-- Pointwise, $`\|D_R \xi_R (s)\| \le 2 \exp (-2 R) \|\xi_R (-s)\|`: since
{lean}`cosh (s - R) + sinh (s - R)` is {lean}`exp (s - R)`, this is
{lean}`exp (s - R) ≤ 2 * exp (-(2 * R)) * cosh (s + R)`. -/
private theorem norm_neckTestImage_le (R : ℝ) (e : F) (s : ℝ) :
    ‖neckTestImage R e s‖ ≤ 2 * exp (-(2 * R)) * ‖neckTestPath R e (-s)‖ := by
  have h₁ := cosh_pos (s - R)
  have key : exp (s - R) ≤ 2 * exp (-(2 * R)) * cosh (s + R) := by
    rw [cosh_eq]
    have h : exp (-(2 * R)) * exp (s + R) = exp (s - R) := by rw [← exp_add]; ring_nf
    nlinarith [mul_pos (exp_pos (-(2 * R))) (exp_pos (-(s + R)))]
  have hscalar : exp (s - R) / (cosh (s - R) * cosh (s + R)) ≤
      2 * exp (-(2 * R)) * (cosh (s - R))⁻¹ := by
    calc exp (s - R) / (cosh (s - R) * cosh (s + R))
        ≤ 2 * exp (-(2 * R)) * cosh (s + R) / (cosh (s - R) * cosh (s + R)) := by gcongr
      _ = 2 * exp (-(2 * R)) * (cosh (s - R))⁻¹ := by field_simp
  simp only [neckTestImage, neckTestPath, norm_smul, norm_neg, Real.norm_eq_abs,
    show -s + R = -(s - R) by ring, cosh_neg]
  rw [abs_of_pos (by positivity), abs_of_pos (inv_pos.2 h₁), ← mul_assoc]
  gcongr

/-- The test path solves $`\xi_R' = D_R \xi_R + a_R \xi_R` classically. -/
private theorem hasDerivAt_neckTestPath (R : ℝ) (e : F) (s : ℝ) :
    HasDerivAt (neckTestPath R e) (neckTestImage R e s + neckCoeff R s • neckTestPath R e s) s := by
  have h₁ := (cosh_pos (s + R)).ne'
  have h₂ := (cosh_pos (s - R)).ne'
  have h := (((hasDerivAt_id' s).add_const R).cosh.inv h₁).smul_const e
  unfold neckTestPath neckTestImage
  convert h using 1
  simp only [smul_smul, ← add_smul, neckCoeff_def,
    tanh_eq_sinh_div_cosh, ← cosh_add_sinh]
  congr 1
  field_simp
  ring

end TestPath

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- *The glued operator is injective.* For every $`1 \le p \le \infty`, the trajectory operator
$`D_R u = u' - a_R u` on $`W^{1,p}(\mathbb{R}, F)`, with coefficient $`A(s) = -a_R(s) \cdot id` in
the convention $`u' + A u`, has zero kernel: the kernel of $`d/ds + \operatorname{tanh}` has
cancelled. -/
theorem ker_trajectoryOperator_neg_neckCoeff_smul_id (R : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ F) :
    (trajectoryOperator (p := p) AL).ker = ⊥ :=
  LinearMap.ker_eq_bot.2 (injective_trajectoryOperator_of_scalarGrowth (hasDerivAt_neckSolution R)
    (neckSolution_pos R) (neckSolution_growth R) one_pos hAL (continuous_neckCoeff R))

/-- *The inverse of the glued operator is not uniformly bounded.* For every {lean}`R` and every
nonzero {lean}`e`, there is a path $`u \in W^{1,2}(\mathbb{R}, F)` with $`u \ne 0` and
$`\|D_R u\| \le 2 \exp (-2 R) \|u\|_{L^2}`; it is $`\operatorname{sech}(s + R) \cdot e`, the kernel
element of $`d/ds + \operatorname{tanh}` at the left end of the neck. -/
theorem exists_norm_trajectoryOperator_neg_neckCoeff_smul_id_le (R : ℝ) {e : F} (he : e ≠ 0)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ F) :
    ∃ u : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp F 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))),
      prev _ u ≠ 0 ∧
        ‖trajectoryOperator AL u‖ ≤ 2 * exp (-(2 * R)) * ‖prev _ u‖ := by
  have hres : volume.restrict ((⊤ : Opens ℝ) : Set ℝ) = volume := by simp
  have hξneg : MemLp (fun s ↦ neckTestPath R e (-s)) 2 :=
    (memLp_neckTestPath R e).comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hξneg' : MemLp (fun s ↦ neckTestPath R e (-s)) 2
      (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    rw [hres]
    exact hξneg
  -- The classical derivative of `ξ_R` is `D_R ξ_R - A ξ_R`, with `D_R ξ_R` in `L²`.
  obtain ⟨u, hu, hux⟩ := exists_trajectoryOperator_ae_eq_of_hasDerivAt hAL
    (fun s ↦ by simpa using hasDerivAt_neckTestPath R e s) (memLp_neckTestPath R e)
    (hξneg.of_le_mul (continuous_neckTestImage R e).aestronglyMeasurable
      (ae_of_all _ (norm_neckTestImage_le R e)))
  refine ⟨u, ?_, ?_⟩
  · -- `ξ_R` is continuous and nonzero at `0`, so its class is nonzero.
    intro h0
    have h := hux.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 h0)
    rw [hres] at h
    have := congrFun ((Continuous.ae_eq_iff_eq volume (continuous_neckTestPath R e)
      continuous_zero).1 h) 0
    simp [neckTestPath, he, (cosh_pos R).ne'] at this
  · calc ‖trajectoryOperator AL u‖ ≤ 2 * exp (-(2 * R)) * ‖hξneg'.toLp _‖ :=
          Lp.norm_le_mul_norm_of_ae_le_mul <| by
            filter_upwards [hu, hξneg'.coeFn_toLp] with s hfs hξs
            rw [hfs, hξs]
            exact norm_neckTestImage_le R e s
      _ = 2 * exp (-(2 * R)) * ‖prev _ u‖ := by
          congr 1
          rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_ae hux, hres]
          exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
            (continuous_neckTestPath R e).aestronglyMeasurable
            (Measure.measurePreserving_neg volume))

/-- *The values of the inverse of the glued operator are not uniformly bounded.* If
$`\|u\|_{L^2} \le C \|D_R u\|` for every $`u \in W^{1,2}(\mathbb{R}, F)`, with $`F \ne 0`, then
$`C \ge \exp (2 R) / 2`. The test path is $`\operatorname{sech}(s + R) \cdot e`
({name}`TauCeti.WeakDerivStep.exists_norm_trajectoryOperator_neg_neckCoeff_smul_id_le`). -/
theorem exp_div_two_le_of_forall_norm_prev_le_mul_norm_trajectoryOperator_neckCoeff
    [Nontrivial F] (R : ℝ) (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ F) {C : ℝ}
    (hC : ∀ u, ‖prev _ u‖ ≤ C * ‖trajectoryOperator (p := 2) AL u‖) :
    exp (2 * R) / 2 ≤ C := by
  obtain ⟨e, he⟩ := exists_ne (0 : F)
  obtain ⟨u, hu0, hu⟩ := exists_norm_trajectoryOperator_neg_neckCoeff_smul_id_le R he AL hAL
  have hp : 0 < ‖prev _ u‖ := norm_pos_iff.2 hu0
  have hle : ‖prev _ u‖ ≤ C * ‖trajectoryOperator (p := 2) AL u‖ := hC u
  have hC0 : 0 < C := by
    by_contra h
    exact absurd (hle.trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (norm_nonneg _)))
      (not_le.2 hp)
  have h1 : ‖prev _ u‖ ≤ C * (2 * exp (-(2 * R))) * ‖prev _ u‖ := by
    calc ‖prev _ u‖ ≤ C * ‖trajectoryOperator (p := 2) AL u‖ := hle
      _ ≤ C * (2 * exp (-(2 * R)) * ‖prev _ u‖) := by gcongr
      _ = _ := by ring
  have h2 : 1 ≤ C * (2 * exp (-(2 * R))) := by
    nlinarith
  have h3 : exp (2 * R) * exp (-(2 * R)) = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (2 * R), exp_pos (-(2 * R))]

/-- *The inverse of the glued operator has norm at least $`\exp (2 R) / 2`.* If
$`\|u\| \le C \|D_R u\|` for every $`u \in W^{1,2}(\mathbb{R}, F)`, with $`F \ne 0`, then
$`C \ge \exp (2 R) / 2`. So the bounded inverse of $`D_R` (which exists by
{forward}`TauCeti.WeakDerivStep.bijective_trajectoryOperator_neg_neckCoeff_smul_id` when
$`1 \le p < \infty`) blows up exponentially in the length of the neck. Its values satisfy the $`L^p`
bound $`\|u\|_{L^p} \le 2 \exp (4 |R|) \|D_R u\|_{L^p}` by
{forward}`TauCeti.WeakDerivStep.norm_prev_le_mul_norm_trajectoryOperator_neg_neckCoeff_smul_id`, and
{name}`TauCeti.WeakDerivStep.norm_le_mul_norm_trajectoryOperator_of_scalarGrowth` turns this into
the graph-norm bound {lean}`C = 1 + (1 + ‖AL‖) * 2 * exp (4 * |R|)`. -/
theorem exp_div_two_le_of_forall_norm_le_mul_norm_trajectoryOperator_neckCoeff
    [Nontrivial F] (R : ℝ) (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ F) {C : ℝ}
    (hC : ∀ u, ‖u‖ ≤ C * ‖trajectoryOperator (p := 2) AL u‖) :
    exp (2 * R) / 2 ≤ C :=
  exp_div_two_le_of_forall_norm_prev_le_mul_norm_trajectoryOperator_neckCoeff R AL hAL
    fun u ↦ (norm_prev_le _ u).trans (hC u)

end Banach

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The $`L^p` value bound for the inverse of the glued operator.* On a real Banach space {lean}`E`
and for $`1 \le p < \infty`, every $`u \in W^{1,p}(\mathbb{R}, E)` satisfies
$`\|u\|_{L^p} \le 2 \exp (4 |R|) \|u' - a_R u\|_{L^p}`. This bounds only the $`L^p` norm of
{lean}`u`, not its graph norm;
{name}`TauCeti.WeakDerivStep.norm_le_mul_norm_trajectoryOperator_of_scalarGrowth` gives the
graph-norm bound $`\|u\| \le (1 + (1 + \|AL\|) \cdot 2 \exp (4 |R|)) \|u' - a_R u\|_{L^p}`. Together
with the lower bound
{name}`TauCeti.WeakDerivStep.exp_div_two_le_of_forall_norm_le_mul_norm_trajectoryOperator_neckCoeff`,
the inverse of $`D_R` grows exponentially in the length of the neck. -/
theorem norm_prev_le_mul_norm_trajectoryOperator_neg_neckCoeff_smul_id (R : ℝ) (hp : p ≠ ∞)
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ E)
    (u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    ‖prev _ u‖ ≤ 2 * exp (4 * |R|) * ‖trajectoryOperator AL u‖ := by
  simpa using norm_prev_le_mul_norm_trajectoryOperator_of_scalarGrowth
    (hasDerivAt_neckSolution R) (neckSolution_pos R) (neckSolution_growth R) one_pos hAL
    (continuous_neckCoeff R) hp u

/-- *The glued operator is bijective.* On a real Banach space {lean}`E` and for $`1 \le p < \infty`,
the trajectory operator $`D_R u = u' - a_R u` is a bijection from $`W^{1,p}(\mathbb{R}, E)` onto
$`L^p(\mathbb{R}, E)`: the kernel of $`d/ds + \operatorname{tanh}` has cancelled against the
cokernel of $`d/ds - \operatorname{tanh}`. -/
theorem bijective_trajectoryOperator_neg_neckCoeff_smul_id (R : ℝ) (hp : p ≠ ∞)
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ E) :
    Function.Bijective (trajectoryOperator (p := p) AL) :=
  bijective_trajectoryOperator_of_scalarGrowth (hasDerivAt_neckSolution R) (neckSolution_pos R)
    (neckSolution_growth R) one_pos hAL (continuous_neckCoeff R) hp

/-- *The glued operator is surjective.* On a real Banach space {lean}`E` and for
$`1 \le p < \infty`, the trajectory operator $`D_R u = u' - a_R u` maps $`W^{1,p}(\mathbb{R}, E)`
onto $`L^p(\mathbb{R}, E)`: the cokernel of $`d/ds - \operatorname{tanh}` has cancelled against the
kernel of $`d/ds + \operatorname{tanh}`. -/
theorem range_trajectoryOperator_neg_neckCoeff_smul_id (R : ℝ) (hp : p ≠ ∞)
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ E) :
    (trajectoryOperator (p := p) AL).range = ⊤ :=
  LinearMap.range_eq_top.2 (bijective_trajectoryOperator_neg_neckCoeff_smul_id R hp AL hAL).2

/-- *The inverse of the glued operator, explicitly.* On a real Banach space {lean}`E` and
for $`1 \le p < \infty`, if $`u \in W^{1,p}(\mathbb{R}, E)` solves $`u' - a_R u = f`, for any
representative {lean}`f` of an element of $`L^p(\mathbb{R}, E)`, then

$`u(s) = -F_R(s) \int_{t > s} f(t) / F_R(t) dt`

for almost every $`s`, where
$`F_R(s) = \exp s \cdot \operatorname{cosh}(s - R) / \operatorname{cosh}(s + R)` is the positive
solution of $`v' = a_R v`. -/
theorem prev_ae_eq_scalarGreenIntegral_neckSolution_of_trajectoryOperator_ae_eq (R : ℝ)
    (hp : p ≠ ∞) (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -neckCoeff R s • ContinuousLinearMap.id ℝ E)
    {f : ℝ → E}
    {u : WeakDerivStep volume ⊤ p
      (ContinuousLinearMap.id ℝ (Lp E p (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))}
    (hu : ⇑(trajectoryOperator AL u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] f) :
    ⇑(prev _ u) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      scalarGreenIntegral (neckSolution R) f :=
  prev_ae_eq_scalarGreenIntegral_of_trajectoryOperator_ae_eq (hasDerivAt_neckSolution R)
    (neckSolution_pos R) (neckSolution_growth R) one_pos hAL (continuous_neckCoeff R) hp hu

end Inverse

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The nonzero Fourier modes of the glued cylinder operator -/

/-- *The nonzero Fourier modes of the glued cylinder operator have uniformly bounded inverses.* For
$`R \ge 0` and $`k \ne 0`, the {lean}`k`-th Fourier mode $`D u = u' - (a_R + 2\pi k) u` of the
cylinder operator $`\partial_s + i \partial_t - a_R(s)` satisfies $`\|u\| \le \|D u\|` on
$`W^{1,2}(\mathbb{R}, E)`, uniformly in {lean}`R` and {lean}`k`. For the zero mode $`k = 0` every
such bound has constant at least $`\exp (2 R) / 2`
({name}`TauCeti.WeakDerivStep.exp_div_two_le_of_forall_norm_le_mul_norm_trajectoryOperator_neckCoeff`).
-/
theorem norm_le_norm_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id {R : ℝ}
    (hR : 0 ≤ R) {k : ℤ} (hk : k ≠ 0)
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -fourierModeCoeff (neckCoeff R) k s • ContinuousLinearMap.id ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))) :
    ‖u‖ ≤ ‖trajectoryOperator AL u‖ :=
  norm_le_norm_trajectoryOperator_neg_fourierModeCoeff_smul_id (contDiff_neckCoeff R)
    (abs_neckCoeff_le_one hR) (abs_deriv_neckCoeff_le_one R) hk AL hAL u

/-- *The nonzero Fourier modes of the glued cylinder operator have no kernel.* For $`R \ge 0` and
$`k \ne 0`, the {lean}`k`-th Fourier mode $`u' - (a_R + 2\pi k) u` of the cylinder operator
$`\partial_s + i \partial_t - a_R(s)` has zero kernel on $`W^{1,2}(\mathbb{R}, E)`. -/
theorem ker_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id {R : ℝ} (hR : 0 ≤ R)
    {k : ℤ} (hk : k ≠ 0) (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -fourierModeCoeff (neckCoeff R) k s • ContinuousLinearMap.id ℝ E) :
    (trajectoryOperator (p := 2) AL).ker = ⊥ :=
  ker_trajectoryOperator_neg_fourierModeCoeff_smul_id (contDiff_neckCoeff R)
    (abs_neckCoeff_le_one hR) (abs_deriv_neckCoeff_le_one R) hk AL hAL

/-- *The nonzero Fourier modes of the glued cylinder operator are onto.* For $`R \ge 0` and
$`k \ne 0`, the {lean}`k`-th Fourier mode $`u' - (a_R + 2\pi k) u` of the cylinder operator
$`\partial_s + i \partial_t - a_R(s)` maps $`W^{1,2}(\mathbb{R}, E)` onto $`L^2(\mathbb{R}, E)`;
with
{name}`TauCeti.WeakDerivStep.norm_le_norm_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id`,
it is invertible with inverse of norm at most $`1`. -/
theorem range_trajectoryOperator_neg_fourierModeCoeff_neckCoeff_smul_id {R : ℝ} (hR : 0 ≤ R)
    {k : ℤ} (hk : k ≠ 0) (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -fourierModeCoeff (neckCoeff R) k s • ContinuousLinearMap.id ℝ E) :
    (trajectoryOperator (p := 2) AL).range = ⊤ :=
  range_trajectoryOperator_neg_fourierModeCoeff_smul_id (contDiff_neckCoeff R)
    (abs_neckCoeff_le_one hR) (abs_deriv_neckCoeff_le_one R) hk AL hAL

end InnerProduct

end TauCeti.WeakDerivStep
