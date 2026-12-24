/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Jacobi.Equation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import scripts.DocRoles

set_option doc.verso true

/-!
# The energy and exponential bounds for the Jacobi function

For real $`\alpha \ge -1/2` and real $`\beta` with $`\rho = \alpha + \beta + 1 \ge 0`, the Jacobi
function satisfies $`|\varphi_\lambda(t)| \le e^{|\operatorname{Im} \lambda| |t|}` for every complex
$`\lambda` ({forward}`Complex.norm_jacobiFunction_le_exp`), and in particular
$`|\varphi_\lambda(t)| \le 1` for real $`\lambda` ({forward}`Complex.norm_jacobiFunction_le_one`).
These are the bounds behind the Paley–Wiener estimate for the Jacobi transform and the boundedness
of the spherical functions of the rank-one symmetric spaces.

The proof is a Lyapunov argument for the Jacobi equation $`u'' + A u' + (\lambda^2 + \rho^2) u = 0`,
with $`A(t) = (2\alpha + 1) \coth t + (2\beta + 1) \tanh t`. Under the hypotheses on $`\alpha` and
$`\beta` the coefficient $`A(t)` is nonnegative for $`t > 0`, since
$`\sinh t \cosh t \cdot A(t) = (2\alpha + 1) + 2\rho \sinh^2 t`. With $`K = |\lambda|^2 + \rho^2`,
the energy $`E = |u'|^2 + K |u|^2` satisfies $`E' \le 2 |\operatorname{Im} \lambda| E` on $`t > 0`,
because $`K - (\lambda^2 + \rho^2) = -2i \operatorname{Im} \lambda \cdot \lambda`. So
$`e^{-2 |\operatorname{Im} \lambda| t} E(t)` decreases from its value $`K` at $`t = 0`, where
$`\varphi_\lambda = 1` and $`\varphi_\lambda' = 0`, and
$`K |\varphi_\lambda(t)|^2 \le E(t) \le K e^{2 |\operatorname{Im} \lambda| t}`. When $`K = 0`, that
is $`\lambda = \rho = 0`, the Jacobi function is the constant $`1`.

## Main results

* {forward}`Complex.norm_jacobiFunction_le_exp`: the exponential bound
  $`|\varphi_\lambda(t)| \le e^{|\operatorname{Im} \lambda| |t|}`.
* {forward}`Complex.norm_jacobiFunction_le_one`: the energy bound $`|\varphi_\lambda(t)| \le 1` for
  real $`\lambda`.

## References

* N. Ja. Vilenkin and A. U. Klimyk, _Representation of Lie Groups and Special Functions_, Vol. 2,
  §11.4.6.
* T. H. Koornwinder, _Jacobi functions and analysis on noncompact semisimple Lie groups_, in
  _Special Functions: Group Theoretical Aspects and Applications_, Reidel, 1984, §2.
* lean-SFVK (B. J. Braams, {url}`https://github.com/bjbraams/lean-SFVK`), file
  [SFVK/RankOne/JacobiEstimates.lean](https://github.com/bjbraams/lean-SFVK/blob/main/SFVK/RankOne/JacobiEstimates.lean),
  a prior formalization of both bounds under the same names
  {forward (full := Complex.norm_jacobiFunction_le_one)}`norm_jacobiFunction_le_one` and
  {forward (full := Complex.norm_jacobiFunction_le_exp)}`norm_jacobiFunction_le_exp` and the same
  hypotheses, which the statements here follow. The proof here runs the Lyapunov argument once on
  complex-valued solutions, with the energy $`|u'|^2 + (|\lambda|^2 + \rho^2) |u|^2` and the weight
  $`e^{-2 |\operatorname{Im} \lambda| t}`, so that one argument gives both bounds.
-/

public section

namespace Complex

/-- For $`\alpha \ge -1/2` and $`\alpha + \beta + 1 \ge 0`, the first-order coefficient
$`(2\alpha + 1) \coth t + (2\beta + 1) \tanh t` of the Jacobi operator is nonnegative for $`t > 0`.
-/
private theorem jacobiCoeff_nonneg {α β t : ℝ} (hα : -1 / 2 ≤ α) (hρ : 0 ≤ α + β + 1)
    (ht : 0 < t) : 0 ≤ (2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t := by
  have hs := Real.sinh_pos_iff.mpr ht
  have hc := Real.cosh_pos t
  rw [Real.coth_eq_cosh_div_sinh, Real.tanh_eq_sinh_div_cosh, mul_div_assoc', mul_div_assoc',
    div_add_div _ _ hs.ne' hc.ne']
  refine div_nonneg ?_ (by positivity)
  nlinarith [Real.cosh_sq t, sq_nonneg (Real.sinh t), mul_nonneg hρ (sq_nonneg (Real.sinh t))]

/-- The pointwise energy inequality: if $`w = -A v - (\lambda^2 + r^2) u` with $`A \ge 0`, then the
derivative $`2 \langle v, w \rangle + 2 K \langle u, v \rangle` of $`|v|^2 + K |u|^2`, with
$`K = |\lambda|^2 + r^2`, is at most $`2 |\operatorname{Im} \lambda| (|v|^2 + K |u|^2)`. -/
private theorem energy_deriv_le {A : ℝ} (hA : 0 ≤ A) (lam : ℂ) (r : ℝ) (u v : ℂ) :
    2 * inner ℝ v (-(A * v) - (lam ^ 2 + r ^ 2) * u) +
        (‖lam‖ ^ 2 + r ^ 2) * (2 * inner ℝ u v) ≤
      2 * |lam.im| * (‖v‖ ^ 2 + (‖lam‖ ^ 2 + r ^ 2) * ‖u‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply]
  simp only [Complex.inner, mul_re, mul_im, sub_re, neg_re, add_re,
    pow_two, conj_re, conj_im, ofReal_re, ofReal_im, sub_im, neg_im, add_im]
  set x := lam.re
  set y := lam.im
  have hv : 0 ≤ A * (v.re * v.re + v.im * v.im) :=
    mul_nonneg hA (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    nlinarith [mul_nonneg hy (sq_nonneg (y * u.re + x * u.im - v.re)),
      mul_nonneg hy (sq_nonneg (y * u.im - x * u.re - v.im)),
      mul_nonneg hy (mul_nonneg (mul_self_nonneg r) (add_nonneg (mul_self_nonneg u.re)
        (mul_self_nonneg u.im)))]
  · rw [abs_of_nonpos hy]
    have hy' : 0 ≤ -y := neg_nonneg.mpr hy
    nlinarith [mul_nonneg hy' (sq_nonneg (y * u.re + x * u.im + v.re)),
      mul_nonneg hy' (sq_nonneg (y * u.im - x * u.re + v.im)),
      mul_nonneg hy' (mul_nonneg (mul_self_nonneg r) (add_nonneg (mul_self_nonneg u.re)
        (mul_self_nonneg u.im)))]

/-- The weighted energy
$`e^{-2 |\operatorname{Im} \lambda| t} (|\varphi_\lambda'(t)|^2 + K |\varphi_\lambda(t)|^2)`, with
$`K = |\lambda|^2 + \rho^2`, is antitone on $`[0, \infty)`. -/
private theorem antitoneOn_jacobiEnergy {α β : ℝ} (hα : -1 / 2 ≤ α) (hρ : 0 ≤ α + β + 1)
    (lam : ℂ) :
    AntitoneOn (fun t => Real.exp (-(2 * |lam.im| * t)) *
      (‖deriv (jacobiFunction α β lam) t‖ ^ 2 +
        (‖lam‖ ^ 2 + (α + β + 1) ^ 2) * ‖jacobiFunction α β lam t‖ ^ 2)) (Set.Ici 0) := by
  set u := jacobiFunction α β lam
  set K := ‖lam‖ ^ 2 + (α + β + 1) ^ 2
  set b := |lam.im|
  have hu : AnalyticOnNhd ℝ u Set.univ := fun t _ => analyticAt_jacobiFunction _ _ _ t
  have hu' := hu.deriv
  have hd1 (t : ℝ) : HasDerivAt u (deriv u t) t :=
    (hu t trivial).differentiableAt.hasDerivAt
  have hd2 (t : ℝ) : HasDerivAt (deriv u) (deriv (deriv u) t) t :=
    (hu' t trivial).differentiableAt.hasDerivAt
  have hF (t : ℝ) : HasDerivAt (fun t => Real.exp (-(2 * b * t)) *
      (‖deriv u t‖ ^ 2 + K * ‖u t‖ ^ 2))
      (Real.exp (-(2 * b * t)) * -(2 * b) * (‖deriv u t‖ ^ 2 + K * ‖u t‖ ^ 2) +
        Real.exp (-(2 * b * t)) * (2 * inner ℝ (deriv u t) (deriv (deriv u) t) +
          K * (2 * inner ℝ (u t) (deriv u t)))) t := by
    have he : HasDerivAt (fun t => Real.exp (-(2 * b * t))) (Real.exp (-(2 * b * t)) * -(2 * b))
        t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * b)).neg.exp
    exact he.mul ((hd2 t).norm_sq.add ((hd1 t).norm_sq.const_mul K))
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (hF t).continuousAt.continuousWithinAt)
    (fun t _ => (hF t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ici, Set.mem_Ioi] at ht
  rw [(hF t).deriv]
  -- The Jacobi equation expresses `u''` through `u'` and `u`, with a nonnegative coefficient.
  have heq := jacobiOperator_jacobiFunction (α : ℂ) β lam ht.ne'
  rw [jacobiOperator_def] at heq
  have hw : deriv (deriv u) t = -(((2 * α + 1) * Real.coth t + (2 * β + 1) * Real.tanh t : ℝ) *
      deriv u t) - (lam ^ 2 + ((α + β + 1 : ℝ) : ℂ) ^ 2) * u t := by
    push_cast at heq ⊢
    linear_combination heq
  have hE := energy_deriv_le (jacobiCoeff_nonneg hα hρ ht) lam (α + β + 1) (u t) (deriv u t)
  rw [← hw] at hE
  have hexp := Real.exp_pos (-(2 * b * t))
  nlinarith

/-- *The exponential bound* for the Jacobi function: for real $`\alpha \ge -1/2` and real {lean}`β`
with $`\alpha + \beta + 1 \ge 0`, $`|\varphi_\lambda(t)| \le e^{|\operatorname{Im} \lambda| |t|}`
for every complex $`\lambda` and real {lean}`t`. -/
theorem norm_jacobiFunction_le_exp {α β : ℝ} (hα : -1 / 2 ≤ α) (hρ : 0 ≤ α + β + 1) (lam : ℂ)
    (t : ℝ) : ‖jacobiFunction α β lam t‖ ≤ Real.exp (|lam.im| * |t|) := by
  -- By evenness in the radius it suffices to treat `t ≥ 0`.
  wlog ht : 0 ≤ t generalizing t
  · simpa [abs_neg] using this (-t) (by linarith)
  rw [abs_of_nonneg ht]
  have hα' : ∀ k : ℕ, (α : ℂ) + 1 ≠ -k := fun k h => by
    have := congrArg re h
    simp only [add_re, ofReal_re, one_re, neg_re, natCast_re] at this
    linarith [k.cast_nonneg (α := ℝ)]
  have hmono := antitoneOn_jacobiEnergy hα hρ lam (Set.mem_Ici.mpr le_rfl) ht ht
  set u := jacobiFunction α β lam
  have hu0 : u 0 = 1 := jacobiFunction_zero _ _ _ hα'
  have hu'0 : deriv u 0 = 0 := deriv_jacobiFunction_zero _ _ _
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at hmono
  rw [hu0, hu'0, norm_zero, norm_one] at hmono
  norm_num at hmono
  rcases (add_nonneg (sq_nonneg ‖lam‖) (sq_nonneg (α + β + 1))).eq_or_lt with hK | hK
  · -- When `K = 0`, `λ = 0` and `ρ = 0`, so `φ_λ = φ_{iρ} ≡ 1`.
    have hlam : lam = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖lam‖, sq_nonneg (α + β + 1)])
    have hρ0 : α + β + 1 = 0 := by nlinarith [sq_nonneg ‖lam‖, sq_nonneg (α + β + 1)]
    have h1 : u t = 1 := by
      have := jacobiFunction_I_mul_rho (α : ℂ) β hα' t
      rwa [show (α : ℂ) + β + 1 = ((α + β + 1 : ℝ) : ℂ) by push_cast; ring, hρ0, ofReal_zero,
        mul_zero, ← hlam] at this
    rw [h1, norm_one]
    exact Real.one_le_exp (by positivity)
  · -- Otherwise `K |φ_λ(t)|² ≤ E(t) ≤ K e^{2 |Im λ| t}`.
    have hE := mul_le_mul_of_nonneg_left hmono (Real.exp_pos (2 * |lam.im| * t)).le
    rw [← mul_assoc, ← Real.exp_add, show 2 * |lam.im| * t + -(2 * |lam.im| * t) = 0 by ring,
      Real.exp_zero, one_mul] at hE
    have hle : ‖u t‖ ^ 2 ≤ Real.exp (|lam.im| * t) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add, show |lam.im| * t + |lam.im| * t = 2 * |lam.im| * t by
        ring]
      nlinarith [sq_nonneg ‖deriv u t‖]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).mp hle

/-- *The energy bound* for the Jacobi function: for real $`\alpha \ge -1/2` and real {lean}`β` with
$`\alpha + \beta + 1 \ge 0`, $`|\varphi_\lambda(t)| \le 1` for every real $`\lambda` and real
{lean}`t`. -/
theorem norm_jacobiFunction_le_one {α β : ℝ} (hα : -1 / 2 ≤ α) (hρ : 0 ≤ α + β + 1) (lam t : ℝ) :
    ‖jacobiFunction α β lam t‖ ≤ 1 := by
  simpa using norm_jacobiFunction_le_exp hα hρ lam t

end Complex
