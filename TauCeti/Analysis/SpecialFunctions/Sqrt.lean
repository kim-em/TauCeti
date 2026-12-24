/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Fable 5, Claude Opus 4.8, Claude Opus 5
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Weighted square-root bounds, derivatives and regularity

This file records a weighted form
$`|\sqrt{t} - \sqrt{s}| \max (\sqrt{t}) (\sqrt{s})^{\gamma} \le |t - s|^{(1 + \gamma) / 2}` for
$`0 \le \gamma \le 1` of the $`1/2`-Hölder bound for the square root, the derivatives of
$`x \mapsto \sqrt{x^2 + p}`, $`t \mapsto \sqrt{f(t)^2 + g(t)^2}` for $`f`, $`g` differentiable at
the point, $`x \mapsto \beta x + \sqrt{x^2 + p}`, $`t \mapsto t + \sqrt{t^2 + p}`,
$`y \mapsto \alpha / (\beta y + \sqrt{y^2 + c})` and $`y \mapsto \sqrt{a / y}`, that
$`1 / \sqrt{1 + f^2}` is as smooth as $`f`, that $`t \mapsto \sqrt{1 + t^2}` is smooth with explicit
first two derivatives and graph curvature, that $`t \mapsto \delta \sqrt{1 + t^2}` has slope at most
$`|\delta|`, that the radial profile $`t \mapsto \psi (\sqrt{t}) / (\sqrt{t})^n` of a $`C^k`
function supported in $`(0, \infty)` is $`C^k`, and the Gaussian normalization
$`\sqrt{4 / \pi} = 2 / \sqrt{\pi}`, and the chain rule $`d\sqrt{f} = (2 \sqrt{f})^{-1} df` for every
real function $`f` on a real normed space. The elementary square-root bounds, identities and limits
that need no {forward_lean (ns := Real)}`rpow`, $`\pi`, or calculus are in
{module}`TauCeti.Analysis.Real.Sqrt`.

## Main results

* {forward}`Real.abs_sqrt_sub_sqrt_mul_max_rpow_le`: for $`0 \le \gamma \le 1`, the weighted bound
  $`|\sqrt{t} - \sqrt{s}| \max (\sqrt{t}) (\sqrt{s})^{\gamma} \le |t - s|^{(1 + \gamma) / 2}`.
* {forward}`ContDiff.inv_sqrt_one_add_sq`: $`x \mapsto 1 / \sqrt{1 + f(x)^2}` is as smooth as $`f`.
* {forward}`Real.contDiff_sqrt_one_add_sq`: $`t \mapsto \sqrt{1 + t^2}` is smooth.
* {forward}`Real.abs_deriv_mul_sqrt_one_add_sq_le`: the slope of $`t \mapsto \delta \sqrt{1 + t^2}`
  is at most $`|\delta|`.
* {forward}`Real.contDiff_div_sqrt_pow`: if $`\psi` is $`C^k` with support in $`(0, \infty)`, then
  $`t \mapsto \psi (\sqrt{t}) / (\sqrt{t})^n` is $`C^k`.
* {forward}`Real.hasDerivAt_sqrt_sq_add`, {forward}`Real.hasDerivAt_mul_add_sqrt_sq_add`: the
  derivatives of $`x \mapsto \sqrt{x^2 + p}` and $`x \mapsto \beta x + \sqrt{x^2 + p}` wherever
  $`t^2 + p \ne 0`.
* {forward}`HasDerivAt.sqrt_sq_add_sq`: if $`f` and $`g` have derivatives $`f'` and $`g'` at $`x`
  and $`f(x)^2 + g(x)^2 \ne 0`, then $`t \mapsto \sqrt{f(t)^2 + g(t)^2}` has derivative
  $`(f(x) f' + g(x) g') / \sqrt{f(x)^2 + g(x)^2}` at $`x`.
* {forward}`Real.hasDerivAt_sqrt_one_add_sq`, {forward}`Real.iter_deriv_two_sqrt_one_add_sq`: the
  first and second derivatives $`x / \sqrt{1 + x^2}` and $`(1 + x^2)^{-3/2}` of
  $`x \mapsto \sqrt{1 + x^2}`.
* {forward}`Real.curvature_sqrt_one_add_sq`: the curvature $`w'' / (1 + w'^2)^{3/2}` of the graph of
  $`w(x) = \sqrt{1 + x^2}` is $`(1 + 2x^2)^{-3/2}`.
* {forward}`Real.hasDerivAt_add_sqrt_sq_add`: the substitution $`t \mapsto t + \sqrt{t^2 + p}` has
  an explicit derivative wherever $`t^2 + p > 0`.
* {forward}`Real.hasDerivAt_div_mul_add_sqrt_sq_add`: the function
  $`y \mapsto \alpha / (\beta y + \sqrt{y^2 + c})` has an explicit derivative where $`y^2 + c` and
  the denominator do not vanish.
* {forward}`Real.hasDerivAt_inv_sqrt_one_add`: the derivative of $`r \mapsto (\sqrt{1 + r})^{-1}` is
  $`-((\sqrt{1 + r})^{-1} / (2 (1 + r)))` where $`1 + r \ne 0`.
* {forward}`Real.hasDerivAt_sqrt_div`: the derivative of $`y \mapsto \sqrt{a / y}` wherever
  $`y \ne 0`.
* {forward}`Real.sqrt_mul_rpow`: $`\sqrt{c b^y} = \sqrt{c} b^{y / 2}` for $`0 \le b`.
* {forward}`Real.image_sqrt_sq_add_sq_Ioi`: $`s \mapsto \sqrt{s^2 + x^2}` maps $`(0, \infty)` onto
  $`(|x|, \infty)`.
* {forward}`TauCeti.sqrt_four_div_pi`: $`\sqrt{4/\pi} = 2/\sqrt{\pi}`.
* {forward}`TauCeti.fderiv_sqrt_comp`: the chain rule $`d\sqrt{f} = (2 \sqrt{f})^{-1} df`, for every
  real function $`f`.

## References

{forward}`Real.hasDerivAt_add_sqrt_sq_add` is extracted from, and its proof adapted from, Jeremy
Tan's [Mathlib PR #34397](https://github.com/leanprover-community/mathlib4/pull/34397), commit
[376352b6e080265bc0380074baaf9aafa0b70a80][mathlib4-376352b].

{forward}`Real.hasDerivAt_div_mul_add_sqrt_sq_add` is adapted from the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/ErrorFunctions/BoundsAsymptotics/ContinuedFractions.lean).

[mathlib4-376352b]: https://github.com/leanprover-community/mathlib4/tree/376352b6e080265bc0380074baaf9aafa0b70a80
-/

public section

open scoped Topology

namespace Real

/-- *A weighted Hölder bound for the square root.* For all reals {lean}`t` and {lean}`s` and
$`0 \le \gamma \le 1`,
$`|\sqrt{t} - \sqrt{s}| \max (\sqrt{t}) (\sqrt{s})^{\gamma} \le |t - s|^{(1 + \gamma) / 2}`. At
$`\gamma = 0` this is the $`1/2`-Hölder bound {name}`Real.abs_sqrt_sub_sqrt_le`. It is the time
increment of a parabolic rescaling $`x - \sqrt{t} y` against a {lean}`γ`-Hölder modulus, as in the
temporal Hölder estimate of heat potentials of $`C^{1,\gamma}` data. -/
theorem abs_sqrt_sub_sqrt_mul_max_rpow_le (t s : ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    |√t - √s| * max √t √s ^ γ ≤ |t - s| ^ ((1 + γ) / 2) := by
  -- First the bound `|a - b| max a b ^ γ ≤ |a² - b²| ^ ((1 + γ) / 2)` for `a, b ≥ 0`.
  have key : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      |a - b| * max a b ^ γ ≤ |a ^ 2 - b ^ 2| ^ ((1 + γ) / 2) := by
    intro a b ha hb
    wlog hab : b ≤ a generalizing a b
    · simpa [abs_sub_comm, max_comm] using this hb ha (le_of_not_ge hab)
    rcases (add_nonneg ha hb).eq_or_lt with hs | hs
    · obtain rfl : a = 0 := by linarith
      obtain rfl : b = 0 := by linarith
      simp only [sub_self, abs_zero, zero_mul]
      positivity
    have hd : 0 ≤ a - b := sub_nonneg.2 hab
    rw [abs_of_nonneg hd, max_eq_left hab, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
      abs_of_nonneg (mul_nonneg hd hs.le), mul_rpow hd hs.le]
    -- Split `a - b = (a - b) ^ ((1 + γ) / 2) (a - b) ^ ((1 - γ) / 2)` and use `a - b ≤ a + b`.
    have he : (1 + γ) / 2 + (1 - γ) / 2 = 1 := by ring
    have h₁ : a - b ≤ (a - b) ^ ((1 + γ) / 2) * (a + b) ^ ((1 - γ) / 2) := by
      calc a - b = (a - b) ^ ((1 + γ) / 2) * (a - b) ^ ((1 - γ) / 2) := by
            rw [← rpow_add' hd (by rw [he]; exact one_ne_zero), he, rpow_one]
        _ ≤ _ := by gcongr; linarith
    have h₂ : a ^ γ ≤ (a + b) ^ γ := by gcongr; linarith
    calc (a - b) * a ^ γ
        ≤ (a - b) ^ ((1 + γ) / 2) * (a + b) ^ ((1 - γ) / 2) * (a + b) ^ γ := by gcongr
      _ = (a - b) ^ ((1 + γ) / 2) * (a + b) ^ ((1 + γ) / 2) := by
          rw [mul_assoc, ← rpow_add hs, show (1 - γ) / 2 + γ = (1 + γ) / 2 by ring]
  refine (key (sqrt_nonneg t) (sqrt_nonneg s)).trans
    (rpow_le_rpow (abs_nonneg _) ?_ (by positivity))
  rw [sq_sqrt', sq_sqrt']
  exact abs_max_sub_max_le_abs t s 0

/-- The function $`x \mapsto 1 / \sqrt{1 + f(x)^2}` is as smooth as {lean}`f`. -/
theorem _root_.ContDiff.inv_sqrt_one_add_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x ↦ (√(1 + f x ^ 2))⁻¹ :=
  ((contDiff_const.add (hf.pow 2)).sqrt fun _ ↦ by positivity).inv fun _ ↦ by positivity

/-- The function $`t \mapsto \sqrt{1 + t^2}` is smooth. -/
theorem contDiff_sqrt_one_add_sq {n : WithTop ℕ∞} : ContDiff ℝ n fun t : ℝ ↦ √(1 + t ^ 2) :=
  (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ by positivity

/-- The slope of $`t \mapsto \delta \sqrt{1 + t^2}` has absolute value at most $`|\delta|`, since
$`t \mapsto \sqrt{1 + t^2}` is $`1`-Lipschitz. For small $`|\delta|` this makes
$`e^{\delta \sqrt{1 + t^2}}` an admissible weight, comparable to $`e^{\delta |t|}`, in weighted
estimates that require a bounded slope. -/
theorem abs_deriv_mul_sqrt_one_add_sq_le (δ t : ℝ) :
    |deriv (fun t ↦ δ * √(1 + t ^ 2)) t| ≤ |δ| := by
  have h : LipschitzWith ‖δ‖₊ fun t : ℝ ↦ δ * √(1 + t ^ 2) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [dist_eq, dist_eq, ← mul_sub, abs_mul, coe_nnNorm, norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub zero_le_one a b) (abs_nonneg δ)
  simpa using norm_deriv_le_of_lipschitz (x₀ := t) h

/-- The radial profile $`t \mapsto \psi (\sqrt{t}) / (\sqrt{t})^n` of a $`C^k` function {lean}`ψ`
supported in $`(0, \infty)` is $`C^k`. -/
lemma contDiff_div_sqrt_pow {k : WithTop ℕ∞} {ψ : ℝ → ℝ} (hψ : ContDiff ℝ k ψ)
    (hψs : tsupport ψ ⊆ Set.Ioi 0) (n : ℕ) : ContDiff ℝ k fun t ↦ ψ (√t) / (√t) ^ n := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : √t ∈ tsupport ψ
  · have ht0 : 0 < t := sqrt_pos.mp (hψs ht)
    exact ((hψ.contDiffAt.comp t (contDiffAt_sqrt ht0.ne')).div
      ((contDiffAt_sqrt ht0.ne').pow _) (pow_ne_zero _ (sqrt_pos.mpr ht0).ne'))
  · have hev : ∀ᶠ s in 𝓝 t, ψ (√s) / (√s) ^ n = 0 := by
      have : ∀ᶠ s in 𝓝 t, √s ∉ tsupport ψ :=
        continuous_sqrt.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds ht)
      filter_upwards [this] with s hs
      simp [image_eq_zero_of_notMem_tsupport hs]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

/-- The derivative of $`x \mapsto \sqrt{x^2 + p}` at a point {lean}`t` where $`t^2 + p \ne 0`. Where
$`t^2 + p < 0` the function vanishes near {lean}`t`, matching the junk value
$`t / \sqrt{t^2 + p} = 0`. -/
theorem hasDerivAt_sqrt_sq_add {p : ℝ} (t : ℝ) (h : t ^ 2 + p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + p)) (t / √(t ^ 2 + p)) t :=
  (((hasDerivAt_pow 2 t).add_const p).sqrt h).congr_deriv
    (by norm_num [mul_div_mul_left _ _ (two_ne_zero' ℝ)])

/-- If {lean}`f` and {lean}`g` have derivatives {lean}`f'` and {lean}`g'` at {lean}`x` and
$`f(x)^2 + g(x)^2 \ne 0`, then $`t \mapsto \sqrt{f(t)^2 + g(t)^2}` has derivative
$`(f(x) f' + g(x) g') / \sqrt{f(x)^2 + g(x)^2}` at {lean}`x`. -/
theorem _root_.HasDerivAt.sqrt_sq_add_sq {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (h : f x ^ 2 + g x ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ √(f t ^ 2 + g t ^ 2))
      ((f x * f' + g x * g') / √(f x ^ 2 + g x ^ 2)) x := by
  have hs : √(f x ^ 2 + g x ^ 2) ≠ 0 :=
    sqrt_ne_zero'.mpr (lt_of_le_of_ne (by positivity) h.symm)
  refine (((hf.pow 2).add (hg.pow 2)).sqrt h).congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  field_simp
  ring

/-- The derivative of $`x \mapsto \sqrt{1 + x^2}` is $`x / \sqrt{1 + x^2}`. -/
theorem hasDerivAt_sqrt_one_add_sq (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ √(1 + x ^ 2)) (x / √(1 + x ^ 2)) x := by
  simpa only [add_comm] using hasDerivAt_sqrt_sq_add (p := 1) x (by positivity)

/-- The second derivative of $`x \mapsto \sqrt{1 + x^2}` is $`(1 + x^2)^{-3/2}`. -/
theorem iter_deriv_two_sqrt_one_add_sq (x : ℝ) :
    deriv^[2] (fun x : ℝ ↦ √(1 + x ^ 2)) x = (√(1 + x ^ 2) ^ 3)⁻¹ := by
  have hd : deriv (fun x : ℝ ↦ √(1 + x ^ 2)) = fun x ↦ x / √(1 + x ^ 2) :=
    funext fun x ↦ (hasDerivAt_sqrt_one_add_sq x).deriv
  have hpos : 0 < √(1 + x ^ 2) := sqrt_pos.2 (by positivity)
  have h := (hasDerivAt_id' x).fun_div (hasDerivAt_sqrt_one_add_sq x) hpos.ne'
  rw [Function.iterate_succ_apply, Function.iterate_one, hd, h.deriv]
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
  field_simp
  linear_combination hs

/-- The curvature $`w'' / (1 + w'^2)^{3/2}` of the graph of $`w(x) = \sqrt{1 + x^2}` at {lean}`x` is
$`(1 + 2x^2)^{-3/2}`. -/
theorem curvature_sqrt_one_add_sq (x : ℝ) :
    deriv^[2] (fun x : ℝ ↦ √(1 + x ^ 2)) x /
        √(1 + deriv (fun x : ℝ ↦ √(1 + x ^ 2)) x ^ 2) ^ 3 =
      (√(1 + 2 * x ^ 2) ^ 3)⁻¹ := by
  rw [iter_deriv_two_sqrt_one_add_sq, (hasDerivAt_sqrt_one_add_sq x).deriv]
  have hpos : 0 < √(1 + x ^ 2) := sqrt_pos.2 (by positivity)
  have hs : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := sq_sqrt (by positivity)
  have ht : √(1 + (x / √(1 + x ^ 2)) ^ 2) = √(1 + 2 * x ^ 2) / √(1 + x ^ 2) := by
    have h2 : 1 + (x / √(1 + x ^ 2)) ^ 2 = (1 + 2 * x ^ 2) / √(1 + x ^ 2) ^ 2 := by
      rw [div_pow, hs]
      field_simp
      ring
    rw [h2, sqrt_div (by positivity), sqrt_sq hpos.le]
  rw [ht]
  field_simp

/-- The derivative of $`x \mapsto \beta x + \sqrt{x^2 + p}` at a point {lean}`t` where
$`t^2 + p \ne 0`. -/
theorem hasDerivAt_mul_add_sqrt_sq_add (β : ℝ) {p : ℝ} (t : ℝ) (h : t ^ 2 + p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ β * x + √(x ^ 2 + p)) (β + t / √(t ^ 2 + p)) t :=
  (((hasDerivAt_id t).const_mul β).add (hasDerivAt_sqrt_sq_add t h)).congr_deriv (by simp)

/-- The derivative of $`t \mapsto t + \sqrt{t^2 + p}` at a point {lean}`t` where $`0 < t^2 + p`. -/
theorem hasDerivAt_add_sqrt_sq_add {p : ℝ} (t : ℝ) (h : 0 < t ^ 2 + p) :
    HasDerivAt (fun t : ℝ ↦ t + √(t ^ 2 + p)) ((t + √(t ^ 2 + p)) / √(t ^ 2 + p)) t := by
  convert hasDerivAt_mul_add_sqrt_sq_add 1 t h.ne' using 1
  · simp only [one_mul]
  · rw [add_div, div_self (sqrt_pos.2 h).ne']
    ring

/-- The derivative of $`y \mapsto \alpha / (\beta y + \sqrt{y^2 + c})` at a point where $`y^2 + c`
and the denominator do not vanish. -/
theorem hasDerivAt_div_mul_add_sqrt_sq_add (α β c : ℝ) {y : ℝ} (hyc : y ^ 2 + c ≠ 0)
    (hy : β * y + √(y ^ 2 + c) ≠ 0) :
    HasDerivAt (fun y => α / (β * y + √(y ^ 2 + c)))
      (-α * (β + y / √(y ^ 2 + c)) / (β * y + √(y ^ 2 + c)) ^ 2) y := by
  have := (hasDerivAt_const y α).div (hasDerivAt_mul_add_sqrt_sq_add β y hyc) hy
  refine this.congr_deriv ?_
  ring

/-- The derivative of $`r \mapsto (\sqrt{1 + r})^{-1}` at a point where $`1 + r` does not vanish.
For $`1 + x < 0` both sides vanish, since the square root is $`0` on nonpositive reals. -/
theorem hasDerivAt_inv_sqrt_one_add {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun r ↦ (√(1 + r))⁻¹) (-((√(1 + x))⁻¹ / (2 * (1 + x)))) x := by
  rcases hx.lt_or_gt with hx | hx
  · rw [sqrt_eq_zero'.2 hx.le, inv_zero, zero_div, neg_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (show x < -1 by linarith)] with r hr
    rw [sqrt_eq_zero'.2 (by linarith), inv_zero]
  · have hs : 0 < √(1 + x) := sqrt_pos.2 hx
    refine ((((hasDerivAt_id' x).const_add 1).sqrt hx.ne').inv hs.ne').congr_deriv ?_
    field_simp
    rw [sq_sqrt hx.le]

/-- The derivative of $`y \mapsto \sqrt{a / y}` at a point $`x \ne 0` is $`-\sqrt{a / x} / (2x)`.
Where $`a / x < 0` the function vanishes near {lean}`x`, matching the junk value
$`\sqrt{a / x} = 0`. -/
theorem hasDerivAt_sqrt_div (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y ↦ √(a / y)) (-(√(a / x) / (2 * x))) x := by
  by_cases ha : a = 0
  · simpa [ha] using hasDerivAt_const x (0 : ℝ)
  refine (((hasDerivAt_const x a).div (hasDerivAt_id' x) hx).sqrt
    (div_ne_zero ha hx)).congr_deriv ?_
  rw [Pi.div_apply]
  -- Both sides are `-(a / x) / √(a / x) / (2x)`, and `(a / x) / √(a / x) = √(a / x)`.
  conv_rhs => rw [← div_sqrt (x := a / x)]
  field_simp
  ring

/-- The square root of $`c b^y` for a nonnegative base {lean}`b` is $`\sqrt{c} b^{y / 2}`, for every
real {lean}`c`. -/
theorem sqrt_mul_rpow (c : ℝ) {b : ℝ} (hb : 0 ≤ b) (y : ℝ) :
    √(c * b ^ y) = √c * b ^ (y / 2) := by
  rw [sqrt_mul' c (rpow_nonneg hb y), sqrt_eq_rpow (b ^ y), ← rpow_mul hb, mul_one_div]

/-- $`s \mapsto \sqrt{s^2 + x^2}` maps $`(0, \infty)` onto $`(|x|, \infty)`. -/
theorem image_sqrt_sq_add_sq_Ioi (x : ℝ) :
    (fun s : ℝ ↦ √(s ^ 2 + x ^ 2)) '' Set.Ioi 0 = Set.Ioi |x| := by
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact lt_sqrt_of_sq_lt (by rw [sq_abs]; exact lt_add_of_pos_left _ (pow_pos hs 2))
  · intro hr
    have hx : 0 < r ^ 2 - x ^ 2 := sub_pos.2 (sq_lt_sq.2 (lt_abs.2 (.inl hr)))
    refine ⟨√(r ^ 2 - x ^ 2), sqrt_pos.2 hx, ?_⟩
    dsimp only
    rw [sq_sqrt hx.le, sub_add_cancel, sqrt_sq ((abs_nonneg x).trans (le_of_lt hr))]

end Real

namespace TauCeti

/-- The Gaussian normalization $`\sqrt{4/\pi} = 2/\sqrt{\pi}`. It relates the constant $`4/\pi` in
the Mills-ratio bounds of DLMF 7.8.2 to the prefactor $`2/\sqrt{\pi}` of the error function. -/
theorem sqrt_four_div_pi : √(4 / Real.pi) = 2 / √Real.pi := by
  rw [Real.sqrt_div' _ Real.pi_pos.le,
    (Real.sqrt_eq_iff_mul_self_eq_of_pos two_pos).2 (by norm_num)]

/-- *The chain rule for $`\sqrt{f}`, for every real function {lean}`f`*:
$`d\sqrt{f} = (2 \sqrt{f})^{-1} df`. Both sides are $`0` where {lean}`f` is not positive (there
$`\sqrt{f}` has a minimum) and where {lean}`f` is positive but not differentiable (there $`\sqrt{f}`
is not differentiable either, since $`f = (\sqrt{f})^2` near the point). -/
theorem fderiv_sqrt_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ)
    (x : E) : fderiv ℝ (fun y ↦ √(f y)) x = (2 * √(f x))⁻¹ • fderiv ℝ f x := by
  rcases le_or_gt (f x) 0 with hx | hx
  · have hmin : IsLocalMin (fun y ↦ √(f y)) x :=
      .of_forall fun y ↦ (Real.sqrt_eq_zero_of_nonpos hx).trans_le (Real.sqrt_nonneg _)
    rw [hmin.fderiv_eq_zero, Real.sqrt_eq_zero_of_nonpos hx, mul_zero, inv_zero, zero_smul]
  by_cases hf : DifferentiableAt ℝ f x
  · rw [fderiv_sqrt hf hx.ne', one_div]
  have hs : ¬ DifferentiableAt ℝ (fun y ↦ √(f y)) x := fun hd ↦ hf <| by
    refine (hd.pow 2).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (Real.sqrt_pos.2 hx))] with y hy
    simp [Real.sq_sqrt (Real.sqrt_pos.1 hy).le]
  rw [fderiv_zero_of_not_differentiableAt hs, fderiv_zero_of_not_differentiableAt hf, smul_zero]

end TauCeti

end
