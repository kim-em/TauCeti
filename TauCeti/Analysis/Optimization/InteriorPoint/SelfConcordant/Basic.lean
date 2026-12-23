/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Convex.Strong
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-concordant functions

A convex $`C^3` function $`f` on an open set $`U` of a real normed space is _self-concordant_ when
its third derivative is bounded by the $`3 / 2` power of its second derivative along every
direction:

$`|D^3f(x)[v, v, v]| \le 2 (D^2f(x)[v, v])^{3 / 2}` for every $`x \in U` and every $`v`.

Both sides scale like $`|v|^3`, and the inequality is unchanged under affine changes of variables,
which is what makes Newton's method on such functions behave independently of the coordinates. The
constant $`2` is a normalization: it makes $`-\log` on $`(0, \infty)` satisfy the inequality with
equality. Self-concordance does not include the barrier property (that $`f` tends to infinity at the
frontier of $`U`); results that need it assume it separately.

The second and third derivatives are Mathlib's iterated {name}`fderiv`. Since {name}`Real.rpow`
sends a negative base to a junk value, convexity is part of the definition: it makes the second
derivative nonnegative in every direction
({forward (full := TauCeti.SelfConcordantOn.fderiv_fderiv_self_nonneg)}`SelfConcordantOn.fderiv_fderiv_self_nonneg`),
so the power on the right is the genuine one.

{forward (full := TauCeti.SelfConcordantOn.abs_fderiv_fderiv_fderiv_le)}`SelfConcordantOn.abs_fderiv_fderiv_fderiv_le`
expresses the defining bound using nested Fréchet derivatives. The second derivative is converted by
{name}`iteratedFDeriv_two_apply` on the constant tuple {forward_lean}`fun _ ↦ v`, without smoothness
or domain membership assumptions.

On the real line the condition need only be checked in the direction $`1`: a convex $`C^3` function
$`f` on an open $`U \subseteq \mathbb{R}` is self-concordant exactly when
$`|f''' x| \le 2 (f'' x)^{3 / 2}` on $`U`.

## Main definitions

* {forward}`TauCeti.SelfConcordantOn` applied to $`f` and $`U`: $`f` is self-concordant on $`U`.

## Main results

* {forward}`TauCeti.SelfConcordantOn.fderiv_fderiv_self_nonneg`: the second derivative of a
  self-concordant function is nonnegative in every direction;
  {forward}`TauCeti.SelfConcordantOn.iteratedFDeriv_two_self_nonneg` is the {name}`iteratedFDeriv`
  form.
* {forward}`TauCeti.SelfConcordantOn.mono`: self-concordance restricts to open convex subsets.
* {forward}`TauCeti.selfConcordantOn_iff_abs_deriv_deriv_deriv_le`: on the real line,
  self-concordance is $`|f'''| \le 2 f''^{3 / 2}`.
* {forward}`TauCeti.selfConcordantOn_of_fderiv_fderiv_fderiv_eq_zero`: a convex $`C^3` function with
  vanishing third derivative is self-concordant;
  {forward}`ContinuousLinearMap.selfConcordantOn_add_const` treats affine functions.
* {forward}`TauCeti.selfConcordantOn_neg_log`: $`-\log` is self-concordant on $`(0, \infty)`.

## References

* S. Boyd and L. Vandenberghe, _Convex Optimization_, Cambridge University Press, 2004, §9.6,
  (9.41) and the definition along lines on p. 498.
* A. Nemirovski, _Interior Point Polynomial Time Methods in Convex Programming_, lecture notes,
  1996, Definition 2.0.1 and (2.1).
* Yu. Nesterov and A. Nemirovski, _Interior-Point Polynomial Algorithms in Convex Programming_,
  SIAM, 1994.
-/

public section

open Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function is self-concordant on {lean}`U` if {lean}`U` is open, the function is convex and
three times continuously differentiable on {lean}`U`, and the absolute third directional derivative
is at most twice the second directional derivative to the power $`3 / 2` at each point of {lean}`U`
in every direction. This is the inequality of Boyd–Vandenberghe, _Convex Optimization_, (9.41),
applied along lines. No boundary growth condition is imposed. -/
structure SelfConcordantOn (f : E → ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 3 f U
  convexOn : ConvexOn ℝ U f
  abs_third_le : ∀ x ∈ U, ∀ v : E,
    |iteratedFDeriv ℝ 3 f x (fun _ ↦ v)| ≤
      2 * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) ^ ((3 : ℝ) / 2)

/-- The self-concordance inequality at a point of {lean}`U`, expressed using nested Fréchet
derivatives in a single direction. -/
theorem SelfConcordantOn.abs_fderiv_fderiv_fderiv_le {f : E → ℝ} {U : Set E}
    (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v| ≤
      2 * fderiv ℝ (fderiv ℝ f) x v v ^ ((3 : ℝ) / 2) := by
  simpa only [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply] using hf.abs_third_le x hx v

namespace SelfConcordantOn

variable {f : E → ℝ} {U : Set E}

/-- The domain of a self-concordant function is convex. -/
theorem convex (hf : SelfConcordantOn f U) : Convex ℝ U :=
  hf.convexOn.1

/-- The second derivative of a self-concordant function is nonnegative in every direction. -/
theorem fderiv_fderiv_self_nonneg (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v :=
  hf.convexOn.fderiv_fderiv_self_nonneg (hf.isOpen.mem_nhds hx)
    ((hf.contDiffOn.contDiffAt (hf.isOpen.mem_nhds hx)).eventually_differentiableAt (by norm_num)) v

/-- The second iterated derivative of a self-concordant function is nonnegative on the diagonal
$`(v, v)`, for every direction {lean}`v`. This is {name}`fderiv_fderiv_self_nonneg` in the
{name}`iteratedFDeriv` form of the field {name}`abs_third_le`; use it to bound that field, and use
{name}`fderiv_fderiv_self_nonneg` for nested {name}`fderiv` terms. -/
theorem iteratedFDeriv_two_self_nonneg (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    0 ≤ iteratedFDeriv ℝ 2 f x (fun _ ↦ v) := by
  rw [iteratedFDeriv_two_apply]
  exact hf.fderiv_fderiv_self_nonneg hx v

/-- A self-concordant function is self-concordant on every open convex subset of its domain. -/
theorem mono {V : Set E} (hf : SelfConcordantOn f U) (hV : IsOpen V) (hVc : Convex ℝ V)
    (hVU : V ⊆ U) : SelfConcordantOn f V where
  isOpen := hV
  contDiffOn := hf.contDiffOn.mono hVU
  convexOn := hf.convexOn.subset hVU hVc
  abs_third_le x hx v := hf.abs_third_le x (hVU hx) v

end SelfConcordantOn

/-- *Self-concordance on the real line.* A function {lean}`f` on an open set
$`U \subseteq \mathbb{R}` is self-concordant exactly when it is $`C^3` and convex on {lean}`U` and
$`|f''' x| \le 2 (f'' x)^{3 / 2}` for every $`x \in U`. -/
theorem selfConcordantOn_iff_abs_deriv_deriv_deriv_le {f : ℝ → ℝ} {U : Set ℝ} :
    SelfConcordantOn f U ↔ IsOpen U ∧ ContDiffOn ℝ 3 f U ∧ ConvexOn ℝ U f ∧
      ∀ x ∈ U, |deriv (deriv (deriv f)) x| ≤ 2 * deriv (deriv f) x ^ ((3 : ℝ) / 2) := by
  refine ⟨fun hf => ⟨hf.isOpen, hf.contDiffOn, hf.convexOn, fun x hx => ?_⟩,
    fun ⟨hU, hcont, hconv, h⟩ => ⟨hU, hcont, hconv, fun x hx v => ?_⟩⟩
  · have h1 := hf.abs_fderiv_fderiv_fderiv_le hx 1
    rwa [fderiv_fderiv_fderiv_apply_one_one_one, fderiv_fderiv_apply_one_one] at h1
  simp only [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply]
  -- The second derivative at `x` is nonnegative by convexity.
  have hb : 0 ≤ deriv (deriv f) x := by
    simpa only [fderiv_fderiv_apply_one_one] using hconv.fderiv_fderiv_self_nonneg (hU.mem_nhds hx)
      ((hcont.contDiffAt (hU.mem_nhds hx)).eventually_differentiableAt (by norm_num)) 1
  -- Both sides scale like `|v| ^ 3`.
  have hv : (v * v) ^ ((3 : ℝ) / 2) = |v| ^ 3 := by
    rw [← abs_mul_abs_self, ← sq, ← Real.rpow_natCast_mul (abs_nonneg v)]
    norm_num
  rw [fderiv_fderiv_fderiv_apply_eq_smul_iteratedDeriv, fderiv_fderiv_apply_eq_smul_iteratedDeriv]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul,
    Real.mul_rpow (mul_self_nonneg v) hb, hv, abs_mul]
  nlinarith [h x hx, pow_nonneg (abs_nonneg v) 3]

/-- A convex $`C^3` function with vanishing third derivative on an open set is self-concordant
there. Affine functions and convex quadratic functions are examples. -/
theorem selfConcordantOn_of_fderiv_fderiv_fderiv_eq_zero {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (hconv : ConvexOn ℝ U f)
    (h3 : ∀ x ∈ U, fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x = 0) : SelfConcordantOn f U where
  isOpen := hU
  contDiffOn := hf
  convexOn := hconv
  abs_third_le x hx v := by
    have hnonneg := hconv.fderiv_fderiv_self_nonneg (hU.mem_nhds hx)
      ((hf.contDiffAt (hU.mem_nhds hx)).eventually_differentiableAt (by norm_num)) v
    simpa [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply, h3 x hx] using
      Real.rpow_nonneg hnonneg ((3 : ℝ) / 2)

/-- An affine function $`x \mapsto \mathcal{l} x + c` is self-concordant on every open convex set.
-/
theorem _root_.ContinuousLinearMap.selfConcordantOn_add_const (ℓ : E →L[ℝ] ℝ) (c : ℝ)
    {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) : SelfConcordantOn (fun x => ℓ x + c) U := by
  refine selfConcordantOn_of_fderiv_fderiv_fderiv_eq_zero hU (by fun_prop)
    ((ℓ.toLinearMap.convexOn hUc).add_const c) fun x _ => ?_
  have h1 : fderiv ℝ (fun x => ℓ x + c) = fun _ => ℓ := by
    ext1 y
    rw [fderiv_add_const, ℓ.fderiv]
  simp [h1]

/-- *$`-\log` is self-concordant* on $`(0, \infty)`, with equality in the defining inequality: its
second and third derivatives are $`1 / x^2` and $`-2 / x^3`. -/
theorem selfConcordantOn_neg_log : SelfConcordantOn (fun x : ℝ => -Real.log x) (Ioi 0) := by
  have h1 : deriv (fun x : ℝ => -Real.log x) = fun x => -x⁻¹ := by
    ext1 x
    rw [deriv.fun_neg, Real.deriv_log']
  have h2 : deriv (deriv fun x : ℝ => -Real.log x) = fun x => x ^ (-2 : ℤ) := by
    ext1 x
    rw [h1, deriv.fun_neg, deriv_inv]
    simp [zpow_neg]
  have h3 (x : ℝ) : deriv (deriv (deriv fun x : ℝ => -Real.log x)) x = -2 * x ^ (-3 : ℤ) := by
    rw [h2, deriv_zpow]
    norm_num
  refine selfConcordantOn_iff_abs_deriv_deriv_deriv_le.2 ⟨isOpen_Ioi,
    (Real.contDiffOn_log.neg).mono fun x hx => ne_of_gt hx,
    strictConcaveOn_log_Ioi.concaveOn.neg, fun x hx => ?_⟩
  have hx : 0 < x := mem_Ioi.1 hx
  -- As real powers of `x > 0`, `(x ^ (-2)) ^ (3 / 2) = x ^ (-3)`, so the bound is an equality.
  rw [h3, h2]
  simp only [← Real.rpow_intCast, ← Real.rpow_mul hx.le, abs_mul]
  norm_num [abs_of_pos hx]

end TauCeti
