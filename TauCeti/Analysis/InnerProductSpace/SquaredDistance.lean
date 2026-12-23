/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Complex.Pseudoconvex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Squared distance along a differentiable map

For a map $`i : V \to E` into a real inner product space and a point $`a : E`, this file computes
the first and second derivatives of the squared-distance function

$`x \mapsto \|i x - a\|^2`.

A point is critical exactly when the displacement from $`a` is orthogonal to the range of $`Di`. The
Hessian is twice the sum of the pullback metric term and the pairing of the displacement with
$`D^2i`. For a holomorphic map between complex normed spaces, the latter terms cancel between $`v`
and $`I \cdot v`. Consequently the Levi diagonal is exactly $`\|Di(v)\|^2`, and a holomorphic
immersion pulls squared distance back to a strictly plurisubharmonic function.

These formulas are the local inner-product-space calculation behind squared-distance
exhaustions of closed complex submanifolds. No immersion hypothesis is needed until strict
positivity is deduced.

The same calculus gives the first and second derivatives of the Gaussian
$`x \mapsto \exp (-\alpha \|x - a\|^2)` of the squared distance, the classical barrier of Hopf's
boundary-point lemma for elliptic operators with variable coefficients.

The file also computes the Hessian of the radial profile
$`(\sigma \|y - c\|^2 + \varepsilon)^{-\beta}`, the barrier of the Krylov–Safonov measure estimate.
For the cutoff $`(1 - \|y - c\|^2 / R^2)^{m + 2}` of the local maximum principle, it gives the range
of the base $`1 - \|y - c\|^2 / R^2` on $`B(c, R)` and the first and second derivatives of the base
and of the cutoff.

## Main results

* {forward}`TauCeti.fderiv_norm_sq_sub_comp`: the first derivative of squared distance along a map.
* {forward}`TauCeti.fderiv_norm_sq_sub_comp_eq_zero_iff`: the critical-point normal-vector test.
* {forward}`TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply`: the full Hessian formula.
* {forward}`TauCeti.contDiff_exp_mul_norm_sq`, {forward}`TauCeti.contDiff_exp_mul_norm_sq_sub_sq`:
  the functions $`x \mapsto \exp (\alpha \|x\|^2)` and $`x \mapsto \exp (\alpha (\|x\|^2 - r)^2)`
  are analytic; the derivative of the second is
  {forward}`TauCeti.hasFDerivAt_exp_mul_norm_sq_sub_sq`.
* {forward}`TauCeti.contDiff_exp_two_mul_comp_norm_sq`: for an analytic
  $`\varphi : \mathbb{R} \to \mathbb{R}`, the function $`x \mapsto \exp (2 \varphi (\|x\|^2))` is
  analytic; its derivative is {forward}`TauCeti.hasFDerivAt_exp_two_mul_comp_norm_sq`.
* {forward}`TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq`,
  {forward}`TauCeti.fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply`: the first and second derivatives
  of $`x \mapsto \exp (-\alpha \|x - a\|^2)`.
* {forward}`TauCeti.fderiv_fderiv_rpow_mul_norm_sq_sub_add_apply`: the Hessian of
  $`(\sigma \|y - c\|^2 + \varepsilon)^{-\beta}`.
* {forward}`TauCeti.one_sub_norm_sq_sub_div_mem_Ioc`: on $`B(c, R)`, $`1 - \|x - c\|^2 / R^2` lies
  in $`(0, 1]`.
* {forward}`TauCeti.fderiv_one_sub_norm_sq_sub_div`,
  {forward}`TauCeti.fderiv_fderiv_one_sub_norm_sq_sub_div_apply`: the first and second derivatives
  of $`1 - \|y - c\|^2 / R^2`.
* {forward}`TauCeti.norm_fderiv_one_sub_norm_sq_sub_div_pow`,
  {forward}`TauCeti.fderiv_fderiv_one_sub_norm_sq_sub_div_pow_apply`: the norm of the first
  derivative and the second derivative of $`(1 - \|y - c\|^2 / R^2)^{m + 2}`.
* {forward}`TauCeti.fderiv_fderiv_norm_sq_apply_complex`: the real second derivative of complex
  squared norm is twice the real part of the inner product.
* {forward}`TauCeti.fderiv_fderiv_norm_sq_sub_comp_add_I_smul`: the complex Hessian identity.
* {forward}`TauCeti.re_leviForm_norm_sq_sub_comp_apply_self`: the Levi diagonal of squared distance.
* {forward}`TauCeti.isStrictlyPlurisubharmonicAt_norm_sq_sub_comp`: strict plurisubharmonicity along
  a holomorphic immersion.

## References

* J. Milnor, _Morse Theory_, Princeton University Press, 1963, Section 7.
* R. Hain, _Notes on the Morse theory of complex manifolds_, Section 2.
-/

public section

open Complex Function Module
open scoped ContDiff RealInnerProductSpace

namespace TauCeti

section Real

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {i : V → E} {a : E} {x : V}

/-- The derivative of squared distance from {lean}`a` along a differentiable map {lean}`i` is the
pairing with {lean}`2 • (i x - a)`, precomposed with the derivative of {lean}`i`. -/
theorem fderiv_norm_sq_sub_comp (hi : DifferentiableAt ℝ i x) :
    fderiv ℝ (fun y ↦ ‖i y - a‖ ^ 2) x =
      2 • (innerSL ℝ (i x - a)).comp (fderiv ℝ i x) := by
  exact ((hi.hasFDerivAt.sub_const a).norm_sq).fderiv

/-- *The critical-point normal-vector test.* Squared distance from {lean}`a` along {lean}`i` is
critical at {lean}`x` exactly when the displacement {lean}`i x - a` is orthogonal to the range of
$`Di(x)`. -/
theorem fderiv_norm_sq_sub_comp_eq_zero_iff (hi : DifferentiableAt ℝ i x) :
    fderiv ℝ (fun y ↦ ‖i y - a‖ ^ 2) x = 0 ↔
      i x - a ∈ (fderiv ℝ i x).rangeᗮ := by
  rw [fderiv_norm_sq_sub_comp hi, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    obtain ⟨v, rfl⟩ := hu
    have hv := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) h
    rw [real_inner_comm]
    rw [inner_sub_left]
    simpa using hv
  · intro h
    ext v
    have hv := h (fderiv ℝ i x v) ⟨v, rfl⟩
    have hv' : inner ℝ (i x - a) (fderiv ℝ i x v) = 0 := by
      rw [real_inner_comm]
      exact hv
    rw [inner_sub_left] at hv'
    simpa using hv'

/-- *The Hessian of squared distance along a map.* It is twice the sum of the pullback inner
product and the pairing of the displacement with the second derivative of the map. -/
theorem fderiv_fderiv_norm_sq_sub_comp_apply (hi : ContDiffAt ℝ 2 i x) (v w : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ‖i y - a‖ ^ 2)) x v w =
      2 * (inner ℝ (fderiv ℝ i x v) (fderiv ℝ i x w) +
        inner ℝ (i x - a) (fderiv ℝ (fderiv ℝ i) x v w)) := by
  let φ : V → E := fun y ↦ i y - a
  have hφ : ContDiffAt ℝ 2 φ x := hi.sub contDiffAt_const
  have hcomp : (fun y ↦ ‖i y - a‖ ^ 2) = (fun z : E ↦ ‖z‖ ^ 2) ∘ φ := rfl
  have hD2 : fderiv ℝ (fderiv ℝ φ) x = fderiv ℝ (fderiv ℝ i) x := by
    congr 1
    exact funext fun _ ↦ fderiv_sub_const a
  rw [hcomp, fderiv_fderiv_comp_apply (contDiff_norm_sq ℝ).contDiffAt hφ]
  simp only [φ, fderiv_sub_const, hD2]
  rw [fderiv_fderiv_norm_sq_apply, fderiv_norm_sq_apply]
  simp only [map_sub, smul_apply, sub_apply, coe_innerSL_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [inner_sub_left]
  ring

end Real

section Exp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For $`\alpha : \mathbb{R}`, the function $`x \mapsto e^{\alpha|x|^2}` is analytic. -/
theorem contDiff_exp_mul_norm_sq (α : ℝ) :
    ContDiff ℝ ω fun y : E ↦ Real.exp (α * ‖y‖ ^ 2) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).exp

/-- For $`\alpha r : \mathbb{R}`, the function $`x \mapsto e^{\alpha(|x|^2 - r)^2}` is analytic. -/
theorem contDiff_exp_mul_norm_sq_sub_sq (α r : ℝ) :
    ContDiff ℝ ω fun y : E ↦ Real.exp (α * (‖y‖ ^ 2 - r) ^ 2) :=
  (contDiff_const.mul (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)).exp

/-- For an analytic $`\varphi : \mathbb{R} \to \mathbb{R}`, the conformal factor
$`x \mapsto e^{2\varphi(|x|^2)}` is analytic. -/
theorem contDiff_exp_two_mul_comp_norm_sq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ω φ) :
    ContDiff ℝ ω fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2)) :=
  (contDiff_const.mul (hφ.comp (contDiff_norm_sq ℝ))).exp

/-- The derivative of $`x \mapsto e^{\alpha(|x|^2 - r)^2}` is
$`4 \alpha (|x|^2 - r) e^{\alpha(|x|^2 - r)^2} \langle x, \cdot \rangle`. -/
theorem hasFDerivAt_exp_mul_norm_sq_sub_sq (α r : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ Real.exp (α * (‖y‖ ^ 2 - r) ^ 2))
      ((4 * α * (‖x‖ ^ 2 - r) * Real.exp (α * (‖x‖ ^ 2 - r) ^ 2)) • innerSL ℝ x) x := by
  refine ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const r).pow 2).const_mul α).exp
    |>.congr_fderiv ?_
  ext v
  simp
  ring

/-- The derivative of $`x \mapsto e^{2\varphi(|x|^2)}` is
$`4 \varphi'(|x|^2) e^{2\varphi(|x|^2)} \langle x, \cdot \rangle`. -/
theorem hasFDerivAt_exp_two_mul_comp_norm_sq {φ : ℝ → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ (‖x‖ ^ 2)) :
    HasFDerivAt (fun y : E ↦ Real.exp (2 * φ (‖y‖ ^ 2)))
      ((4 * deriv φ (‖x‖ ^ 2) * Real.exp (2 * φ (‖x‖ ^ 2))) • innerSL ℝ x) x := by
  refine ((hφ.hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul
    2).exp |>.congr_fderiv ?_
  ext v
  simp
  ring

/-- The derivative of the Gaussian $`x \mapsto \exp (-\alpha \|x - a\|^2)` of the squared distance
from {lean}`a` is $`-2 \alpha \exp(-\alpha \|x - a\|^2) \langle x - a, \cdot \rangle`. -/
theorem hasFDerivAt_exp_neg_mul_norm_sub_sq (α : ℝ) (a x : E) :
    HasFDerivAt (fun z ↦ Real.exp (-α * ‖z - a‖ ^ 2))
      ((-2 * α * Real.exp (-α * ‖x - a‖ ^ 2)) • innerSL ℝ (x - a)) x := by
  have h := (((hasFDerivAt_id x).sub_const a).norm_sq.const_mul (-α)).exp
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- The second derivative of the Gaussian $`x \mapsto \exp (-\alpha \|x - a\|^2)` of the squared
distance from {lean}`a` is
$`(4 \alpha^2 \langle x - a, v \rangle \langle x - a, w \rangle - 2 \alpha \langle v, w \rangle) \exp(-\alpha \|x - a\|^2)`.
-/
theorem fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply (α : ℝ) (a x v w : E) :
    fderiv ℝ (fderiv ℝ fun z ↦ Real.exp (-α * ‖z - a‖ ^ 2)) x v w =
      (4 * α ^ 2 * inner ℝ (x - a) v * inner ℝ (x - a) w - 2 * α * inner ℝ v w) *
        Real.exp (-α * ‖x - a‖ ^ 2) := by
  have hD : fderiv ℝ (fun z ↦ Real.exp (-α * ‖z - a‖ ^ 2)) = fun x ↦
      (-2 * α * Real.exp (-α * ‖x - a‖ ^ 2)) • innerSL ℝ (x - a) :=
    funext fun x ↦ (hasFDerivAt_exp_neg_mul_norm_sub_sq α a x).fderiv
  have h1 : HasFDerivAt (fun z : E ↦ -2 * α * Real.exp (-α * ‖z - a‖ ^ 2))
      ((-2 * α) • ((-2 * α * Real.exp (-α * ‖x - a‖ ^ 2)) • innerSL ℝ (x - a))) x :=
    (hasFDerivAt_exp_neg_mul_norm_sub_sq α a x).const_mul _
  have h2 : HasFDerivAt (fun z : E ↦ innerSL ℝ (z - a)) (innerSL ℝ) x := by
    simpa only [map_sub] using ((innerSL ℝ (E := E)).hasFDerivAt (x := x)).sub_const
      (innerSL ℝ a)
  have h3 : HasFDerivAt (fun z : E ↦
      (-2 * α * Real.exp (-α * ‖z - a‖ ^ 2)) • innerSL ℝ (z - a)) _ x := h1.smul h2
  rw [hD, h3.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  -- `simp` leaves the term `innerSL ℝ v w` coming from the `smul` product rule unreduced.
  rw [innerSL_apply_apply]
  ring

end Exp

section Rpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {σ ε : ℝ} {c x : E}

/-- The radial profile $`(\sigma \|y - c\|^2 + \varepsilon)^{-\beta}` is smooth when $`\sigma \ge 0`
and $`\varepsilon > 0`. -/
theorem contDiffAt_rpow_mul_norm_sq_sub_add (hσ : 0 ≤ σ) (hε : 0 < ε) (β : ℝ)
    {k : WithTop ℕ∞} : ContDiffAt ℝ k (fun y : E ↦ (σ * ‖y - c‖ ^ 2 + ε) ^ (-β)) x :=
  ((contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)).add
    contDiffAt_const).rpow_const_of_ne (by positivity)

/-- *The Hessian of a power of a shifted squared distance.* For $`\sigma \ge 0` and
$`\varepsilon > 0`, with $`s = \sigma \|x - c\|^2 + \varepsilon`, the second derivative of
$`(\sigma \|y - c\|^2 + \varepsilon)^{-\beta}` at {lean}`x` is
$`4 \sigma^2 \beta (\beta + 1) s^{-\beta-2} \langle x - c, v \rangle \langle x - c, w \rangle - 2 \sigma \beta s^{-\beta-1} \langle v, w \rangle`.
-/
theorem fderiv_fderiv_rpow_mul_norm_sq_sub_add_apply (hσ : 0 ≤ σ) (hε : 0 < ε) (β : ℝ)
    (v w : E) :
    fderiv ℝ (fderiv ℝ fun y : E ↦ (σ * ‖y - c‖ ^ 2 + ε) ^ (-β)) x v w =
      4 * σ ^ 2 * β * (β + 1) * (σ * ‖x - c‖ ^ 2 + ε) ^ (-β - 2) * ⟪x - c, v⟫ * ⟪x - c, w⟫ -
        2 * σ * β * (σ * ‖x - c‖ ^ 2 + ε) ^ (-β - 1) * ⟪v, w⟫ := by
  have hs : 0 < σ * ‖x - c‖ ^ 2 + ε := by positivity
  have hD : fderiv ℝ (fun y : E ↦ σ * ‖y - c‖ ^ 2 + ε) = fderiv ℝ (σ • fun y : E ↦ ‖y - c‖ ^ 2) :=
    funext fun _ ↦ fderiv_add_const ε
  have hid : fderiv ℝ (fun y : E ↦ y) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_fun_id
  have h := fderiv_fderiv_scalar_comp_apply (f := fun y : E ↦ σ * ‖y - c‖ ^ 2 + ε)
    (Real.contDiffAt_rpow_const_of_ne (p := -β) hs.ne')
    ((contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ)).add contDiffAt_const)
    v w
  simp only [Function.comp_def] at h
  rw [h, hD, fderiv_fderiv_const_smul, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_norm_sq_sub_comp_apply (i := fun y ↦ y) contDiffAt_id,
    fderiv_norm_sq_sub_comp (i := fun y ↦ y) differentiableAt_id, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, Real.deriv_rpow_const]
  simp only [hid, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_zero, map_sub, ContinuousLinearMap.comp_id,
    smul_apply, sub_apply, innerSL_apply_apply, nsmul_eq_mul, sub_zero, mul_neg, one_mul,
    neg_mul, ContinuousLinearMap.id_apply, fderiv_fun_const, zero_apply,
    inner_zero_right, add_zero, inner_sub_left]
  ring_nf

end Rpow

section OneSubNormSqDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- On $`B(c, R)`, $`1 - \|x - c\|^2 / R^2` lies in $`(0, 1]`. -/
theorem one_sub_norm_sq_sub_div_mem_Ioc {c x : E} {R : ℝ} (hx : x ∈ Metric.ball c R) :
    1 - ‖x - c‖ ^ 2 / R ^ 2 ∈ Set.Ioc 0 1 := by
  have hR : 0 < R := Metric.pos_of_mem_ball hx
  refine ⟨?_, sub_le_self _ (by positivity)⟩
  rw [sub_pos, div_lt_one (by positivity)]
  exact pow_lt_pow_left₀ (mem_ball_iff_norm.1 hx) (norm_nonneg _) two_ne_zero

/-- $`1 - \|y - c\|^2 / R^2` is smooth. -/
theorem contDiff_one_sub_norm_sq_sub_div (c : E) (R : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2) :=
  contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)

/-- $`1 - \|y - c\|^2 / R^2` is $`1` plus the multiple $`-(R^2)^{-1}` of the squared distance from
{lean}`c`, so its derivatives are those of the squared distance, scaled. -/
private theorem fderiv_one_sub_norm_sq_sub_div_eq (c : E) (R : ℝ) :
    fderiv ℝ (fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2) =
      fderiv ℝ (-(R ^ 2)⁻¹ • fun y : E ↦ ‖y - c‖ ^ 2) := by
  funext y
  have hfun : (fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2) =
      fun y ↦ 1 + (-(R ^ 2)⁻¹ • fun y : E ↦ ‖y - c‖ ^ 2) y := by
    funext z; simp; ring
  rw [hfun, fderiv_const_add]

/-- The derivative of $`1 - \|y - c\|^2 / R^2` is $`-(2 / R^2) \langle x - c, \cdot \rangle`. -/
theorem fderiv_one_sub_norm_sq_sub_div (c x : E) (R : ℝ) :
    fderiv ℝ (fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2) x = -(2 / R ^ 2) • innerSL ℝ (x - c) := by
  rw [fderiv_one_sub_norm_sq_sub_div_eq, fderiv_const_smul_field, Pi.smul_apply,
    fderiv_norm_sq_sub_comp (i := fun y ↦ y) differentiableAt_id, fderiv_fun_id,
    ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  push_cast
  ring

/-- The derivative of $`1 - \|y - c\|^2 / R^2`, as a {name}`HasFDerivAt` statement. -/
theorem hasFDerivAt_one_sub_norm_sq_sub_div (c x : E) (R : ℝ) :
    HasFDerivAt (fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2) (-(2 / R ^ 2) • innerSL ℝ (x - c)) x :=
  fderiv_one_sub_norm_sq_sub_div c x R ▸
    ((contDiff_one_sub_norm_sq_sub_div c R (k := 1)).differentiable one_ne_zero x).hasFDerivAt

/-- The second derivative of $`1 - \|y - c\|^2 / R^2` is $`-(2 / R^2) \langle \cdot, \cdot \rangle`.
-/
theorem fderiv_fderiv_one_sub_norm_sq_sub_div_apply (c x : E) (R : ℝ) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2) x v w = -(2 / R ^ 2) * ⟪v, w⟫ := by
  have hid : fderiv ℝ (fun y : E ↦ y) = fun _ ↦ ContinuousLinearMap.id ℝ E :=
    funext fun _ ↦ fderiv_fun_id
  rw [fderiv_one_sub_norm_sq_sub_div_eq, fderiv_fderiv_const_smul, smul_apply, smul_apply,
    fderiv_fderiv_norm_sq_sub_comp_apply (i := fun y ↦ y) contDiffAt_id, hid]
  simp only [ContinuousLinearMap.id_apply, fderiv_fun_const, zero_apply,
    inner_zero_right, add_zero, smul_eq_mul]
  ring

/-- The second derivative of $`(1 - \|y - c\|^2 / R^2)^{m + 2}`. -/
theorem fderiv_fderiv_one_sub_norm_sq_sub_div_pow_apply (c x : E) (R : ℝ) (m : ℕ) (v w : E) :
    fderiv ℝ (fderiv ℝ fun y : E ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2)) x v w =
      (m + 2) * (m + 1) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ m * (2 / R ^ 2) ^ 2 * ⟪x - c, v⟫ *
          ⟪x - c, w⟫ -
        (m + 2) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (m + 1) * (2 / R ^ 2) * ⟪v, w⟫ := by
  have h := fderiv_fderiv_scalar_comp_apply (f := fun y : E ↦ 1 - ‖y - c‖ ^ 2 / R ^ 2)
    (φ := fun t : ℝ ↦ t ^ (m + 2)) (x := x) (contDiff_id.pow _).contDiffAt
    (contDiff_one_sub_norm_sq_sub_div c R).contDiffAt v w
  simp only [Function.comp_def] at h
  rw [h, fderiv_fderiv_one_sub_norm_sq_sub_div_apply, fderiv_one_sub_norm_sq_sub_div,
    iteratedDeriv_pow, deriv_pow_field]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Nat.descFactorial_succ,
    Nat.descFactorial_zero]
  push_cast
  ring

/-- Where $`1 - \|x - c\|^2 / R^2 \ge 0`, the derivative of $`(1 - \|y - c\|^2 / R^2)^{m + 2}` at
{lean}`x` has norm $`(m + 2) (1 - \|x - c\|^2 / R^2)^{m + 1} (2 / R^2) \|x - c\|`. -/
theorem norm_fderiv_one_sub_norm_sq_sub_div_pow (c x : E) (R : ℝ) (m : ℕ)
    (hs : 0 ≤ 1 - ‖x - c‖ ^ 2 / R ^ 2) :
    ‖fderiv ℝ (fun y : E ↦ (1 - ‖y - c‖ ^ 2 / R ^ 2) ^ (m + 2)) x‖ =
      (m + 2) * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ (m + 1) * (2 / R ^ 2) * ‖x - c‖ := by
  have hD := (hasDerivAt_pow (m + 2) _).comp_hasFDerivAt x
    (hasFDerivAt_one_sub_norm_sq_sub_div c x R)
  simp only [Function.comp_def] at hD
  rw [hD.fderiv, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity), norm_neg, Real.norm_of_nonneg (by positivity)]
  push_cast
  ring

end OneSubNormSqDiv

section Complex

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {i : V → E} {a : E} {x : V}

/-- The real second derivative of the squared norm of a complex inner product space is
$`2 \operatorname{Re} \langle v, w \rangle_{\mathbb{C}}`. -/
theorem fderiv_fderiv_norm_sq_apply_complex (x v w : E) :
    fderiv ℝ (fderiv ℝ fun z : E ↦ ‖z‖ ^ 2) x v w = 2 * (inner ℂ v w).re := by
  -- The real inner product of the underlying real inner product space is `Re ⟪v, w⟫_ℂ` by
  -- definition (`real_inner_eq_re_inner`); it is not a global instance, to avoid diamonds.
  let := InnerProductSpace.complexToReal (G := E)
  exact fderiv_fderiv_norm_sq_apply x v w

/-- *The complex Hessian identity for squared distance.* For a holomorphic $`C^2` map, the sum of
the real Hessian on {lean}`v` and $`I \cdot v` is four times the squared norm of the complex
derivative. The identity holds at every point; at a critical point it is the intrinsic Hessian
identity used in the squared-distance Morse-index estimate. -/
theorem fderiv_fderiv_norm_sq_sub_comp_add_I_smul (hi : ContDiffAt ℂ 2 i x) (v : V) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ‖i y - a‖ ^ 2)) x v v +
        fderiv ℝ (fderiv ℝ (fun y ↦ ‖i y - a‖ ^ 2)) x (I • v) (I • v) =
      4 * ‖fderiv ℂ i x v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hiR : ContDiffAt ℝ 2 i x := hi.restrict_scalars ℝ
  rw [fderiv_fderiv_norm_sq_sub_comp_apply hiR,
    fderiv_fderiv_norm_sq_sub_comp_apply hiR]
  have hD : fderiv ℝ i x = (fderiv ℂ i x).restrictScalars ℝ :=
    (hi.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ
  have hD2 (u w : V) :
      fderiv ℝ (fderiv ℝ i) x u w = fderiv ℂ (fderiv ℂ i) x u w :=
    hi.fderiv_fderiv_restrictScalars_apply u w
  rw [hD]
  simp only [map_smul, hD2]
  simp [inner_smul_right, real_inner_eq_re_inner, norm_smul]
  ring

/-- The Levi diagonal of squared distance along a holomorphic $`C^2` map is the squared norm of its
complex derivative. -/
theorem re_leviForm_norm_sq_sub_comp_apply_self (hi : ContDiffAt ℂ 2 i x) (v : V) :
    (leviForm (fun y ↦ ‖i y - a‖ ^ 2) x v v).re = ‖fderiv ℂ i x v‖ ^ 2 := by
  rw [re_leviForm_apply]
  have h := fderiv_fderiv_norm_sq_sub_comp_add_I_smul (a := a) hi v
  linarith

/-- Squared distance pulled back along a holomorphic immersion is strictly plurisubharmonic at
the point of immersion. -/
theorem isStrictlyPlurisubharmonicAt_norm_sq_sub_comp (hi : ContDiffAt ℂ 2 i x)
    (hi' : Injective (fderiv ℂ i x)) :
    IsStrictlyPlurisubharmonicAt (fun y ↦ ‖i y - a‖ ^ 2) x := by
  rw [isStrictlyPlurisubharmonicAt_iff]
  intro v hv
  rw [re_leviForm_norm_sq_sub_comp_apply_self hi]
  exact sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ hi').2 hv))

end Complex

end TauCeti
