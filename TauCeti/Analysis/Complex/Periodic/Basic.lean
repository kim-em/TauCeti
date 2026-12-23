/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.RootsOfUnity.Orthogonality
import scripts.DocRoles

set_option doc.verso true

/-!
# The local parameter under translation, period rescaling, and differentiation

Identities for the local parameter $`\mathbb{q}(h, z) = \exp(2 \pi I z / h)` at a cusp: translating
the argument multiplies by an exponential, so that $`\mathbb{q} h` has period $`h`, for positive
width $`\|\mathbb{q} h z\| \le e^{-2\pi A / h}` exactly when $`A \le \operatorname{Im} z` (at width
one, $`\|\exp (2 \pi I \tau)\| < 1` exactly on the upper half-plane), the $`m`-th power of the local
parameter at period $`m \cdot h` is the local parameter at period $`h`, the values at the integer
offsets $`b < p` satisfy the roots-of-unity orthogonality relation for every integer frequency, the
parameter differentiates to itself times $`2\pi i/h`, and the logarithmic derivative of any periodic
function of nonzero width $`h` factors through its cusp function along the parameter.

## Main declarations

* {forward}`TauCeti.Periodic.analyticAt_invQParam`,
  {forward (full := TauCeti.Periodic.invQParam_qParam_eventuallyEq)}`invQParam_qParam_eventuallyEq`,
  and
  {forward (full := TauCeti.Periodic.analyticAt_of_comp_invQParam)}`analyticAt_of_comp_invQParam`:
  the logarithmic cusp coordinate is an analytic local inverse of the exponential cusp coordinate on
  the slit plane.
* {forward}`TauCeti.Periodic.analyticAt_cuspFunction_iff`: a raw complex function is analytic at its
  logarithmic lift exactly when its cusp function is analytic at the slit-plane point.

* {forward}`TauCeti.Periodic.qParam_zpow`: $`\mathbb{q}(h, z)^n = \exp(2 \pi I n z / h)`.
* {forward}`TauCeti.Periodic.qParam_sub`:
  $`\mathbb{q}(h, z - j) = \mathbb{q}(h, z) \cdot \exp(-2 \pi I j / h)`.
* {forward}`TauCeti.Periodic.qParam_add`:
  $`\mathbb{q}(h, z + w) = \mathbb{q}(h, z) \cdot \mathbb{q}(h, w)`.
* {forward}`TauCeti.Periodic.periodic_qParam`: the parameter $`\mathbb{q} h` has period $`h`.
* {forward}`TauCeti.Periodic.qParam_add_half`: translation by half a period negates the parameter.
* {forward}`TauCeti.Periodic.qParam_add_mul_I_zpow`: along the vertical ray from $`z`, the integer
  powers of the local parameter acquire the factor $`e^{-2\pi m t/h}`; this decays when $`h > 0` and
  $`m > 0`.
* {forward}`TauCeti.Periodic.norm_qParam_le_iff`: for positive width $`h`,
  $`\|\mathbb{q} h z\| \le e^{-2\pi A / h}` iff $`A \le \operatorname{Im} z`, the non-strict
  companion of Mathlib's {name}`Function.Periodic.norm_qParam_lt_iff`.
* {forward}`TauCeti.Periodic.norm_qParam_mul`:
  $`\|\mathbb{q}(h, s \cdot z)\| = e^{-2\pi (\operatorname{Re} s \operatorname{Im} z + \operatorname{Im} s \operatorname{Re} z) / h}`.
* {forward}`TauCeti.Periodic.qParam_nat_mul_pow`: $`\mathbb{q}(m \cdot h, z)^m = \mathbb{q}(h, z)`
  for $`m \ne 0`.
* {forward}`TauCeti.Periodic.exp_pi_mul_I_mul_eq_qParam_zpow`:
  $`\exp(\pi I t z) = \mathbb{q}(h, z)^m` when $`h t = 2 m` with $`m \in \mathbb{Z}` and $`h \ne 0`.
* {forward}`TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_le_iff`,
  {forward}`TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_lt_one_iff`,
  {forward}`TauCeti.Periodic.norm_exp_pi_mul_I_mul_lt_one_iff`: the width-one and width-two cases of
  the norm criteria, $`\|\exp(2 \pi I \tau)\| \le e^{-2\pi t}` iff $`t \le \operatorname{Im} \tau`,
  and $`\|\exp (2 \pi I \tau)\| < 1`, or $`\|\exp (\pi I \tau)\| < 1`, iff
  $`0 < \operatorname{Im} \tau`.
* {forward}`TauCeti.Periodic.norm_exp_pi_mul_I_mul`,
  {forward}`TauCeti.Periodic.norm_exp_pi_mul_I_mul_sq_lt_one`:
  $`\|\exp(\pi I \tau)\| = e^{-\pi \operatorname{Im} \tau}`, and $`\|\exp (\pi I \tau)^2\| < 1` for
  $`0 < \operatorname{Im} \tau`.
* {forward}`TauCeti.Periodic.sum_qParam_natCast_zpow`: the roots-of-unity orthogonality relation
  $`\sum_{b < p} \mathbb{q}(p, b)^m = \begin{cases} p & \text{if } p \mid m \\ 0 & \text{otherwise} \end{cases}`
  for $`m \in \mathbb{Z}`.
* {forward}`TauCeti.Periodic.hasDerivAt_qParam` (with
  {forward (full := TauCeti.Periodic.deriv_qParam)}`deriv_qParam`): the $`q`-parameter
  differentiates to itself times $`2\pi i/h`.
* {forward}`TauCeti.Periodic.logDeriv_eq_logDeriv_cuspFunction_mul_deriv_qParam`: the chain rule
  for the logarithmic derivative of a periodic function of nonzero width through its
  cusp function.

## References

* [Mathlib PR #39083](https://github.com/leanprover-community/mathlib4/pull/39083)
  (Chris Birkbeck) — the upstream draft this file ports onto the current Mathlib pin.
-/

public section

open Complex
open scoped Real Topology

namespace TauCeti.Periodic

open Function.Periodic

local notation "𝕢" => Function.Periodic.qParam

variable {h : ℝ}

/-- An integer power of the local parameter {lean}`𝕢 h z` is $`\exp(2 \pi I n z / h)`. -/
theorem qParam_zpow (z : ℂ) (n : ℤ) : 𝕢 h z ^ n = exp (2 * π * I * n * z / h) := by
  rw [qParam, ← Complex.exp_intCast_mul]
  congr 1
  ring

/-- Translation by {lean}`j` in the argument of {name}`qParam` corresponds to multiplication by
$`\exp(-2 \pi I j / h)`. -/
theorem qParam_sub (z j : ℂ) : 𝕢 h (z - j) = 𝕢 h z * exp (-2 * π * I * j / h) := by
  simp only [qParam, ← Complex.exp_add]
  ring_nf

/-- The local parameter turns a sum in its argument into a product. -/
theorem qParam_add (z w : ℂ) : 𝕢 h (z + w) = 𝕢 h z * 𝕢 h w := by
  simp only [qParam, ← Complex.exp_add]
  congr 1
  ring

/-- The local parameter {lean}`𝕢 h` has period {lean}`h`. -/
theorem periodic_qParam (h : ℝ) : Function.Periodic (𝕢 h) h := fun z ↦ by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have : -2 * π * I * -(h : ℂ) / h = 2 * π * I := by
    field_simp [ofReal_ne_zero.mpr hh]
  rw [← sub_neg_eq_add, qParam_sub, this, exp_two_pi_mul_I, mul_one]

/-- Translating by half a period negates the local parameter. -/
theorem qParam_add_half (hh : h ≠ 0) (z : ℂ) :
    𝕢 h (z + (h : ℂ) / 2) = -𝕢 h z := by
  have he : 2 * π * I * (z + (h : ℂ) / 2) / h = 2 * π * I * z / h + π * I := by
    field_simp [Complex.ofReal_ne_zero.mpr hh]
  simp only [qParam, he, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Along the vertical ray from {lean}`z`, the integer powers of the local parameter acquire an
exponential factor: $`\mathbb{q}(h, z + t I)^m = \mathbb{q}(h, z)^m \cdot e^{-2\pi m t/h}`. When
$`h > 0` and $`m > 0`, this factor decays exponentially as {lean}`t` increases. -/
theorem qParam_add_mul_I_zpow (z : ℂ) (t : ℝ) (m : ℤ) :
    𝕢 h (z + t * I) ^ m = 𝕢 h z ^ m * (Real.exp (-(2 * π * m / h * t)) : ℂ) := by
  rw [qParam_zpow, qParam_zpow, ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * π * m * t / h) * I_sq

/-- For positive width {lean}`h`, the local parameter satisfies
$`\|\mathbb{q} h z\| \le e^{-2\pi A / h}` exactly when $`A \le \operatorname{Im} z`: the non-strict
companion of Mathlib's {name}`Function.Periodic.norm_qParam_lt_iff`. -/
theorem norm_qParam_le_iff (hh : 0 < h) (A : ℝ) (z : ℂ) :
    ‖𝕢 h z‖ ≤ Real.exp (-2 * π * A / h) ↔ A ≤ z.im := by
  rw [norm_qParam, Real.exp_le_exp, div_le_div_iff_of_pos_right hh, mul_le_mul_left_of_neg]
  simpa using Real.pi_pos

/-- The norm of the local parameter at a complex multiple $`s \cdot z`: the real part of {lean}`s`
scales the height $`\operatorname{Im} z` and the imaginary part of {lean}`s` the horizontal
coordinate $`\operatorname{Re} z`. -/
theorem norm_qParam_mul (h : ℝ) (s z : ℂ) :
    ‖𝕢 h (s * z)‖ = Real.exp (-2 * π * (s.re * z.im + s.im * z.re) / h) := by
  rw [norm_qParam, mul_im]

/-- The {lean}`m`-th power of the local parameter at period $`m \cdot h` is the local parameter at
period {lean}`h`. -/
theorem qParam_nat_mul_pow {m : ℕ} (hm : m ≠ 0) (z : ℂ) : 𝕢 (m * h) z ^ m = 𝕢 h z := by
  simp only [qParam, ← Complex.exp_natCast_mul, ofReal_mul, ofReal_natCast]
  rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm)]

/-- If $`h t = 2 m` with $`m \in \mathbb{Z}` and $`h \ne 0`, then $`\exp(\pi(I, t, z))` is the
{lean}`m`-th power of the local parameter $`\mathbb{q}(h, z) = \exp(2 \pi I z / h)`. This is how a
term $`\exp(\pi(I, t, z))` whose exponent {lean}`t` lies in the lattice $`(2 / h) \mathbb{Z}`
becomes an integer power of the local parameter. -/
theorem exp_pi_mul_I_mul_eq_qParam_zpow (hh : h ≠ 0) {t : ℝ} {m : ℤ} (ht : h * t = 2 * m)
    (z : ℂ) : exp (π * I * t * z) = 𝕢 h z ^ m := by
  rw [qParam_zpow]
  congr 1
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh
  have ht' : (h : ℂ) * t = 2 * m := by exact_mod_cast ht
  rw [eq_div_iff hh']
  linear_combination (π * I * z) * ht'

/-- The local parameter at width two is $`\exp(\pi(I, z))`. -/
theorem exp_pi_mul_I_mul_eq_qParam_two (z : ℂ) : exp (π * I * z) = 𝕢 2 z := by
  simpa using exp_pi_mul_I_mul_eq_qParam_zpow
    (h := 2) (t := 1) (m := 1) (by norm_num) (by norm_num) z

/-- $`\|\exp(2 \pi I \tau)\| \le e^{-2\pi t}` exactly when $`t \le \operatorname{Im} \tau`: the
width-one case of {name}`TauCeti.Periodic.norm_qParam_le_iff`. -/
@[simp]
theorem norm_exp_two_pi_mul_I_mul_le_iff {t : ℝ} {τ : ℂ} :
    ‖exp (2 * π * I * τ)‖ ≤ Real.exp (-(2 * π * t)) ↔ t ≤ τ.im := by
  simpa [qParam] using norm_qParam_le_iff one_pos t τ

/-- The nome $`\exp(2 \pi I \tau)` has norm less than $`1` exactly on the upper half-plane: the
width-one case of {name}`Function.Periodic.norm_qParam_lt_iff`. -/
@[simp]
theorem norm_exp_two_pi_mul_I_mul_lt_one_iff {τ : ℂ} :
    ‖exp (2 * π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  simpa [qParam] using norm_qParam_lt_iff one_pos 0 τ

/-- The square root $`\exp(\pi(I, \tau))` of the nome has norm less than $`1` exactly on the upper
half-plane: the width-two case of {name}`Function.Periodic.norm_qParam_lt_iff`. -/
@[simp]
theorem norm_exp_pi_mul_I_mul_lt_one_iff {τ : ℂ} : ‖exp (π * I * τ)‖ < 1 ↔ 0 < τ.im := by
  simpa [exp_pi_mul_I_mul_eq_qParam_two] using norm_qParam_lt_iff two_pos 0 τ

/-- The square root $`\exp(\pi(I, \tau))` of the nome has norm $`e^{-\pi \operatorname{Im} \tau}`.
-/
theorem norm_exp_pi_mul_I_mul (τ : ℂ) : ‖exp (π * I * τ)‖ = Real.exp (-(π * τ.im)) := by
  rw [norm_exp]
  simp

/-- On the upper half-plane the nome $`\exp (\pi I \tau)^2 = \exp (2 \pi I \tau)`, in its squared
spelling, has norm less than $`1`. -/
theorem norm_exp_pi_mul_I_mul_sq_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖exp (π * I * τ) ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (norm_exp_pi_mul_I_mul_lt_one_iff.2 hτ) two_ne_zero

/-- *Orthogonality of the {lean}`p`-th roots of unity*, in the local-parameter spelling: the values
$`\mathbb{q}(p, b) = \exp(2 \pi I b / p)` at the integer offsets $`b < p` are the {lean}`p`-th roots
of unity, so summing their {lean}`m`-th powers, for any integer {lean}`m`, gives {lean}`p` when
$`p \mid m` and $`0` otherwise.

This is the identity that makes a sum over the offsets $`b < p` of a translated
$`q`-expansion pick out the coefficients in the arithmetic progression $`p \mathbb{N}`. -/
theorem sum_qParam_natCast_zpow {p : ℕ} (m : ℤ) :
    ∑ b ∈ Finset.range p, 𝕢 (p : ℝ) (b : ℂ) ^ m = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  -- Every value `𝕢 p b` is the `b`-th power of the primitive root `ζ = 𝕢 p 1`.
  have hζ : IsPrimitiveRoot (𝕢 (p : ℝ) 1) p := by
    simpa [qParam] using Complex.isPrimitiveRoot_exp p hp
  rw [← hζ.sum_zpow_pow_eq m, Fin.sum_univ_eq_sum_range (fun b ↦ (𝕢 (p : ℝ) 1 ^ m) ^ b)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [qParam_zpow, qParam_zpow, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- The $`q`-parameter differentiates to itself times $`2\pi i/h`. For $`h = 0` the parameter
is the constant $`1`, whose derivative is genuinely $`0` — the value the division junk
$`2\pi i/0 = 0` also produces — so the statement is unconditional. -/
theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (𝕢 h) (𝕢 h z * (2 * π * I / h)) z := by
  simpa only [Function.Periodic.qParam, id_eq, mul_one] using!
    (((hasDerivAt_id z).const_mul (2 * (π : ℂ) * I)).div_const h).cexp

/-- The derivative of the $`q`-parameter, in rewrite form. -/
@[simp]
theorem deriv_qParam (h : ℝ) (z : ℂ) : deriv (𝕢 h) z = 𝕢 h z * (2 * π * I / h) :=
  (hasDerivAt_qParam h z).deriv

/-- The chain rule for the logarithmic derivative of a periodic function through its
cusp function: {lean}`logDeriv g` factors through {lean}`logDeriv (cuspFunction h g)` along the
$`q`-parameter, for nonzero width {lean}`h`. The statement needs no differentiability: where
{lean}`g` is not differentiable, neither is the cusp function at {lean}`𝕢 h z` — the composition
{lean}`cuspFunction h g ∘ 𝕢 h` is {lean}`g` — so both logarithmic derivatives take the junk
value $`0`. -/
theorem logDeriv_eq_logDeriv_cuspFunction_mul_deriv_qParam {g : ℂ → ℂ} (hh : h ≠ 0)
    (hg : Function.Periodic g h) (z : ℂ) :
    logDeriv g z = logDeriv (cuspFunction h g) (𝕢 h z) * deriv (𝕢 h) z := by
  have hfun : g = fun w ↦ cuspFunction h g (𝕢 h w) :=
    funext fun w ↦ (eq_cuspFunction hh hg w).symm
  rcases em (DifferentiableAt ℂ g z) with hd | hd
  · conv_lhs => rw [hfun]
    exact logDeriv_comp (differentiableAt_cuspFunction hh hg hd)
      (hasDerivAt_qParam h z).differentiableAt
  · have hnc : ¬DifferentiableAt ℂ (cuspFunction h g) (𝕢 h z) := fun hc ↦ hd <| by
      rw [hfun]
      exact hc.comp z (hasDerivAt_qParam h z).differentiableAt
    rw [logDeriv_eq_zero_of_not_differentiableAt _ _ hd,
      logDeriv_eq_zero_of_not_differentiableAt _ _ hnc, zero_mul]

/-- The logarithmic cusp coordinate is analytic off its branch cut. -/
theorem analyticAt_invQParam {h : ℝ} {q : ℂ} (hq : q ∈ slitPlane) :
    AnalyticAt ℂ (invQParam h) q := by
  have ha : AnalyticAt ℂ ((fun _ : ℂ ↦ (h : ℂ) / (2 * π * I)) * Complex.log) q :=
    analyticAt_const.mul (analyticAt_clog hq)
  apply ha.congr
  exact Filter.Eventually.of_forall (fun z ↦ by simp only [Pi.mul_apply, invQParam])

/-- The exponential cusp coordinate locally inverts its logarithmic lift on the slit plane. -/
theorem invQParam_qParam_eventuallyEq {h : ℝ} (hh : h ≠ 0) {q : ℂ}
    (hq : q ∈ slitPlane) :
    (fun z ↦ invQParam h (qParam h z)) =ᶠ[𝓝 (invQParam h q)] id := by
  have hmul : (2 * π * I) * invQParam h q / h = Complex.log q := by
    simp only [invQParam]
    field_simp [Complex.ofReal_ne_zero.mpr hh]
  have hlim : Filter.Tendsto (fun z : ℂ ↦ (2 * π * I) * z / h)
      (𝓝 (invQParam h q)) (𝓝 (Complex.log q)) := by
    rw [← hmul]
    exact ((continuous_const.mul continuous_id).div_const (h : ℂ)).continuousAt.tendsto
  have hleft := Complex.expOpenPartialHomeomorph.eventually_left_inverse' hq
  filter_upwards [hlim.eventually hleft] with z hz
  -- The partial homeomorphism and its inverse coerce to exp and log. This definitional
  -- change exposes their eventual left-inverse identity before the linear rescaling.
  change Complex.log (Complex.exp ((2 * π * I) * z / h)) = (2 * π * I) * z / h at hz
  simp only [invQParam, qParam]
  rw [hz]
  simp only [id_eq]
  field_simp [Complex.ofReal_ne_zero.mpr hh]

/-- Analyticity of the logarithmic cusp pullback implies analyticity of the original germ. -/
theorem analyticAt_of_comp_invQParam {h : ℝ} (hh : h ≠ 0) {f : ℂ → ℂ} {q : ℂ}
    (hq : q ∈ slitPlane)
    (hf : AnalyticAt ℂ (f ∘ invQParam h) q) : AnalyticAt ℂ f (invQParam h q) := by
  have hqp : AnalyticAt ℂ (qParam h) (invQParam h q) :=
    differentiable_qParam.analyticAt _
  have hcomp := hf.comp_of_eq hqp (qParam_right_inv hh (slitPlane_ne_zero hq))
  apply hcomp.congr
  filter_upwards [invQParam_qParam_eventuallyEq hh hq] with z hz
  simp only [Function.comp_apply, hz, id_eq]

/-- Off the logarithmic branch cut, cusp analyticity is exactly analyticity of the lift. -/
theorem analyticAt_cuspFunction_iff {h : ℝ} (hh : h ≠ 0) {g : ℂ → ℂ} {q : ℂ}
    (hq : q ∈ slitPlane) :
    AnalyticAt ℂ (Function.Periodic.cuspFunction h g) q ↔
      AnalyticAt ℂ g (invQParam h q) := by
  have heq : Function.Periodic.cuspFunction h g =ᶠ[𝓝 q] g ∘ invQParam h := by
    filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hq)] with z hz
    exact Function.Periodic.cuspFunction_eq_of_ne_zero h g hz
  constructor
  · intro hg
    exact analyticAt_of_comp_invQParam hh hq (hg.congr heq)
  · intro hg
    exact (hg.comp (analyticAt_invQParam hq)).congr heq.symm

end TauCeti.Periodic

end
