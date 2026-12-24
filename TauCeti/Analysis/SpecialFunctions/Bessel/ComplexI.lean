/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The modified Bessel function $`I_{\nu}` of a complex argument

The modified Bessel function of the first kind is

$`I_{\nu}(z) = (z / 2)^{\nu} {}_0F_1(; \nu + 1; (z / 2)^2) / \Gamma(\nu + 1)`   (DLMF 10.25.2),

defined here, as Mathlib defines {name}`Complex.besselJ`, with the regularized series
{forward_lean}`Complex.regularizedHGFun 0 {ν + 1}`, so that it makes sense for every complex order
$`\nu`, and with the principal power $`(z / 2)^{\nu}`. It is holomorphic in $`z` on the slit plane,
and entire for integer orders.

## Main definitions

* {forward_lean}`Complex.besselI ν z`: the modified Bessel function $`I_{\nu}(z)`.

## Main results

* {forward}`Complex.besselI_ofReal`: $`I_{\nu}(x)` is Tau Ceti's {forward_lean}`Real.besselI ν x`
  for real $`\nu` and $`x \ge 0`;
* {forward}`Complex.besselI_zero`: $`I_{\nu}(0)` is $`1` for $`\nu = 0` and $`0` otherwise;
* {forward}`Complex.hasSum_besselI`: the power series of $`I_{\nu}(z)`, for every $`z`;
* {forward}`Complex.besselI_one_half_eq_sinh_div`: the order-$`1/2` formula in terms of
  {forward_lean (ns := Real)}`sinh` divided by a principal square root, valid on all of
  $`\mathbb{C}`;
* {forward}`Complex.besselI_one_half`, {forward}`Real.besselI_one_half`: the order-$`1/2` formula in
  terms of {forward_lean (ns := Real)}`sinh` (DLMF 10.39.1), off the negative real axis of
  $`\mathbb{C}` and on the whole real line, respectively;
* {forward}`Complex.analyticOnNhd_besselI`: $`I_{\nu}` is holomorphic on the slit plane;
  {forward}`Complex.analyticAt_besselI_int`: $`I_n` is entire for $`n \in \mathbb{Z}`;
* {forward}`Complex.differentiable_besselI_left`: for $`z \ne 0`, $`\nu \mapsto I_{\nu}(z)` is
  entire;
* {forward}`Complex.besselI_neg_int`: $`I_{-n} = I_n` for $`n \in \mathbb{Z}` (DLMF 10.27.1);
* {forward}`Complex.besselI_int_neg`: $`I_n(-z) = (-1)^n I_n(z)` for $`n \in \mathbb{Z}` (DLMF
  10.34.1);
* {forward}`Complex.two_mul_self_mul_besselI`, {forward}`Complex.hasDerivAt_besselI`,
  {forward}`Complex.besselI_sub_one_add_besselI_add_one`: the recurrences DLMF 10.29.1–10.29.2;
* {forward}`Complex.hasDerivAt_cpow_mul_besselI`,
  {forward}`Complex.hasDerivAt_cpow_neg_mul_besselI`: the derivatives of $`z^{\nu} I_{\nu}(z)` and
  $`z^{-\nu} I_{\nu}(z)` (DLMF 10.29.4 with $`k = 1`);
* {forward}`Complex.besselI_ode`: the modified Bessel equation DLMF 10.25.1,
  $`z^2 I_{\nu}'' + z I_{\nu}' - (z^2 + \nu^2) I_{\nu} = 0` on the slit plane, for every complex
  $`\nu`;
* {forward}`Complex.analyticAt_uncurry_besselI`, {forward}`Complex.hasDerivAt_deriv_besselI_left`,
  {forward}`Complex.deriv_besselI_left_sub_one_sub_add_one`: $`I_{\nu}(z)` is jointly analytic in
  $`(\nu, z)` for $`z` in the slit plane, the derivative in $`z` of the order derivative
  $`\partial_{\nu} I_{\nu}(z)`, and the order derivative of the first recurrence DLMF 10.29.1;
* {forward}`Complex.besselI_eq_exp_mul_besselJ_I_mul`,
  {forward}`Complex.besselI_eq_exp_mul_besselJ_neg_I_mul`:
  $`I_{\nu}(z) = e^{\mp \nu \pi i/2} J_{\nu}(z e^{\pm \pi i/2})` (DLMF 10.27.6), for those $`z` for
  which $`z e^{\pm \pi i/2}` has principal argument $`\arg z \pm \pi / 2`, and
  {forward}`Complex.besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul`: $`I_n(z) = (-i)^n J_n(i z)` for
  $`n \in \mathbb{Z}` and every $`z`;
* {forward}`Real.besselI_eq_re_besselI`: at every real $`x`, {forward_lean}`Real.besselI ν x` is the
  real part of {forward_lean}`Complex.besselI ν x`.

## References

* NIST Digital Library of Mathematical Functions, §§10.25, 10.27, 10.29,
  {url}`https://dlmf.nist.gov/10.25`.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, (9.25)–(9.31) and (9.34)–(9.36).
* G. E. Andrews, R. Askey and R. Roy, _Special Functions_, Cambridge University Press, 1999,
  (4.12.1)–(4.12.3).

The definition and the statements follow the lean-DLMF project
({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/Bessel/Basic/Definitions.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Bessel/Basic/Definitions.lean)
({forward (full := Complex.besselI)}`besselI`),
[DLMF/Bessel/Basic/Equation.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Bessel/Basic/Equation.lean)
({forward (full := Complex.besselI_ode)}`besselI_ode`,
{forward (full := Complex.analyticAt_besselI)}`analyticAt_besselI`, the source's lemma on the value
at zero),
[DLMF/Bessel/Basic/SecondKind.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Bessel/Basic/SecondKind.lean)
({forward (full := Complex.hasDerivAt_besselI)}`hasDerivAt_besselI`, the source's recurrence lemma,
{forward (full := Complex.besselI_neg_int)}`besselI_neg_int`) and
[DLMF/Bessel/Basic/RealModified.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Bessel/Basic/RealModified.lean)
({forward (full := Complex.besselI_ofReal)}`besselI_ofReal`). The proofs follow Mathlib's
{name}`Complex.besselJ` and Tau Ceti's {name}`Complex.besselJ_ode`.
-/

public section

noncomputable section

open Filter
open scoped Topology Nat Real

namespace Complex

/-- The *modified Bessel function of the first kind*
$`I_{\nu}(z) = (z / 2)^{\nu} \mathbf{F}(\nu + 1, (z / 2)^2)` (DLMF 10.25.2), where
$`\mathbf{F}(b, w) = \sum_n w^n / (n! \, \Gamma(b + n))` is the regularized $`{}_0F_1` series and
$`(z / 2)^{\nu}` is the principal power. -/
@[pp_nodot]
def besselI (ν z : ℂ) : ℂ := (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2)

/-- The defining formula of {name}`besselI`. -/
theorem besselI_def (ν z : ℂ) :
    besselI ν z = (z / 2) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := (rfl)

/-- $`I_{\nu}(0)` is $`1` for $`\nu = 0` and $`0` otherwise. -/
@[simp]
theorem besselI_zero (ν : ℂ) : besselI ν 0 = if ν = 0 then 1 else 0 := by
  split_ifs with h <;> simp [besselI, h, regularizedHGFunCoeff]

/-- For $`\mu \mapsto I_{\mu}(0)`, which is $`1` at $`\mu = 0` and $`0` elsewhere, {name}`deriv`
returns $`0` everywhere. The function is locally constant off $`0`; at $`0` it is discontinuous, so
{name}`deriv` returns its default value $`0`. -/
theorem deriv_besselI_left_zero (μ : ℂ) : deriv (fun μ => besselI μ 0) μ = 0 := by
  simp only [besselI_zero]
  rcases eq_or_ne μ 0 with rfl | hμ
  · refine deriv_zero_of_not_differentiableAt fun hd => ?_
    have h := hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h0 : Tendsto (fun μ : ℂ => if μ = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun μ hμ =>
        (ite_eq_right (Set.mem_compl_singleton_iff.mp hμ)).symm)
    simpa using tendsto_nhds_unique h h0
  · refine (Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) ?_).trans (deriv_const μ 0)
    filter_upwards [isOpen_ne.mem_nhds hμ] with ν hν
    exact ite_eq_right hν

/-- *$`I_{\nu}` restricts to the real modified Bessel function* on $`[0, \infty)`: for real
{lean}`ν` and $`x \ge 0`, $`I_{\nu}(x)` equals {lean}`Real.besselI ν x`. -/
theorem besselI_ofReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    besselI ν x = (Real.besselI ν x : ℂ) := by
  have hF := regularizedHGFun_zero_singleton_ofReal_im (ν + 1) ((x / 2) ^ 2)
  have hpow : ((x : ℂ) / 2) ^ (ν : ℂ) = ((x / 2 : ℝ) ^ ν : ℝ) := by
    rw [ofReal_cpow (by positivity)]
    simp only [ofReal_div, ofReal_ofNat]
  apply Complex.ext
  · rw [besselI_def, ofReal_re, Real.besselI_def]
  · rw [besselI_def, hpow, mul_im, ofReal_im, ofReal_re]
    push_cast at hF
    simp [hF]

/-- The power series of $`I_{\nu}`:
$`I_{\nu}(z) = \sum_j (z / 2)^{\nu} ((z / 2)^2)^j / (j! \, \Gamma(\nu + 1 + j))`, for every
{lean}`ν` and {lean}`z`. -/
theorem hasSum_besselI (ν z : ℂ) :
    HasSum (fun j : ℕ => (z / 2) ^ ν * ((z / 2) ^ 2) ^ j / (j ! * Gamma (ν + 1 + j)))
      (besselI ν z) := by
  have h := (hasSum_regularizedHGFun (a := 0) (b := {ν + 1}) (by simp) ((z / 2) ^ 2)).mul_left
    ((z / 2) ^ ν)
  simp only [regularizedHGFunCoeff_zero_singleton] at h
  rw [besselI_def]
  convert h using 2 with j
  rw [div_eq_mul_inv]
  ring

/-- At every complex argument, the order-$`1/2` modified Bessel function is
{lean}`sinh z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ))`, with the principal power (DLMF 10.39.1).
The quotient is totalized to zero at $`z = 0`. -/
theorem besselI_one_half_eq_sinh_div (z : ℂ) :
    besselI (1 / 2) z = sinh z / ((√π : ℝ) * (z / 2) ^ (1 / 2 : ℂ)) := by
  rcases eq_or_ne z 0 with rfl | hz₀
  · norm_num [besselI_zero]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hp : (z / 2) ^ (1 / 2 : ℂ) * (z / 2) ^ (1 / 2 : ℂ) = z / 2 := by
    simpa only [one_div, Nat.cast_ofNat, pow_two] using
      cpow_nat_inv_pow (z / 2) (n := 2) (by decide)
  refine (hasSum_besselI (1 / 2) z).unique ((z.hasSum_sinh.div_const _).congr_fun ?_)
  intro j
  have hg : (1 / 2 : ℂ) + 1 + j = ((j + 1 : ℕ) : ℂ) + 1 / 2 := by push_cast; ring
  have hn : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  have hΓ : Gamma ((1 / 2 : ℂ) + 1 + j) = (2 * j + 1)! * (√π : ℝ) / (2 * 4 ^ j * j !) := by
    rw [hg, Gamma_natCast_add_half_eq_factorial, hn]
    rw [Nat.factorial_succ (2 * j + 1), Nat.factorial_succ j, pow_succ (4 : ℂ)]
    push_cast
    field
  have hpow : ((z / 2) ^ 2) ^ j = z ^ (2 * j) / (4 : ℂ) ^ j := by
    norm_num [div_pow, ← pow_mul]
  have hf : (↑(j !) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hq : (z / 2) ^ (1 / 2 : ℂ) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero hz₀ (by norm_num)))
  have hodd : z ^ (2 * j + 1) = z ^ (2 * j) * (2 * ((z / 2) ^ (1 / 2 : ℂ) *
      (z / 2) ^ (1 / 2 : ℂ))) := by
    rw [pow_succ, hp, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  rw [hΓ, hpow, hodd]
  field

/-- Off the negative real axis, the order-$`1/2` modified Bessel function satisfies
$`I_{1/2}(z) = (2/(\pi z))^{1/2} \sinh z` with the principal power (DLMF 10.39.1); at $`z = 0` both
sides are $`0`. -/
theorem besselI_one_half {z : ℂ} (hz : z.arg ≠ π) :
    besselI (1 / 2) z = (2 / (π * z)) ^ (1 / 2 : ℂ) * sinh z := by
  rw [two_div_pi_mul_cpow_one_half hz,
    besselI_one_half_eq_sinh_div, div_eq_mul_one_div, mul_comm]

/-! ### Analyticity -/

/-- $`I_{\nu}` is analytic on the slit plane. -/
theorem analyticAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ (besselI ν) z := by
  fun_prop (disch := simpa [slitPlane] using hz) [besselI]

/-- $`I_{\nu}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_besselI (ν : ℂ) : AnalyticOnNhd ℂ (besselI ν) slitPlane :=
  fun _ hz ↦ analyticAt_besselI ν hz

/-- *DLMF 10.27.1*: $`I_{-n} = I_n` for every integer {lean}`n`. -/
theorem besselI_neg_int (n : ℤ) (z : ℂ) : besselI (-n) z = besselI n z := by
  wlog! hn : 0 ≤ n
  · simpa using (this (-n) z (by omega)).symm
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  push_cast
  have h : (z / 2) ^ (n : ℂ) = (z / 2) ^ (-n : ℂ) * ((z / 2) ^ 2) ^ n := by
    by_cases hz : z = 0
    · by_cases hn : n = 0 <;> simp [hz, hn]
    rw [← pow_mul, ← cpow_natCast, ← cpow_add _ _ (by simpa using hz)]
    push_cast
    ring_nf
  rw [besselI_def, besselI_def, regularizedHGFun_zero_singleton_neg_nat_add_one, h]
  ring

/-- $`I_n` is even or odd with {lean}`n`: $`I_n(-z) = (-1)^n I_n(z)` for every integer {lean}`n`
(DLMF 10.34.1 at $`m = 1`). -/
theorem besselI_int_neg (n : ℤ) (z : ℂ) : besselI n (-z) = (-1) ^ n * besselI n z := by
  simp [besselI_def, ← mul_assoc, neg_div, ← mul_zpow]

/-- $`I_n` is entire for every integer {lean}`n`. -/
@[fun_prop]
theorem analyticAt_besselI_int (n : ℤ) (z : ℂ) : AnalyticAt ℂ (besselI n) z := by
  wlog! hn : 0 ≤ n
  · have hI : besselI (n : ℂ) = besselI ((-n : ℤ) : ℂ) := by
      funext w
      rw [Int.cast_neg, besselI_neg_int]
    rw [hI]
    exact this (-n) z (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hI : besselI ((n : ℤ) : ℂ) = fun w ↦ (w / 2) ^ n * regularizedHGFun 0 {(n : ℂ) + 1}
      ((w / 2) ^ 2) :=
    funext fun w => by rw [besselI_def, Int.cast_natCast, cpow_natCast]
  rw [hI]
  fun_prop

/-- $`I_n` is holomorphic on the whole complex plane for every integer {lean}`n`. -/
@[fun_prop]
theorem analyticOnNhd_besselI_int (n : ℤ) : AnalyticOnNhd ℂ (besselI n) .univ :=
  fun z _ ↦ analyticAt_besselI_int n z

-- Register the general rules last so that integer-order matching does not make
-- slit-plane automation for an arbitrary complex order time out.
attribute [fun_prop] analyticAt_besselI analyticOnNhd_besselI

/-- For $`z \ne 0`, $`I_{\nu}(z)` is an entire function of the order $`\nu`. -/
theorem differentiable_besselI_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselI ν z := by
  simp only [besselI_def]
  exact fun ν => (differentiableAt_id.const_cpow (Or.inl (div_ne_zero hz two_ne_zero))).mul
    ((differentiable_id.add_const 1).regularizedHGFun_zero_singleton (differentiable_const _) ν)

/-! ### Recurrences and derivatives -/

/-- *DLMF 10.29.1*, first identity: $`2\nu I_{\nu}(z) = z I_{\nu-1}(z) - z I_{\nu+1}(z)`, for every
{lean}`ν` and {lean}`z`. -/
theorem two_mul_self_mul_besselI (ν z : ℂ) :
    2 * ν * besselI ν z = z * besselI (ν - 1) z - z * besselI (ν + 1) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [besselI_zero]
    split_ifs with h <;> simp [h]
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul ν ((z / 2) ^ 2)
  have h2 : ν + 1 + 1 = ν + 2 := by ring
  rw [besselI_def, besselI_def, besselI_def, sub_add_cancel, h2, h, cpow_sub _ _ hz2,
    cpow_add _ _ hz2, cpow_one]
  field_simp
  ring

/-- The derivative of $`I_{\nu}` on the slit plane (DLMF 10.29.2):
$`I_{\nu}'(z) = (\nu / z) I_{\nu}(z) + I_{\nu+1}(z)`. -/
theorem hasDerivAt_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (ν / z * besselI ν z + besselI (ν + 1) z) z := by
  have hz2 : z / 2 ∈ slitPlane := by simpa [slitPlane] using hz
  have hz0 : z / 2 ≠ 0 := slitPlane_ne_zero hz2
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have hpow : HasDerivAt (fun w : ℂ => (w / 2) ^ ν) (ν * (z / 2) ^ (ν - 1) * (1 / 2)) z :=
    hd.cpow_const hz2
  have hg : HasDerivAt (fun w : ℂ => (w / 2) ^ 2) (2 * (z / 2) ^ 1 * (1 / 2)) z := hd.pow 2
  have hF : HasDerivAt (fun w : ℂ => regularizedHGFun 0 {ν + 1} ((w / 2) ^ 2))
      (regularizedHGFun 0 {ν + 1 + 1} ((z / 2) ^ 2) * (2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hasDerivAt_regularizedHGFun_zero_singleton (ν + 1) ((z / 2) ^ 2)).comp z hg
  refine (hpow.mul hF).congr_deriv ?_
  simp only [besselI, cpow_sub _ _ hz0, cpow_add _ _ hz0, cpow_one]
  field_simp

/-- The derivative of $`I_{\nu}` on the slit plane (DLMF 10.29.2), in the form
$`I_{\nu}'(z) = I_{\nu-1}(z) - (\nu / z) I_{\nu}(z)`. -/
theorem hasDerivAt_besselI' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselI ν) (besselI (ν - 1) z - ν / z * besselI ν z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (hasDerivAt_besselI ν hz).congr_deriv ?_
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination h

/-- The derivative of $`I_{\nu}` on the slit plane, as a value of {name}`deriv`:
$`I_{\nu}'(z) = (\nu / z) I_{\nu}(z) + I_{\nu+1}(z)`. -/
theorem deriv_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = ν / z * besselI ν z + besselI (ν + 1) z :=
  (hasDerivAt_besselI ν hz).deriv

/-- *DLMF 10.29.1*, second identity: $`I_{\nu-1}(z) + I_{\nu+1}(z) = 2 I_{\nu}'(z)` on the slit
plane. -/
theorem besselI_sub_one_add_besselI_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselI (ν - 1) z + besselI (ν + 1) z = 2 * deriv (besselI ν) z := by
  rw [deriv_besselI ν hz]
  have hz0 := slitPlane_ne_zero hz
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination -h

/-- *The modified Bessel equation* (DLMF 10.25.1): on the slit plane, $`I_{\nu}` satisfies
$`z^2 I_{\nu}''(z) + z I_{\nu}'(z) - (z^2 + \nu^2) I_{\nu}(z) = 0`, for every complex order
{lean}`ν`. -/
theorem besselI_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv^[2] (besselI ν) z + z * deriv (besselI ν) z - (z ^ 2 + ν ^ 2) * besselI ν z =
      0 := by
  have hI₁ := hasDerivAt_besselI' (ν + 1) hz
  rw [add_sub_cancel_right] at hI₁
  have h := bessel_ode_of_hasDerivAt (σ := -1)
    (eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun w hw =>
      by simpa only [neg_one_mul, sub_neg_eq_add] using hasDerivAt_besselI ν hw) hI₁
  linear_combination h

/-- The derivative of $`z^{\nu} I_{\nu}(z)` on the slit plane is $`z^{\nu} I_{\nu-1}(z)` (DLMF
10.29.4 with $`k = 1`). -/
theorem hasDerivAt_cpow_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ ν * besselI ν w) (z ^ ν * besselI (ν - 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := ν) hz).mul (hasDerivAt_besselI' ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-- The derivative of $`z^{-\nu} I_{\nu}(z)` on the slit plane is $`z^{-\nu} I_{\nu+1}(z)` (DLMF
10.29.4 with $`k = 1`). -/
theorem hasDerivAt_cpow_neg_mul_besselI (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (-ν) * besselI ν w) (z ^ (-ν) * besselI (ν + 1) z) z := by
  have hz0 := slitPlane_ne_zero hz
  refine (((hasDerivAt_id' z).cpow_const (c := -ν) hz).mul (hasDerivAt_besselI ν hz)).congr_deriv
    ?_
  rw [cpow_sub _ _ hz0, cpow_one]
  field_simp
  ring

/-! ### Dependence on the order -/

/-- $`I_{\nu}(z)` is jointly analytic in the order $`\nu` and the argument $`z`, for $`z` in the
slit plane. -/
theorem analyticAt_uncurry_besselI {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => besselI q.1 q.2) p := by
  have h2 : p.2 / 2 ∈ slitPlane := by simpa [slitPlane] using hp
  have hfst : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2 / 2) p := analyticAt_snd.div_const
  simp only [besselI_def]
  exact (hsnd.cpow hfst h2).mul
    ((hfst.add analyticAt_const).regularizedHGFun_zero_singleton (hsnd.pow 2))

/-- The derivative in $`w` of $`\partial_{\nu} I_{\nu}(w)` at order {lean}`μ`, on the slit plane:
$`\partial_w \partial_{\nu} I_{\nu}(w)|_{\nu=\mu} = I_{\mu}(w)/w + (\mu/w) \partial_{\nu} I_{\nu}(w)|_{\nu=\mu} + \partial_{\nu} I_{\nu}(w)|_{\nu=\mu+1}`.
-/
theorem hasDerivAt_deriv_besselI_left (μ : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => deriv (fun ν => besselI ν w) μ)
      (besselI μ z / z + μ / z * deriv (fun ν => besselI ν z) μ +
        deriv (fun ν => besselI ν z) (μ + 1)) z := by
  have hI := differentiable_besselI_left (slitPlane_ne_zero hz)
  have hA := analyticAt_uncurry_besselI (p := (μ, z)) hz
  have hc := deriv_deriv_comm (g := fun q : ℂ × ℂ => besselI q.1 q.2) (t := μ) (x := z)
    hA.contDiffAt
  refine ((TauCeti.contDiffAt_deriv_slice_left (n := 1) hA.contDiffAt).differentiableAt
    one_ne_zero).hasDerivAt.congr_deriv ?_
  dsimp only at hc ⊢
  rw [← hc]
  have h2 : HasDerivAt (fun ν => ν / z * besselI ν z + besselI (ν + 1) z)
      (1 / z * besselI μ z + μ / z * deriv (fun ν => besselI ν z) μ +
        deriv (fun ν => besselI ν z) (μ + 1)) μ :=
    (((hasDerivAt_id' μ).div_const z).mul (hI μ).hasDerivAt).add
      ((hI (μ + 1)).hasDerivAt.comp_add_const μ 1)
  rw [funext fun ν => deriv_besselI ν hz, h2.deriv]
  ring

/-- The derivative in the order of the first identity of DLMF 10.29.1:
$`\partial_{\nu} I_{\nu}(z)|_{\nu=\mu-1} - \partial_{\nu} I_{\nu}(z)|_{\nu=\mu+1} = (2/z) I_{\mu}(z) + (2\mu/z) \partial_{\nu} I_{\nu}(z)|_{\nu=\mu}`,
for every {lean}`z`; at $`z = 0` both sides vanish. -/
theorem deriv_besselI_left_sub_one_sub_add_one (z μ : ℂ) :
    deriv (fun ν => besselI ν z) (μ - 1) - deriv (fun ν => besselI ν z) (μ + 1) =
      2 / z * besselI μ z + 2 * μ / z * deriv (fun ν => besselI ν z) μ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [deriv_besselI_left_zero, sub_self, div_zero, zero_mul, add_zero]
  have hI := differentiable_besselI_left hz
  have h1 : HasDerivAt (fun ν => besselI (ν - 1) z - besselI (ν + 1) z)
      (deriv (fun ν => besselI ν z) (μ - 1) - deriv (fun ν => besselI ν z) (μ + 1)) μ :=
    ((hI (μ - 1)).hasDerivAt.comp_sub_const μ 1).sub ((hI (μ + 1)).hasDerivAt.comp_add_const μ 1)
  have h2 : HasDerivAt (fun ν => 2 * ν / z * besselI ν z)
      (2 / z * besselI μ z + 2 * μ / z * deriv (fun ν => besselI ν z) μ) μ := by
    refine ((((hasDerivAt_id' μ).const_mul 2).div_const z).mul (hI μ).hasDerivAt).congr_deriv ?_
    ring
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ν => ?_))
  -- `I_{ν−1}(z) − I_{ν+1}(z) = (2ν/z) I_ν(z)`
  have h := two_mul_self_mul_besselI ν z
  field_simp
  linear_combination -h

/-- DLMF 10.27.6 with the upper signs: $`I_{\nu}(z) = e^{-\nu \pi i/2} J_{\nu}(i z)` whenever
{lean}`arg z ≤ π / 2`, so that $`i z` has the principal argument {lean}`arg z + π / 2`. -/
theorem besselI_eq_exp_mul_besselJ_I_mul (ν : ℂ) {z : ℂ} (hz : arg z ≤ π / 2) :
    besselI ν z = exp (-(ν * π * I / 2)) * besselJ ν (I * z) := by
  have harg : arg I + arg (z / 2) ∈ Set.Ioc (-π) π := by
    rw [arg_I, arg_div_ofNat]
    constructor <;> linarith [neg_pi_lt_arg z, Real.pi_pos]
  have hJ : besselJ ν (I * z) = (I * (z / 2)) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
    simp only [besselJ_def, mul_div_assoc, mul_pow, I_sq, neg_one_mul, neg_neg]
  rw [hJ, mul_cpow harg, I_cpow, besselI_def]
  simp [← mul_assoc, ← exp_add]

/-- DLMF 10.27.6 with the lower signs: $`I_{\nu}(z) = e^{\nu \pi i/2} J_{\nu}(-i z)` whenever
$`-\pi / 2 < \arg z`, so that $`-i z` has the principal argument $`\arg z - \pi / 2`. -/
theorem besselI_eq_exp_mul_besselJ_neg_I_mul (ν : ℂ) {z : ℂ} (hz : -(π / 2) < arg z) :
    besselI ν z = exp (ν * π * I / 2) * besselJ ν (-I * z) := by
  have harg : arg (-I) + arg (z / 2) ∈ Set.Ioc (-π) π := by
    rw [arg_neg_I, arg_div_ofNat]
    constructor <;> linarith [arg_le_pi z, Real.pi_pos]
  have hJ : besselJ ν (-I * z) =
      (-I * (z / 2)) ^ ν * regularizedHGFun 0 {ν + 1} ((z / 2) ^ 2) := by
    simp only [besselJ_def, mul_div_assoc, mul_pow, neg_sq, I_sq, neg_one_mul, neg_neg]
  rw [hJ, mul_cpow harg, neg_I_cpow, besselI_def]
  simp [← mul_assoc, ← exp_add]

/-- DLMF 10.27.6 at an integer order {lean}`n`: $`I_n(z) = (-i)^n J_n(i z)` for every complex
{lean}`z`. Both sides are entire, so unlike {name}`Complex.besselI_eq_exp_mul_besselJ_I_mul` no
condition on {lean}`arg z` is needed. -/
theorem besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul (n : ℤ) (z : ℂ) :
    besselI n z = (-I) ^ n * besselJ n (I * z) := by
  simp [besselI_def, besselJ_def, mul_div_assoc, mul_pow, ← mul_assoc, ← mul_zpow]

end Complex

/-- At every real order {lean}`ν` and real argument {lean}`x`, {lean}`Real.besselI ν x` is the real
part of {lean}`Complex.besselI ν x`. -/
theorem Real.besselI_eq_re_besselI (ν x : ℝ) : Real.besselI ν x = (Complex.besselI ν x).re := by
  rw [Real.besselI_def, Complex.besselI_def]

/-- The order-$`1/2` modified Bessel function satisfies $`I_{1/2}(x) = \sqrt{2/(\pi x)} \sinh x`
(DLMF 10.39.1). Both sides vanish for $`x \le 0` with the real totalizations. -/
theorem Real.besselI_one_half (x : ℝ) : Real.besselI (1 / 2) x = √(2 / (π * x)) * Real.sinh x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hcos : Real.cos ((1 / 2 : ℝ) * π) = 0 := by
      rw [mul_comm, mul_one_div, Real.cos_pi_div_two]
    have hs : 2 / (π * x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hx.le)
    have hp : (x / 2) ^ (1 / 2 : ℝ) = 0 := by
      rw [Real.rpow_def_of_neg (div_neg_of_neg_of_pos hx (by norm_num)), hcos, mul_zero]
    rw [Real.besselI_eq_rpow_mul, hp, Real.sqrt_eq_zero_of_nonpos hs, zero_mul, zero_mul]
  · norm_num [Real.besselI_zero]
  · rw [Real.besselI_eq_re_besselI]
    push_cast
    rw [Complex.besselI_one_half
        (Complex.slitPlane_arg_ne_pi (Complex.ofReal_mem_slitPlane.mpr hx)),
      Complex.two_div_pi_mul_ofReal_cpow_one_half hx.le, ← Complex.ofReal_sinh,
      ← Complex.ofReal_mul, Complex.ofReal_re]
