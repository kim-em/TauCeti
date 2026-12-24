/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Hankel
public import TauCeti.Analysis.SpecialFunctions.Bessel.LargeArgument.K
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.SpecialFunctions.Bessel.K.Hankel
import TauCeti.Analysis.SpecialFunctions.Bessel.Rotation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.TwoDivPi
import scripts.DocRoles

set_option doc.verso true

/-!
# Hankel's expansions of $`H^{(1)}_{\nu}` and $`H^{(2)}_{\nu}` for large argument

Put $`\omega = z - \nu\pi/2 - \pi/4`. For every complex order $`\nu`, every $`N` and every
$`\delta > 0`, as $`z \to \infty`,

$`H^{(1)}_{\nu}(z) = (2/(\pi z))^{1/2} e^{i\omega} \left(\sum_{k < N} i^k a_k(\nu) z^{-k} + O(|z|^{-N})\right)`
in $`-\pi/2 + \delta \le \arg z < \pi`, and

$`H^{(2)}_{\nu}(z) = (2/(\pi z))^{1/2} e^{-i\omega} \left(\sum_{k < N} (-i)^k a_k(\nu) z^{-k} + O(|z|^{-N})\right)`
in $`-\pi < \arg z \le \pi/2 - \delta`

(DLMF 10.17.5 and 10.17.6), where $`a_k(\nu)` are Hankel's coefficients {name}`TauCeti.hankelCoeff`.
For $`\delta \le \pi/2` both sectors contain the positive real axis, where the two functions are the
outgoing and the incoming cylindrical wave for the time factor $`e^{-it}`.

By the connection formula $`K_{\nu}(-iz) = (\pi i/2) e^{\nu\pi i/2} H^{(1)}_{\nu}(z)` (DLMF
10.27.8), the first is the expansion of $`K_{\nu}(w)` in the sector
$`|\arg w| \le \pi - \min \delta (\pi/2)` at $`w = -iz`, which is why its sector is not symmetric
about the positive axis. The second follows by conjugation.

DLMF states the expansions in larger sectors, $`-\pi + \delta \le \arg z \le 2\pi - \delta` for
$`H^{(1)}_{\nu}`. Two different restrictions account for the rest of that sector. For
$`-\pi + \delta \le \arg z < -\pi/2 + \delta` the point $`z` has a principal argument, but
$`\arg z - \pi/2`, the argument of $`-iz` continued from the positive axis, is within $`\delta` of
the end $`-\pi` of the principal range for $`K_{\nu}`, or beyond it. For $`\arg z \ge \pi` it is
$`z` itself that is at or beyond the cut of the principal branch of $`H^{(1)}_{\nu}`.

Since $`H^{(1)}_{\nu+1}` has the leading term of $`-i H^{(1)}_{\nu}`, the derivative satisfies
$`(H^{(1)}_{\nu})'(z) - i H^{(1)}_{\nu}(z) = O(|e^{i\omega}| |z|^{-3/2})`, one order smaller than
$`H^{(1)}_{\nu}` itself. On the positive axis this is the Sommerfeld radiation condition for the
outgoing cylindrical wave.

## Main results

* {forward}`Complex.isBigO_hankelH1_sub_sum`, {forward}`Complex.isBigO_hankelH2_sub_sum`: the
  expansions.
* {forward}`Complex.isBigO_deriv_hankelH1_sub`, {forward}`Complex.isBigO_deriv_hankelH2_add`: the
  derivatives to leading order.
* {forward}`Complex.isBigO_hankelH1_ofReal_sub_sum`,
  {forward}`Complex.isBigO_hankelH2_ofReal_sub_sum`,
  {forward}`Complex.isBigO_deriv_hankelH1_ofReal_sub`,
  {forward}`Complex.isBigO_deriv_hankelH2_ofReal_add`: the same on the positive axis, with the
  bounds as powers of $`x`.

## References

* F. W. J. Olver, _Asymptotics and Special Functions_, A K Peters, 1997, Chapter 7, (4.03)–(4.04),
  p. 238.
* N. M. Temme, _Special Functions_, Wiley, 1996, (9.48)–(9.51), pp. 238–239.
* _NIST Digital Library of Mathematical Functions_, 10.17.5, 10.17.6 and 10.27.8,
  {url}`https://dlmf.nist.gov/10.17`, {url}`https://dlmf.nist.gov/10.27`.
-/

public section

open Asymptotics Bornology Filter Set TauCeti Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Rotation to $`K_{\nu}` -/

/-- The base $`2/(\pi z)` of the prefactor of the Hankel functions has argument $`-\arg z` off the
negative real axis. -/
private theorem arg_two_div_pi_mul {z : ℂ} (hz : arg z ≠ π) : arg (2 / (π * z)) = -arg z := by
  have h : (2 : ℂ) / (π * z) = ((2 / π : ℝ) : ℂ) / z := by
    push_cast
    rw [div_div]
  rw [h, arg_ofReal_div _ (by positivity) hz]

/-- With $`v = u^{-1}`, the prefactor $`(\pi/(2uz))^{1/2}` of the expansion of $`K_{\nu}` at $`uz`
is $`(\pi/2) v^{1/2}` times the prefactor $`(2/(\pi z))^{1/2}` of the Hankel functions at {lean}`z`,
provided $`\arg v + \arg(2/(\pi z))` lies in $`(-\pi, \pi]`. -/
private theorem pi_div_two_mul_mul_cpow_half {u v z : ℂ} (huv : v * u = 1)
    (harg : arg v + arg (2 / (π * z)) ∈ Ioc (-π) π) :
    ((π : ℂ) / (2 * (u * z))) ^ (1 / 2 : ℂ) =
      π / 2 * (v ^ (1 / 2 : ℂ) * (2 / (π * z)) ^ (1 / 2 : ℂ)) := by
  have h : (2 : ℂ) / (π * (u * z)) = v * (2 / (π * z)) := by
    rw [eq_inv_of_mul_eq_one_left huv]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [pi_div_two_mul_cpow_one_half, h, mul_cpow harg]

/-- The constant of $`H^{(1)}_{\nu}(z) = (2/(\pi i)) e^{-\nu\pi i/2} K_{\nu}(-iz)` times that of the
prefactor of $`K_{\nu}` is the constant part $`e^{-i(\nu\pi/2 + \pi/4)}` of $`e^{i\omega}`. -/
private theorem two_div_pi_mul_I_mul_cpow_half (ν : ℂ) :
    2 / (π * I) * cexp (-(ν * π * I / 2)) * (π / 2 * I ^ (1 / 2 : ℂ)) =
      cexp (-(ν * π * I / 2)) * cexp (-(π * I / 4)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h4 : I ^ (1 / 2 : ℂ) = I * cexp (-(π * I / 4)) := by
    have h := exp_add (π / 2 * I) (-(π * I / 4))
    rw [exp_pi_div_two_mul_I] at h
    rw [I_cpow, ← h]
    congr 1
    ring
  rw [h4]
  field_simp

/-! ### The expansions -/

/-- *Hankel's expansion of $`H^{(1)}_{\nu}`* (DLMF 10.17.5): for every complex order {lean}`ν`,
every $`\delta > 0` and every {lean}`N`, as $`z \to \infty` in $`-\pi/2 + \delta \le \arg z < \pi`,
with $`\omega = z - \nu\pi/2 - \pi/4`,
$`H^{(1)}_{\nu}(z) - (2/(\pi z))^{1/2} e^{i\omega} \sum_{k < N} i^k a_k(\nu) z^{-k} = O(|e^{i\omega}| |z|^{-N - 1/2})`.
-/
theorem isBigO_hankelH1_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ hankelH1 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}]
      fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hε : 0 < min δ (π / 2) := lt_min hδ (by positivity)
  have hK := (isBigO_besselK_sub_sum ν hε N).comp_tendsto (tendsto_const_mul_cobounded_sector
    (neg_ne_zero.2 I_ne_zero) (S := {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}) fun z hz hz0 ↦ by
      rw [arg_neg_I_mul hz0 (by linarith [hz.1])]
      exact abs_le.2 ⟨by linarith [hz.1, min_le_left δ (π / 2)],
        by linarith [arg_le_pi z, min_le_right δ (π / 2)]⟩)
  have hexp (z : ℂ) : cexp (I * (z - ν * π / 2 - π / 4)) =
      cexp (-(ν * π * I / 2)) * cexp (-(π * I / 4)) * cexp (-(-I * z)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have hc : ‖cexp (-(ν * π * I / 2)) * cexp (-(π * I / 4))‖ ≠ 0 :=
    norm_ne_zero_iff.2 (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
  refine ((hK.const_mul_left (2 / (π * I) * cexp (-(ν * π * I / 2)))).const_mul_right hc).congr' ?_
    (Eventually.of_forall fun z ↦ ?_)
  · filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
      mem_inf_of_right (mem_principal_self _)] with z hz0 ⟨hz, hzπ⟩
    have hroot := pi_div_two_mul_mul_cpow_half (u := -I) (v := I) (z := z) (by simp) (by
      rw [arg_I, arg_two_div_pi_mul hzπ]
      exact ⟨by linarith [(arg_le_pi z).lt_of_ne hzπ], by linarith⟩)
    have hsum : ∑ k ∈ Finset.range N, hankelCoeff ν k / (-I * z) ^ k =
        ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / z ^ k :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hI : I ^ k * (-I) ^ k = 1 := by simp [← mul_pow]
        have hI0 : (-I) ^ k ≠ 0 := right_ne_zero_of_mul_eq_one hI
        rw [mul_pow]
        field_simp
        linear_combination -hankelCoeff ν k * hI
    simp only [Function.comp_apply]
    rw [hankelH1_eq_besselK ν hz0 (by linarith), hroot, hsum, hexp,
      ← two_div_pi_mul_I_mul_cpow_half]
    ring
  · simp only [Function.comp_apply, hexp, norm_mul, norm_neg, norm_I, one_mul, mul_assoc]

/-- *Hankel's expansion of $`H^{(2)}_{\nu}`* (DLMF 10.17.6): for every complex order {lean}`ν`,
every $`\delta > 0` and every {lean}`N`, as $`z \to \infty` in $`-\pi < \arg z \le \pi/2 - \delta`,
with $`\omega = z - \nu\pi/2 - \pi/4`,
$`H^{(2)}_{\nu}(z) - (2/(\pi z))^{1/2} e^{-i\omega} \sum_{k < N} (-i)^k a_k(\nu) z^{-k} = O(|e^{-i\omega}| |z|^{-N - 1/2})`.
-/
theorem isBigO_hankelH2_sub_sum (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    (fun z ↦ hankelH2 ν z - (2 / (π * z)) ^ (1 / 2 : ℂ) * cexp (-I * (z - ν * π / 2 - π / 4)) *
        ∑ k ∈ Finset.range N, (-I) ^ k * hankelCoeff ν k / z ^ k)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π / 2 - δ}]
      fun z ↦ ‖cexp (-I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(N : ℝ) - 1 / 2) := by
  have hπ {z : ℂ} (hz : arg z ≤ π / 2 - δ) : arg z ≠ π := by linarith [Real.pi_pos]
  have hconj : Tendsto conj (cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π / 2 - δ})
      (cobounded ℂ ⊓ 𝓟 {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
    · rw [← tendsto_norm_atTop_iff_cobounded]
      simpa only [norm_conj] using tendsto_norm_cobounded_atTop.mono_left inf_le_left
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : arg z ≤ π / 2 - δ)
      have h : arg (conj z) = -arg z := by rw [arg_conj, ite_eq_right (hπ hz)]
      exact ⟨by rw [h]; linarith, by rw [h]; linarith [neg_pi_lt_arg z]⟩
  have hexp (z : ℂ) : cexp (I * (conj z - conj ν * π / 2 - π / 4)) =
      conj (cexp (-I * (z - ν * π / 2 - π / 4))) := by
    rw [← exp_conj]
    simp [map_ofNat]
  -- the expansion of `H⁽¹⁾` at the conjugate order and argument is the conjugate of the claim
  refine isBigO_norm_left.1 ((((isBigO_hankelH1_sub_sum (conj ν) hδ N).comp_tendsto
    hconj).norm_left).congr' ?_ (Eventually.of_forall fun z ↦ ?_))
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z (hz : arg z ≤ π / 2 - δ)
    have hz' : arg (conj z) ≠ π := by
      rw [arg_conj, ite_eq_right (hπ hz)]
      linarith [neg_pi_lt_arg z]
    have hroot : (2 / (π * conj z)) ^ (1 / 2 : ℂ) = conj ((2 / (π * z)) ^ (1 / 2 : ℂ)) := by
      have h := cpow_conj (2 / (π * conj z)) (1 / 2) (by
        rw [arg_two_div_pi_mul hz']
        linarith [neg_pi_lt_arg (conj z)])
      simpa [map_ofNat] using h
    rw [Function.comp_apply, hankelH1_conj ν (hπ hz), hexp, hroot, ← norm_conj (hankelH2 ν z - _)]
    simp only [map_sub, map_mul, map_sum, map_div₀, map_pow, map_neg, conj_I, neg_neg,
      hankelCoeff_conj]
  · simp only [Function.comp_apply, hexp, norm_conj]

/-! ### The derivatives to leading order -/

/-- Combining the two leading terms in $`(H_{\nu})' = (\nu/z) H_{\nu} - H_{\nu+1}`, when the leading
term of $`g = H_{\nu+1}` is {lean}`b` times the leading term $`P e` of $`f = H_{\nu}`. -/
private theorem isBigO_div_mul_sub_add {l : Filter ℂ} {f g P e : ℂ → ℂ} (ν b : ℂ)
    (hf₀ : f =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(1 / 2) : ℝ))
    (hf : (fun z ↦ f z - P z * e z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ))
    (hg : (fun z ↦ g z - P z * (b * e z)) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ)) :
    (fun z ↦ ν / z * f z - g z + b * f z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hν : (fun z : ℂ ↦ ν / z) =O[l] fun z ↦ ‖z‖⁻¹ :=
    IsBigO.of_bound ‖ν‖ (Eventually.of_forall fun z ↦ by simp [div_eq_mul_inv])
  have h₀ : (fun z ↦ ν / z * f z) =O[l] fun z ↦ ‖e z‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
    refine (hν.mul hf₀).congr_right fun z ↦ ?_
    rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num,
      Real.rpow_add' (norm_nonneg z) (by norm_num), Real.rpow_neg_one]
    ring
  exact ((h₀.sub hg).add (hf.const_mul_left b)).congr_left fun z ↦ by ring

/-- *The derivative of $`H^{(1)}_{\nu}` to leading order*: for every $`\delta > 0`, as
$`z \to \infty` in $`-\pi/2 + \delta \le \arg z < \pi`, with $`\omega = z - \nu\pi/2 - \pi/4`,
$`(H^{(1)}_{\nu})'(z) - i H^{(1)}_{\nu}(z) = O(|e^{i\omega}| |z|^{-3/2})`. -/
theorem isBigO_deriv_hankelH1_sub (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z ↦ deriv (hankelH1 ν) z - I * hankelH1 ν z)
      =O[cobounded ℂ ⊓ 𝓟 {z | -(π / 2) + δ ≤ arg z ∧ arg z ≠ π}]
      fun z ↦ ‖cexp (I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hexp (z : ℂ) : cexp (I * (z - (ν + 1) * π / 2 - π / 4)) =
      -I * cexp (I * (z - ν * π / 2 - π / 4)) := by
    rw [← exp_neg_pi_div_two_mul_I, ← exp_add]
    congr 1
    ring
  refine (isBigO_div_mul_sub_add (f := hankelH1 ν) (g := hankelH1 (ν + 1))
    (P := fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) (e := fun z ↦ cexp (I * (z - ν * π / 2 - π / 4)))
    ν (-I)
    ((isBigO_hankelH1_sub_sum ν hδ 0).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH1_sub_sum ν hδ 1).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH1_sub_sum (ν + 1) hδ 1).congr (fun z ↦ by simp [hexp])
      (fun z ↦ by norm_num [hexp]))).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 ⟨_, hzπ⟩
  rw [deriv_hankelH1 ν (mem_slitPlane_iff_arg.2 ⟨hzπ, hz0⟩)]
  ring

/-- *The derivative of $`H^{(2)}_{\nu}` to leading order*: for every $`\delta > 0`, as
$`z \to \infty` in $`-\pi < \arg z \le \pi/2 - \delta`, with $`\omega = z - \nu\pi/2 - \pi/4`,
$`(H^{(2)}_{\nu})'(z) + i H^{(2)}_{\nu}(z) = O(|e^{-i\omega}| |z|^{-3/2})`. -/
theorem isBigO_deriv_hankelH2_add (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun z ↦ deriv (hankelH2 ν) z + I * hankelH2 ν z)
      =O[cobounded ℂ ⊓ 𝓟 {z | arg z ≤ π / 2 - δ}]
      fun z ↦ ‖cexp (-I * (z - ν * π / 2 - π / 4))‖ * ‖z‖ ^ (-(3 / 2) : ℝ) := by
  have hexp (z : ℂ) : cexp (-I * (z - (ν + 1) * π / 2 - π / 4)) =
      I * cexp (-I * (z - ν * π / 2 - π / 4)) := by
    nth_rw 2 [← exp_pi_div_two_mul_I]
    rw [← exp_add]
    congr 1
    ring
  refine (isBigO_div_mul_sub_add (f := hankelH2 ν) (g := hankelH2 (ν + 1))
    (P := fun z ↦ (2 / (π * z)) ^ (1 / 2 : ℂ)) (e := fun z ↦ cexp (-I * (z - ν * π / 2 - π / 4)))
    ν I
    ((isBigO_hankelH2_sub_sum ν hδ 0).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH2_sub_sum ν hδ 1).congr (fun z ↦ by simp) (fun z ↦ by norm_num))
    ((isBigO_hankelH2_sub_sum (ν + 1) hδ 1).congr (fun z ↦ by rw [hexp]; simp)
      (fun z ↦ by rw [hexp, norm_mul, norm_I, one_mul]; norm_num))).congr' ?_ .rfl
  filter_upwards [mem_inf_of_left (eventually_ne_cobounded (0 : ℂ)),
    mem_inf_of_right (mem_principal_self _)] with z hz0 (hz : arg z ≤ π / 2 - δ)
  rw [deriv_hankelH2 ν (mem_slitPlane_iff_arg.2 ⟨by linarith [Real.pi_pos], hz0⟩)]

/-! ### The positive real axis -/

/-- Hankel's expansion of $`H^{(1)}_{\nu}` on the positive axis (DLMF 10.17.5): as $`x \to +\infty`,
$`H^{(1)}_{\nu}(x) - (2/(\pi x))^{1/2} e^{i\omega} \sum_{k < N} i^k a_k(\nu) x^{-k} = O(x^{-N - 1/2})`
with $`\omega = x - \nu\pi/2 - \pi/4`. -/
theorem isBigO_hankelH1_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ hankelH1 ν x -
        (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (I * (x - ν * π / 2 - π / 4)) *
          ∑ k ∈ Finset.range N, I ^ k * hankelCoeff ν k / x ^ k)
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_hankelH1_sub_sum ν (by positivity : 0 < π / 2) N).congr_right
      fun z ↦ by rw [sub_sub])
    I_re ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx, Real.pi_pos.ne])

/-- Hankel's expansion of $`H^{(2)}_{\nu}` on the positive axis (DLMF 10.17.6): as $`x \to +\infty`,
$`H^{(2)}_{\nu}(x) - (2/(\pi x))^{1/2} e^{-i\omega} \sum_{k < N} (-i)^k a_k(\nu) x^{-k} = O(x^{-N - 1/2})`
with $`\omega = x - \nu\pi/2 - \pi/4`. -/
theorem isBigO_hankelH2_ofReal_sub_sum (ν : ℂ) (N : ℕ) :
    (fun x : ℝ ↦ hankelH2 ν x -
        (2 / (π * x)) ^ (1 / 2 : ℂ) * cexp (-I * (x - ν * π / 2 - π / 4)) *
          ∑ k ∈ Finset.range N, (-I) ^ k * hankelCoeff ν k / x ^ k)
      =O[atTop] fun x ↦ x ^ (-(N : ℝ) - 1 / 2) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_hankelH2_sub_sum ν (by positivity : 0 < π / 2) N).congr_right
      fun z ↦ by rw [sub_sub])
    (by simp) ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx])

/-- *$`H^{(1)}_{\nu}` is outgoing*: $`(H^{(1)}_{\nu})'(x) - i H^{(1)}_{\nu}(x) = O(x^{-3/2})` as
$`x \to +\infty`, while $`H^{(1)}_{\nu}` itself is of the order $`x^{-1/2}`. -/
theorem isBigO_deriv_hankelH1_ofReal_sub (ν : ℂ) :
    (fun x : ℝ ↦ deriv (hankelH1 ν) x - I * hankelH1 ν x)
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_deriv_hankelH1_sub ν (by positivity : 0 < π / 2)).congr_right
      fun z ↦ by rw [sub_sub])
    I_re ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx, Real.pi_pos.ne])

/-- *$`H^{(2)}_{\nu}` is incoming*: $`(H^{(2)}_{\nu})'(x) + i H^{(2)}_{\nu}(x) = O(x^{-3/2})` as
$`x \to +\infty`, while $`H^{(2)}_{\nu}` itself is of the order $`x^{-1/2}`. -/
theorem isBigO_deriv_hankelH2_ofReal_add (ν : ℂ) :
    (fun x : ℝ ↦ deriv (hankelH2 ν) x + I * hankelH2 ν x)
      =O[atTop] fun x ↦ x ^ (-(3 / 2) : ℝ) :=
  IsBigO.comp_ofReal_of_norm_cexp_mul_rpow (a := ν * π / 2 + π / 4)
    ((isBigO_deriv_hankelH2_add ν (by positivity : 0 < π / 2)).congr_right
      fun z ↦ by rw [sub_sub])
    (by simp) ((eventually_ge_atTop 0).mono fun x hx ↦ by
      simp [arg_ofReal_of_nonneg hx])

end Complex
