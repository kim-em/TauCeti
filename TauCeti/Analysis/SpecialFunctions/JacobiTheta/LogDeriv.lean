/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Calculus.LogDerivUniformlyOn
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm
import TauCeti.Topology.Algebra.InfiniteSum.UniformOn
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic derivatives of Jacobi's theta functions

With the nome $`q = e^{i\pi\tau}`, the product formulas of the four theta functions
({name}`TauCeti.hasProd_jacobiThetaThree`, {name}`TauCeti.jacobiThetaOne_eq_qTheta_mul_tprod`, …)
write each of them as an elementary factor ($`\sin z`, $`\cos z` or $`1`) times a constant times a
_cosine product_ $`\prod_{k \ge 0} (1 - 2 b Q^k \cos 2z + b^2 Q^{2k})` with $`Q = q^2` and
$`b = q^2, -q^2, -q, q` for $`\theta_1, \theta_2, \theta_3, \theta_4`. Differentiating the cosine
product logarithmically term by term
({forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_tprod_cos`) and expanding each term in a
geometric series in $`b Q^k e^{\pm2iz}` ({name}`Complex.hasSum_four_mul_pow_mul_sin`) gives the two
series of each logarithmic derivative (DLMF 20.5.10–20.5.13):

  $`\theta_1'/\theta_1(z) - \cot z = 4 \sin 2z \sum_{n \ge 1} q^{2n} / (1 - 2 q^{2n} \cos 2z + q^{4n})`
  $`= 4 \sum_{n \ge 1} q^{2n} / (1 - q^{2n}) \sin 2nz`,
  $`\theta_2'/\theta_2(z) + \tan z = -4 \sin 2z \sum_{n \ge 1} q^{2n} / (1 + 2 q^{2n} \cos 2z + q^{4n})`
  $`= 4 \sum_{n \ge 1} (-1)^n q^{2n} / (1 - q^{2n}) \sin 2nz`,
  $`\theta_3'/\theta_3(z) = -4 \sin 2z \sum_{n \ge 1} q^{2n-1} / (1 + 2 q^{2n-1} \cos 2z + q^{4n-2})`
  $`= 4 \sum_{n \ge 1} (-1)^n q^n / (1 - q^{2n}) \sin 2nz`,
  $`\theta_4'/\theta_4(z) = 4 \sin 2z \sum_{n \ge 1} q^{2n-1} / (1 - 2 q^{2n-1} \cos 2z + q^{4n-2})`
  $`= 4 \sum_{n \ge 1} q^n / (1 - q^{2n}) \sin 2nz`.

The first series of each line holds wherever no factor of the cosine product vanishes: for
$`\theta_3` and $`\theta_4` wherever the theta function does not vanish, for $`\theta_1` and
$`\theta_2` also at their real zeros $`m\pi` and $`(m + \tfrac{1}{2})\pi`, where both sides vanish
by the convention $`x / 0 = 0`. The Fourier series in $`\sin 2nz` hold in the strips
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau` ($`\theta_1`, $`\theta_2`) and
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2` ($`\theta_3`, $`\theta_4`), whose only
zeros of the theta functions are the real zeros of $`\theta_1` and $`\theta_2`. In these strips both
series converge absolutely and locally uniformly.

## Main results

* {forward}`TauCeti.hasSum_logDeriv_jacobiThetaOne_sub_cot`,
  {forward}`TauCeti.hasSum_logDeriv_jacobiThetaTwo_add_tan`,
  {forward}`TauCeti.hasSum_logDeriv_jacobiThetaThree`,
  {forward}`TauCeti.hasSum_logDeriv_jacobiThetaFour`: the first series of each logarithmic
  derivative.
* {forward}`TauCeti.hasSum_logDeriv_jacobiThetaOne_sub_cot_fourier`,
  {forward}`TauCeti.hasSum_logDeriv_jacobiThetaTwo_add_tan_fourier`,
  {forward}`TauCeti.hasSum_logDeriv_jacobiThetaThree_fourier`,
  {forward}`TauCeti.hasSum_logDeriv_jacobiThetaFour_fourier`: the Fourier series in $`\sin 2nz`.
* {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaOne_sub_cot`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaOne_sub_cot_fourier`, and the same
  for $`\theta_2`, $`\theta_3` and $`\theta_4`
  ({forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaTwo_add_tan`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaTwo_add_tan_fourier`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaThree`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaThree_fourier`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaFour`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_jacobiThetaFour_fourier`):
  locally uniform convergence of both series in the strips.
* {forward}`TauCeti.summable_norm_logDeriv_jacobiThetaOne_series`, …,
  {forward}`TauCeti.summable_norm_logDeriv_jacobiThetaFour_series`: absolute convergence of both
  series in the strips.
* {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_tprod_cos`,
  {forward}`TauCeti.hasSum_logDeriv_tprod_cos_fourier`,
  {forward}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_tprod_cos_fourier`,
  {forward}`TauCeti.summable_norm_four_mul_mul_sin_div`,
  {forward}`TauCeti.summable_norm_four_mul_div_mul_sin`: the same statements for the logarithmic
  derivative of the cosine product $`\prod_{k \ge 0} (1 - 2 b Q^k \cos 2z + b^2 Q^{2k})`, for
  $`\|Q\| < 1`; the Fourier series in the strip $`\|b\| e^{2|\operatorname{Im} z|} < 1`.
* {forward}`TauCeti.differentiable_tprod_cos`, {forward}`TauCeti.tprod_cos_ne_zero`: for
  $`\|Q\| < 1` the cosine product is entire, and it does not vanish where none of its factors does.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., Cambridge University
  Press, 1927, Ch. XXI, Misc. Ex. 11–12 and 15, p. 489.
* D. F. Lawden, _Elliptic Functions and Applications_, Applied Mathematical Sciences 80,
  Springer, 1989, Ch. 1, Ex. 17, p. 23.
* NIST _Digital Library of Mathematical Functions_, §20.5(ii), 20.5.10–20.5.13.

The proofs are adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`),
files DLMF/Theta/Products/LogDerivativesAndDoubleProducts.lean (the source's logarithmic derivative
lemma for $`\theta_1`, …, the source's logarithmic derivative lemma for $`\theta_4`, the source's
lemma on uniform convergence of the logarithmic derivative series) and
DLMF/Theta/Products/InfiniteProducts.lean (the source's logarithmic derivative lemma for the cosine
product), with the products of {module}`TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product` in
place of the source's product forms.
-/

public section

open Complex Set Filter
open scoped Real

namespace TauCeti

/-! ### The cosine product -/

section CosProduct

variable {b Q : ℂ}

/-- For $`\|Q\| \le 1`, $`\|b Q^k\| \le \|b\|`. -/
private theorem norm_mul_pow_le_norm (hQ : ‖Q‖ ≤ 1) (k : ℕ) : ‖b * Q ^ k‖ ≤ ‖b‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ)

/-- The cosine product does not vanish where none of its factors does. -/
theorem tprod_cos_ne_zero (hQ : ‖Q‖ < 1) {z : ℂ}
    (hz : ∀ k : ℕ, 1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 ≠ 0) :
    ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2) ≠ 0 := by
  simp_rw [sub_add_eq_add_sub, add_sub_assoc] at hz ⊢
  exact tprod_one_add_ne_zero_of_summable hz <|
    ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_left _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (norm_sq_sub_two_mul_cos_le hQ.le z)

/-- The derivative of a factor of the cosine product. -/
private theorem hasDerivAt_one_sub_two_mul_cos_add_sq (c z : ℂ) :
    HasDerivAt (fun w ↦ 1 - 2 * c * cos (2 * w) + c ^ 2) (4 * c * sin (2 * z)) z := by
  have h := ((((hasDerivAt_id' z).const_mul (2 : ℂ)).ccos.const_mul (2 * c)).const_sub 1).add_const
    (c ^ 2)
  convert h using 1
  ring

/-- *The logarithmic derivative of the cosine product*: for $`\|Q\| < 1`, the series
$`\sum_{k \ge 0} 4 b Q^k \sin 2z / (1 - 2 b Q^k \cos 2z + b^2 Q^{2k})` converges locally uniformly
to the logarithmic derivative of $`\prod_{k \ge 0} (1 - 2 b Q^k \cos 2z + b^2 Q^{2k})` on every set
where no factor vanishes. -/
theorem hasSumLocallyUniformlyOn_logDeriv_tprod_cos (hQ : ‖Q‖ < 1) {V : Set ℂ}
    (hV : ∀ k : ℕ, ∀ z ∈ V, 1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 ≠ 0) :
    HasSumLocallyUniformlyOn (fun (k : ℕ) (z : ℂ) ↦
        4 * (b * Q ^ k) * sin (2 * z) / (1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2))
      (logDeriv fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)) V := by
  have h := (hasProdLocallyUniformlyOn_cos hQ).hasSumLocallyUniformlyOn_logDeriv isOpen_univ
    (fun k ↦ by fun_prop) (subset_univ V) hV fun z hz ↦ tprod_cos_ne_zero hQ fun k ↦ hV k z hz
  convert h using 1
  funext k z
  rw [logDeriv_apply, (hasDerivAt_one_sub_two_mul_cos_add_sq _ z).deriv]

/-- Pointwise form of {name}`TauCeti.hasSumLocallyUniformlyOn_logDeriv_tprod_cos`. -/
private theorem hasSum_logDeriv_tprod_cos (hQ : ‖Q‖ < 1) {z : ℂ}
    (hz : ∀ k : ℕ, 1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 ≠ 0) :
    HasSum (fun k : ℕ ↦
        4 * (b * Q ^ k) * sin (2 * z) / (1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2))
      (logDeriv (fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)) z) :=
  (hasSumLocallyUniformlyOn_logDeriv_tprod_cos hQ (V := {z}) fun k w hw ↦ by
    rw [mem_singleton_iff.1 hw]; exact hz k).hasSum (mem_singleton z)

/-- In the strip $`\|b\| e^{2|\operatorname{Im} z|} < 1` no factor of the cosine product vanishes.
-/
private theorem one_sub_two_mul_cos_add_sq_ne_zero (hQ : ‖Q‖ ≤ 1) {z : ℂ}
    (hz : ‖b‖ * Real.exp (2 * |z.im|) < 1) (k : ℕ) :
    1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 ≠ 0 := by
  have hk : ‖b * Q ^ k‖ * Real.exp (2 * |z.im|) ≤ ‖b‖ * Real.exp (2 * |z.im|) := by
    gcongr
    exact norm_mul_pow_le_norm hQ k
  have h := sq_one_sub_le_norm_one_sub_two_mul_cos_add_sq (hk.trans hz.le)
  refine norm_pos_iff.1 (lt_of_lt_of_le ?_ h)
  have : 0 < 1 - ‖b * Q ^ k‖ * Real.exp (2 * |z.im|) := by linarith
  positivity

/-- $`\|\sin (2 (m + 1) w)\| \le (e^{2|\operatorname{Im} w|})^{m+1}`, the case $`n = m + 1`,
$`z = 2w` of {name}`Complex.norm_sin_natCast_mul_le`. -/
private theorem norm_sin_two_mul_succ_mul_le (m : ℕ) (w : ℂ) :
    ‖sin (2 * (m + 1) * w)‖ ≤ Real.exp (2 * |w.im|) ^ (m + 1) := by
  have h := norm_sin_natCast_mul_le (m + 1) (2 * w)
  have him : |(2 * w).im| = 2 * |w.im| := by simp [abs_mul]
  rwa [him, Nat.cast_succ, ← mul_assoc, mul_comm _ (2 : ℂ)] at h

/-- Bound for the terms of the Fourier series of the logarithmic derivative. -/
private theorem norm_four_mul_div_mul_sin_le (hQ : ‖Q‖ < 1) (w : ℂ) (m : ℕ) :
    ‖4 * (b ^ (m + 1) / (1 - Q ^ (m + 1))) * sin (2 * (m + 1) * w)‖ ≤
      4 * (‖b‖ * Real.exp (2 * |w.im|)) ^ (m + 1) / (1 - ‖Q‖) := by
  have hQm : ‖Q‖ ^ (m + 1) ≤ ‖Q‖ := pow_le_of_le_one (norm_nonneg _) hQ.le (by omega)
  have hd : 1 - ‖Q‖ ≤ ‖1 - Q ^ (m + 1)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Q ^ (m + 1))
    rw [norm_one, norm_pow] at this
    linarith
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, mul_pow]
  calc 4 * (‖b‖ ^ (m + 1) / ‖1 - Q ^ (m + 1)‖) * ‖sin (2 * (m + 1) * w)‖
      ≤ 4 * (‖b‖ ^ (m + 1) / (1 - ‖Q‖)) * Real.exp (2 * |w.im|) ^ (m + 1) := by
        gcongr
        exact norm_sin_two_mul_succ_mul_le m w
    _ = 4 * (‖b‖ ^ (m + 1) * Real.exp (2 * |w.im|) ^ (m + 1)) / (1 - ‖Q‖) := by ring

/-- *The Fourier series of the logarithmic derivative of the cosine product*: for $`\|Q\| < 1` and
$`\|b\| e^{2|\operatorname{Im} z|} < 1`, the logarithmic derivative of
$`\prod_{k \ge 0} (1 - 2 b Q^k \cos 2z + b^2 Q^{2k})` is
$`4 \sum_{m \ge 1} b^m / (1 - Q^m) \sin 2mz`. -/
theorem hasSum_logDeriv_tprod_cos_fourier (hQ : ‖Q‖ < 1) {z : ℂ}
    (hz : ‖b‖ * Real.exp (2 * |z.im|) < 1) :
    HasSum (fun m : ℕ ↦ 4 * (b ^ (m + 1) / (1 - Q ^ (m + 1))) * sin (2 * (m + 1) * z))
      (logDeriv (fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2)) z) := by
  set ρ := ‖b‖ * Real.exp (2 * |z.im|)
  have hck : ∀ k : ℕ, ‖b * Q ^ k‖ * Real.exp (2 * |z.im|) < 1 := fun k ↦
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (norm_mul_pow_le_norm hQ.le k) (Real.exp_pos _).le) hz
  set G : ℕ × ℕ → ℂ := fun p ↦ 4 * (b * Q ^ p.1) ^ (p.2 + 1) * sin (2 * (p.2 + 1) * z)
  have hG : Summable G := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hQ).mul_of_nonneg
      ((summable_geometric_of_lt_one (by positivity) hz).mul_left (4 * ρ))
      (fun _ ↦ by positivity) fun _ ↦ by positivity) fun ⟨k, m⟩ ↦ ?_
    have hq : ‖Q‖ ^ (k * (m + 1)) ≤ ‖Q‖ ^ k :=
      pow_le_pow_of_le_one (norm_nonneg _) hQ.le (Nat.le_mul_of_pos_right _ (by omega))
    simp only [G, norm_mul, norm_pow, Complex.norm_ofNat, mul_pow, ← pow_mul]
    calc 4 * (‖b‖ ^ (m + 1) * ‖Q‖ ^ (k * (m + 1))) * ‖sin (2 * (m + 1) * z)‖
        ≤ 4 * (‖b‖ ^ (m + 1) * ‖Q‖ ^ k) * Real.exp (2 * |z.im|) ^ (m + 1) := by
          gcongr
          exact norm_sin_two_mul_succ_mul_le m z
      _ = ‖Q‖ ^ k * (4 * ρ * ρ ^ m) := by ring
  have h₁ : HasSum (fun k : ℕ ↦
      4 * (b * Q ^ k) * sin (2 * z) / (1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2))
      (∑' p, G p) :=
    hG.hasSum.prod_fiberwise fun k ↦ hasSum_four_mul_pow_mul_sin (hck k)
  rw [(hasSum_logDeriv_tprod_cos hQ (one_sub_two_mul_cos_add_sq_ne_zero hQ.le hz)).unique h₁]
  refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hG.hasSum).prod_fiberwise fun m ↦ ?_
  have hQm : ‖Q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)
  convert (hasSum_geometric_of_norm_lt_one hQm).mul_left
    (4 * b ^ (m + 1) * sin (2 * (m + 1) * z)) using 1
  · funext k
    simp only [G, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k]
    ring
  · ring

/-- *Locally uniform convergence of the Fourier series* of the logarithmic derivative of the
cosine product on the strip $`\|b\| e^{2|\operatorname{Im} z|} < 1`, for $`\|Q\| < 1`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_tprod_cos_fourier (hQ : ‖Q‖ < 1) :
    HasSumLocallyUniformlyOn (fun (m : ℕ) (z : ℂ) ↦
        4 * (b ^ (m + 1) / (1 - Q ^ (m + 1))) * sin (2 * (m + 1) * z))
      (logDeriv fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2))
      {z | ‖b‖ * Real.exp (2 * |z.im|) < 1} := by
  refine hasSumLocallyUniformlyOn_of_forall_compact
    (isOpen_lt (by fun_prop) continuous_const) fun K hKU hK ↦ ?_
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ w ∈ K, ‖b‖ * Real.exp (2 * |w.im|) ≤ ρ := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, one_pos, by simp⟩
    obtain ⟨w₀, hw₀, hmax⟩ := hK.exists_isMaxOn hne
      (f := fun w : ℂ ↦ ‖b‖ * Real.exp (2 * |w.im|)) (by fun_prop)
    exact ⟨_, by positivity, hKU hw₀, fun w hw ↦ hmax hw⟩
  refine (hasSumUniformlyOn_iff_tendstoUniformlyOn.2 (tendstoUniformlyOn_tsum
    (((summable_geometric_of_lt_one hρ0 hρ1).mul_left (4 * ρ)).div_const (1 - ‖Q‖))
    fun m w hw ↦ (norm_four_mul_div_mul_sin_le hQ w m).trans ?_)).congr_right
      fun w hw ↦ (hasSum_logDeriv_tprod_cos_fourier hQ (hKU hw)).tsum_eq
  have : 0 < 1 - ‖Q‖ := by linarith
  calc 4 * (‖b‖ * Real.exp (2 * |w.im|)) ^ (m + 1) / (1 - ‖Q‖) ≤ 4 * ρ ^ (m + 1) / (1 - ‖Q‖) := by
        gcongr
        exact hρ w hw
    _ = 4 * ρ * ρ ^ m / (1 - ‖Q‖) := by ring

/-- For $`\|Q\| < 1` and every {lean}`z`, the series
$`\sum_{k \ge 0} 4 b Q^k \sin 2z / (1 - 2 b Q^k \cos 2z + b^2 Q^{2k})` converges absolutely; a term
whose denominator vanishes is $`0` by the convention $`x / 0 = 0`. -/
theorem summable_norm_four_mul_mul_sin_div (hQ : ‖Q‖ < 1) (z : ℂ) :
    Summable fun k : ℕ ↦
      ‖4 * (b * Q ^ k) * sin (2 * z) / (1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2)‖ := by
  set C := ‖b‖ ^ 2 + 2 * ‖b‖ * ‖cos (2 * z)‖
  have hev : ∀ᶠ k in atTop, C * ‖Q‖ ^ k ≤ 1 / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hQ).const_mul C
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  refine Summable.of_norm_bounded_eventually_nat ((summable_geometric_of_lt_one (norm_nonneg _)
    hQ).mul_left (8 * ‖b‖ * ‖sin (2 * z)‖)) (hev.mono fun k hk ↦ ?_)
  have hf : 1 / 2 ≤ ‖1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((b * Q ^ k) ^ 2 - 2 * (b * Q ^ k) * cos (2 * z)))
    have e : (1 : ℂ) - -((b * Q ^ k) ^ 2 - 2 * (b * Q ^ k) * cos (2 * z)) =
        1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 := by ring
    rw [norm_one, norm_neg, e] at h1
    linarith [norm_sq_sub_two_mul_cos_le (b := b) hQ.le z k]
  simp only [norm_norm, norm_div, norm_mul, norm_pow]
  rw [Complex.norm_ofNat, div_le_iff₀ (by linarith)]
  have hs : 0 ≤ ‖b‖ * ‖Q‖ ^ k * ‖sin (2 * z)‖ := by positivity
  nlinarith

/-- In the strip $`\|b\| e^{2|\operatorname{Im} z|} < 1`, for $`\|Q\| < 1`, the series
$`\sum_{m \ge 1} 4 b^m / (1 - Q^m) \sin 2mz` converges absolutely. -/
theorem summable_norm_four_mul_div_mul_sin (hQ : ‖Q‖ < 1) {z : ℂ}
    (hz : ‖b‖ * Real.exp (2 * |z.im|) < 1) :
    Summable fun m : ℕ ↦ ‖4 * (b ^ (m + 1) / (1 - Q ^ (m + 1))) * sin (2 * (m + 1) * z)‖ :=
  ((((summable_geometric_of_lt_one (by positivity) hz).mul_left
    (4 * (‖b‖ * Real.exp (2 * |z.im|)))).div_const (1 - ‖Q‖))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ (norm_four_mul_div_mul_sin_le hQ z m).trans_eq (by ring)

/-- For $`\|Q\| < 1` the cosine product is an entire function. -/
theorem differentiable_tprod_cos (hQ : ‖Q‖ < 1) :
    Differentiable ℂ fun w ↦ ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * w) + (b * Q ^ k) ^ 2) :=
  differentiableOn_univ.1 <| (hasProdLocallyUniformlyOn_cos hQ).differentiableOn
    (.of_forall fun _ ↦ DifferentiableOn.fun_finsetProd fun _ _ ↦ by fun_prop) isOpen_univ

/-- The cosine product vanishes where one of its factors does. -/
private theorem tprod_cos_eq_zero {z : ℂ} {k : ℕ}
    (hk : 1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2 = 0) :
    ∏' k : ℕ, (1 - 2 * (b * Q ^ k) * cos (2 * z) + (b * Q ^ k) ^ 2) = 0 :=
  tprod_of_exists_eq_zero ⟨k, hk⟩

end CosProduct

/-! ### The theta functions -/

section Theta

/-- The strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau` is the strip
$`\|q^2\| e^{2|\operatorname{Im} z|} < 1` of the cosine product. -/
private theorem abs_im_lt_iff_norm_sq_mul_exp_lt_one (z τ : ℂ) :
    |z.im| < π * τ.im ↔ ‖cexp (π * I * τ) ^ 2‖ * Real.exp (2 * |z.im|) < 1 := by
  rw [norm_pow, Periodic.norm_exp_pi_mul_I_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
    Real.exp_lt_one_iff]
  push_cast
  constructor <;> intro h <;> linarith

/-- The strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau` is the strip
$`\|-q^2\| e^{2|\operatorname{Im} z|} < 1` of the cosine product. -/
private theorem abs_im_lt_iff_norm_neg_sq_mul_exp_lt_one (z τ : ℂ) :
    |z.im| < π * τ.im ↔ ‖-cexp (π * I * τ) ^ 2‖ * Real.exp (2 * |z.im|) < 1 := by
  rw [norm_neg, abs_im_lt_iff_norm_sq_mul_exp_lt_one]

/-- The strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2` is the strip
$`\|q\| e^{2|\operatorname{Im} z|} < 1` of the cosine product. -/
private theorem abs_im_lt_half_iff_norm_mul_exp_lt_one (z τ : ℂ) :
    |z.im| < π * τ.im / 2 ↔ ‖cexp (π * I * τ)‖ * Real.exp (2 * |z.im|) < 1 := by
  rw [Periodic.norm_exp_pi_mul_I_mul, ← Real.exp_add, Real.exp_lt_one_iff]
  constructor <;> intro h <;> linarith

/-- The strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2` is the strip
$`\|-q\| e^{2|\operatorname{Im} z|} < 1` of the cosine product. -/
private theorem abs_im_lt_half_iff_norm_neg_mul_exp_lt_one (z τ : ℂ) :
    |z.im| < π * τ.im / 2 ↔ ‖-cexp (π * I * τ)‖ * Real.exp (2 * |z.im|) < 1 := by
  rw [norm_neg, abs_im_lt_half_iff_norm_mul_exp_lt_one]

/-- A point of the strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau` forces
{lean}`0 < τ.im`. -/
private theorem im_pos_of_abs_im_lt {z τ : ℂ} (h : |z.im| < π * τ.im) : 0 < τ.im :=
  pos_of_mul_pos_right ((abs_nonneg _).trans_lt h) Real.pi_pos.le

/-- The strip $`|\operatorname{Im} z| < r` is empty for $`r \le 0`. -/
private theorem setOf_abs_im_lt_eq_empty {r : ℝ} (hr : r ≤ 0) : {z : ℂ | |z.im| < r} = ∅ :=
  eq_empty_iff_forall_notMem.2 fun z (hz : |z.im| < r) ↦ by linarith [abs_nonneg z.im]

/-- For {lean}`0 < τ.im`, $`\prod_{n \ge 1} (1 - q^{2n}) \ne 0` with $`q = e^{i\pi\tau}`. -/
private theorem tprod_one_sub_exp_pi_mul_I_mul_pow_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 2)) ≠ 0 :=
  (tprod_congr fun n ↦ by ring).trans_ne
    (tprod_one_sub_pow_ne_zero (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ))

/-! #### $`\theta_1` -/

/-- $`\theta_1'(z|\tau)/\theta_1(z|\tau) - \cot z` is the logarithmic derivative of the cosine
product of $`\theta_1` wherever none of its factors vanishes. -/
private theorem logDeriv_jacobiThetaOne_sub_cot {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ k : ℕ, 1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * z) +
      (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2 ≠ 0) :
    logDeriv (jacobiThetaOne · τ) z - cot z = logDeriv (fun w ↦ ∏' k : ℕ,
      (1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
        (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) z := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hC : 2 * cexp (π * I * τ / 4) * ∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) (tprod_one_sub_pow_ne_zero hq2)
  rw [funext (jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ), logDeriv_const_mul _ _ hC]
  by_cases hs : sin z = 0
  · rw [(hasSum_logDeriv_tprod_cos hq2 hz).unique (a₂ := 0) (by simp [sin_two_mul, hs])]
    simp [logDeriv_apply, cot_eq_cos_div_sin, hs]
  · rw [logDeriv_fun_mul z hs (tprod_cos_ne_zero hq2 hz) differentiable_sin.differentiableAt
      (differentiable_tprod_cos hq2 z), logDeriv_apply, Complex.deriv_sin, cot_eq_cos_div_sin]
    ring

/-- The terms of the first series of $`\theta_1'/\theta_1 - \cot` are those of the cosine product.
-/
private theorem jacobiThetaOne_term_eq (τ z : ℂ) (n : ℕ) :
    4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4))) =
      4 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n) * sin (2 * z) /
        (1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n) * cos (2 * z) +
          (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n) ^ 2) := by
  rw [show cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n = cexp (π * I * τ) ^ (2 * n + 2) by
      ring,
    show (cexp (π * I * τ) ^ (2 * n + 2)) ^ 2 = cexp (π * I * τ) ^ (4 * n + 4) by ring]
  ring

/-- The terms of the Fourier series of $`\theta_1'/\theta_1 - \cot` are those of the cosine product.
-/
private theorem jacobiThetaOne_fourier_term_eq (τ z : ℂ) (n : ℕ) :
    4 * (cexp (π * I * τ) ^ (2 * n + 2) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
        sin (2 * (n + 1) * z) =
      4 * ((cexp (π * I * τ) ^ 2) ^ (n + 1) / (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1))) *
        sin (2 * (n + 1) * z) := by
  rw [← pow_mul]
  ring_nf

/-- *The logarithmic derivative of $`\theta_1`* (DLMF 20.5.10): at every {lean}`z` that is not a
zero of $`\theta_1(\cdot|\tau)` off the real zeros $`m\pi`,
$`\theta_1'(z|\tau)/\theta_1(z|\tau) - \cot z = 4 \sin 2z \sum_{n \ge 1} q^{2n} / (1 - 2 q^{2n} \cos 2z + q^{4n})`
with $`q = e^{i\pi\tau}`. The hypothesis $`\theta_1(z|\tau) = 0 \to \sin z = 0` admits the real
zeros $`z = m\pi`, where both sides vanish with the conventions $`x / 0 = 0`, and forces
{lean}`0 < τ.im` unless {lean}`sin z = 0`; it holds in the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`. -/
theorem hasSum_logDeriv_jacobiThetaOne_sub_cot {z τ : ℂ}
    (hz : jacobiThetaOne z τ = 0 → sin z = 0) :
    HasSum (fun n : ℕ ↦ 4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4))))
      (logDeriv (jacobiThetaOne · τ) z - cot z) := by
  by_cases hs : sin z = 0
  · have hθ : jacobiThetaOne z τ = 0 := by
      rcases le_or_gt τ.im 0 with hτ | hτ
      · exact jacobiThetaOne_undef z hτ
      · rw [jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ, hs, zero_mul, mul_zero]
    simp [logDeriv_apply, cot_eq_cos_div_sin, hθ, hs, sin_two_mul]
  have hτ : 0 < τ.im := lt_of_not_ge fun h ↦ hs (hz (jacobiThetaOne_undef z h))
  have hk : ∀ k : ℕ, 1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * z) +
      (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2 ≠ 0 := fun k hk ↦ hs (hz (by
    rw [jacobiThetaOne_eq_mul_sin_mul_tprod_cos hτ, tprod_cos_eq_zero hk, mul_zero, mul_zero]))
  rw [logDeriv_jacobiThetaOne_sub_cot hτ hk]
  exact (hasSum_logDeriv_tprod_cos (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ) hk).congr_fun
    (jacobiThetaOne_term_eq τ z)

/-- *The Fourier series of $`\theta_1'/\theta_1 - \cot`* (DLMF 20.5.10): for
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`,
$`\theta_1'(z|\tau)/\theta_1(z|\tau) - \cot z = 4 \sum_{n \ge 1} q^{2n} / (1 - q^{2n}) \sin 2nz`
with $`q = e^{i\pi\tau}`. Both sides vanish at the real zeros $`z = m\pi` of $`\theta_1`. -/
theorem hasSum_logDeriv_jacobiThetaOne_sub_cot_fourier {z τ : ℂ} (hz : |z.im| < π * τ.im) :
    HasSum (fun n : ℕ ↦ 4 * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z))
      (logDeriv (jacobiThetaOne · τ) z - cot z) := by
  have hτ := im_pos_of_abs_im_lt hz
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hz' := (abs_im_lt_iff_norm_sq_mul_exp_lt_one z τ).1 hz
  rw [logDeriv_jacobiThetaOne_sub_cot hτ (one_sub_two_mul_cos_add_sq_ne_zero hq2.le hz')]
  exact (hasSum_logDeriv_tprod_cos_fourier hq2 hz').congr_fun (jacobiThetaOne_fourier_term_eq τ z)

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaOne_sub_cot` converges locally uniformly
to $`\theta_1'/\theta_1 - \cot` on the strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`.
-/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaOne_sub_cot (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ 4 * sin (2 * z) *
        (cexp (π * I * τ) ^ (2 * n + 2) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4))))
      (fun z ↦ logDeriv (jacobiThetaOne · τ) z - cot z) {z : ℂ | |z.im| < π * τ.im} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hV : ∀ k : ℕ, ∀ z ∈ {z : ℂ | |z.im| < π * τ.im},
      1 - 2 * (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * z) +
        (cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2 ≠ 0 := fun k z hz ↦
    one_sub_two_mul_cos_add_sq_ne_zero hq2.le ((abs_im_lt_iff_norm_sq_mul_exp_lt_one z τ).1 hz) k
  exact (hasSumLocallyUniformlyOn_logDeriv_tprod_cos hq2 hV).congr_of_eqOn
    (fun n z _ ↦ (jacobiThetaOne_term_eq τ z n).symm)
    fun z hz ↦ (logDeriv_jacobiThetaOne_sub_cot hτ fun k ↦ hV k z hz).symm

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaOne_sub_cot_fourier` converges locally
uniformly to $`\theta_1'/\theta_1 - \cot` on the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaOne_sub_cot_fourier (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ 4 * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z))
      (fun z ↦ logDeriv (jacobiThetaOne · τ) z - cot z) {z : ℂ | |z.im| < π * τ.im} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have h := (hasSumLocallyUniformlyOn_logDeriv_tprod_cos_fourier hq2).mono
    (show {z : ℂ | |z.im| < π * τ.im} ⊆ _ from fun z hz ↦
      (abs_im_lt_iff_norm_sq_mul_exp_lt_one z τ).1 hz)
  exact h.congr_of_eqOn (fun n z _ ↦ (jacobiThetaOne_fourier_term_eq τ z n).symm)
    fun z (hz : |z.im| < π * τ.im) ↦ (logDeriv_jacobiThetaOne_sub_cot hτ
      (one_sub_two_mul_cos_add_sq_ne_zero hq2.le
        ((abs_im_lt_iff_norm_sq_mul_exp_lt_one z τ).1 hz))).symm

/-- Both series for $`\theta_1'/\theta_1 - \cot` converge absolutely in the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`. -/
theorem summable_norm_logDeriv_jacobiThetaOne_series {z τ : ℂ} (hz : |z.im| < π * τ.im) :
    (Summable fun n : ℕ ↦ ‖4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) +
          cexp (π * I * τ) ^ (4 * n + 4)))‖) ∧
      Summable fun n : ℕ ↦ ‖4 * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z)‖ := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one (im_pos_of_abs_im_lt hz)
  have hz' := (abs_im_lt_iff_norm_sq_mul_exp_lt_one z τ).1 hz
  simp only [jacobiThetaOne_term_eq, jacobiThetaOne_fourier_term_eq]
  exact ⟨summable_norm_four_mul_mul_sin_div hq2 z, summable_norm_four_mul_div_mul_sin hq2 hz'⟩

/-! #### $`\theta_2` -/

/-- $`\theta_2'(z|\tau)/\theta_2(z|\tau) + \tan z` is the logarithmic derivative of the cosine
product of $`\theta_2` wherever none of its factors vanishes. -/
private theorem logDeriv_jacobiThetaTwo_add_tan {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : ∀ k : ℕ, 1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * z) +
      (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2 ≠ 0) :
    logDeriv (jacobiThetaTwo · τ) z + tan z = logDeriv (fun w ↦ ∏' k : ℕ,
      (1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
        (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2)) z := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hC : 2 * cexp (π * I * τ / 4) * ∏' n : ℕ, (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (exp_ne_zero _)) (tprod_one_sub_pow_ne_zero hq2)
  rw [funext (jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ), logDeriv_const_mul _ _ hC]
  by_cases hc : cos z = 0
  · rw [(hasSum_logDeriv_tprod_cos hq2 hz).unique (a₂ := 0) (by simp [sin_two_mul, hc])]
    simp [logDeriv_apply, tan_eq_sin_div_cos, hc]
  · rw [logDeriv_fun_mul z hc (tprod_cos_ne_zero hq2 hz) differentiable_cos.differentiableAt
      (differentiable_tprod_cos hq2 z), logDeriv_apply, Complex.deriv_cos, tan_eq_sin_div_cos]
    ring

/-- The terms of the first series of $`\theta_2'/\theta_2 + \tan` are those of the cosine product.
-/
private theorem jacobiThetaTwo_term_eq (τ z : ℂ) (n : ℕ) :
    -4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4))) =
      4 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n) * sin (2 * z) /
        (1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n) * cos (2 * z) +
          (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n) ^ 2) := by
  have e : -cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ n = -cexp (π * I * τ) ^ (2 * n + 2) :=
    by ring
  rw [e, show 1 - 2 * -cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) +
      (-cexp (π * I * τ) ^ (2 * n + 2)) ^ 2 =
    1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4) by ring]
  ring

/-- The terms of the Fourier series of $`\theta_2'/\theta_2 + \tan` are those of the cosine product.
-/
private theorem jacobiThetaTwo_fourier_term_eq (τ z : ℂ) (n : ℕ) :
    4 * (-1) ^ (n + 1) * (cexp (π * I * τ) ^ (2 * n + 2) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
        sin (2 * (n + 1) * z) =
      4 * ((-cexp (π * I * τ) ^ 2) ^ (n + 1) / (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1))) *
        sin (2 * (n + 1) * z) := by
  rw [neg_pow, ← pow_mul]
  ring_nf

/-- *The logarithmic derivative of $`\theta_2`* (DLMF 20.5.11): at every {lean}`z` that is not a
zero of $`\theta_2(\cdot|\tau)` off the real zeros $`(m + \tfrac{1}{2})\pi`,
$`\theta_2'(z|\tau)/\theta_2(z|\tau) + \tan z = -4 \sin 2z \sum_{n \ge 1} q^{2n} / (1 + 2 q^{2n} \cos 2z + q^{4n})`
with $`q = e^{i\pi\tau}`. The hypothesis $`\theta_2(z|\tau) = 0 \to \cos z = 0` admits the real
zeros $`z = (m + \tfrac{1}{2})\pi`, where both sides vanish with the conventions $`x / 0 = 0`, and
forces {lean}`0 < τ.im` unless {lean}`cos z = 0`; it holds in the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`. -/
theorem hasSum_logDeriv_jacobiThetaTwo_add_tan {z τ : ℂ}
    (hz : jacobiThetaTwo z τ = 0 → cos z = 0) :
    HasSum (fun n : ℕ ↦ -4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4))))
      (logDeriv (jacobiThetaTwo · τ) z + tan z) := by
  by_cases hs : cos z = 0
  · have hθ : jacobiThetaTwo z τ = 0 := by
      rcases le_or_gt τ.im 0 with hτ | hτ
      · exact jacobiThetaTwo_undef z hτ
      · rw [jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ, hs, zero_mul, mul_zero]
    simp [logDeriv_apply, tan_eq_sin_div_cos, hθ, hs, sin_two_mul]
  have hτ : 0 < τ.im := lt_of_not_ge fun h ↦ hs (hz (jacobiThetaTwo_undef z h))
  have hk : ∀ k : ℕ, 1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * z) +
      (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2 ≠ 0 := fun k hk ↦ hs (hz (by
    rw [jacobiThetaTwo_eq_mul_cos_mul_tprod_cos hτ, tprod_cos_eq_zero hk, mul_zero, mul_zero]))
  rw [logDeriv_jacobiThetaTwo_add_tan hτ hk]
  exact (hasSum_logDeriv_tprod_cos (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ) hk).congr_fun
    (jacobiThetaTwo_term_eq τ z)

/-- *The Fourier series of $`\theta_2'/\theta_2 + \tan`* (DLMF 20.5.11): for
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`,
$`\theta_2'(z|\tau)/\theta_2(z|\tau) + \tan z = 4 \sum_{n \ge 1} (-1)^n q^{2n} / (1 - q^{2n}) \sin 2nz`
with $`q = e^{i\pi\tau}`. Both sides vanish at the real zeros $`z = (m + \tfrac{1}{2})\pi` of
$`\theta_2`. -/
theorem hasSum_logDeriv_jacobiThetaTwo_add_tan_fourier {z τ : ℂ} (hz : |z.im| < π * τ.im) :
    HasSum (fun n : ℕ ↦ 4 * (-1) ^ (n + 1) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z))
      (logDeriv (jacobiThetaTwo · τ) z + tan z) := by
  have hτ := im_pos_of_abs_im_lt hz
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hz' := (abs_im_lt_iff_norm_neg_sq_mul_exp_lt_one z τ).1 hz
  rw [logDeriv_jacobiThetaTwo_add_tan hτ (one_sub_two_mul_cos_add_sq_ne_zero hq2.le hz')]
  exact (hasSum_logDeriv_tprod_cos_fourier (b := -cexp (π * I * τ) ^ 2) hq2 hz').congr_fun
    (jacobiThetaTwo_fourier_term_eq τ z)

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaTwo_add_tan` converges locally uniformly
to $`\theta_2'/\theta_2 + \tan` on the strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`.
-/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaTwo_add_tan (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ -4 * sin (2 * z) *
        (cexp (π * I * τ) ^ (2 * n + 2) /
          (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 4))))
      (fun z ↦ logDeriv (jacobiThetaTwo · τ) z + tan z) {z : ℂ | |z.im| < π * τ.im} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hV : ∀ k : ℕ, ∀ z ∈ {z : ℂ | |z.im| < π * τ.im},
      1 - 2 * (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * z) +
        (-cexp (π * I * τ) ^ 2 * (cexp (π * I * τ) ^ 2) ^ k) ^ 2 ≠ 0 := fun k z hz ↦
    one_sub_two_mul_cos_add_sq_ne_zero hq2.le
      ((abs_im_lt_iff_norm_neg_sq_mul_exp_lt_one z τ).1 hz) k
  exact (hasSumLocallyUniformlyOn_logDeriv_tprod_cos hq2 hV).congr_of_eqOn
    (fun n z _ ↦ (jacobiThetaTwo_term_eq τ z n).symm)
    fun z hz ↦ (logDeriv_jacobiThetaTwo_add_tan hτ fun k ↦ hV k z hz).symm

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaTwo_add_tan_fourier` converges locally
uniformly to $`\theta_2'/\theta_2 + \tan` on the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaTwo_add_tan_fourier (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ 4 * (-1) ^ (n + 1) *
        (cexp (π * I * τ) ^ (2 * n + 2) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
          sin (2 * (n + 1) * z))
      (fun z ↦ logDeriv (jacobiThetaTwo · τ) z + tan z) {z : ℂ | |z.im| < π * τ.im} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have h := (hasSumLocallyUniformlyOn_logDeriv_tprod_cos_fourier
    (b := -cexp (π * I * τ) ^ 2) hq2).mono
    (show {z : ℂ | |z.im| < π * τ.im} ⊆ _ from fun z hz ↦
      (abs_im_lt_iff_norm_neg_sq_mul_exp_lt_one z τ).1 hz)
  exact h.congr_of_eqOn (fun n z _ ↦ (jacobiThetaTwo_fourier_term_eq τ z n).symm)
    fun z (hz : |z.im| < π * τ.im) ↦ (logDeriv_jacobiThetaTwo_add_tan hτ
      (one_sub_two_mul_cos_add_sq_ne_zero hq2.le
        ((abs_im_lt_iff_norm_neg_sq_mul_exp_lt_one z τ).1 hz))).symm

/-- Both series for $`\theta_2'/\theta_2 + \tan` converge absolutely in the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau`. -/
theorem summable_norm_logDeriv_jacobiThetaTwo_series {z τ : ℂ} (hz : |z.im| < π * τ.im) :
    (Summable fun n : ℕ ↦ ‖-4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 2) * cos (2 * z) +
          cexp (π * I * τ) ^ (4 * n + 4)))‖) ∧
      Summable fun n : ℕ ↦ ‖4 * (-1) ^ (n + 1) * (cexp (π * I * τ) ^ (2 * n + 2) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z)‖ := by
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one (im_pos_of_abs_im_lt hz)
  have hz' := (abs_im_lt_iff_norm_neg_sq_mul_exp_lt_one z τ).1 hz
  simp only [jacobiThetaTwo_term_eq, jacobiThetaTwo_fourier_term_eq]
  exact ⟨summable_norm_four_mul_mul_sin_div hq2 z, summable_norm_four_mul_div_mul_sin hq2 hz'⟩

/-! #### $`\theta_3` -/

/-- $`\theta_3'/\theta_3` is the logarithmic derivative of the cosine product of $`\theta_3`. -/
private theorem logDeriv_jacobiThetaThree_eq {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (jacobiThetaThree · τ) = logDeriv fun w ↦ ∏' k : ℕ,
      (1 - 2 * (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
        (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) := by
  rw [funext (jacobiThetaThree_eq_mul_tprod_cos hτ)]
  exact funext fun z ↦ logDeriv_const_mul z _ (tprod_one_sub_exp_pi_mul_I_mul_pow_ne_zero hτ)

/-- The terms of the first series of $`\theta_3'/\theta_3` are those of the cosine product. -/
private theorem jacobiThetaThree_term_eq (τ z : ℂ) (n : ℕ) :
    -4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 1) /
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2))) =
      4 * (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n) * sin (2 * z) /
        (1 - 2 * (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n) * cos (2 * z) +
          (-cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n) ^ 2) := by
  have e : -cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n = -cexp (π * I * τ) ^ (2 * n + 1) := by
    ring
  rw [e, show 1 - 2 * -cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) +
      (-cexp (π * I * τ) ^ (2 * n + 1)) ^ 2 =
    1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2) by ring]
  ring

/-- The terms of the Fourier series of $`\theta_3'/\theta_3` are those of the cosine product. -/
private theorem jacobiThetaThree_fourier_term_eq (τ z : ℂ) (n : ℕ) :
    4 * (-1) ^ (n + 1) * (cexp (π * I * τ) ^ (n + 1) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
        sin (2 * (n + 1) * z) =
      4 * ((-cexp (π * I * τ)) ^ (n + 1) / (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1))) *
        sin (2 * (n + 1) * z) := by
  rw [neg_pow, ← pow_mul]
  ring_nf

/-- *The logarithmic derivative of $`\theta_3`* (DLMF 20.5.12): wherever $`\theta_3(z|\tau) \ne 0`,
$`\theta_3'(z|\tau)/\theta_3(z|\tau) = -4 \sin 2z \sum_{n \ge 1} q^{2n-1} / (1 + 2 q^{2n-1} \cos 2z + q^{4n-2})`
with $`q = e^{i\pi\tau}`. -/
theorem hasSum_logDeriv_jacobiThetaThree {z τ : ℂ} (hz : jacobiThetaThree z τ ≠ 0) :
    HasSum (fun n : ℕ ↦ -4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 1) /
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2))))
      (logDeriv (jacobiThetaThree · τ) z) := by
  have hτ : 0 < τ.im := lt_of_not_ge fun h ↦ hz (jacobiThetaThree_undef z h)
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [logDeriv_jacobiThetaThree_eq hτ]
  refine (hasSum_logDeriv_tprod_cos hq2 fun k hk ↦ hz ?_).congr_fun (jacobiThetaThree_term_eq τ z)
  rw [jacobiThetaThree_eq_mul_tprod_cos hτ, tprod_cos_eq_zero hk, mul_zero]

/-- *The Fourier series of $`\theta_3'/\theta_3`* (DLMF 20.5.12): for
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`,
$`\theta_3'(z|\tau)/\theta_3(z|\tau) = 4 \sum_{n \ge 1} (-1)^n q^n / (1 - q^{2n}) \sin 2nz` with
$`q = e^{i\pi\tau}`. -/
theorem hasSum_logDeriv_jacobiThetaThree_fourier {z τ : ℂ} (hz : |z.im| < π * τ.im / 2) :
    HasSum (fun n : ℕ ↦ 4 * (-1) ^ (n + 1) *
        (cexp (π * I * τ) ^ (n + 1) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z))
      (logDeriv (jacobiThetaThree · τ) z) := by
  have hτ := im_pos_of_abs_im_lt (z := z) (τ := τ) (by linarith [abs_nonneg z.im])
  rw [logDeriv_jacobiThetaThree_eq hτ]
  exact (hasSum_logDeriv_tprod_cos_fourier (b := -cexp (π * I * τ))
    (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ)
    ((abs_im_lt_half_iff_norm_neg_mul_exp_lt_one z τ).1 hz)).congr_fun
      (jacobiThetaThree_fourier_term_eq τ z)

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaThree` converges locally uniformly to
$`\theta_3'/\theta_3` on the strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaThree (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ -4 * sin (2 * z) *
        (cexp (π * I * τ) ^ (2 * n + 1) /
          (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2))))
      (logDeriv (jacobiThetaThree · τ)) {z : ℂ | |z.im| < π * τ.im / 2} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [logDeriv_jacobiThetaThree_eq hτ]
  convert hasSumLocallyUniformlyOn_logDeriv_tprod_cos (b := -cexp (π * I * τ)) hq2
    (V := {z : ℂ | |z.im| < π * τ.im / 2}) fun k z hz ↦
    one_sub_two_mul_cos_add_sq_ne_zero hq2.le
      ((abs_im_lt_half_iff_norm_neg_mul_exp_lt_one z τ).1 hz) k
    using 1
  funext n z
  exact jacobiThetaThree_term_eq τ z n

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaThree_fourier` converges locally
uniformly to $`\theta_3'/\theta_3` on the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaThree_fourier (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦
        4 * (-1) ^ (n + 1) * (cexp (π * I * τ) ^ (n + 1) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
          sin (2 * (n + 1) * z))
      (logDeriv (jacobiThetaThree · τ)) {z : ℂ | |z.im| < π * τ.im / 2} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  rw [logDeriv_jacobiThetaThree_eq hτ]
  convert (hasSumLocallyUniformlyOn_logDeriv_tprod_cos_fourier (b := -cexp (π * I * τ))
    (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ)).mono
      (show {z : ℂ | |z.im| < π * τ.im / 2} ⊆ _ from fun z hz ↦
        (abs_im_lt_half_iff_norm_neg_mul_exp_lt_one z τ).1 hz) using 1
  funext n z
  exact jacobiThetaThree_fourier_term_eq τ z n

/-- Both series for $`\theta_3'/\theta_3` converge absolutely in the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`. -/
theorem summable_norm_logDeriv_jacobiThetaThree_series {z τ : ℂ} (hz : |z.im| < π * τ.im / 2) :
    (Summable fun n : ℕ ↦ ‖-4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 1) /
        (1 + 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) +
          cexp (π * I * τ) ^ (4 * n + 2)))‖) ∧
      Summable fun n : ℕ ↦ ‖4 * (-1) ^ (n + 1) * (cexp (π * I * τ) ^ (n + 1) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z)‖ := by
  have hτ := im_pos_of_abs_im_lt (z := z) (τ := τ) (by linarith [abs_nonneg z.im])
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hz' := (abs_im_lt_half_iff_norm_neg_mul_exp_lt_one z τ).1 hz
  simp only [jacobiThetaThree_term_eq, jacobiThetaThree_fourier_term_eq]
  exact ⟨summable_norm_four_mul_mul_sin_div hq2 z, summable_norm_four_mul_div_mul_sin hq2 hz'⟩

/-! #### $`\theta_4` -/

/-- $`\theta_4'/\theta_4` is the logarithmic derivative of the cosine product of $`\theta_4`. -/
private theorem logDeriv_jacobiThetaFour_eq {τ : ℂ} (hτ : 0 < τ.im) :
    logDeriv (jacobiThetaFour · τ) = logDeriv fun w ↦ ∏' k : ℕ,
      (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) * cos (2 * w) +
        (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ k) ^ 2) := by
  rw [funext (jacobiThetaFour_eq_mul_tprod_cos hτ)]
  exact funext fun z ↦ logDeriv_const_mul z _ (tprod_one_sub_exp_pi_mul_I_mul_pow_ne_zero hτ)

/-- The terms of the first series of $`\theta_4'/\theta_4` are those of the cosine product. -/
private theorem jacobiThetaFour_term_eq (τ z : ℂ) (n : ℕ) :
    4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 1) /
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2))) =
      4 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n) * sin (2 * z) /
        (1 - 2 * (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n) * cos (2 * z) +
          (cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n) ^ 2) := by
  rw [show cexp (π * I * τ) * (cexp (π * I * τ) ^ 2) ^ n = cexp (π * I * τ) ^ (2 * n + 1) by ring,
    show (cexp (π * I * τ) ^ (2 * n + 1)) ^ 2 = cexp (π * I * τ) ^ (4 * n + 2) by ring]
  ring

/-- The terms of the Fourier series of $`\theta_4'/\theta_4` are those of the cosine product. -/
private theorem jacobiThetaFour_fourier_term_eq (τ z : ℂ) (n : ℕ) :
    4 * (cexp (π * I * τ) ^ (n + 1) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
        sin (2 * (n + 1) * z) =
      4 * (cexp (π * I * τ) ^ (n + 1) / (1 - (cexp (π * I * τ) ^ 2) ^ (n + 1))) *
        sin (2 * (n + 1) * z) := by
  rw [← pow_mul]
  ring_nf

/-- *The logarithmic derivative of $`\theta_4`* (DLMF 20.5.13): wherever $`\theta_4(z|\tau) \ne 0`,
$`\theta_4'(z|\tau)/\theta_4(z|\tau) = 4 \sin 2z \sum_{n \ge 1} q^{2n-1} / (1 - 2 q^{2n-1} \cos 2z + q^{4n-2})`
with $`q = e^{i\pi\tau}`. -/
theorem hasSum_logDeriv_jacobiThetaFour {z τ : ℂ} (hz : jacobiThetaFour z τ ≠ 0) :
    HasSum (fun n : ℕ ↦ 4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 1) /
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2))))
      (logDeriv (jacobiThetaFour · τ) z) := by
  have hτ := im_pos_of_jacobiThetaFour_ne_zero hz
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [logDeriv_jacobiThetaFour_eq hτ]
  refine (hasSum_logDeriv_tprod_cos hq2 fun k hk ↦ hz ?_).congr_fun (jacobiThetaFour_term_eq τ z)
  rw [jacobiThetaFour_eq_mul_tprod_cos hτ, tprod_cos_eq_zero hk, mul_zero]

/-- *The Fourier series of $`\theta_4'/\theta_4`* (DLMF 20.5.13): for
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`,
$`\theta_4'(z|\tau)/\theta_4(z|\tau) = 4 \sum_{n \ge 1} q^n / (1 - q^{2n}) \sin 2nz` with
$`q = e^{i\pi\tau}`. -/
theorem hasSum_logDeriv_jacobiThetaFour_fourier {z τ : ℂ} (hz : |z.im| < π * τ.im / 2) :
    HasSum (fun n : ℕ ↦ 4 * (cexp (π * I * τ) ^ (n + 1) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
        sin (2 * (n + 1) * z))
      (logDeriv (jacobiThetaFour · τ) z) := by
  have hτ := im_pos_of_abs_im_lt (z := z) (τ := τ) (by linarith [abs_nonneg z.im])
  rw [logDeriv_jacobiThetaFour_eq hτ]
  exact (hasSum_logDeriv_tprod_cos_fourier (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ)
    ((abs_im_lt_half_iff_norm_mul_exp_lt_one z τ).1 hz)).congr_fun
      (jacobiThetaFour_fourier_term_eq τ z)

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaFour` converges locally uniformly to
$`\theta_4'/\theta_4` on the strip $`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaFour (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦ 4 * sin (2 * z) *
        (cexp (π * I * τ) ^ (2 * n + 1) /
          (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) + cexp (π * I * τ) ^ (4 * n + 2))))
      (logDeriv (jacobiThetaFour · τ)) {z : ℂ | |z.im| < π * τ.im / 2} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  rw [logDeriv_jacobiThetaFour_eq hτ]
  convert hasSumLocallyUniformlyOn_logDeriv_tprod_cos hq2
    (V := {z : ℂ | |z.im| < π * τ.im / 2}) fun k z hz ↦
    one_sub_two_mul_cos_add_sq_ne_zero hq2.le ((abs_im_lt_half_iff_norm_mul_exp_lt_one z τ).1 hz) k
    using 1
  funext n z
  exact jacobiThetaFour_term_eq τ z n

/-- The series of {name}`TauCeti.hasSum_logDeriv_jacobiThetaFour_fourier` converges locally
uniformly to $`\theta_4'/\theta_4` on the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_jacobiThetaFour_fourier (τ : ℂ) :
    HasSumLocallyUniformlyOn (fun (n : ℕ) (z : ℂ) ↦
        4 * (cexp (π * I * τ) ^ (n + 1) / (1 - cexp (π * I * τ) ^ (2 * n + 2))) *
          sin (2 * (n + 1) * z))
      (logDeriv (jacobiThetaFour · τ)) {z : ℂ | |z.im| < π * τ.im / 2} := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [setOf_abs_im_lt_eq_empty (by nlinarith [Real.pi_pos])]
    exact hasSumLocallyUniformlyOn_empty _ _
  rw [logDeriv_jacobiThetaFour_eq hτ]
  convert (hasSumLocallyUniformlyOn_logDeriv_tprod_cos_fourier
    (Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ)).mono
      (show {z : ℂ | |z.im| < π * τ.im / 2} ⊆ _ from fun z hz ↦
        (abs_im_lt_half_iff_norm_mul_exp_lt_one z τ).1 hz) using 1
  funext n z
  exact jacobiThetaFour_fourier_term_eq τ z n

/-- Both series for $`\theta_4'/\theta_4` converge absolutely in the strip
$`|\operatorname{Im} z| < \pi \operatorname{Im} \tau / 2`. -/
theorem summable_norm_logDeriv_jacobiThetaFour_series {z τ : ℂ} (hz : |z.im| < π * τ.im / 2) :
    (Summable fun n : ℕ ↦ ‖4 * sin (2 * z) * (cexp (π * I * τ) ^ (2 * n + 1) /
        (1 - 2 * cexp (π * I * τ) ^ (2 * n + 1) * cos (2 * z) +
          cexp (π * I * τ) ^ (4 * n + 2)))‖) ∧
      Summable fun n : ℕ ↦ ‖4 * (cexp (π * I * τ) ^ (n + 1) /
        (1 - cexp (π * I * τ) ^ (2 * n + 2))) * sin (2 * (n + 1) * z)‖ := by
  have hτ := im_pos_of_abs_im_lt (z := z) (τ := τ) (by linarith [abs_nonneg z.im])
  have hq2 := Periodic.norm_exp_pi_mul_I_mul_sq_lt_one hτ
  have hz' := (abs_im_lt_half_iff_norm_mul_exp_lt_one z τ).1 hz
  simp only [jacobiThetaFour_term_eq, jacobiThetaFour_fourier_term_eq]
  exact ⟨summable_norm_four_mul_mul_sin_div hq2 z, summable_norm_four_mul_div_mul_sin hq2 hz'⟩

end Theta

end TauCeti
