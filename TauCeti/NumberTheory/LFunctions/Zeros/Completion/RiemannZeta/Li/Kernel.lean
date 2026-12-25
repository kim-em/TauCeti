/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.TestFunction
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.MellinTransform.PowerLog
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# Li's kernels and their truncations

Li's test function $`G_n(s) = 1 - (1 - 1 / s)^n` is, on the half-plane $`0 < \operatorname{Re} s`,
the Mellin transform of Li's kernel $`g_n(x) = \sum_{j < n} C(n, j + 1) (\log x)^j / j!` for
$`0 < x \le 1`, and $`g_n(x) = 0` otherwise. Indeed
$`\int_0^1 x^{s - 1} (\log x)^j \, dx = (-1)^j j! / s^{j + 1}`, and the binomial theorem sums these
terms to $`G_n(s)`.

For $`n \ge 1` the transform $`G_n` has a pole at $`s = 0`, and for $`n \ge 2` the kernel is
unbounded near $`0`. Cutting it off to $`(\varepsilon, 1]` gives the compactly supported real
kernels $`g_{n, \varepsilon} = \mathbf{1}_{(\varepsilon, \infty)} \, g_n`, whose Mellin transforms
converge everywhere. For $`s \ne 0` and $`0 < \varepsilon \le 1` they differ from $`G_n(s)` by at
most
$`2^n \varepsilon^{\operatorname{Re} s} (1 + |\log \varepsilon|)^{n - 1} \max(1, \|s\|^{-(n - 1)}) / \|s\|`,
which decays like $`1 / \|s\|` on vertical lines and tends to $`0` as $`\varepsilon \to 0+` when
$`0 < \operatorname{Re} s`. Since
$`\varepsilon^{\sigma} (1 + |\log \varepsilon|)^k \le \exp \sigma k! / \sigma^k` on $`(0, 1]`, for
$`0 < \operatorname{Re} s` the transforms are also bounded uniformly in $`\varepsilon`, by
$`\|G_n(s)\|` plus a term of size $`(\operatorname{Re} s)^{1 - n} / \|s\|`. In Bombieri's proof that
positivity of Weil's quadratic form implies the Riemann hypothesis, these truncations, after
smoothing, are the test functions at which Weil's form approximates the Li coefficient
$`2 \lambda_n`.

## Main definitions

* {forward}`TauCeti.LFunctions.liKernel`: Li's kernel $`g_n`.

## Main results

* {forward}`TauCeti.LFunctions.hasMellin_liKernel`: for $`0 < \operatorname{Re} s`, the Mellin
  transform of $`g_n` converges at $`s` and equals $`G_n(s)`.
* {forward}`TauCeti.LFunctions.mellinConvergent_indicator_Ioi_liKernel`,
  {forward}`TauCeti.LFunctions.mellin_indicator_Ioi_liKernel`: the truncated kernels have absolutely
  convergent Mellin transforms at every $`s`, finite sums of integrals over $`[\varepsilon, 1]`.
* {forward}`TauCeti.LFunctions.norm_mellin_indicator_Ioi_liKernel_sub_liTestFunction_le`: the bound
  above on the distance from the Mellin transform of $`g_{n, \varepsilon}` to $`G_n`.
* {forward}`TauCeti.LFunctions.norm_mellin_indicator_Ioi_liKernel_le`: for
  $`0 < \operatorname{Re} s`, a bound on the Mellin transform of $`g_{n, \varepsilon}` at $`s` that
  is uniform in $`0 < \varepsilon \le 1`.
* {forward}`TauCeti.LFunctions.tendsto_mellin_indicator_Ioi_liKernel`: for
  $`0 < \operatorname{Re} s`, the Mellin transforms of $`g_{n, \varepsilon}` at $`s` tend to
  $`G_n(s)` as $`\varepsilon \to 0+`.

## References

* E. Bombieri, _Remarks on Weil's quadratic functional in the theory of prime numbers, I_,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, §3, p. 192.
* X.-J. Li, _The positivity of a sequence of numbers and the Riemann hypothesis_,
  J. Number Theory 65 (1997), 325–333.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- Li's kernel $`g_n`: on $`(0, 1]` it is $`\sum_{j < n} C(n, j + 1) (\log x)^j / j!`, and it
vanishes elsewhere. Its Mellin transform is Li's test function $`G_n` on $`0 < \operatorname{Re} s`
({forward}`TauCeti.LFunctions.hasMellin_liKernel`). -/
noncomputable def liKernel (n : ℕ) : ℝ → ℂ :=
  (Ioc 0 1).indicator fun x ↦
    ∑ j ∈ Finset.range n, (n.choose (j + 1) / j.factorial : ℂ) * (Real.log x : ℂ) ^ j

/-- Unfolding of {name}`liKernel`. -/
theorem liKernel_def (n : ℕ) :
    liKernel n = (Ioc 0 1).indicator fun x ↦
      ∑ j ∈ Finset.range n, (n.choose (j + 1) / j.factorial : ℂ) * (Real.log x : ℂ) ^ j :=
  (rfl)

/-- On $`(0, 1]`, Li's kernel is a polynomial in {lean}`log x`. -/
theorem liKernel_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ Ioc 0 1) :
    liKernel n x =
      ∑ j ∈ Finset.range n, (n.choose (j + 1) / j.factorial : ℂ) * (Real.log x : ℂ) ^ j :=
  indicator_of_mem hx _

/-- Off $`(0, 1]`, Li's kernel vanishes. -/
theorem liKernel_of_notMem {n : ℕ} {x : ℝ} (hx : x ∉ Ioc 0 1) : liKernel n x = 0 :=
  indicator_of_notMem hx _

/-- Li's kernel is real-valued. -/
@[simp]
theorem conj_liKernel (n : ℕ) (x : ℝ) : conj (liKernel n x) = liKernel n x := by
  by_cases hx : x ∈ Ioc 0 1
  · simp only [liKernel_of_mem hx, map_sum, map_mul, map_div₀, map_natCast, map_pow,
      conj_ofReal]
  · rw [liKernel_of_notMem hx, map_zero]

/-- The Mellin integrand of Li's kernel, expanded in powers of {lean}`log t`. -/
private theorem cpow_smul_liKernel_sum (n : ℕ) (s : ℂ) (t : ℝ) :
    (t : ℂ) ^ (s - 1) • ∑ j ∈ Finset.range n,
        (n.choose (j + 1) / j.factorial : ℂ) * (Real.log t : ℂ) ^ j =
      ∑ j ∈ Finset.range n, (n.choose (j + 1) / j.factorial : ℂ) *
        ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ) ^ j) := by
  rw [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- For $`0 < \operatorname{Re} s`, the Mellin transform of Li's kernel $`g_n` converges at
{lean}`s` and equals Li's test function $`G_n(s) = 1 - (1 - 1 / s)^n`. -/
theorem hasMellin_liKernel (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (liKernel n) s (liTestFunction n s) := by
  have hp : -1 < (s - 1).re := by simp only [sub_re, one_re]; linarith
  have hint (j : ℕ) := integrableOn_cpow_mul_log_pow_Ioc_zero_one hp j
  refine ⟨?_, ?_⟩
  · rw [liKernel_def, mellinConvergent_indicator_iff_of_subset_Ioi measurableSet_Ioc
      Ioc_subset_Ioi_self]
    simp_rw [cpow_smul_liKernel_sum]
    exact integrable_finsetSum _ fun j _ ↦ (hint j).const_mul _
  · rw [liKernel_def, mellin_indicator_of_subset_Ioi _ measurableSet_Ioc Ioc_subset_Ioi_self]
    simp_rw [cpow_smul_liKernel_sum]
    rw [integral_finsetSum _ fun j _ ↦ (hint j).const_mul _, liTestFunction_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, integral_cpow_mul_log_pow_Ioc_zero_one hp,
      sub_add_cancel]

/-- For $`0 < \operatorname{Re} s`, the Mellin transform of Li's kernel $`g_n` at {lean}`s` is
$`G_n(s)`. -/
theorem mellin_liKernel (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    mellin (liKernel n) s = liTestFunction n s :=
  (hasMellin_liKernel n hs).2

/-- For $`0 \le \varepsilon`, the truncated kernel $`g_{n, \varepsilon}` is the polynomial in
$`\log x` on $`(\varepsilon, 1]`, and vanishes elsewhere. -/
theorem indicator_Ioi_liKernel (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Ioi ε).indicator (liKernel n) = (Ioc ε 1).indicator fun x ↦
      ∑ j ∈ Finset.range n, (n.choose (j + 1) / j.factorial : ℂ) * (Real.log x : ℂ) ^ j := by
  rw [liKernel_def, indicator_indicator, inter_comm, Ioc_inter_Ioi, max_eq_right hε]

/-- For $`0 < \varepsilon`, the truncated Li kernel
$`g_{n, \varepsilon} = \mathbf{1}_{(\varepsilon, \infty)} \, g_n` has an absolutely convergent
Mellin transform at every {lean}`s`. -/
theorem mellinConvergent_indicator_Ioi_liKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) (s : ℂ) :
    MellinConvergent ((Ioi ε).indicator (liKernel n)) s := by
  rw [indicator_Ioi_liKernel n hε.le, mellinConvergent_indicator_iff_of_subset_Ioi
    measurableSet_Ioc fun x hx ↦ hε.trans hx.1]
  simp_rw [cpow_smul_liKernel_sum]
  rcases le_or_gt ε 1 with hε1 | hε1
  · rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hε1]
    have hne : (0 : ℝ) ∉ uIcc ε 1 := notMem_uIcc_of_lt hε one_pos
    have h := IntervalIntegrable.sum (Finset.range n) fun j _ ↦
      (intervalIntegrable_cpow_mul_log_pow (s - 1) j hne).const_mul
        (n.choose (j + 1) / j.factorial : ℂ)
    rwa [Finset.sum_fn] at h
  · simp [Ioc_eq_empty_of_le hε1.le]

/-- For $`0 < \varepsilon \le 1`, the Mellin transform of the truncated Li kernel
$`g_{n, \varepsilon} = \mathbf{1}_{(\varepsilon, \infty)} \, g_n` at {lean}`s` is
$`\sum_{j < n} \frac{C(n, j + 1)}{j!} \int_{\varepsilon}^{1} t^{s - 1} (\log t)^j \, dt`. -/
theorem mellin_indicator_Ioi_liKernel (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (s : ℂ) :
    mellin ((Ioi ε).indicator (liKernel n)) s = ∑ j ∈ Finset.range n,
      (n.choose (j + 1) / j.factorial : ℂ) *
        ∫ t in ε..1, (t : ℂ) ^ (s - 1) * (Real.log t : ℂ) ^ j := by
  have hne : (0 : ℝ) ∉ uIcc ε 1 := notMem_uIcc_of_lt hε one_pos
  rw [indicator_Ioi_liKernel n hε.le, mellin_indicator_of_subset_Ioi _ measurableSet_Ioc
    fun x hx ↦ hε.trans hx.1, ← intervalIntegral.integral_of_le hε1]
  simp_rw [cpow_smul_liKernel_sum]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    (intervalIntegrable_cpow_mul_log_pow _ j hne).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

/-- For $`0 < \varepsilon \le 1` and $`s \ne 0`, the Mellin transform of the truncated Li kernel
$`g_{n, \varepsilon} = \mathbf{1}_{(\varepsilon, \infty)} \, g_n` differs from Li's test function
$`G_n(s)` by at most
$`2^n \varepsilon^{\operatorname{Re} s} (1 + |\log \varepsilon|)^{n - 1} \max(1, \|s\|^{-(n - 1)}) / \|s\|`.
-/
theorem norm_mellin_indicator_Ioi_liKernel_sub_liTestFunction_le (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {s : ℂ} (hs : s ≠ 0) :
    ‖mellin ((Ioi ε).indicator (liKernel n)) s - liTestFunction n s‖ ≤
      2 ^ n * ε ^ s.re * (1 + |Real.log ε|) ^ (n - 1) * max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖ := by
  have hp : s - 1 ≠ -1 := fun h ↦ hs (by simpa using h)
  set c : ℕ → ℂ := fun j ↦ (n.choose (j + 1) / j.factorial : ℂ)
  set B := ε ^ s.re * (1 + |Real.log ε|) ^ (n - 1) * max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖
  -- each term of the difference is at most `C(n, j + 1) B`
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖c j * ((∫ t in ε..1, (t : ℂ) ^ (s - 1) * (Real.log t : ℂ) ^ j) -
        (-1) ^ j * j.factorial / s ^ (j + 1))‖ ≤ n.choose (j + 1) * B := by
    have hjn : j ≤ n - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    have h := norm_intervalIntegral_cpow_mul_log_pow_sub_le hp hε j
    simp only [sub_add_cancel, sub_re, one_re] at h
    rw [norm_mul, show ‖c j‖ = n.choose (j + 1) / j.factorial by
      simp only [c, norm_div, Complex.norm_natCast]]
    have h1 : (1 + |Real.log ε|) ^ j ≤ (1 + |Real.log ε|) ^ (n - 1) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hjn
    have h2 : max 1 ‖s‖⁻¹ ^ j ≤ max 1 ‖s‖⁻¹ ^ (n - 1) := pow_le_pow_right₀ (le_max_left _ _) hjn
    calc (n.choose (j + 1) / j.factorial : ℝ) * ‖_‖ ≤ n.choose (j + 1) / j.factorial *
          (ε ^ s.re * j.factorial * (1 + |Real.log ε|) ^ j * max 1 ‖s‖⁻¹ ^ j / ‖s‖) := by
          gcongr
      _ = n.choose (j + 1) * (ε ^ s.re * (1 + |Real.log ε|) ^ j * max 1 ‖s‖⁻¹ ^ j / ‖s‖) := by
          field_simp
      _ ≤ n.choose (j + 1) * B := by
          simp only [B]
          gcongr
  calc ‖mellin ((Ioi ε).indicator (liKernel n)) s - liTestFunction n s‖ =
        ‖∑ j ∈ Finset.range n, c j * ((∫ t in ε..1, (t : ℂ) ^ (s - 1) *
          (Real.log t : ℂ) ^ j) - (-1) ^ j * j.factorial / s ^ (j + 1))‖ := by
        rw [mellin_indicator_Ioi_liKernel n hε hε1, liTestFunction_eq_sum_range,
          ← Finset.sum_sub_distrib]
        simp only [c, mul_sub]
    _ ≤ ∑ j ∈ Finset.range n, (n.choose (j + 1) : ℝ) * B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ 2 ^ n * B := by
        have hsum : ∑ j ∈ Finset.range n, n.choose (j + 1) ≤ 2 ^ n := by
          have h := Nat.sum_range_choose n
          rw [Finset.sum_range_succ'] at h
          omega
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (mod_cast hsum) (by positivity)
    _ = _ := by simp only [B]; ring

/-- For $`0 < \varepsilon \le 1` and $`0 < \operatorname{Re} s`, the Mellin transform of the
truncated Li kernel $`g_{n, \varepsilon} = \mathbf{1}_{(\varepsilon, \infty)} \, g_n` at {lean}`s`
is bounded uniformly in {lean}`ε` by
$`\|G_n(s)\| + 2^n \exp(\operatorname{Re} s) (n - 1)! (\operatorname{Re} s)^{1 - n} \max(1, \|s\|^{-(n - 1)}) / \|s\|`.
-/
theorem norm_mellin_indicator_Ioi_liKernel_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℂ} (hs : 0 < s.re) :
    ‖mellin ((Ioi ε).indicator (liKernel n)) s‖ ≤ ‖liTestFunction n s‖ +
      2 ^ n * (Real.exp s.re * (n - 1).factorial / s.re ^ (n - 1)) *
        max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖ := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have h := norm_mellin_indicator_Ioi_liKernel_sub_liTestFunction_le n hε hε1 hs0
  have hlog := Real.rpow_mul_one_add_abs_log_pow_le hε hε1 hs (n - 1)
  calc ‖mellin ((Ioi ε).indicator (liKernel n)) s‖ ≤ ‖liTestFunction n s‖ +
        ‖mellin ((Ioi ε).indicator (liKernel n)) s - liTestFunction n s‖ := norm_le_insert' _ _
    _ ≤ ‖liTestFunction n s‖ + 2 ^ n * (ε ^ s.re * (1 + |Real.log ε|) ^ (n - 1)) *
          max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖ := by
        rw [← mul_assoc (2 ^ n : ℝ) (ε ^ s.re)]
        gcongr
    _ ≤ _ := by gcongr

/-- For $`0 < \operatorname{Re} s`, the Mellin transforms at {lean}`s` of the truncated Li kernels
$`g_{n, \varepsilon} = \mathbf{1}_{(\varepsilon, \infty)} \, g_n` tend to Li's test function
$`G_n(s)` as $`\varepsilon \to 0+`. -/
theorem tendsto_mellin_indicator_Ioi_liKernel (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun ε ↦ mellin ((Ioi ε).indicator (liKernel n)) s) (𝓝[>] 0)
      (𝓝 (liTestFunction n s)) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.tendsto_rpow_mul_one_add_abs_log_pow_nhdsGT_zero hs (n - 1)).const_mul
    (2 ^ n * max 1 ‖s‖⁻¹ ^ (n - 1) / ‖s‖)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
  refine (norm_mellin_indicator_Ioi_liKernel_sub_liTestFunction_le n hε.1 hε.2 hs0).trans_eq ?_
  ring

end TauCeti.LFunctions
