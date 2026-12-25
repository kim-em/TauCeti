/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Bounds
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.JInvariant
import TauCeti.Analysis.SpecialFunctions.Exp.NegPiMulSqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic
import TauCeti.Analysis.Complex.Periodic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Recovering the discriminant from the six singular values of $`j`

In Heegner's and Stark's proof of the class number one theorem, the remaining branch ends with the
value of the cube root $`\gamma_2` of $`j` at the CM point $`\tau_D` of an imaginary quadratic field
of discriminant $`D` being one of $`0, -32, -96, -960, -5280, -640320`
({name (scope := "TauCeti.NumberTheory.ClassNumberOne.HeegnerQuartic")}`TauCeti.mem_image_intCast_of_tschirnhausPolynomial_X_pow_four_eq`).
Then $`j(\tau_D) = \gamma_2(\tau_D)^3` is the cube of one of these integers, and this file recovers
$`D` from that value. The CM point has imaginary part $`\sqrt{|}D| / 2`, and the six values belong
to $`|D| = 3, 11, 19, 43, 67, 163`.

The argument is a rigorous enclosure of the $`q`-expansion of $`j` at $`i\infty`, with an explicit
tail. Write $`q = e^{2\pi i \tau}` and $`A = |q| = e^{-2\pi \operatorname{Im} \tau}`. The twelfth
power of the Siegel function $`g_0 = g_{(0, 1/2)}` is $`x = 4096 q \prod_{n \ge 1} (1 + q^n)^{24}`
({name (full := TauCeti.ModularForm.siegelFunction_zero_half_pow_twelve)}`siegelFunction_zero_half_pow_twelve`),
and the product is within $`A / (1 - 2A)` of $`1`, so $`|x| = 4096 A (1 + O(A))`
({name (full := TauCeti.ModularForm.norm_siegelFunction_zero_half_pow_twelve_le)}`norm_siegelFunction_zero_half_pow_twelve_le`,
{name (full := TauCeti.ModularForm.le_norm_siegelFunction_zero_half_pow_twelve)}`le_norm_siegelFunction_zero_half_pow_twelve`).
Weber's cubic $`(x + 16)^3 = j x`
({name (full := TauCeti.ModularForm.siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three)}`siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three`)
and $`j = v^3` give $`|x + 16|^3 = |v|^3 |x|`. For $`\operatorname{Im} \tau = \sqrt{n} / 2` with
$`n \ge 3` this pins down $`A = e^{-\pi \sqrt{n}}` to within a few percent:

* if $`n` is larger than the expected value, $`|x|` is so small that $`|v|^3 |x| < (16 - |x|)^3`;
* if $`n` is smaller (but at least $`3`), $`|x|` lies in an interval on which the concave function
  $`|v|^3 t - (16 + t)^3` is positive at both ends.

Certified rational bounds on $`\pi`, $`e`, square roots and the exponential series turn both cases
into exact rational inequalities. The closest call is $`n = 163` against $`n = 162`, where the
two sides differ by about half a percent.

## Main results

* {forward}`TauCeti.ModularForm.mk_mem_of_j_eq_intCast_pow_three`: if
  $`\operatorname{Im} \tau = \sqrt{n} / 2` with $`n \ge 3` and $`j(\tau) = v^3` with
  $`v \in \{0, -32, -96, -960, -5280, -640320\}`, then $`(n, v)` is one of
  $`(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)`.
* {forward}`TauCeti.ModularForm.mem_of_j_eq_intCast_pow_three`: in particular
  $`n \in \{3, 11, 19, 43, 67, 163\}`.

## References

* H. M. Stark, _On the “gap” in a theorem of Heegner_, J. Number Theory 1 (1969), 16–27.
* D. A. Cox, _Primes of the Form x² + ny²_, §12 (Weber's functions and the singular values of
  $`\gamma_2`).
-/

public section

open Complex
open UpperHalfPlane hiding I
open scoped Real

namespace TauCeti.ModularForm

/-! ### Weber's cubic in norms -/

/-- If $`j(\tau) = v^3`, then Weber's cubic gives $`|g_0^{12} + 16|^3 = |v|^3 |g_0^{12}|`. -/
private theorem norm_siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three {τ : ℍ} {v : ℂ}
    (hj : j τ = v ^ 3) :
    ‖siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ ^ 3 =
      ‖v‖ ^ 3 * ‖siegelFunction ![0, 1 / 2] τ ^ 12‖ := by
  have h := congrArg norm (siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three τ)
  rwa [hj, norm_pow, norm_mul, norm_pow] at h

/-! ### Excluding imaginary parts that are too large or too small -/

/-- If $`j(\tau) = v^3` and $`|q| \le \alpha` with $`T = 4096 \alpha U` so small that
$`|v|^3 T < (16 - T)^3`, there is no such {lean}`τ`. Here {lean}`U` bounds the product factor
$`\left|\prod_{n \ge 1} (1 + q^n)\right|^{24}` through $`|q| \le \alpha'`. -/
private theorem false_of_norm_le {τ : ℍ} {v : ℂ} (hj : j τ = v ^ 3) {α α' U : ℝ}
    (hq : ‖cexp (2 * π * I * τ)‖ ≤ α) (hα' : 2 * α' < 1) (hq' : ‖cexp (2 * π * I * τ)‖ ≤ α')
    (hU : (1 + α' / (1 - 2 * α')) ^ 24 ≤ U) (hT : 4096 * α * U ≤ 16)
    (hcert : ‖v‖ ^ 3 * (4096 * α * U) < (16 - 4096 * α * U) ^ 3) : False := by
  set A := ‖cexp (2 * π * I * τ)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hU₀ : 0 ≤ U := (by positivity : (0 : ℝ) ≤ (1 + α' / (1 - 2 * α')) ^ 24).trans hU
  have hQ₀ : 0 ≤ A / (1 - 2 * A) := div_nonneg hA (by linarith)
  have hQ := div_le_div₀ (hA.trans hq') hq' (by linarith) (by linarith : 1 - 2 * α' ≤ 1 - 2 * A)
  have hP : (1 + A / (1 - 2 * A)) ^ 24 ≤ U := le_trans (by gcongr) hU
  have hx : ‖siegelFunction ![0, 1 / 2] τ ^ 12‖ ≤ 4096 * A * U :=
    (norm_siegelFunction_zero_half_pow_twelve_le (by linarith)).trans (by gcongr)
  set t := ‖siegelFunction ![0, 1 / 2] τ ^ 12‖
  have ht : t ≤ 4096 * α * U := hx.trans (by gcongr)
  -- `16 - t ≤ |x + 16|`.
  have hlow : 16 - t ≤ ‖siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ := by
    have := norm_sub_norm_le (16 : ℂ) (-(siegelFunction ![0, 1 / 2] τ ^ 12))
    rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_ofNat] at this
    linarith
  have h := norm_siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three hj
  have h₁ : (16 - 4096 * α * U) ^ 3 ≤ (16 - t) ^ 3 := by gcongr
  have h₂ : (16 - t) ^ 3 ≤ ‖siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ ^ 3 := by
    gcongr
    linarith
  have h₃ : ‖v‖ ^ 3 * t ≤ ‖v‖ ^ 3 * (4096 * α * U) := by gcongr
  linarith

/-- If $`j(\tau) = v^3` and $`\beta \le |q| \le \alpha`, where $`|v|^3 t > (16 + t)^3` at both ends
of the resulting interval $`[4096 \beta L, 4096 \alpha U]` for $`|g_0^{12}|`, there is no such
{lean}`τ`. -/
private theorem false_of_le_norm {τ : ℍ} {v : ℂ} (hj : j τ = v ^ 3) {α β L U : ℝ}
    (hα : 3 * α < 1) (hq : ‖cexp (2 * π * I * τ)‖ ≤ α) (hβ : β ≤ ‖cexp (2 * π * I * τ)‖)
    (hβ₀ : 0 ≤ β) (hU : (1 + α / (1 - 2 * α)) ^ 24 ≤ U) (hL : L ≤ (1 - α / (1 - 2 * α)) ^ 24)
    (hL₀ : 0 ≤ L) (hcerta : (16 + 4096 * β * L) ^ 3 < ‖v‖ ^ 3 * (4096 * β * L))
    (hcertb : (16 + 4096 * α * U) ^ 3 < ‖v‖ ^ 3 * (4096 * α * U)) : False := by
  set A := ‖cexp (2 * π * I * τ)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hU₀ : 0 ≤ U := (by positivity : (0 : ℝ) ≤ (1 + α / (1 - 2 * α)) ^ 24).trans hU
  have hε : 0 ≤ 1 - α / (1 - 2 * α) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have hα₀ : 0 ≤ α := hA.trans hq
  have hQ₀ : 0 ≤ A / (1 - 2 * A) := div_nonneg hA (by linarith)
  have hQ := div_le_div₀ hα₀ hq (by linarith) (by linarith : 1 - 2 * α ≤ 1 - 2 * A)
  have hP : (1 + A / (1 - 2 * A)) ^ 24 ≤ U := le_trans (by gcongr) hU
  have hP' : L ≤ (1 - A / (1 - 2 * A)) ^ 24 := hL.trans (by gcongr)
  have hlo := le_norm_siegelFunction_zero_half_pow_twelve (by linarith)
  have hhi := norm_siegelFunction_zero_half_pow_twelve_le (by linarith)
  set t := ‖siegelFunction ![0, 1 / 2] τ ^ 12‖
  have ha : 4096 * β * L ≤ t := le_trans (by gcongr) hlo
  have hb : t ≤ 4096 * α * U := hhi.trans (by gcongr)
  -- The convex function `(16 + t)³ - |v|³ t` is negative at both ends of `[4096 β L, 4096 α U]`.
  have hf : ConvexOn ℝ (Set.Ici 0) fun t : ℝ ↦ (16 + t) ^ 3 - ‖v‖ ^ 3 * t := by
    refine ((((convexOn_pow 3).translate_right 16).subset (fun t ht ↦ ?_) (convex_Ici 0)).sub
      ((LinearMap.mul ℝ ℝ (‖v‖ ^ 3)).concaveOn (convex_Ici 0))).congr fun t _ ↦ ?_
    · rw [Set.mem_Ici] at ht
      rw [Set.mem_preimage, Set.mem_Ici]
      linarith
    · simp only [Pi.sub_apply, Function.comp_apply, LinearMap.mul_apply']
  have hmax := hf.le_max_of_mem_Icc (by positivity : (0 : ℝ) ≤ 4096 * β * L)
    (by positivity : (0 : ℝ) ≤ 4096 * α * U) ⟨ha, hb⟩
  have hlt : (16 + t) ^ 3 < ‖v‖ ^ 3 * t := by
    rw [le_max_iff] at hmax
    rcases hmax with h | h <;> linarith
  -- `|x + 16| ≤ 16 + t`.
  have hup : ‖siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ ≤ 16 + t := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_ofNat, add_comm]
  have h := norm_siegelFunction_zero_half_pow_twelve_add_sixteen_pow_three hj
  have h₁ : ‖siegelFunction ![0, 1 / 2] τ ^ 12 + 16‖ ^ 3 ≤ (16 + t) ^ 3 := by gcongr
  linarith

/-! ### The imaginary part from the value of {name}`j` -/

/-- $`|q| = e^{-\pi \sqrt{n}}` when $`\operatorname{Im} \tau = \sqrt{n} / 2`. -/
private theorem norm_exp_two_pi_I_eq {τ : ℍ} {n : ℕ} (hτ : τ.im = √n / 2) :
    ‖cexp (2 * π * I * τ)‖ = Real.exp (-(π * √n)) := by
  rw [Complex.norm_exp_two_pi_mul_I_mul, UpperHalfPlane.coe_im, hτ]
  ring_nf

/-- $`e^{-\pi \sqrt{m}} \le |q|` when $`\operatorname{Im} \tau = \sqrt{n} / 2` and $`n \le m`. -/
private theorem le_norm_exp_two_pi_I {τ : ℍ} {n m : ℕ} (hτ : τ.im = √n / 2) (h : n ≤ m) :
    Real.exp (-(π * √m)) ≤ ‖cexp (2 * π * I * τ)‖ := by
  rw [norm_exp_two_pi_I_eq hτ, Real.exp_le_exp, neg_le_neg_iff]
  gcongr

/-- For $`\operatorname{Im} \tau \ge \sqrt{3} / 2`, $`|q| \le 0.00434`. -/
private theorem norm_exp_two_pi_I_le_of_three_le {τ : ℍ} {n : ℕ} (hτ : τ.im = √n / 2)
    (hn : 3 ≤ n) : ‖cexp (2 * π * I * τ)‖ ≤ 0.00434 :=
  (((TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_le_iff (t := √3 / 2)).mpr
      (by rw [UpperHalfPlane.coe_im, hτ]; gcongr; exact_mod_cast hn)).trans_eq
    (by ring_nf)).trans <| exp_neg_pi_mul_sqrt_le (s := 1.73205) (c := 0.4413) 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- If $`j(\tau) = v^3` with $`\operatorname{Im} \tau = \sqrt{n} / 2` and the certificate at
$`\sqrt{m + 1}` holds, then $`n \le m`. -/
private theorem le_of_j_eq_pow_three {τ : ℍ} {n m m' : ℕ} {v : ℂ} (hτ : τ.im = √n / 2)
    (hj : j τ = v ^ 3) (hm : m + 1 = m') {α : ℝ} (hα : Real.exp (-(π * √m')) ≤ α)
    (hα₀ : α ≤ 0.002)
    (hcert : ‖v‖ ^ 3 * (4096 * α * 1.05) < (16 - 4096 * α * 1.05) ^ 3) : n ≤ m := by
  by_contra! h
  have hq := (((TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_le_iff (t := √m' / 2)).mpr
      (by rw [UpperHalfPlane.coe_im, hτ]; gcongr; exact_mod_cast (by omega : m' ≤ n))).trans_eq
    (by ring_nf)).trans hα
  exact false_of_norm_le hj hq (α' := 0.002) (by norm_num) (hq.trans hα₀) (by norm_num)
    (by linarith) hcert

/-- If $`j(\tau) = v^3` with $`\operatorname{Im} \tau = \sqrt{n} / 2`, $`n \ge 3`, and the
certificates at $`\sqrt{m - 1}` and at $`\sqrt{3}` hold, then $`m \le n`. -/
private theorem le_of_j_eq_pow_three' {τ : ℍ} {n m m' : ℕ} {v : ℂ} (hτ : τ.im = √n / 2)
    (hn : 3 ≤ n) (hj : j τ = v ^ 3) (hm : m' + 1 = m) {β : ℝ}
    (hβ : β ≤ Real.exp (-(π * √m'))) (hβ₀ : 0 ≤ β)
    (hcerta : (16 + 4096 * β * 0.89) ^ 3 < ‖v‖ ^ 3 * (4096 * β * 0.89))
    (hcertb : (16 + 4096 * 0.00434 * 1.111) ^ 3 < ‖v‖ ^ 3 * (4096 * 0.00434 * 1.111)) :
    m ≤ n := by
  by_contra! h
  exact false_of_le_norm hj (by norm_num) (norm_exp_two_pi_I_le_of_three_le hτ hn)
    (hβ.trans (le_norm_exp_two_pi_I hτ (by omega))) hβ₀ (by norm_num) (by norm_num) (by norm_num)
    hcerta hcertb

/-- *Recovering the discriminant from a singular value of {name}`j`.* Let {lean}`τ` be a point of
the upper half-plane with $`\operatorname{Im} \tau = \sqrt{n} / 2` for a natural number $`n \ge 3`,
such as the CM point of an imaginary quadratic field of discriminant $`-n`. If $`j(\tau) = v^3` with
$`v \in \{0, -32, -96, -960, -5280, -640320\}`, then $`(n, v)` is one of
$`(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)`. -/
theorem mk_mem_of_j_eq_intCast_pow_three {τ : ℍ} {n : ℕ} (hn : 3 ≤ n) (hτ : τ.im = √n / 2)
    {v : ℤ} (hv : v ∈ ({0, -32, -96, -960, -5280, -640320} : Finset ℤ))
    (hj : j τ = (v : ℂ) ^ 3) :
    (n, v) ∈ ({(3, 0), (11, -32), (19, -96), (43, -960), (67, -5280), (163, -640320)} :
      Finset (ℕ × ℤ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · -- `v = 0`: `n = 3`.
    obtain rfl : n = 3 := by
      refine le_antisymm (le_of_j_eq_pow_three (m := 3) (m' := 4) (α := 1.88e-3) hτ hj rfl
        (exp_neg_pi_mul_sqrt_le (s := 2) (c := 0.2831) 6 ?_ ?_ ?_ ?_ ?_) ?_ ?_) hn <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    simp
  · -- `v = -32`: `n = 11`.
    obtain rfl : n = 11 := by
      refine le_antisymm (le_of_j_eq_pow_three (m := 11) (m' := 12) (α := 1.89e-5) hτ hj rfl
        (exp_neg_pi_mul_sqrt_le (s := 3.464101) (c := 0.8827) 10 ?_ ?_ ?_ ?_ ?_) ?_ ?_)
        (le_of_j_eq_pow_three' (m := 11) (m' := 10) (β := 4.84e-5) hτ hn hj rfl
          (le_exp_neg_pi_mul_sqrt (s := 3.162278) (d := 0.0654) 10 ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    simp
  · -- `v = -96`: `n = 19`.
    obtain rfl : n = 19 := by
      refine le_antisymm (le_of_j_eq_pow_three (m := 19) (m' := 20) (α := 7.92e-7) hτ hj rfl
        (exp_neg_pi_mul_sqrt_le (s := 4.472135) (c := 0.0496) 14 ?_ ?_ ?_ ?_ ?_) ?_ ?_)
        (le_of_j_eq_pow_three' (m := 19) (m' := 18) (β := 1.62e-6) hτ hn hj rfl
          (le_exp_neg_pi_mul_sqrt (s := 4.242641) (d := 0.6713) 14 ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    simp
  · -- `v = -960`: `n = 43`.
    obtain rfl : n = 43 := by
      refine le_antisymm (le_of_j_eq_pow_three (m := 43) (m' := 44) (α := 8.92e-10) hτ hj rfl
        (exp_neg_pi_mul_sqrt_le (s := 6.633249) (c := 0.8389) 20 ?_ ?_ ?_ ?_ ?_) ?_ ?_)
        (le_of_j_eq_pow_three' (m := 43) (m' := 42) (β := 1.43e-9) hτ hn hj rfl
          (le_exp_neg_pi_mul_sqrt (s := 6.480741) (d := 0.6401) 21 ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    simp
  · -- `v = -5280`: `n = 67`.
    obtain rfl : n = 67 := by
      refine le_antisymm (le_of_j_eq_pow_three (m := 67) (m' := 68) (α := 5.62e-12) hτ hj rfl
        (exp_neg_pi_mul_sqrt_le (s := 8.246211) (c := 0.9062) 25 ?_ ?_ ?_ ?_ ?_) ?_ ?_)
        (le_of_j_eq_pow_three' (m := 67) (m' := 66) (β := 8.23e-12) hτ hn hj rfl
          (le_exp_neg_pi_mul_sqrt (s := 8.124039) (d := 0.4775) 26 ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    simp
  · -- `v = -640320`: `n = 163`.
    obtain rfl : n = 163 := by
      refine le_antisymm (le_of_j_eq_pow_three (m := 163) (m' := 164) (α := 3.38e-18) hτ hj rfl
        (exp_neg_pi_mul_sqrt_le (s := 12.806248) (c := 0.232) 40 ?_ ?_ ?_ ?_ ?_) ?_ ?_)
        (le_of_j_eq_pow_three' (m := 163) (m' := 162) (β := 4.30e-18) hτ hn hj rfl
          (le_exp_neg_pi_mul_sqrt (s := 12.727923) (d := 0.014) 40 ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_) <;>
      norm_num [Finset.sum_range_succ, Nat.factorial]
    simp

/-- *The six singular values of {name}`j` determine the discriminant.* If
$`\operatorname{Im} \tau = \sqrt{n} / 2` with $`n \ge 3` and $`j(\tau) = v^3` with
$`v \in \{0, -32, -96, -960, -5280, -640320\}`, then $`n \in \{3, 11, 19, 43, 67, 163\}`. -/
theorem mem_of_j_eq_intCast_pow_three {τ : ℍ} {n : ℕ} (hn : 3 ≤ n) (hτ : τ.im = √n / 2)
    {v : ℤ} (hv : v ∈ ({0, -32, -96, -960, -5280, -640320} : Finset ℤ))
    (hj : j τ = (v : ℂ) ^ 3) : n ∈ ({3, 11, 19, 43, 67, 163} : Finset ℕ) := by
  have h := mk_mem_of_j_eq_intCast_pow_three hn hτ hv hj
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  omega

end TauCeti.ModularForm
