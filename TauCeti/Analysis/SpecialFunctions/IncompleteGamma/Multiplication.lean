/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplication theorem of the lower incomplete Gamma function

The multiplication theorem DLMF 8.15.1,
$`\gamma(a, \lambda x) = \lambda^a \sum_k \gamma(a + k, x) (1 - \lambda)^k / k!`. It follows from
its entire counterpart for Tricomi's function $`\gamma^*`
({name}`Complex.hasSum_tricomiIncompleteGamma_mul`), the Taylor expansion of the entire function
$`\gamma\cdot(a, \cdot)`, through $`\gamma(a, z) = \Gamma(a) z^a \gamma^*(a, z)`.

## Main results

* {forward}`Complex.hasSum_lowerIncompleteGamma_add_natCast_mul_pow`: the series without the factor
  $`\lambda^a`,
  $`\sum_k \gamma(a + k, z) (1 - \lambda)^k / k! = \Gamma(a) z^a \gamma^*(a, \lambda z)` for
  $`a \notin -\mathbb{N}` and complex $`z`, $`\lambda`;
* {forward}`Complex.summable_lowerIncompleteGamma_add_natCast_mul_pow`: that series converges for
  every complex $`a`, $`z` and $`\lambda`;
* {forward}`Complex.hasSum_lowerIncompleteGamma_mul`: a formulation of *DLMF 8.15.1* with Mathlib's
  principal power, $`\gamma(a, \lambda z) = \lambda^a \sum_k \gamma(a + k, z) (1 - \lambda)^k / k!`
  for $`a \notin -\mathbb{N}` and complex $`\lambda`, $`z` with
  $`\arg \lambda + \arg z \in (-\pi, \pi]`;
* {forward}`Complex.hasSum_lowerIncompleteGamma_mul_ofReal`: the same for real $`x \ge 0` in place
  of $`z` and every complex $`\lambda`.

## Implementation notes

The multiplier $`\lambda` of DLMF is the variable $`t` here, since $`\lambda` is reserved in Lean.
DLMF states 8.15.1 for $`\lambda` in the slit plane and $`x > 0`. The statements here use Mathlib's
principal power {name}`Complex.cpow`, which takes the argument $`\pi` on the negative reals and
assigns $`0^a = 0` for $`a \ne 0`. With it the identity holds whenever
$`(\lambda z)^a = \lambda^a z^a`, which is the case when $`\arg \lambda + \arg z \in (-\pi, \pi]`
({name}`Complex.mul_cpow`), in particular for every complex $`\lambda` and real $`z = x \ge 0`; the
series converges for every $`\lambda` because $`\gamma\cdot(a, \cdot)` is entire. At $`\lambda = 0`,
$`z = 0` or $`x = 0` the values of both sides are those given by this convention for the power.

The hypothesis $`a \notin -\mathbb{N}` cannot be dropped: at $`a = 0`, $`x = 1` and $`\lambda = 1/2`
the left side is $`\gamma(0, 1/2)`, Mathlib's junk value $`0` at a pole of $`\Gamma`, while every
term of the right side $`(1/2)^0 \sum_k \gamma(k, 1) (1/2)^k / k!` is nonnegative and the terms with
$`k \ge 1` are positive.

## References

* NIST Digital Library of Mathematical Functions, §8.15, {url}`https://dlmf.nist.gov/8.15`.

The proof follows lean-DLMF's multiplication theorem for the lower incomplete Gamma function (file
[DLMF/IncompleteGamma/IntegralTransforms.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/IncompleteGamma/IntegralTransforms.lean)
of {url}`https://github.com/bjbraams/lean-DLMF`), the Taylor expansion of $`\gamma\cdot(a, \cdot)`,
restated with principal powers in place of lean-DLMF's logarithmic coordinates.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- The series of DLMF 8.15.1 without the factor $`t^a`:
$`\sum_k \gamma(a + k, z) (1 - t)^k / k! = \Gamma(a) z^a \gamma^*(a, tz)` for
$`a \notin -\mathbb{N}` and every complex {lean}`z` and {lean}`t`, including $`t = 0`, where the sum
is $`\Gamma(a) z^a / \Gamma(a + 1)`. The power is Mathlib's principal power {name}`Complex.cpow`; at
$`z = 0` both sides are $`0`, as $`0^a = 0` for $`a \ne 0`. -/
theorem hasSum_lowerIncompleteGamma_add_natCast_mul_pow {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m)
    (z t : ℂ) :
    HasSum (fun k : ℕ => lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k !)
      (Gamma a * z ^ a * tricomiIncompleteGamma a (t * z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [zero_cpow (by simpa using ha 0)]
  refine ((hasSum_tricomiIncompleteGamma_mul a z t).mul_left (Gamma a * z ^ a)).congr_fun
    fun k => ?_
  rw [lowerIncompleteGamma_def, regularizedGamma_def,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul ha, cpow_add _ _ hz, cpow_natCast]
  ring

/-- The series $`\sum_k \gamma(a + k, z) (1 - t)^k / k!` of DLMF 8.15.1 converges absolutely for
every complex {lean}`a`, {lean}`z` and {lean}`t`, also at the poles $`a = -n`, where the terms with
$`k \le n` vanish. -/
theorem summable_lowerIncompleteGamma_add_natCast_mul_pow (a z t : ℂ) :
    Summable fun k : ℕ => lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k ! := by
  -- Shift the index past the poles, to the parameter `a + N` with positive real part.
  obtain ⟨N, hN⟩ := exists_nat_gt (-a.re)
  have hre : 0 < (a + N).re := by
    rw [add_re, natCast_re]
    linarith
  rw [← summable_nat_add_iff N]
  have hs := summable_norm_iff.mpr
    (hasSum_lowerIncompleteGamma_add_natCast_mul_pow (ne_neg_natCast_of_re_pos hre) z t).summable
  refine (hs.mul_left ‖(1 - t) ^ N‖).of_norm_bounded fun k => ?_
  have hk : a + ((k + N : ℕ) : ℂ) = a + N + k := by push_cast; ring
  have hf : ((k ! : ℕ) : ℝ) ≤ ((k + N)! : ℕ) := by exact_mod_cast Nat.factorial_le (by omega)
  simp only [hk, pow_add, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  -- Both sides are `‖1 - t‖ ^ N ‖γ(a + N + k, z)‖ ‖1 - t‖ ^ k` over a factorial.
  calc _ = ‖1 - t‖ ^ N * (‖lowerIncompleteGamma (a + N + k) z‖ * ‖1 - t‖ ^ k / ((k + N)! : ℕ)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hf) (by positivity)

/-- A formulation of *DLMF 8.15.1*, the multiplication theorem for the lower incomplete Gamma
function, with Mathlib's principal power:
$`\gamma(a, tz) = t^a \sum_k \gamma(a + k, z) (1 - t)^k / k!` for $`a \notin -\mathbb{N}` and
complex {lean}`t` (DLMF's $`\lambda`) and {lean}`z` with $`\arg t + \arg z \in (-\pi, \pi]`, the
condition under which $`(tz)^a = t^a z^a`. At $`t = 0` or $`z = 0` both sides take the values given
by $`0^a = 0` for $`a \ne 0`. -/
theorem hasSum_lowerIncompleteGamma_mul {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {z t : ℂ}
    (h : t.arg + z.arg ∈ Set.Ioc (-Real.pi) Real.pi) :
    HasSum (fun k : ℕ => t ^ a * lowerIncompleteGamma (a + k) z * (1 - t) ^ k / k !)
      (lowerIncompleteGamma a (t * z)) := by
  rw [lowerIncompleteGamma_def, regularizedGamma_def, mul_cpow h]
  convert (hasSum_lowerIncompleteGamma_add_natCast_mul_pow ha z t).mul_left (t ^ a) using 1
  · ext k
    ring
  · ring

/-- *DLMF 8.15.1* at a real argument: $`\gamma(a, tx) = t^a \sum_k \gamma(a + k, x) (1 - t)^k / k!`
with the principal power $`t^a`, for $`a \notin -\mathbb{N}`, real $`x \ge 0` and every complex
{lean}`t` (DLMF's $`\lambda`). -/
theorem hasSum_lowerIncompleteGamma_mul_ofReal {a : ℂ} (ha : ∀ m : ℕ, a ≠ -m) {x : ℝ}
    (hx : 0 ≤ x) (t : ℂ) :
    HasSum (fun k : ℕ => t ^ a * lowerIncompleteGamma (a + k) x * (1 - t) ^ k / k !)
      (lowerIncompleteGamma a (t * x)) :=
  hasSum_lowerIncompleteGamma_mul ha <| by
    rw [arg_ofReal_of_nonneg hx, add_zero]
    exact arg_mem_Ioc t

end Complex
