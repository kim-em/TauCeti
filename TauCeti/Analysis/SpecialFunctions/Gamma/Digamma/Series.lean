/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import scripts.DocRoles

set_option doc.verso true

/-!
# Series summed by the digamma function

Gauss' series $`\psi(s) + \gamma = \sum_n (1 / (n + 1) - 1 / (s + n))`
({name}`Complex.digamma_eq_gaussSeries`) sums three families of series in closed form by the digamma
function {forward_lean}`ψ = Complex.digamma`.

* *Rational functions.* If $`\sum_k A_k = 0` and no $`a_k` is a nonnegative integer, then
  $`\sum_n \sum_k A_k / (n - a_k) = -\sum_k A_k \psi(-a_k)`, the series converging absolutely.
  This sums $`\sum_n P(n) / Q(n)` when $`\deg Q \ge \deg P + 2` and $`Q` has simple roots off
  $`\{0, 1, 2, \ldots\}`, with $`A_k` the residues of $`P / Q` (Duverney, (2.34)).
* *The alternating series.* Away from the poles $`z = 0, -1, -2, \ldots`, the partial sums of
  $`2 \sum_k (-1)^k / (k + z)` converge to $`\psi((z + 1) / 2) - \psi(z / 2)` (DLMF 5.7.7). The
  series converges only conditionally; its consecutive pairs of terms are the differences of the
  terms of Gauss' series at $`(z + 1) / 2` and at $`z / 2`.
* *The imaginary axis.* For real $`y`,
  $`\operatorname{Im} \psi(1 + i y) = \sum_{k \ge 1} y / (k^2 + y^2)` (DLMF 5.7.8), the imaginary
  part of Gauss' series at $`1 + i y`.

## Main results

* {forward}`Complex.hasSum_sum_div_sub`:
  $`\sum_n \sum_k A_k / (n - a_k) = -\sum_k A_k \psi(-a_k)` when $`\sum_k A_k = 0`.
* {forward}`Complex.tendsto_digamma_half_sub`: the partial sums of $`2 \sum_k (-1)^k / (k + z)`
  tend to $`\psi((z + 1) / 2) - \psi(z / 2)`.
* {forward}`Complex.hasSum_im_digamma_one_add_mul_I`:
  $`\sum_{k \ge 0} y / ((k + 1)^2 + y^2) = \operatorname{Im} \psi(1 + i y)`.

The first two results are adapted from
{forward (full := Complex.hasSum_sum_div_sub)}`hasSum_sum_div_sub` and
the alternating-series lemma in the Gamma rational-series file of B. Braams, lean-DLMF,
{url}`https://github.com/bjbraams/lean-DLMF`, whose Gamma series-expansions file also states
the third through the cotangent series; here it is read off Gauss' series directly.

## References

* D. Duverney, _An Introduction to Hypergeometric Functions_, Birkhäuser, 2024, Ch. 2, §2.2,
  (2.34), p. 34, and (2.36), p. 35.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, Example 3.1, p. 56, and (3.14), p. 56.
* [NIST DLMF, equation 5.7.7](https://dlmf.nist.gov/5.7.E7).
* [NIST DLMF, equation 5.7.8](https://dlmf.nist.gov/5.7.E8).
-/

public section

open Filter Finset Topology

namespace Complex

/-- *Series of rational functions summed by the digamma function* (Duverney, (2.34)): if
$`\sum_k A_k = 0` and no $`a_k` is a nonnegative integer, then $`\sum_n \sum_k A_k / (n - a_k)`
converges absolutely to $`-\sum_k A_k \psi(-a_k)`. -/
theorem hasSum_sum_div_sub {ι : Type*} [Fintype ι] (a A : ι → ℂ) (hA : ∑ k, A k = 0)
    (ha : ∀ k, ∀ n : ℕ, a k ≠ n) :
    HasSum (fun n : ℕ ↦ ∑ k, A k / (n - a k)) (-∑ k, A k * digamma (-a k)) := by
  have hpole (k : ι) : ∀ m : ℕ, -a k ≠ -(m : ℂ) := fun m h ↦ ha k m (neg_inj.mp h)
  have h := (hasSum_sum (s := univ) fun k _ ↦
    (hasSum_gaussSeries (hpole k)).mul_left (A k)).neg
  -- The terms `Aₖ / (n + 1)` and `Aₖ γ` drop out because $`\sum_k A_k = 0`.
  convert h using 1
  · ext n
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hA, zero_mul, zero_sub, neg_neg]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_one_div, neg_add_eq_sub]
  · simp only [mul_add, sum_add_distrib, ← sum_mul, hA, zero_mul, add_zero]

/-- Gauss' series at $`(z + 1) / 2` minus Gauss' series at $`z / 2`, written as the series of the
consecutive pairs of terms of $`2 \sum_k (-1)^k / (k + z)`. -/
private theorem hasSum_two_mul_neg_one_pow_div_add_pair {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    HasSum (fun n : ℕ ↦ 2 * (-1) ^ (2 * n) / ((2 * n : ℕ) + z) +
        2 * (-1) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) + z))
      (digamma ((z + 1) / 2) - digamma (z / 2)) := by
  have h1 : ∀ m : ℕ, (z + 1) / 2 ≠ -(m : ℂ) := fun m h ↦ hz (2 * m + 1) (by
    push_cast
    linear_combination 2 * h)
  have h0 : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := fun m h ↦ hz (2 * m) (by
    push_cast
    linear_combination 2 * h)
  convert (hasSum_gaussSeries h1).sub (hasSum_gaussSeries h0) using 1
  · ext n
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast
    field_simp
    ring
  · ring

/-- *The alternating series of DLMF 5.7.7*: away from the poles $`z = 0, -1, -2, \ldots`, the
partial sums of $`2 \sum_k (-1)^k / (k + z)` converge to $`\psi((z + 1) / 2) - \psi(z / 2)`. The
series converges only conditionally. -/
theorem tendsto_digamma_half_sub {z : ℂ} (hz : ∀ m : ℕ, z ≠ -m) :
    Tendsto (fun N : ℕ ↦ 2 * ∑ k ∈ range N, (-1) ^ k / (k + z)) atTop
      (𝓝 (digamma ((z + 1) / 2) - digamma (z / 2))) := by
  have hterm : Tendsto (fun k : ℕ ↦ 2 * (-1) ^ (2 * k) / (((2 * k : ℕ) : ℂ) + z)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_id.const_mul_atTop' two_pos
    have hk : Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℂ) + z) atTop (Bornology.cobounded ℂ) :=
      (tendsto_add_const_cobounded z).comp (tendsto_natCast_atTop_cobounded.comp h2)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [norm_div, norm_pow, norm_neg, norm_one, div_eq_mul_inv, norm_inv] using
      (tendsto_inv₀_cobounded.comp hk).norm.const_mul 2
  simp only [mul_sum, ← mul_div_assoc]
  exact (hasSum_two_mul_neg_one_pow_div_add_pair hz).tendsto_sum_nat.sum_range_of_even_add_odd hterm

/-- *The imaginary part of $`\psi` on the line $`1 + i \mathbb{R}`* (DLMF 5.7.8): for every real
{lean}`y`, $`\sum_{k \ge 0} y / ((k + 1)^2 + y^2) = \operatorname{Im} \psi(1 + i y)`. -/
theorem hasSum_im_digamma_one_add_mul_I (y : ℝ) :
    HasSum (fun k : ℕ ↦ y / (((k : ℝ) + 1) ^ 2 + y ^ 2)) (digamma (1 + I * y)).im := by
  have hs : ∀ m : ℕ, 1 + I * y ≠ -(m : ℂ) := ne_neg_natCast_of_re_pos (by simp)
  convert hasSum_im (hasSum_gaussSeries hs) using 1
  · ext k
    simp only [one_div, sub_im, inv_im, add_im, natCast_im, one_im, add_zero, neg_zero,
      normSq_apply, add_re, natCast_re, one_re, mul_zero, zero_div, mul_im, I_re, ofReal_im,
      I_im, ofReal_re, one_mul, zero_add, mul_re, zero_mul, sub_self, zero_sub]
    ring
  · simp

end Complex
