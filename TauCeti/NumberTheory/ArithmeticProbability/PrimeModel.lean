/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Choose.Multinomial
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field

set_option doc.verso true

/-!
# The finite centered prime model

In the independent model of divisibility by a finite set $`P` of primes, the events $`p \mid n`
become independent events of probability $`u_p = 1 / p`. The centered indicator
$`1_{p \mid n} - u_p` then has $`e`-th moment

  $`\nu_p(e) = u_p (1 - u_p)^e + (1 - u_p) (-u_p)^e`,

the $`e`-th central moment of a Bernoulli variable of mean $`u_p`, and the model $`k`-th moment of
the weighted sum $`\sum_{p \in P} a(p) (1_{p \mid n} - u_p)` is

  $`M_k = \sum_{t : \operatorname{Fin}(k) \to P} \left(\prod_j a(t(j))\right) \prod_{p \in \operatorname{image}(t)} \nu_p(\#\{j \mid t(j) = p\})`.

This is the model moment against which
{name (scope := "TauCeti.NumberTheory.ArithmeticProbability.Moments")}`ArithmeticFunction.abs_integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_sub_le`
compares the moments of
{name (scope := "TauCeti.NumberTheory.ArithmeticProbability.Moments")}`ArithmeticFunction.primeDivisibilitySum`
applied to $`P` and $`a` under the uniform probability measure on $`\{1, \ldots, N\}`. This file
records the two facts about the model that the comparison with Gaussian moments, in the method of
moments for the Erdős–Kac theorem, starts from. Write $`v_p = u_p (1 - u_p)` for the variance.

* The local factors are bounded: $`0 \le \nu_p(e)` for every natural $`p` and $`e`, and
  $`\nu_p(e) \le v_p` for $`e \ne 0`. Both are first proved for a parameter $`u` in a linearly
  ordered commutative ring, the first for $`0 \le u \le 1 - u` and the second for $`0 \le u \le 1`.
  The first needs $`u \le 1 / 2`, since $`\nu(3) = u (1 - u) (1 - 2 u)`; this holds for $`u = 1 / p`
  unless $`p = 1`, where $`\nu_1(e) = 0^e` directly. The second fails at $`e = 0`, where
  $`\nu_p(0) = 1`.
* The model moment is a multinomial sum over multiplicity vectors:
  $`M_k = \sum_{\alpha \in \operatorname{piAntidiag}(P, k)} \operatorname{multinomial}(P, \alpha) \prod_{p \in P} a(p)^{\alpha(p)} \nu_p(\alpha(p))`.

Since $`\nu_p(1) = 0`, a multiplicity vector with an entry equal to $`1` contributes nothing to the
second form. Among the others, the paired vectors, whose nonzero entries all equal $`2`, give the
Gaussian moments, and the local bounds control the rest. Neither statement assumes $`P` to consist
of primes.

## References

* A. Granville and K. Soundararajan, _Sieving and the Erdős–Kac theorem_, in Equidistribution in
  Number Theory, An Introduction, Springer (2007), 15–27, proof of Proposition 2.
-/

public section

open Finset

namespace TauCeti

namespace Probability

section Bounds

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {u : R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The centered Bernoulli moment of positive order $`j + 1` factors through the variance
$`u(1 - u)`. -/
private lemma mul_one_sub_pow_succ_add_one_sub_mul_neg_pow_succ (u : R) (j : ℕ) :
    u * (1 - u) ^ (j + 1) + (1 - u) * (-u) ^ (j + 1) =
      u * (1 - u) * ((1 - u) ^ j - (-u) ^ j) := by
  ring

/-- The {lean}`e`-th central moment $`u (1 - u)^e + (1 - u) (-u)^e` of a Bernoulli variable of mean
{lean}`u` is nonnegative when $`0 \le u \le 1 - u`. -/
theorem mul_one_sub_pow_add_one_sub_mul_neg_pow_nonneg (h0 : 0 ≤ u) (hu : u ≤ 1 - u) (e : ℕ) :
    0 ≤ u * (1 - u) ^ e + (1 - u) * (-u) ^ e := by
  rcases e with _ | j
  · simp
  rw [mul_one_sub_pow_succ_add_one_sub_mul_neg_pow_succ]
  refine mul_nonneg (mul_nonneg h0 (h0.trans hu)) (sub_nonneg.2 ?_)
  calc (-u) ^ j ≤ |(-u) ^ j| := le_abs_self _
    _ = u ^ j := by rw [abs_pow, abs_neg, abs_of_nonneg h0]
    _ ≤ (1 - u) ^ j := pow_le_pow_left₀ h0 hu j

/-- For $`0 \le u \le 1`, the {lean}`e`-th central moment $`u (1 - u)^e + (1 - u) (-u)^e` of a
Bernoulli variable of mean {lean}`u` and positive order {lean}`e` is at most its variance
$`u(1 - u)`. -/
theorem mul_one_sub_pow_add_one_sub_mul_neg_pow_le (h0 : 0 ≤ u) (h1 : u ≤ 1) {e : ℕ}
    (he : e ≠ 0) : u * (1 - u) ^ e + (1 - u) * (-u) ^ e ≤ u * (1 - u) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [mul_one_sub_pow_succ_add_one_sub_mul_neg_pow_succ]
  have h1' : 0 ≤ 1 - u := sub_nonneg.2 h1
  refine mul_le_of_le_one_right (mul_nonneg h0 h1') ?_
  rcases j with _ | j
  · simp
  have ha : (1 - u) ^ (j + 1) ≤ 1 - u := pow_le_of_le_one h1' (by linarith) j.succ_ne_zero
  have hb : -(-u) ^ (j + 1) ≤ u :=
    calc -(-u) ^ (j + 1) ≤ |(-u) ^ (j + 1)| := neg_le_abs _
      _ = u ^ (j + 1) := by rw [abs_pow, abs_neg, abs_of_nonneg h0]
      _ ≤ u := pow_le_of_le_one h0 h1 j.succ_ne_zero
  linarith

end Bounds

/-- For every natural {lean}`p` and {lean}`e`, the model moment
$`\nu_p(e) = (1 / p) (1 - 1 / p)^e + (1 - 1 / p) (-1 / p)^e` of the centered indicator of
divisibility by {lean}`p` is nonnegative. -/
theorem inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_nonneg (p e : ℕ) :
    0 ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ e + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ e := by
  rcases eq_or_ne p 1 with rfl | hp
  · simp
  refine mul_one_sub_pow_add_one_sub_mul_neg_pow_nonneg (by positivity) ?_ e
  -- Since `p ≠ 1`, either `p = 0` and `1 / p = 0`, or `p ≥ 2` and `1 / p ≤ 1 / 2`.
  rcases Nat.lt_or_ge p 2 with hp2 | hp2
  · obtain rfl : p = 0 := by omega
    norm_num
  · have : (p : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
    linarith

/-- For every natural {lean}`p` and positive {lean}`e`, the model moment
$`\nu_p(e) = (1 / p) (1 - 1 / p)^e + (1 - 1 / p) (-1 / p)^e` of the centered indicator of
divisibility by {lean}`p` is at most the model variance $`(1 / p) (1 - 1 / p)`. -/
theorem inv_mul_one_sub_inv_pow_add_one_sub_inv_mul_neg_inv_pow_le (p : ℕ) {e : ℕ} (he : e ≠ 0) :
    (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ e + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ e ≤
      (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) :=
  mul_one_sub_pow_add_one_sub_mul_neg_pow_le (by positivity) (Nat.cast_inv_le_one p) he

/-- The weighted model {lean}`k`-th moment
$`M_k = \sum_{t : \operatorname{Fin}(k) \to P} \left(\prod_j a(t(j))\right) \prod_{p \in \operatorname{image}(t)} \nu_p(\#\{j \mid t(j) = p\})`,
where $`\nu_p(e) = (1 / p) (1 - 1 / p)^e + (1 - 1 / p) (-1 / p)^e`, is the multinomial sum
$`\sum_{\alpha \in \operatorname{piAntidiag}(P, k)} \operatorname{multinomial}(P, \alpha) \prod_{p \in P} a(p)^{\alpha(p)} \nu_p(\alpha(p))`
over the multiplicity vectors $`\alpha` of total {lean}`k` supported on {lean}`P`. -/
theorem sum_piFinset_prod_mul_prod_image_eq_sum_piAntidiag (P : Finset ℕ) (a : ℕ → ℝ) (k : ℕ) :
    ∑ t ∈ Fintype.piFinset fun _ : Fin k => P, (∏ j, a (t j)) *
        ∏ p ∈ univ.image t, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ #{j | t j = p} +
          (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ #{j | t j = p}) =
      ∑ α ∈ P.piAntidiag k, Nat.multinomial P α * ∏ p ∈ P, a p ^ α p *
        ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) := by
  rw [← Finset.sum_piFinset_prod_card_filter_eq_sum_piAntidiag P fun p e => a p ^ e *
    ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ e + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ e)]
  refine sum_congr rfl fun t ht => ?_
  have hsub : univ.image t ⊆ P := image_subset_iff.2 fun j _ => Fintype.mem_piFinset.1 ht j
  -- Multiplicity zero contributes the factor `ν_p(0) = 1`, so the product over the values of `t`
  -- extends to all of `P`.
  rw [prod_mul_distrib, prod_subset hsub fun p _ hp => ?_]
  · rw [← prod_fiberwise_of_maps_to' fun j _ => Fintype.mem_piFinset.1 ht j]
    simp only [prod_const]
  · have : #{j | t j = p} = 0 := by
      simp only [card_eq_zero, filter_eq_empty_iff]
      exact fun j _ hj => hp (hj ▸ mem_image_of_mem t (mem_univ j))
    simp [this]

end Probability

end TauCeti
