/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.NumberTheory.ArithmeticProbability.Divisibility
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Data.Nat.Factorization.FilterPowDvd
import TauCeti.NumberTheory.ArithmeticFunction.RepeatedFactors
import TauCeti.NumberTheory.ArithmeticProbability.Patterns
import scripts.DocRoles

set_option doc.verso true

/-!
# Repeated prime factors of a uniform positive integer

For $`m : \mathbb{N}` put $`N = m + 1` and let
$`\mu_N = \operatorname{empiricalMeasure}(\cdot + 1, m)` be the uniform probability measure on
$`\{1, \ldots, N\}`. Put $`D(n) = \Omega n - \omega n`, with casts to $`\mathbb{R}` before the
subtraction. Here $`D` is a local expression and not a new definition.

The finite prime-power expansion of $`D` gives the exact mean
$`\int D \, d\mu_N = \sum_{p \le N \text{ prime}} \sum_{2 \le j \le N} \lfloor N / p^j \rfloor / N`.
Each inner sum is at most $`1 / (p(p - 1)) = 1 / (p - 1) - 1 / p`, and the telescoping sum over
$`2 \le r \le N` gives the uniform bound $`0 \le \int D \, d\mu_N \le 1 - 1 / N`. No infinite series
is used.

The mean bound gives a tail bound $`\mu_N \{t \le D\} \le (1 - 1 / N) / t` for $`t > 0`, and an
$`L^1` bound $`\int |D / s| \, d\mu_N \le (1 - 1 / N) / s` for $`s \ge 0`. With the same center $`b`
and scale $`s`, put $`X = (\omega - b) / s` and $`Y = (\Omega - b) / s`. For $`s \ge 0`,
$`\mu \{Y \le x\} \le \mu \{X \le x\}` holds for every finite measure $`\mu` on $`\mathbb{N}`. For
$`s \ge 0` and $`\delta > 0` the tail bound gives the opposite bound
$`\mu_N \{X \le x - \delta\} - (1 - 1 / N) / (s \delta) \le \mu_N \{Y \le x\}`. Both bounds are
finite inequalities: they need no continuity assumption and they are not a convergence theorem.

The second part of this file proves that $`D` has an exponential moment under $`\mu_N` bounded
independently of $`N`: $`\int \exp(\log(3 / 2) \cdot D) \, d\mu_N \le \exp 2`. The mean bound above
only gives the Markov tail; the exponential moment gives an exponential tail and bounds every fixed
moment of $`D`, with constants independent of $`N`.

The proof is a finite Euler product bound. For $`a \ge 1` and $`0 < n \le N`, the weight $`a^D(n)`
is the product over the primes $`p \le N` of $`a^{v_p(n) - 1}`, and each factor has the finite
geometric expansion $`1 + \sum_{2 \le j \le N} 1_{p^j \mid n} (a - 1) a^{j - 2}` into nonnegative
terms. Multiplying out, each term is a nonnegative weight times the indicator that the product of
the chosen prime powers divides $`n`, and that event has probability at most the reciprocal of the
product. Reassembling the product gives
$`\int a^D \, d\mu_N \le \prod_{p \le N \text{ prime}} \left(1 + \sum_{2 \le j \le N} (a - 1) a^{j - 2} / p^j\right)`.
No independence of the divisibility events is used, and no infinite product appears.

For $`a = 3 / 2` and $`p \ge 2` the local sum is at most $`2 / p^2`, by a geometric series with
ratio $`3 / (2 p) \le 3 / 4`. Since $`\sum_{p \ge 2} 1 / p^2 \le 1`, every such product is at most
$`\exp 2`. The base $`3 / 2` matters: at base $`2` the local ratio at $`p = 2` is $`1` and the local
sums are unbounded in $`N`.

## Main statements

All names are in the namespace TauCeti.Probability.

* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors)}`integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors`:
  the exact mean of $`D` under $`\mu_N`.
* {forward (full := TauCeti.Probability.integral_cardFactors_sub_cardDistinctFactors_nonneg)}`integral_cardFactors_sub_cardDistinctFactors_nonneg`:
  $`0 \le \int D \, d\mu`.
* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le)}`integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le`:
  $`\int D \, d\mu_N \le 1 - 1 / N`.
* {forward (full := TauCeti.Probability.empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le)}`empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le`:
  $`\mu_N \{t \le D\} \le (1 - 1 / N) / t` for $`t > 0`.
* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le)}`integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le`:
  $`\int |D / s| \, d\mu_N \le (1 - 1 / N) / s` for $`s \ge 0`.
* {forward (full := TauCeti.Probability.measureReal_cardFactors_sub_div_le_le)}`measureReal_cardFactors_sub_div_le_le`:
  $`\mu \{Y \le x\} \le \mu \{X \le x\}`.
* {forward (full := TauCeti.Probability.empiricalMeasure_add_one_real_cardDistinctFactors_sub_div_le_sub_le)}`empiricalMeasure_add_one_real_cardDistinctFactors_sub_div_le_sub_le`:
  $`\mu_N \{X \le x - \delta\} - (1 - 1 / N) / (s \delta) \le \mu_N \{Y \le x\}`.
* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod)}`integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod`:
  the finite Euler bound for $`\int a^D \, d\mu_N`, $`a \ge 1`.
* {forward (full := TauCeti.Probability.prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two)}`prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two`:
  the Euler products at $`a = 3 / 2` over any finite set of primes are at most $`\exp 2`.
* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le)}`integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le`:
  $`\int \exp(\log(3 / 2) \cdot D) \, d\mu_N \le \exp 2`.
* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le)}`integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le`:
  $`\int |D|^k \, d\mu_N \le \exp 2 \cdot k! / \log(3 / 2)^k`.
* {forward (full := TauCeti.Probability.empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le_exp)}`empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le_exp`:
  $`\mu_N \{u \le D\} \le \exp(2 - \log(3 / 2) \cdot u)` for every real $`u`.
* {forward (full := TauCeti.Probability.integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_pow_le)}`integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_pow_le`:
  $`\int |D / s|^k \, d\mu_N \le \exp 2 \cdot k! / (\log(3 / 2)^k \cdot s^k)` for $`s \ge 0`.

## References

* T. Tao, _254A, Notes 1: Elementary multiplicative number theory_, web exposition,
  23 November 2014, Section 4, including Exercise 46.
-/

public section

noncomputable section

open MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace TauCeti

namespace Probability

/-- The mean of $`\Omega n - \omega n` under the uniform probability measure on $`\{1, \ldots, N\}`
is $`\sum_{p \le N \text{ prime}} \sum_{2 \le j \le N} \lfloor N / p^j \rfloor / N`. -/
theorem integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors (m : ℕ) :
    ∫ n, ((Ω n : ℝ) - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ p ∈ (m + 1).primesLE, ∑ j ∈ Icc 2 (m + 1), ((m + 1) / p ^ j : ℕ) / (m + 1 : ℝ) := by
  have h (k : ℕ) (hk : k ∈ range (m + 1)) : (Ω (k + 1) : ℝ) - ω (k + 1) =
      ∑ p ∈ (m + 1).primesLE, ∑ j ∈ Icc 2 (m + 1), if p ^ j ∣ k + 1 then (1 : ℝ) else 0 :=
    natCast_cardFactors_sub_natCast_cardDistinctFactors_eq_sum_primesLE k.add_one_ne_zero
      (Nat.add_one_le_of_lt (mem_range.1 hk))
  rw [integral_empiricalMeasure_add_one, smul_eq_mul, sum_congr rfl h, sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_ite_dvd_add_one, inv_mul_eq_div]

/-- The mean of $`\Omega n - \omega n` is nonnegative under every measure on $`\mathbb{N}`. -/
theorem integral_cardFactors_sub_cardDistinctFactors_nonneg (μ : Measure ℕ) :
    0 ≤ ∫ n, ((Ω n : ℝ) - ω n) ∂μ :=
  integral_nonneg natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg

/-- For $`p \ge 2`, the sum over $`2 \le j \le N` of the probabilities that $`p^j` divides the
sample is at most $`1 / (p(p - 1)) = 1 / (p - 1) - 1 / p`. -/
private lemma sum_Icc_two_empiricalMeasure_add_one_real_pow_dvd_le (m : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∑ j ∈ Icc 2 (m + 1), (empiricalMeasure (· + 1) m : Measure ℕ).real {n | p ^ j ∣ n} ≤
      ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  -- the divisibility probability of `p ^ j` is at most `(1 / p) ^ j`
  calc _ ≤ ∑ j ∈ Ico 2 (m + 1 + 1), (p : ℝ)⁻¹ ^ j := by
        rw [Finset.Ico_add_one_right_eq_Icc]
        refine sum_le_sum fun j _ => ?_
        rw [inv_pow, ← Nat.cast_pow]
        exact empiricalMeasure_add_one_real_dvd_le_inv m _
    _ ≤ (p : ℝ)⁻¹ ^ 2 / (1 - (p : ℝ)⁻¹) :=
        geom_sum_Ico_le_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    _ = ((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹ := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring

/-- The mean of $`\Omega n - \omega n` under the uniform probability measure on $`\{1, \ldots, N\}`
is at most $`1 - 1 / N`. -/
theorem integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le (m : ℕ) :
    ∫ n, ((Ω n : ℝ) - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤ 1 - (m + 1 : ℝ)⁻¹ := by
  rw [integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors]
  calc _ ≤ ∑ p ∈ (m + 1).primesLE, (((p : ℝ) - 1)⁻¹ - (p : ℝ)⁻¹) := by
        refine sum_le_sum fun p hp => ?_
        simp_rw [← empiricalMeasure_add_one_real_dvd]
        exact sum_Icc_two_empiricalMeasure_add_one_real_pow_dvd_le m (Nat.two_le_of_mem_primesLE hp)
    _ ≤ ∑ r ∈ Ico 2 (m + 2), (((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun r hr _ => ?_
        · have := Nat.mem_primesLE.1 hp
          exact mem_Ico.2 ⟨this.2.two_le, by omega⟩
        · have : (2 : ℝ) ≤ r := by exact_mod_cast (mem_Ico.1 hr).1
          exact sub_nonneg.2 (inv_anti₀ (by linarith) (by linarith))
    _ = 1 - (m + 1 : ℝ)⁻¹ := by
        -- the sum telescopes: the term at `r` is `F r - F (r + 1)` with `F r = 1 / (r - 1)`
        have hF (r : ℕ) : ((r : ℝ) - 1)⁻¹ - (r : ℝ)⁻¹ =
            -(((r + 1 : ℕ) : ℝ) - 1)⁻¹ - -((r : ℝ) - 1)⁻¹ := by
          push_cast
          ring
        rw [sum_congr rfl fun r _ => hF r,
          sum_Ico_sub (fun r : ℕ => -((r : ℝ) - 1)⁻¹) (by omega : 2 ≤ m + 2)]
        push_cast
        ring

/-- *Tail bound for repeated prime factors.* Under the uniform probability measure on
$`\{1, \ldots, N\}`, the probability of $`t \le \Omega n - \omega n` is at most $`(1 - 1 / N) / t`
for $`t > 0`. -/
theorem empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le (m : ℕ) {t : ℝ}
    (ht : 0 < t) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | t ≤ (Ω n : ℝ) - ω n} ≤
      (1 - (m + 1 : ℝ)⁻¹) / t := by
  rw [le_div_iff₀' ht]
  exact (mul_meas_ge_le_integral_of_nonneg
    (.of_forall natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg)
    (integrable_empiricalMeasure _) t).trans
    (integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le m)

/-- Under the uniform probability measure on $`\{1, \ldots, N\}`, the mean of
$`|(\Omega n - \omega n) / s|` is at most $`(1 - 1 / N) / s` for $`s \ge 0`. -/
theorem integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_le (m : ℕ)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ n, |((Ω n : ℝ) - ω n) / s| ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      (1 - (m + 1 : ℝ)⁻¹) / s := by
  have h : (fun n => |((Ω n : ℝ) - ω n) / s|) = fun n => ((Ω n : ℝ) - ω n) / s :=
    funext fun n =>
      abs_of_nonneg (div_nonneg (natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg n) hs)
  rw [h, integral_div]
  exact div_le_div_of_nonneg_right
    (integral_empiricalMeasure_add_one_cardFactors_sub_cardDistinctFactors_le m) hs

/-- With the same center {lean}`b` and scale $`s \ge 0`, the event $`(\Omega n - b) / s \le x` is at
most as likely as the event $`(\omega n - b) / s \le x`, under every finite measure on
$`\mathbb{N}`. -/
theorem measureReal_cardFactors_sub_div_le_le (μ : Measure ℕ) [IsFiniteMeasure μ] {b s : ℝ}
    (hs : 0 ≤ s) (x : ℝ) :
    μ.real {n | ((Ω n : ℝ) - b) / s ≤ x} ≤ μ.real {n | ((ω n : ℝ) - b) / s ≤ x} :=
  measureReal_mono fun n (hn : ((Ω n : ℝ) - b) / s ≤ x) =>
    (div_le_div_of_nonneg_right (sub_le_sub_right
      (Nat.cast_le.2 (cardDistinctFactors_le_cardFactors n)) b) hs).trans hn

/-- *Finite ω-to-Ω distribution comparison.* With the same center {lean}`b`, a scale $`s \ge 0` and
$`\delta > 0`, under the uniform probability measure on $`\{1, \ldots, N\}`, the probability of
$`(\omega n - b) / s \le x - \delta`, minus $`(1 - 1 / N) / (s \delta)`, is at most the probability
of $`(\Omega n - b) / s \le x`. -/
theorem empiricalMeasure_add_one_real_cardDistinctFactors_sub_div_le_sub_le (m : ℕ) {b s δ : ℝ}
    (hs : 0 ≤ s) (hδ : 0 < δ) (x : ℝ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ((ω n : ℝ) - b) / s ≤ x - δ} -
        (1 - (m + 1 : ℝ)⁻¹) / (s * δ) ≤
      (empiricalMeasure (· + 1) m : Measure ℕ).real {n | ((Ω n : ℝ) - b) / s ≤ x} := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [div_zero, zero_mul, sub_zero]
    refine measureReal_mono fun _ hn => ?_
    rw [Set.mem_ofPred_eq] at hn ⊢
    linarith
  -- if `X n ≤ x - δ` and `x < Y n`, then `δ < Y n - X n = D(n) / s`
  have hsub : {n | ((ω n : ℝ) - b) / s ≤ x - δ} ⊆
      {n | ((Ω n : ℝ) - b) / s ≤ x} ∪ {n | s * δ ≤ (Ω n : ℝ) - ω n} := by
    intro n hn
    rw [Set.mem_ofPred_eq] at hn
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← le_div_iff₀' hs]
    have hD : ((Ω n : ℝ) - b) / s - ((ω n : ℝ) - b) / s = ((Ω n : ℝ) - ω n) / s := by ring
    rcases le_or_gt (((Ω n : ℝ) - b) / s) x with hY | hY
    · exact Or.inl hY
    · exact Or.inr (by linarith)
  rw [sub_le_iff_le_add]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl
    (empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le m (mul_pos hs hδ))))

/-! ### Exponential and fixed moments of the excess -/

section ExponentialMoments

open Real
open scoped Nat

/-- Splitting off the exponent $`0` from a sum over {lean}`insert 0 (Icc 2 N)`, where the weight of
$`0` is $`1` and the weight of $`j \ge 2` is $`g(j)`. -/
private lemma sum_insert_zero_Icc_two_ite (N : ℕ) (g h : ℕ → ℝ) (h0 : h 0 = 1) :
    ∑ j ∈ insert 0 (Icc 2 N), (if j = 0 then 1 else g j) * h j =
      1 + ∑ j ∈ Icc 2 N, g j * h j := by
  rw [sum_insert (by simp), h0]
  simp only [↓reduceIte, mul_one, add_right_inj]
  refine sum_congr rfl fun j hj => ?_
  simp [show j ≠ 0 by have := (mem_Icc.1 hj).1; omega]

/-- *Finite Euler bound for the excess exponential.* For $`a \ge 1`, under the uniform probability
measure on $`\{1, \ldots, N\}`, the mean of $`a^{\Omega n - \omega n}` (natural subtraction) is at
most $`\prod_{p \le N \text{ prime}} \left(1 + \sum_{2 \le j \le N} (a - 1) a^{j - 2} / p^j\right)`.
-/
theorem integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod (m : ℕ)
    {a : ℝ} (ha : 1 ≤ a) :
    ∫ n, a ^ (Ω n - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      ∏ p ∈ (m + 1).primesLE, (1 + ∑ j ∈ Icc 2 (m + 1), (a - 1) * a ^ (j - 2) / (p : ℝ) ^ j) := by
  set P := (m + 1).primesLE
  set S := insert 0 (Icc 2 (m + 1))
  -- the weight of the exponent `j` in the expansion of a local factor
  set w : ℕ → ℝ := fun j => if j = 0 then 1 else (a - 1) * a ^ (j - 2) with hw
  have hw0 (j : ℕ) : 0 ≤ w j := by
    simp only [hw]
    split_ifs
    exacts [zero_le_one, mul_nonneg (sub_nonneg.2 ha) (pow_nonneg (by linarith) _)]
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE hp
  -- multiply out the local geometric expansions at a sampled integer `n = k + 1 ≤ N`
  have hexp (k : ℕ) (hk : k ∈ range (m + 1)) : a ^ (Ω (k + 1) - ω (k + 1)) =
      ∑ x ∈ Fintype.piFinset fun _ : P => S,
        ∏ i : P, (if (i : ℕ) ^ x i ∣ k + 1 then w (x i) else 0) := by
    have hkN : k + 1 ≤ m + 1 := Nat.add_one_le_of_lt (mem_range.1 hk)
    rw [pow_cardFactors_sub_cardDistinctFactors_eq_prod (fun p hp => Nat.mem_primesLE.2
      ⟨(Nat.le_of_mem_primeFactors hp).trans hkN, Nat.prime_of_mem_primeFactors hp⟩),
      ← prod_coe_sort,
      ← prod_univ_sum (fun _ : P => S) fun (i : P) j => if (i : ℕ) ^ j ∣ k + 1 then w j else 0]
    refine prod_congr rfl fun i _ => ?_
    rw [← Nat.one_add_sum_Icc_two_ite_pow_dvd_mul_pow (hP i i.property) k.add_one_ne_zero
      ((Nat.factorization_lt _ k.add_one_ne_zero).le.trans hkN)]
    have := sum_insert_zero_Icc_two_ite (m + 1) (fun j => (a - 1) * a ^ (j - 2))
      (fun j => if (i : ℕ) ^ j ∣ k + 1 then 1 else 0) (by simp)
    simp only [mul_ite, mul_one, mul_zero] at this
    exact this.symm
  calc ∫ n, a ^ (Ω n - ω n) ∂(empiricalMeasure (· + 1) m : Measure ℕ)
      = ∑ x ∈ Fintype.piFinset (fun _ : P => S), (∏ i : P, w (x i)) * ((m + 1 : ℝ)⁻¹ *
          ∑ k ∈ range (m + 1),
            (if ∀ i ∈ (univ : Finset P), (i : ℕ) ^ x i ∣ k + 1 then (1 : ℝ) else 0)) := by
        rw [integral_empiricalMeasure_add_one, smul_eq_mul, sum_congr rfl hexp, sum_comm, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp_rw [prod_ite_zero, ← mul_boole _ (∏ i : P, w (x i)), ← mul_sum]
        ring_nf
    _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : P => S), ∏ i : P, w (x i) * (((i : ℕ) : ℝ) ^ x i)⁻¹ := by
        refine sum_le_sum fun x _ => ?_
        rw [prod_mul_distrib]
        refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hw0 _)
        simp_rw [← Finset.lcm_dvd_iff]
        rw [sum_range_ite_dvd_add_one, inv_mul_eq_div, ← empiricalMeasure_add_one_real_dvd]
        simp_rw [Finset.lcm_dvd_iff]
        -- powers of distinct primes are pairwise coprime
        refine (empiricalMeasure_add_one_real_forall_dvd_le_prod_inv
          (d := fun i : P => (i : ℕ) ^ x i) (fun i _ j _ hij => Nat.coprime_pow_primes _ _
            (hP i i.property) (hP j j.property) (Subtype.coe_injective.ne hij)) m).trans_eq
              (by simp)
    _ = ∏ p ∈ P, (1 + ∑ j ∈ Icc 2 (m + 1), (a - 1) * a ^ (j - 2) / (p : ℝ) ^ j) := by
        rw [← prod_univ_sum (fun _ : P => S) fun (i : P) j => w j * (((i : ℕ) : ℝ) ^ j)⁻¹]
        refine (prod_coe_sort P fun p : ℕ => ∑ j ∈ S, w j * ((p : ℝ) ^ j)⁻¹).trans
          (prod_congr rfl fun p _ => ?_)
        simp_rw [div_eq_mul_inv]
        exact sum_insert_zero_Icc_two_ite (m + 1) _ (fun j => ((p : ℝ) ^ j)⁻¹) (by simp)

/-- For $`p \ne 1`, the local repeated-factor Euler sum at base $`3 / 2` is at most $`2 / p^2`, for
every cutoff {lean}`N`. For $`p \ge 2` this is a geometric series with ratio $`3 / (2 p) \le 3 / 4`.
-/
private lemma sum_Icc_two_three_halves_pow_div_pow_le {p : ℕ} (hp : p ≠ 1) (N : ℕ) :
    ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j ≤ 2 / (p : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [sum_eq_zero fun j hj => by
      rw [Nat.cast_zero, zero_pow (by have := (mem_Icc.1 hj).1; omega), div_zero]]
    simp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hp' : (p : ℝ) ≠ 0 := by positivity
  set r : ℝ := 3 / (2 * p) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity)]
    linarith
  have hterm (j : ℕ) (hj : j ∈ Icc 2 N) :
      2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j = 2 / 9 * r ^ j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by have := (mem_Icc.1 hj).1; omega⟩
    rw [Nat.add_sub_cancel, hr]
    simp only [div_pow, mul_pow, pow_add]
    field_simp
    ring
  calc ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j
      = 2 / 9 * ∑ j ∈ Ico 2 (N + 1), r ^ j := by
        rw [Finset.Ico_add_one_right_eq_Icc, mul_sum]
        exact sum_congr rfl hterm
    _ ≤ 2 / 9 * (r ^ 2 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) (by norm_num)
    _ ≤ 2 / (p : ℝ) ^ 2 := by
        have h2 : (1 - r) * (2 * p) = 2 * p - 3 := by
          rw [hr]
          field_simp
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity), hr]
        rw [div_pow]
        field_simp
        nlinarith [h2]

/-- *Uniform bound for the excess Euler products.* For every finite set {lean}`P` of natural numbers
not containing $`1` (in particular every finite set of primes) and every cutoff {lean}`N`, the
product $`\prod_{p \in P} (1 + \sum_{2 \le j \le N} (1 / 2) (3 / 2)^{j - 2} / p^j)` is at most
{lean}`exp 2`. -/
theorem prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two {P : Finset ℕ} (hP : 1 ∉ P)
    (N : ℕ) :
    ∏ p ∈ P, (1 + ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j) ≤ exp 2 := by
  have hp1 (p : ℕ) (hp : p ∈ P) : p ≠ 1 := fun h => hP (h ▸ hp)
  -- `∑_{p ∈ P} 1 / p ^ 2 ≤ 1`, the term `p = 0` being `0`
  have hsum : ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ ≤ 1 := by
    calc ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ = ∑ p ∈ P with 1 < p, ((p : ℝ) ^ 2)⁻¹ :=
          (sum_filter_of_ne fun p hp h => by
            have : p ≠ 0 := by rintro rfl; simp at h
            have := hp1 p hp
            omega).symm
      _ ≤ 2 / ((1 : ℕ) + 1) := sum_inv_sq_le_two_div_of_forall_lt fun p hp => (mem_filter.1 hp).2
      _ = 1 := by norm_num
  calc ∏ p ∈ P, (1 + ∑ j ∈ Icc 2 N, 2⁻¹ * (3 / 2 : ℝ) ^ (j - 2) / (p : ℝ) ^ j)
      ≤ ∏ p ∈ P, (1 + 2 / (p : ℝ) ^ 2) :=
        prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (sum_nonneg fun j _ => by positivity))
          fun p hp => add_le_add_right (sum_Icc_two_three_halves_pow_div_pow_le (hp1 p hp) N) 1
    _ ≤ exp (∑ p ∈ P, 2 / (p : ℝ) ^ 2) := prod_one_add_le_exp_sum P fun p => by positivity
    _ ≤ exp 2 := by
        rw [exp_le_exp]
        simp_rw [div_eq_mul_inv]
        rw [← mul_sum]
        linarith

/-- *Exponential moment of the excess.* Under the uniform probability measure on
$`\{1, \ldots, N\}`, the mean of {forward_lean}`exp (log (3 / 2) * (Ω n - ω n))` is at most
{lean}`exp 2`, uniformly in $`N`.
-/
theorem integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le (m : ℕ) :
    ∫ n, exp (log (3 / 2) * ((Ω n : ℝ) - ω n)) ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      exp 2 := by
  have h (n : ℕ) : exp (log (3 / 2) * ((Ω n : ℝ) - ω n)) = (3 / 2 : ℝ) ^ (Ω n - ω n) := by
    rw [← Nat.cast_sub (cardDistinctFactors_le_cardFactors n), mul_comm, exp_natCast_mul,
      exp_log (by norm_num)]
  simp_rw [h]
  refine (integral_empiricalMeasure_add_one_pow_cardFactors_sub_cardDistinctFactors_le_prod m
    (by norm_num)).trans ?_
  have := prod_one_add_sum_Icc_two_three_halves_pow_div_pow_le_exp_two (P := (m + 1).primesLE)
    (fun h => Nat.not_prime_one (Nat.prime_of_mem_primesLE h)) (m + 1)
  simp_rw [show (3 / 2 : ℝ) - 1 = 2⁻¹ by norm_num]
  exact this

/-- *Fixed moments of the excess.* Under the uniform probability measure on $`\{1, \ldots, N\}`, the
{lean}`k`-th absolute moment of $`\Omega n - \omega n` is at most
$`\exp 2 \cdot k! / \log (3 / 2)^k`, uniformly in $`N`. -/
theorem integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le
    (m k : ℕ) :
    ∫ n, |(Ω n : ℝ) - ω n| ^ k ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      exp 2 * k ! / log (3 / 2) ^ k := by
  have ht : 0 < log (3 / 2 : ℝ) := log_pos (by norm_num)
  -- pointwise, `D ^ k ≤ k! / t ^ k * exp (t D)` for `t = log (3 / 2)`
  have hpt (n : ℕ) : |(Ω n : ℝ) - ω n| ^ k ≤
      k ! / log (3 / 2) ^ k * exp (log (3 / 2) * ((Ω n : ℝ) - ω n)) := by
    have hD := natCast_cardFactors_sub_natCast_cardDistinctFactors_nonneg (R := ℝ) n
    have h := pow_mul_exp_neg_mul_le ht hD k
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
    rw [abs_of_nonneg hD]
    exact h
  calc ∫ n, |(Ω n : ℝ) - ω n| ^ k ∂(empiricalMeasure (· + 1) m : Measure ℕ)
      ≤ ∫ n, k ! / log (3 / 2) ^ k * exp (log (3 / 2) * ((Ω n : ℝ) - ω n))
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) :=
        integral_mono (integrable_empiricalMeasure _) (integrable_empiricalMeasure _) hpt
    _ = k ! / log (3 / 2) ^ k * ∫ n, exp (log (3 / 2) * ((Ω n : ℝ) - ω n))
          ∂(empiricalMeasure (· + 1) m : Measure ℕ) := integral_const_mul _ _
    _ ≤ k ! / log (3 / 2) ^ k * exp 2 := mul_le_mul_of_nonneg_left
        (integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le m)
        (by positivity)
    _ = exp 2 * k ! / log (3 / 2) ^ k := by ring

/-- *Exponential tail of the excess.* Under the uniform probability measure on $`\{1, \ldots, N\}`,
the probability of $`u \le \Omega n - \omega n` is at most {lean}`exp (2 - log (3 / 2) * u)`, for
every real {lean}`u`. -/
theorem empiricalMeasure_add_one_real_le_cardFactors_sub_cardDistinctFactors_le_exp (m : ℕ)
    (u : ℝ) :
    (empiricalMeasure (· + 1) m : Measure ℕ).real {n | u ≤ (Ω n : ℝ) - ω n} ≤
      exp (2 - log (3 / 2) * u) := by
  refine (ProbabilityTheory.measure_ge_le_exp_mul_mgf (X := fun n => (Ω n : ℝ) - ω n) u
    (log_pos (by norm_num : (1 : ℝ) < 3 / 2)).le (integrable_empiricalMeasure _)).trans ?_
  rw [sub_eq_neg_add, exp_add, neg_mul_eq_neg_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_empiricalMeasure_add_one_exp_mul_cardFactors_sub_cardDistinctFactors_le m)
    (exp_pos _).le

/-- *Scaled moments of the excess.* Under the uniform probability measure on $`\{1, \ldots, N\}`,
for $`s \ge 0` the {lean}`k`-th absolute moment of $`(\Omega n - \omega n) / s` is at most
$`\exp 2 \cdot k! / (\log (3 / 2)^k \cdot s^k)`, uniformly in $`N`. -/
theorem integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_div_pow_le
    (m k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ n, |((Ω n : ℝ) - ω n) / s| ^ k ∂(empiricalMeasure (· + 1) m : Measure ℕ) ≤
      exp 2 * k ! / (log (3 / 2) ^ k * s ^ k) := by
  simp_rw [abs_div, abs_of_nonneg hs, div_pow]
  rw [integral_div, ← div_div]
  exact div_le_div_of_nonneg_right
    (integral_empiricalMeasure_add_one_abs_cardFactors_sub_cardDistinctFactors_pow_le m k)
    (pow_nonneg hs k)

end ExponentialMoments

end Probability

end TauCeti
