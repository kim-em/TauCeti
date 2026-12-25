/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebyshev.WeightedPrimeMellin
public import TauCeti.NumberTheory.DirichletCharacter.Bounds
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
public import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne
import scripts.DocRoles

set_option doc.verso true

/-!
# Split primes and the Landau combination $`-\zeta'/\zeta - L'/L`

Let $`\chi` be a Dirichlet character of positive level. For real $`\sigma > 1`, the combination
$`-\zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi)` is the sum of the series
$`\sum \Lambda(n) (1 + re \chi(n)) / n^{\sigma}`, whose terms are nonnegative because
$`\|\chi(n)\| \le 1`. Keeping only the primes $`p \le X` and comparing $`p^{\sigma}` with
$`p X^{\sigma - 1}` ({name}`TauCeti.weightedPrimeSum_le_rpow_mul_sum`) bounds the weighted prime sum
$`\sum_{p \le X} (1 + re \chi(p)) \log p / p` by $`X^{\sigma - 1}` times the combination. At the
primes with $`\chi(p) = 1` the weight is $`2`, so

$`\sum_{p \le X, \chi(p) = 1} \log p / p \le (X^{\sigma - 1} / 2) (-\zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi))`.

At Landau's point $`\sigma = 1 + 1 / \log X` the factor $`X^{\sigma - 1}` is $`e`. The pole of
$`-\zeta'/\zeta` at $`1` ({name}`TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le`)
then gives one absolute constant $`C` with

$`\sum_{p \le X, \chi(p) = 1} \log p / p \le (e / 2) (\log X + C - re L'/L(1 + 1 / \log X, \chi))`

for every $`X \ge e`, every positive level and every character of that level. Neither primitivity,
nor reality, nor nontriviality of $`\chi` is needed.

This is the prime side of Landau's deduction that a real zero $`\beta` of $`L(s, \chi)` close to
$`1` leaves few primes with $`\chi(p) = 1`: an upper bound
$`-re L'/L(\sigma, \chi) \le A - 1 / (\sigma - \beta)` turns the last display into a bound for the
sum over those primes.

## Main results

* {forward}`DirichletCharacter.hasSum_vonMangoldt_mul_one_add_re_div_rpow`: for real $`\sigma > 1`,
  $`\sum \Lambda(n) (1 + re \chi(n)) / n^{\sigma} = -re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi)`.
* {forward}`DirichletCharacter.sum_vonMangoldt_mul_one_add_re_div_rpow_le`: every finite partial sum
  of that nonnegative series is at most $`-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi)`.
* {forward}`DirichletCharacter.weightedPrimeSum_one_add_re_le`: the weighted prime sum with weights
  $`1 + re \chi(p)` is at most $`X^{\sigma - 1} (-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi))`.
* {forward}`DirichletCharacter.sum_primesLE_filter_eq_one_log_div_le`: the split-prime bound at any
  $`\sigma > 1`.
* {forward}`DirichletCharacter.sum_primesLE_filter_eq_one_log_div_le_exp_one`: the split-prime bound
  at $`\sigma = 1 + 1 / \log X`, with the factor $`e / 2`.
* {forward}`DirichletCharacter.exists_sum_primesLE_filter_eq_one_log_div_le`: the uniform form with
  the pole of $`-\zeta'/\zeta` made explicit.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Springer GTM 74 (2000), Chapter 14,
  for the nonnegativity of such combinations of logarithmic derivatives at real $`\sigma > 1`.
* OpenAI, _Uniform exclusion of Landau–Siegel zeros_, OpenAI mathematics release of
  1 October 2026, §2, Lemma 2, for the split-prime deduction at $`\sigma = 1 + 1 / \log X`.
-/

public section

open ArithmeticFunction LSeries

open scoped LSeries.notation

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ}

/-- *The Landau combination as a positive series.* For real $`\sigma > 1`,
$`-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi)` is the sum of
$`\sum \Lambda(n) (1 + re \chi(n)) / n^{\sigma}`, a series of nonnegative terms. -/
theorem hasSum_vonMangoldt_mul_one_add_re_div_rpow (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ Λ n * (1 + (χ n).re) / (n : ℝ) ^ σ)
      (-(logDeriv riemannZeta σ).re - (logDeriv (LFunction χ) σ).re) := by
  have hs : 1 < (σ : ℂ).re := by simpa
  have h := Complex.hasSum_re
    ((LSeriesSummable_vonMangoldt hs).hasSum.add (LSeriesSummable_twist_vonMangoldt χ hs).hasSum)
  rw [logDeriv_apply riemannZeta, ← neg_neg (deriv riemannZeta _ / _), ← neg_div,
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, χ.logDeriv_LFunction_eq_neg_LSeries hs]
  convert h using 1
  · funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [term_of_ne_zero hn, term_of_ne_zero hn, ← add_div, ← Complex.ofReal_natCast n,
      ← Complex.ofReal_cpow n.cast_nonneg, Complex.div_ofReal_re]
    simp only [Pi.mul_apply, Complex.add_re, Complex.ofReal_re, Complex.re_mul_ofReal]
    ring
  · simp only [Complex.neg_re, neg_neg, sub_neg_eq_add, Complex.add_re, LSeries]

/-- Every finite partial sum of the positive series $`\sum \Lambda(n) (1 + re \chi(n)) / n^{\sigma}`
is at most $`-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi)`, for real $`\sigma > 1`. -/
theorem sum_vonMangoldt_mul_one_add_re_div_rpow_le (hσ : 1 < σ) (s : Finset ℕ) :
    ∑ n ∈ s, Λ n * (1 + (χ n).re) / (n : ℝ) ^ σ ≤
      -(logDeriv riemannZeta σ).re - (logDeriv (LFunction χ) σ).re :=
  sum_le_hasSum s (fun n _ ↦ div_nonneg (mul_nonneg vonMangoldt_nonneg (χ.one_add_re_nonneg n))
    (Real.rpow_nonneg n.cast_nonneg σ))
    (χ.hasSum_vonMangoldt_mul_one_add_re_div_rpow hσ)

/-- *Weighted primes and the Landau combination.* For real $`\sigma > 1` and $`X \ge 0`, the
weighted prime sum $`\sum_{p \le X} (1 + re \chi(p)) \log p / p` is at most
$`X^{\sigma - 1} (-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi))`. -/
theorem weightedPrimeSum_one_add_re_le (hσ : 1 < σ) {X : ℝ} (hX : 0 ≤ X) :
    TauCeti.weightedPrimeSum (fun p ↦ 1 + (χ p).re) X ≤
      X ^ (σ - 1) * (-(logDeriv riemannZeta σ).re - (logDeriv (LFunction χ) σ).re) := by
  calc TauCeti.weightedPrimeSum (fun p ↦ 1 + (χ p).re) X
      ≤ X ^ (σ - 1) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.log p * (1 + (χ p).re) / (p : ℝ) ^ σ :=
        TauCeti.weightedPrimeSum_le_rpow_mul_sum (fun p _ ↦ χ.one_add_re_nonneg p) hσ.le X
    _ = X ^ (σ - 1) * ∑ p ∈ Nat.primesLE ⌊X⌋₊, Λ p * (1 + (χ p).re) / (p : ℝ) ^ σ := by
        congr 1
        exact Finset.sum_congr rfl fun p hp ↦ by
          rw [vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
    _ ≤ X ^ (σ - 1) * (-(logDeriv riemannZeta σ).re - (logDeriv (LFunction χ) σ).re) :=
        mul_le_mul_of_nonneg_left (χ.sum_vonMangoldt_mul_one_add_re_div_rpow_le hσ _)
          (Real.rpow_nonneg hX _)

/-- *Split primes and the Landau combination.* For real $`\sigma > 1` and $`X \ge 0`, the primes
$`p \le X` with $`\chi(p) = 1` satisfy
$`\sum \log p / p \le (X^{\sigma - 1} / 2) (-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi))`. -/
theorem sum_primesLE_filter_eq_one_log_div_le (hσ : 1 < σ) {X : ℝ} (hX : 0 ≤ X) :
    ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ χ (p : ZMod N) = 1), Real.log p / p ≤
      X ^ (σ - 1) / 2 * (-(logDeriv riemannZeta σ).re - (logDeriv (LFunction χ) σ).re) := by
  set S := (Nat.primesLE ⌊X⌋₊).filter fun p : ℕ ↦ χ (p : ZMod N) = 1
  -- the weight `1 + re χ(p)` is `2` on `S` and nonnegative at every prime
  have hle : 2 * ∑ p ∈ S, Real.log p / p ≤ TauCeti.weightedPrimeSum (fun p ↦ 1 + (χ p).re) X := by
    rw [TauCeti.weightedPrimeSum_def, Finset.mul_sum]
    calc ∑ p ∈ S, 2 * (Real.log p / p) = ∑ p ∈ S, (Real.log p / p) • (1 + (χ p).re) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(Finset.mem_filter.mp hp).2, Complex.one_re, smul_eq_mul]
          ring
      _ ≤ ∑ p ∈ Nat.primesLE ⌊X⌋₊, (Real.log p / p) • (1 + (χ p).re) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ ↦
            smul_nonneg (div_nonneg (Real.log_natCast_nonneg p) p.cast_nonneg)
              (χ.one_add_re_nonneg p)
  linarith [χ.weightedPrimeSum_one_add_re_le hσ hX]

/-- *Split primes at Landau's point.* For $`X > 1` and $`\sigma = 1 + 1 / \log X`, the primes
$`p \le X` with $`\chi(p) = 1` satisfy
$`\sum \log p / p \le (e / 2) (-re \zeta'/\zeta(\sigma) - re L'/L(\sigma, \chi))`. -/
theorem sum_primesLE_filter_eq_one_log_div_le_exp_one {X : ℝ} (hX : 1 < X) :
    ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ χ (p : ZMod N) = 1), Real.log p / p ≤
      Real.exp 1 / 2 * (-(logDeriv riemannZeta ((1 + (Real.log X)⁻¹ : ℝ) : ℂ)).re -
        (logDeriv (LFunction χ) ((1 + (Real.log X)⁻¹ : ℝ) : ℂ)).re) := by
  have hlog : 0 < Real.log X := Real.log_pos hX
  have h := χ.sum_primesLE_filter_eq_one_log_div_le (lt_add_of_pos_right 1 (inv_pos.mpr hlog))
    (zero_le_one.trans hX.le)
  rwa [add_sub_cancel_left, Real.rpow_def_of_pos (zero_lt_one.trans hX),
    mul_inv_cancel₀ hlog.ne'] at h

/-- *Split primes and the pole of $`-\zeta'/\zeta`.* One absolute constant $`C` satisfies, for every
positive level $`N`, every Dirichlet character $`\chi` of level $`N` and every $`X \ge e`,
$`\sum_{p \le X, \chi(p) = 1} \log p / p \le (e / 2) (\log X + C - re L'/L(1 + 1 / \log X, \chi))`.
-/
theorem exists_sum_primesLE_filter_eq_one_log_div_le :
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (X : ℝ), Real.exp 1 ≤ X →
      ∑ p ∈ (Nat.primesLE ⌊X⌋₊).filter (fun p : ℕ ↦ χ (p : ZMod N) = 1), Real.log p / p ≤
        Real.exp 1 / 2 *
          (Real.log X + C - (logDeriv (LFunction χ) ((1 + (Real.log X)⁻¹ : ℝ) : ℂ)).re) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨C, fun N _ χ X hX ↦ ?_⟩
  have hX1 : 1 < X := (Real.one_lt_exp_iff.mpr one_pos).trans_le hX
  have hlog : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hlog0 : 0 < Real.log X := one_pos.trans_le hlog
  -- the pole of `-ζ′/ζ` at `1` bounds `-re ζ′/ζ(1 + 1 / log X)` by `log X + C`
  have hζ : -(logDeriv riemannZeta ((1 + (Real.log X)⁻¹ : ℝ) : ℂ)).re ≤ Real.log X + C := by
    have h := hC (Real.log X)⁻¹ (inv_pos.mpr hlog0) (inv_le_one_of_one_le₀ hlog)
    rw [← Complex.ofReal_inv, inv_inv] at h
    have hre := (Complex.re_le_norm _).trans h
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at hre
    rw [Complex.ofReal_add, Complex.ofReal_one]
    linarith
  exact (χ.sum_primesLE_filter_eq_one_log_div_le_exp_one hX1).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end DirichletCharacter
