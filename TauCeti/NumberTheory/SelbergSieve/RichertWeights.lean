/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Field
import TauCeti.NumberTheory.PrimeFactors.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Richert's logarithmic sieve weights

Fix $`N > 1`, exponents $`0 < \alpha < \beta` and an integer $`r` with $`(r + 1) \beta > 1`.
Richert's weight of a prime $`p` with $`N^{\alpha} \le p < N^{\beta}` is
$`w_p = \frac{\beta}{(r + 1) \beta - 1} \left(1 - \frac{\log p}{\beta \log N}\right)`, and
$`w_p = 0` otherwise. For a finite family $`A \subseteq [0, N]` with nonnegative weights $`a`, the
weighted sum

$`W = \sum_{\substack{n \in A \\ \text{every prime factor of } n \text{ is } \ge N^{\alpha}}} a(n) \left(1 - \sum_{p \mid n} w_p\right)`

is a combination $`S - \sum_p w_p S_p` of sifted sums, to which upper and lower sieve bounds apply.
The weights are chosen so that $`\sum_{p \mid n} w_p \ge 1` as soon as $`n \le N`, every prime
factor of $`n` is at least $`N^{\alpha}`, and $`n` has at least $`r + 1` prime factors: with
distinct prime factors always, and with prime factors counted with multiplicity unless the square of
a prime in $`[N^{\alpha}, N^{\beta})` divides $`n`. Hence a positive lower bound for $`W` produces
members of $`A` with at most $`r` prime factors, up to that square exception.

The inner sum runs over the distinct prime factors of $`n`; no hypothesis $`\alpha < \beta` is
needed for the statements below.

## Main definitions

* {forward_lean}`TauCeti.SieveWeighted.richertWeight N α β r p`: the weight $`w_p`.
* {forward_lean}`TauCeti.SieveWeighted.richertSum A a N α β r`: the weighted sum $`W`.

## Main results

* {forward}`TauCeti.SieveWeighted.richertWeight_nonneg`: the weights are nonnegative.
* {forward}`TauCeti.SieveWeighted.richertSum_eq_sum_sub_sum_mul`: $`W = S - \sum_p w_p S_p`.
* {forward}`TauCeti.SieveWeighted.one_le_sum_primeFactors_richertWeight`:
  $`\sum_{p \mid n} w_p \ge 1` when $`n \le N`, every prime factor of $`n` is at least
  $`N^{\alpha}`, and $`n` has at least $`r + 1` distinct prime factors.
* {forward}`TauCeti.SieveWeighted.one_le_sum_primeFactors_richertWeight_of_forall_sq_dvd`: the same,
  for $`n \le N` with every prime factor at least $`N^{\alpha}`, when $`\Omega(n) \ge r + 1` and no
  prime below $`N^{\beta}` has its square dividing $`n`.
* {forward}`TauCeti.SieveWeighted.richertSum_le_sum_add_sum`: $`W` is at most the weight of the $`n`
  with $`\Omega(n) \le r` plus the weight of the $`n` divisible by the square of a prime in
  $`[N^{\alpha}, N^{\beta})`.

## References

* D. R. Heath-Brown, _Lectures on sieves_, arXiv:math/0209360, §6, (6.1)–(6.4).
-/

public section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega

namespace TauCeti.SieveWeighted

variable {N α β : ℝ} {r : ℕ} {n p : ℕ}

/-- *Richert's logarithmic weight* of a natural number {lean}`p`: for a prime {lean}`p` with
$`N^{\alpha} \le p < N^{\beta}` it is
{lean}`β / ((r + 1) * β - 1) * (1 - Real.log p / (β * Real.log N))`, and it is $`0` for every other
{lean}`p`. The upper endpoint is strict. -/
noncomputable def richertWeight (N α β : ℝ) (r : ℕ) (p : ℕ) : ℝ :=
  if p.Prime ∧ N ^ α ≤ (p : ℝ) ∧ (p : ℝ) < N ^ β then
    β / ((r + 1) * β - 1) * (1 - Real.log p / (β * Real.log N))
  else 0

/-- The value of Richert's weight at a prime in the weighted range. -/
@[simp]
theorem richertWeight_of_prime (hp : p.Prime) (hpα : N ^ α ≤ (p : ℝ)) (hpβ : (p : ℝ) < N ^ β) :
    richertWeight N α β r p = β / ((r + 1) * β - 1) * (1 - Real.log p / (β * Real.log N)) :=
  ite_eq_left ⟨hp, hpα, hpβ⟩

/-- Richert's weight vanishes at a number that is not prime. -/
@[simp]
theorem richertWeight_eq_zero_of_not_prime (hp : ¬p.Prime) : richertWeight N α β r p = 0 :=
  ite_eq_right fun h ↦ hp h.1

/-- Richert's weight vanishes below the range: at $`p < N^{\alpha}`. -/
@[simp]
theorem richertWeight_eq_zero_of_lt (hpα : (p : ℝ) < N ^ α) : richertWeight N α β r p = 0 :=
  ite_eq_right fun h ↦ hpα.not_ge h.2.1

/-- Richert's weight vanishes above the range, including at the endpoint $`p = N^{\beta}`. -/
@[simp]
theorem richertWeight_eq_zero_of_le (hpβ : N ^ β ≤ (p : ℝ)) : richertWeight N α β r p = 0 :=
  ite_eq_right fun h ↦ hpβ.not_gt h.2.2

/-- Richert's weights are nonnegative when $`(r + 1) \beta > 1`, for every real {lean}`N`. -/
theorem richertWeight_nonneg (hr : 1 < (r + 1) * β) (p : ℕ) :
    0 ≤ richertWeight N α β r p := by
  have hβ : 0 < β := pos_of_mul_pos_right (zero_lt_one.trans hr) (by positivity)
  rw [richertWeight]
  split_ifs with h
  · obtain ⟨hp, -, hpβ⟩ := h
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    -- `p < N ^ β ≤ |N| ^ β` gives `0 < log p < β log N`, with no condition on `N`.
    have hN0 : N ≠ 0 := by
      rintro rfl
      rw [Real.zero_rpow hβ.ne'] at hpβ
      linarith
    have habs : (p : ℝ) < |N| ^ β :=
      hpβ.trans_le ((le_abs_self _).trans (Real.abs_rpow_le_abs_rpow N β))
    have hlt : Real.log p < β * Real.log N := by
      rw [← Real.log_abs N]
      exact (Real.lt_rpow_iff_log_lt (by linarith) (abs_pos.2 hN0)).1 habs
    refine mul_nonneg (div_nonneg hβ.le (by linarith)) (sub_nonneg.2 ?_)
    exact (div_le_one ((Real.log_pos hp1).trans hlt)).2 hlt.le
  · exact le_rfl

/-- At a prime $`p \ge N^{\alpha}`, Richert's weight is at least the unrestricted expression
{lean}`β / ((r + 1) * β - 1) * (1 - Real.log p / (β * Real.log N))`: beyond $`N^{\beta}` that
expression is nonpositive.
-/
theorem mul_one_sub_log_div_le_richertWeight (hN : 1 < N) (hr : 1 < (r + 1) * β)
    (hp : p.Prime) (hpα : N ^ α ≤ (p : ℝ)) :
    β / ((r + 1) * β - 1) * (1 - Real.log p / (β * Real.log N)) ≤ richertWeight N α β r p := by
  have hβ : 0 < β := pos_of_mul_pos_right (zero_lt_one.trans hr) (by positivity)
  rcases lt_or_ge (p : ℝ) (N ^ β) with hpβ | hpβ
  · rw [richertWeight_of_prime hp hpα hpβ]
  · rw [richertWeight_eq_zero_of_le hpβ]
    have hlog : 0 < Real.log N := Real.log_pos hN
    have hN0 : 0 < N := zero_lt_one.trans hN
    have hle : β * Real.log N ≤ Real.log p := by
      rw [← Real.log_rpow hN0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hN0 β) hpβ
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg hβ.le (by linarith)) (sub_nonpos.2 ?_)
    exact (one_le_div (mul_pos hβ hlog)).2 hle

/-- The normalization of Richert's weights: if $`K \ge r + 1` and $`\log n \le \log N`, then
$`\frac{\beta}{(r + 1) \beta - 1} \left(K - \frac{\log n}{\beta \log N}\right) \ge 1`. -/
private theorem one_le_mul_sub_log_div (hN : 1 < N) (hr : 1 < (r + 1) * β)
    {K : ℝ} (hK : (r : ℝ) + 1 ≤ K) {x : ℝ} (hx : x ≤ Real.log N) :
    1 ≤ β / ((r + 1) * β - 1) * (K - x / (β * Real.log N)) := by
  have hβ : 0 < β := pos_of_mul_pos_right (zero_lt_one.trans hr) (by positivity)
  have hlog : 0 < Real.log N := Real.log_pos hN
  have hden : 0 < (r + 1) * β - 1 := by linarith
  have hx' : x / (β * Real.log N) ≤ 1 / β := by
    rw [div_le_div_iff₀ (mul_pos hβ hlog) hβ, one_mul]
    nlinarith
  have hd : β * ((r : ℝ) + 1) - 1 ≠ 0 := by
    rw [mul_comm]
    exact hden.ne'
  calc (1 : ℝ) = β / ((r + 1) * β - 1) * ((r + 1) - 1 / β) := by
        field_simp
    _ ≤ β / ((r + 1) * β - 1) * (K - x / (β * Real.log N)) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hβ.le hden.le)

/-- *Richert's weights exceed one on numbers with many distinct prime factors.* If $`n \le N`, every
prime factor of {lean}`n` is at least $`N^{\alpha}`, and {lean}`n` has at least $`r + 1` distinct
prime factors, then $`\sum_{p \mid n} w_p \ge 1`. -/
theorem one_le_sum_primeFactors_richertWeight
    (hr : 1 < (r + 1) * β) (hnN : (n : ℝ) ≤ N)
    (hrough : ∀ p ∈ n.primeFactors, N ^ α ≤ (p : ℝ)) (hω : r + 1 ≤ #n.primeFactors) :
    1 ≤ ∑ p ∈ n.primeFactors, richertWeight N α β r p := by
  -- `n` has a prime factor, so `2 ≤ n ≤ N`.
  have hN : 1 < N := by
    obtain ⟨p, hp⟩ := card_pos.1 ((Nat.succ_pos r).trans_le hω)
    have h2 : (2 : ℝ) ≤ n := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le.trans
        (Nat.le_of_mem_primeFactors hp)
    linarith
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hω
  have hlogn : ∑ p ∈ n.primeFactors, Real.log p ≤ Real.log N :=
    (Nat.sum_primeFactors_log_le n).trans
      (Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)) hnN)
  have hK : (r : ℝ) + 1 ≤ (#n.primeFactors : ℝ) := by exact_mod_cast hω
  calc (1 : ℝ) ≤ β / ((r + 1) * β - 1) *
        ((#n.primeFactors : ℝ) - (∑ p ∈ n.primeFactors, Real.log p) / (β * Real.log N)) :=
        one_le_mul_sub_log_div hN hr hK hlogn
    _ = ∑ p ∈ n.primeFactors,
          β / ((r + 1) * β - 1) * (1 - Real.log p / (β * Real.log N)) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, sum_div]
    _ ≤ ∑ p ∈ n.primeFactors, richertWeight N α β r p :=
        sum_le_sum fun p hp ↦ mul_one_sub_log_div_le_richertWeight hN hr
          (Nat.prime_of_mem_primeFactors hp) (hrough p hp)

/-- *The square exception.* If $`n \le N`, every prime factor of {lean}`n` is at least
$`N^{\alpha}`, {lean}`n` has at least $`r + 1` prime factors counted with multiplicity, and every
prime whose square divides {lean}`n` is at least $`N^{\beta}`, then $`\sum_{p \mid n} w_p \ge 1`.
Hence a number with $`\Omega(n) > r` can have a positive Richert summand only if the square of some
prime in $`[N^{\alpha}, N^{\beta})` divides it. -/
theorem one_le_sum_primeFactors_richertWeight_of_forall_sq_dvd
    (hr : 1 < (r + 1) * β) (hnN : (n : ℝ) ≤ N)
    (hrough : ∀ p ∈ n.primeFactors, N ^ α ≤ (p : ℝ)) (hΩ : r + 1 ≤ Ω n)
    (hsq : ∀ p ∈ n.primeFactors, p ^ 2 ∣ n → N ^ β ≤ (p : ℝ)) :
    1 ≤ ∑ p ∈ n.primeFactors, richertWeight N α β r p := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hΩ
  -- `Ω n ≥ 1`, so `1 < n ≤ N`.
  have hN : 1 < N := by
    have h1 : (1 : ℝ) < n := by
      exact_mod_cast cardFactors_pos_iff_one_lt.1 ((Nat.succ_pos r).trans_le hΩ)
    linarith
  have hlog : 0 < Real.log N := Real.log_pos hN
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hβ : 0 < β := pos_of_mul_pos_right (zero_lt_one.trans hr) (by positivity)
  have hc : 0 ≤ β / ((r + 1) * β - 1) := div_nonneg hβ.le (by linarith)
  have hlogn : Real.log n ≤ Real.log N :=
    Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)) hnN
  have hK : (r : ℝ) + 1 ≤ (Ω n : ℝ) := by exact_mod_cast hΩ
  have hΩsum : (Ω n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Nat.cast_sum]
  have hlogsum : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hterm (p : ℕ) (hp : p ∈ n.primeFactors) :
      β / ((r + 1) * β - 1) * ((n.factorization p : ℝ) -
        (n.factorization p : ℝ) * Real.log p / (β * Real.log N)) ≤ richertWeight N α β r p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have he : 1 ≤ n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    rcases he.eq_or_lt with he1 | he2
    · rw [← he1, Nat.cast_one, one_mul]
      exact mul_one_sub_log_div_le_richertWeight hN hr hpp (hrough p hp)
    · have hpβ : N ^ β ≤ (p : ℝ) := hsq p hp ((hpp.pow_dvd_iff_le_factorization hn0).2 he2)
      have hle : β * Real.log N ≤ Real.log p := by
        rw [← Real.log_rpow hN0]
        exact Real.log_le_log (Real.rpow_pos_of_pos hN0 β) hpβ
      have hfac : (n.factorization p : ℝ) - (n.factorization p : ℝ) * Real.log p /
          (β * Real.log N) = (n.factorization p : ℝ) * (1 - Real.log p / (β * Real.log N)) := by
        ring
      rw [hfac]
      exact (mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) (sub_nonpos.2 ((one_le_div (mul_pos hβ hlog)).2 hle)))).trans
        (richertWeight_nonneg hr p)
  calc (1 : ℝ) ≤ β / ((r + 1) * β - 1) * ((Ω n : ℝ) - Real.log n / (β * Real.log N)) :=
        one_le_mul_sub_log_div hN hr hK hlogn
    _ = ∑ p ∈ n.primeFactors, β / ((r + 1) * β - 1) * ((n.factorization p : ℝ) -
          (n.factorization p : ℝ) * Real.log p / (β * Real.log N)) := by
        rw [← mul_sum, sum_sub_distrib, ← sum_div, ← hΩsum, ← hlogsum]
    _ ≤ ∑ p ∈ n.primeFactors, richertWeight N α β r p := sum_le_sum hterm

/-- *Richert's weighted sum* of a finite family {lean}`A` with weights {lean}`a`: the sum of
$`a(n) \left(1 - \sum_{p \mid n} w_p\right)` over the $`n \in A` all of whose prime factors are at
least $`N^{\alpha}`. The inner sum is over the distinct prime factors of $`n`. -/
noncomputable def richertSum (A : Finset ℕ) (a : ℕ → ℝ) (N α β : ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ A.filter fun n : ℕ ↦ ∀ p ∈ n.primeFactors, N ^ α ≤ ((p : ℕ) : ℝ),
    a n * (1 - ∑ p ∈ n.primeFactors, richertWeight N α β r p)

/-- The defining formula for Richert's weighted sum. -/
theorem richertSum_def (A : Finset ℕ) (a : ℕ → ℝ) (N α β : ℝ) (r : ℕ) :
    richertSum A a N α β r =
      ∑ n ∈ A.filter fun n : ℕ ↦ ∀ p ∈ n.primeFactors, N ^ α ≤ ((p : ℕ) : ℝ),
        a n * (1 - ∑ p ∈ n.primeFactors, richertWeight N α β r p) := by
  rfl

/-- Richert's weighted sum of the empty family is $`0`. -/
@[simp]
theorem richertSum_empty (a : ℕ → ℝ) (N α β : ℝ) (r : ℕ) : richertSum ∅ a N α β r = 0 := by
  rw [richertSum_def, filter_empty, sum_empty]

/-- *Richert's sum as a combination of sifted sums.* If {lean}`A` consists of positive integers
whose prime factors all lie in the finite set {lean}`P`, then $`W = S - \sum_{p \in P} w_p S_p`,
where $`S` is the sum of $`a(n)` over the $`n \in A` with every prime factor at least $`N^{\alpha}`,
and $`S_p` is the part of that sum with $`p \mid n`. -/
theorem richertSum_eq_sum_sub_sum_mul {A : Finset ℕ} (a : ℕ → ℝ) (N α β : ℝ) (r : ℕ)
    (hA : ∀ n ∈ A, n ≠ 0) {P : Finset ℕ} (hP : ∀ n ∈ A, n.primeFactors ⊆ P) :
    richertSum A a N α β r =
      ∑ n ∈ A.filter fun n : ℕ ↦ ∀ p ∈ n.primeFactors, N ^ α ≤ ((p : ℕ) : ℝ), a n -
        ∑ p ∈ P, richertWeight N α β r p *
          ∑ n ∈ (A.filter fun n : ℕ ↦ ∀ q ∈ n.primeFactors, N ^ α ≤ ((q : ℕ) : ℝ)).filter
            (p ∣ ·), a n := by
  have hterm (n : ℕ) (hn : n ∈ A.filter fun n : ℕ ↦ ∀ q ∈ n.primeFactors,
      N ^ α ≤ ((q : ℕ) : ℝ)) :
      a n * (1 - ∑ p ∈ n.primeFactors, richertWeight N α β r p) =
        a n - ∑ p ∈ P, if p ∣ n then richertWeight N α β r p * a n else 0 := by
    have hnA := (mem_filter.1 hn).1
    have hinner : ∑ p ∈ n.primeFactors, richertWeight N α β r p =
        ∑ p ∈ P.filter (· ∣ n), richertWeight N α β r p :=
      sum_subset (fun p hp ↦ mem_filter.2 ⟨hP n hnA hp, Nat.dvd_of_mem_primeFactors hp⟩)
        fun p hp hpn ↦ richertWeight_eq_zero_of_not_prime fun hpp ↦
          hpn (Nat.mem_primeFactors.2 ⟨hpp, (mem_filter.1 hp).2, hA n hnA⟩)
    rw [mul_sub, mul_one, hinner, mul_sum, sum_filter]
    exact congrArg (a n - ·) (sum_congr rfl fun p _ ↦ by split_ifs <;> ring)
  rw [richertSum_def, sum_congr rfl hterm, sum_sub_distrib, sum_comm]
  refine congrArg _ (sum_congr rfl fun p _ ↦ ?_)
  rw [mul_sum]
  exact (sum_filter _ _).symm

open Classical in
/-- *Richert's weighted sum detects almost-primes.* Let $`(r + 1) \beta > 1`, and let {lean}`A` be a
finite set of natural numbers at most {lean}`N` with nonnegative weights {lean}`a`. Then Richert's
weighted sum is at most the weight of the $`n \in A` with $`\Omega(n) \le r` plus the weight of the
$`n \in A` divisible by the square of a prime in $`[N^{\alpha}, N^{\beta})`. -/
theorem richertSum_le_sum_add_sum (hr : 1 < (r + 1) * β)
    {A : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ n ∈ A, 0 ≤ a n) (hA : ∀ n ∈ A, (n : ℝ) ≤ N) :
    richertSum A a N α β r ≤ ∑ n ∈ A.filter (fun n : ℕ ↦ Ω n ≤ r), a n +
      ∑ n ∈ A.filter (fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ N ^ α ≤ (p : ℝ) ∧ (p : ℝ) < N ^ β ∧
        p ^ 2 ∣ n), a n := by
  rw [richertSum_def, sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n hn ↦ ?_
  have han := ha n hn
  have hnN := hA n hn
  have hw : 0 ≤ ∑ p ∈ n.primeFactors, richertWeight N α β r p :=
    sum_nonneg fun p _ ↦ richertWeight_nonneg hr p
  have hle : a n * (1 - ∑ p ∈ n.primeFactors, richertWeight N α β r p) ≤ a n :=
    mul_le_of_le_one_right han (by linarith)
  have h1 : 0 ≤ (if Ω n ≤ r then a n else 0) := by split_ifs <;> first | exact han | exact le_rfl
  have h2 : 0 ≤ (if ∃ p : ℕ, p.Prime ∧ N ^ α ≤ (p : ℝ) ∧ (p : ℝ) < N ^ β ∧ p ^ 2 ∣ n
      then a n else 0) := by split_ifs <;> first | exact han | exact le_rfl
  by_cases hrough : ∀ p ∈ n.primeFactors, N ^ α ≤ ((p : ℕ) : ℝ)
  swap
  · rw [ite_eq_right hrough]
    exact add_nonneg h1 h2
  rw [ite_eq_left hrough]
  by_cases hΩ : Ω n ≤ r
  · rw [ite_eq_left hΩ]
    exact hle.trans (le_add_of_nonneg_right h2)
  by_cases hsq : ∃ p : ℕ, p.Prime ∧ N ^ α ≤ (p : ℝ) ∧ (p : ℝ) < N ^ β ∧ p ^ 2 ∣ n
  · rw [ite_eq_left hsq]
    exact hle.trans (le_add_of_nonneg_left h1)
  · rw [ite_eq_right hΩ, ite_eq_right hsq, add_zero]
    refine mul_nonpos_of_nonneg_of_nonpos han (sub_nonpos.2 ?_)
    refine one_le_sum_primeFactors_richertWeight_of_forall_sq_dvd hr hnN hrough
      (by omega) fun p hp hp2 ↦ ?_
    by_contra hlt
    exact hsq ⟨p, Nat.prime_of_mem_primeFactors hp, hrough p hp, not_le.1 hlt, hp2⟩

/-! ### Examples -/

/-- At the upper endpoint `p = N ^ β` the weight is `0`: the range is half-open. -/
example (hp : (p : ℝ) = N ^ β) : richertWeight N α β r p = 0 :=
  richertWeight_eq_zero_of_le hp.ge

/-- For `N = 8`, `α = 1 / 4`, `β = 1`: the number `8` has one distinct prime factor but
`Ω(8) = 3`, and it is divisible by the square of the prime `2`, which lies in `[8 ^ (1 / 4), 8)`.
It is counted by the square exception. -/
example : ∃ q : ℕ, q.Prime ∧ (8 : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (8 : ℝ) ^ (1 : ℝ) ∧
    q ^ 2 ∣ 8 := by
  refine ⟨2, Nat.prime_two, ?_, by norm_num, by norm_num⟩
  have h24 : (16 : ℝ) = 2 ^ (4 : ℝ) := by norm_num
  have h16 : ((16 : ℝ)) ^ (1 / 4 : ℝ) = 2 := by
    rw [h24, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Nat.cast_ofNat, ← h16]
  exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)

end TauCeti.SieveWeighted
