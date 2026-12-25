/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Finset.NatDivisors
import TauCeti.NumberTheory.Divisors
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet convolutions: weighted hyperbola sums, prime powers and restricted divisor sums

Mathlib's {name}`ArithmeticFunction.sum_Ioc_mul_eq_sum_sum` rewrites
$`\sum_{0<n\le N} (f \cdot g)(n)` as a sum over the hyperbola $`m\ell \le N`. This file adds the
weighted form, where each term carries a weight $`w(n)` with values in a module; the weight stays
attached to the product $`m\ell`, so it need not be multiplicative (for instance
$`w(n) = e(n\alpha)`). The proof follows the plan of Mathlib's
{name}`ArithmeticFunction.sum_Ioc_mul_eq_sum_sum`, through
{name}`Nat.divisorsAntidiagonal_eq_prod_filter_of_le`. It also proves Dirichlet's hyperbola method,
which splits the hyperbola $`ab \le N` at $`a = u` and $`b = v` and counts the corner $`a \le u`,
$`b \le v` twice; with $`u = v = \lfloor\sqrt{N}\rfloor` both pieces are sums of length $`\sqrt{N}`.

The file also evaluates a Dirichlet convolution at a prime power $`p^k` as a sum over the pairs of
exponents with sum $`k`, so at a prime $`p` as $`f(1) g(p) + f(p) g(1)`, and records the elementary
bound $`z^{\Omega} n \le n`, for $`n \ne 0` all of whose prime factors are at least $`z`, on the
number $`\Omega n` of prime factors of $`n` counted with multiplicity; in particular
$`2^{\Omega} n \le n`.

For multiplicative $`f` and fixed $`k`, the sum $`\sum f(d)` over the divisors $`d` of $`n` with
$`d^k \mid n` is again multiplicative in $`n`, because for coprime $`m` and $`n` these divisors of
$`m \cdot n` split uniquely as products of the corresponding divisors of $`m` and of $`n`
({name}`Nat.Coprime.divisors_filter_pow_dvd_mul`).

At a prime $`p`, the product $`\prod_{q \mid p,\ q \text{ prime}} f(q)` over the prime factors of
$`p` is just $`f(p)` ({forward}`ArithmeticFunction.prodPrimeFactors_apply_prime`).

Splitting the hyperbola $`k\ell \le N` at $`\mathcal{l} = u`, where $`N < (u + 1) (K + 1)` (for
instance $`u = N / (K + 1)`), leaves a tail in which only $`k \le K` occurs; exchanging its two sums
({forward}`TauCeti.sum_Ioc_mul_sum_Icc_div_comm`) is the step behind Dirichlet's hyperbola method
and the hyperbola decompositions of summatory functions of Dirichlet convolutions.

Finally, for $`n \ne 0` the divisor count is
$`d(n) = \prod_{p \in \operatorname{primeFactors}(n)} (v_p(n) + 1)`, so
$`\log d(n) = \sum_{p \in \operatorname{primeFactors}(n)} \log (v_p(n) + 1)`. This logarithmic
identity also holds at $`n = 0`, where $`d(0) = 0`, the set {lean}`Nat.primeFactors 0` is empty, and
both sides are zero ({forward}`Nat.log_card_divisors`). It is the form used to bound the maximal
order of $`d(n)`.

## Main results

* {forward}`ArithmeticFunction.sum_Ioc_mul_smul_eq_sum_sum`:
  $`\sum_{0<n\le N} (f * g)(n) \cdot w(n) = \sum_{0<m\le N} f(m) \cdot \sum_{0<\ell\le N/m} g(\ell) \cdot w(m\ell)`.
* {forward}`ArithmeticFunction.sum_Ioc_mul_add_mul_eq_sum_sum_add_sum_sum`: Dirichlet's hyperbola
  method,
  $`\sum_{n \le N} (f * g)(n) + F(u) G(v) = \sum_{a \le u} f(a) G(N / a) + \sum_{b \le v} F(N / b) g(b)`
  for $`u v \le N < (u + 1) (v + 1)`, with $`F`, $`G` the summatory functions of $`f`, $`g`.
* {forward}`ArithmeticFunction.mul_apply_prime_pow`:
  $`(f * g)(p^k) = \sum_{i + j = k} f(p^i) g(p^j)` for a prime $`p`.
* {forward}`ArithmeticFunction.mul_apply_prime`: $`(f * g)(p) = f(1) g(p) + f(p) g(1)` for a prime
  $`p`.
* {forward}`ArithmeticFunction.pow_cardFactors_le`: $`z^{\Omega} n \le n` for $`n \ne 0` all of
  whose prime factors are at least $`z`, since $`n` is the product of its $`\Omega n` prime factors,
  counted with multiplicity.
* {forward}`ArithmeticFunction.two_pow_cardFactors_le`: $`2^{\Omega} n \le n` for $`n \ne 0`, the
  case $`z = 2`.
* {forward}`ArithmeticFunction.IsMultiplicative.sum_divisors_filter_pow_dvd_mul`: for multiplicative
  $`f`, $`n \mapsto \sum_{d^k \mid n} f(d)` is multiplicative.
* {forward}`TauCeti.sum_Ioc_mul_sum_Icc_div_comm`: for $`N < (u + 1) (K + 1)`, the part
  $`u < \mathcal{l} \le N` of the hyperbola sum
  $`\sum_{\mathcal{l} \le N} a(\mathcal{l}) \sum_{k \le N / \mathcal{l}} b(k)` is
  $`\sum_{k \le K} (\sum_{u < \mathcal{l} \le N / k} a(\mathcal{l})) b(k)`.
* {forward}`Nat.log_card_divisors`: the logarithm of the number of divisors of $`n` is
  $`\sum_{p \in \operatorname{primeFactors}(n)} \log (v_p(n) + 1)`, for every $`n`.
-/

public section

open Finset

namespace TauCeti

/-- *The tail of a Dirichlet hyperbola*: if $`N < (u + 1) (K + 1)`, then in
$`\sum_{\mathcal{l} \le N} a(\mathcal{l}) \sum_{k \le N / \mathcal{l}} b(k)` the terms with
$`u < \mathcal{l}` only involve $`k \le K`, and exchanging the two sums writes them as a sum over
$`k \le K` of $`b(k)` against the sum of {lean}`a` over $`u < \mathcal{l} \le N / k`. The split
point $`u = N / (K + 1)` always qualifies. -/
theorem sum_Ioc_mul_sum_Icc_div_comm {R : Type*} [NonUnitalNonAssocSemiring R] (a b : ℕ → R)
    {N u K : ℕ} (hN : N < (u + 1) * (K + 1)) :
    ∑ ℓ ∈ Ioc u N, a ℓ * ∑ k ∈ Icc 1 (N / ℓ), b k =
      ∑ k ∈ Icc 1 K, (∑ ℓ ∈ Ioc u (N / k), a ℓ) * b k := by
  simp_rw [mul_sum, sum_mul]
  refine sum_comm' fun ℓ k ↦ ?_
  simp only [mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hℓ, -⟩, hk1, hk⟩
    have hℓ0 : 0 < ℓ := (Nat.zero_le _).trans_lt hℓ
    rw [Nat.le_div_iff_mul_le hℓ0] at hk
    refine ⟨⟨hℓ, (Nat.le_div_iff_mul_le hk1).2 (by linarith)⟩, hk1, ?_⟩
    by_contra! h
    nlinarith
  · rintro ⟨⟨hℓ, hℓk⟩, hk1, hkK⟩
    have hℓ0 : 0 < ℓ := (Nat.zero_le _).trans_lt hℓ
    rw [Nat.le_div_iff_mul_le hk1] at hℓk
    exact ⟨⟨hℓ, by nlinarith⟩, hk1, (Nat.le_div_iff_mul_le hℓ0).2 (by linarith)⟩

end TauCeti

namespace ArithmeticFunction

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- Summing a Dirichlet convolution $`f \cdot g` against an arbitrary weight {lean}`w` over
$`0 < n \le N` is the sum of $`f(m) g(\ell) w(m\ell)` over the hyperbola $`m\ell \le N`. The weight
stays attached to the product $`m\ell`; it need not be multiplicative. -/
theorem sum_Ioc_mul_smul_eq_sum_sum (f g : ArithmeticFunction R) (w : ℕ → A) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (f * g) n • w n =
      ∑ m ∈ Ioc 0 N, f m • ∑ ℓ ∈ Ioc 0 (N / m), g ℓ • w (m * ℓ) := by
  calc ∑ n ∈ Ioc 0 N, (f * g) n • w n
      = ∑ n ∈ Ioc 0 N, ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 = n,
          (f x.1 * g x.2) • w (x.1 * x.2) := by
        refine sum_congr rfl fun n hn ↦ ?_
        rw [mem_Ioc] at hn
        rw [ArithmeticFunction.mul_apply, sum_smul,
          Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
        exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]
    _ = ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N with x.1 * x.2 ∈ Ioc 0 N, (f x.1 * g x.2) • w (x.1 * x.2) :=
        sum_fiberwise_eq_sum_filter _ _ _ _
    _ = ∑ m ∈ Ioc 0 N, ∑ ℓ ∈ Ioc 0 N with m * ℓ ≤ N, (f m * g ℓ) • w (m * ℓ) := by
        rw [sum_filter, sum_product]
        refine sum_congr rfl fun m hm ↦ ?_
        rw [sum_filter]
        refine sum_congr rfl fun ℓ hℓ ↦ ?_
        simp only [mem_Ioc] at hm hℓ
        have : 0 < m * ℓ := Nat.mul_pos hm.1 hℓ.1
        simp [this]
    _ = ∑ m ∈ Ioc 0 N, f m • ∑ ℓ ∈ Ioc 0 (N / m), g ℓ • w (m * ℓ) := by
        refine sum_congr rfl fun m hm ↦ ?_
        rw [smul_sum]
        have hm : 0 < m := (mem_Ioc.1 hm).1
        have : {ℓ ∈ Ioc 0 N | m * ℓ ≤ N} = Ioc 0 (N / m) := by
          ext ℓ
          simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hm, mul_comm ℓ m]
          constructor
          · exact fun h ↦ ⟨h.1.1, h.2⟩
          · exact fun h ↦ ⟨⟨h.1, h.2.trans' (Nat.le_mul_of_pos_left ℓ hm)⟩, h.2⟩
        rw [this]
        exact sum_congr rfl fun ℓ _ ↦ (smul_smul _ _ _).symm

/-- *Dirichlet's hyperbola method*: if $`u v \le N < (u + 1) (v + 1)`, then every pair $`(a, b)`
with $`a b \le N` has $`a \le u` or $`b \le v`, and every pair with $`a \le u` and $`b \le v` has
$`a b \le N`, so
$`\sum_{n \le N} (f * g)(n) + F(u) G(v) = \sum_{a \le u} f(a) G(N / a) + \sum_{b \le v} F(N / b) g(b)`,
where $`F` and $`G` are the summatory functions of {lean}`f` and {lean}`g`. The usual choice is
$`u = v = \lfloor\sqrt{N}\rfloor`. -/
theorem sum_Ioc_mul_add_mul_eq_sum_sum_add_sum_sum (f g : ArithmeticFunction R) {N u v : ℕ}
    (huv : u * v ≤ N) (hN : N < (u + 1) * (v + 1)) :
    ∑ n ∈ Ioc 0 N, (f * g) n + (∑ a ∈ Ioc 0 u, f a) * ∑ b ∈ Ioc 0 v, g b =
      ∑ a ∈ Ioc 0 u, f a * ∑ b ∈ Ioc 0 (N / a), g b +
        ∑ b ∈ Ioc 0 v, (∑ a ∈ Ioc 0 (N / b), f a) * g b := by
  set M := max u N
  -- Extend the outer sum to `a ≤ max u N`: the added terms have `N / a = 0`.
  have hext : ∑ a ∈ Ioc 0 N, f a * ∑ b ∈ Ioc 0 (N / a), g b =
      ∑ a ∈ Ioc 0 M, f a * ∑ b ∈ Ioc 0 (N / a), g b := by
    refine sum_subset (Ioc_subset_Ioc_right (le_max_right u N)) fun a ha haN ↦ ?_
    have : N < a := by simp only [mem_Ioc, not_and, not_le] at ha haN; exact haN ha.1
    simp [Nat.div_eq_of_lt this]
  -- For `u < a`, every `b ≤ N / a` is at most `v`; exchange the two sums of the tail.
  have htail : ∑ a ∈ Ioc u M, f a * ∑ b ∈ Ioc 0 (N / a), g b =
      ∑ b ∈ Ioc 0 v, (∑ a ∈ Ioc u (N / b), f a) * g b := by
    have hM : Ioc u M = Ioc u N := by ext a; simp only [mem_Ioc, M]; omega
    simpa only [hM, ← Icc_add_one_left_eq_Ioc 0, zero_add] using
      TauCeti.sum_Ioc_mul_sum_Icc_div_comm f g hN
  rw [sum_Ioc_mul_eq_sum_sum, hext, ← sum_Ioc_consecutive _ (Nat.zero_le u) (le_max_left u N),
    htail, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun b hb ↦ ?_
  have hb : 0 < b ∧ b ≤ v := mem_Ioc.1 hb
  have hu : u ≤ N / b :=
    (Nat.le_div_iff_mul_le hb.1).2 ((Nat.mul_le_mul_left u hb.2).trans huv)
  rw [← add_mul, add_comm, sum_Ioc_consecutive _ (Nat.zero_le u) hu]

/-- At a prime power, a Dirichlet convolution is the sum over the pairs of exponents with sum
{lean}`k`: $`(f * g)(p^k) = \sum_{i + j = k} f(p^i) g(p^j)`. -/
theorem mul_apply_prime_pow (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ ij ∈ antidiagonal k, f (p ^ ij.1) * g (p ^ ij.2) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b),
    Nat.sum_divisors_prime_pow hp,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f (p ^ i) * g (p ^ j))]
  exact sum_congr rfl fun i hi ↦ by
    rw [Nat.pow_div (Nat.lt_succ_iff.1 (mem_range.1 hi)) hp.pos]

/-- At a prime {lean}`p`, a Dirichlet convolution has the two terms at $`(1, p)` and $`(p, 1)`:
$`(f * g)(p) = f(1) g(p) + f(p) g(1)`. -/
theorem mul_apply_prime (f g : ArithmeticFunction R) {p : ℕ} (hp : p.Prime) :
    (f * g) p = f 1 * g p + f p * g 1 := by
  simpa [Finset.Nat.antidiagonal_succ, add_comm] using mul_apply_prime_pow f g hp 1

open scoped ArithmeticFunction.Omega in
/-- If every prime factor of $`n \ne 0` is at least {lean}`z`, then {lean}`z ^ Ω n ≤ n`: the number
{lean}`n` is the product of its {lean}`Ω n` prime factors, counted with multiplicity. -/
theorem pow_cardFactors_le {z n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ n.primeFactors, z ≤ p) :
    z ^ Ω n ≤ n := by
  conv_rhs => rw [← Nat.prod_primeFactorsList hn]
  rw [cardFactors_apply]
  exact List.pow_length_le_prod _ _ fun p hp ↦ h p (by simpa using hp)

open scoped ArithmeticFunction.Omega in
/-- A nonzero natural number {lean}`n` is at least {lean}`2 ^ Ω n`, since each of its {lean}`Ω n`
prime factors (counted with multiplicity) is at least $`2`. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ Ω n ≤ n :=
  pow_cardFactors_le hn fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le

/-- For multiplicative {lean}`f`, the sum of {lean}`f` over the divisors $`d` of {lean}`n` with
$`d^k \mid n` is multiplicative in {lean}`n`. -/
theorem IsMultiplicative.sum_divisors_filter_pow_dvd_mul {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (k : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    ∑ d ∈ (m * n).divisors with d ^ k ∣ m * n, f d =
      (∑ d ∈ m.divisors with d ^ k ∣ m, f d) * ∑ d ∈ n.divisors with d ^ k ∣ n, f d := by
  rw [hmn.divisors_filter_pow_dvd_mul, sum_image, sum_mul_sum, sum_product]
  · refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hf.map_mul_of_coprime ?_
    exact (hmn.coprime_dvd_left (Nat.dvd_of_mem_divisors (mem_filter.1 ha).1)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors (mem_filter.1 hb).1)
  · exact hmn.mul_injOn_divisors.mono <| coe_subset.2 <|
      product_subset_product (filter_subset _ _) (filter_subset _ _)

/-- At a prime {lean}`p`, the product of {lean}`f` over the prime factors of {lean}`p` is
{lean}`f p`. -/
theorem prodPrimeFactors_apply_prime {M : Type*} [CommMonoidWithZero M] (f : ℕ → M) {p : ℕ}
    (hp : p.Prime) : prodPrimeFactors f p = f p := by
  rw [prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]

end ArithmeticFunction

namespace Nat

/-- The logarithm of the number of divisors of {lean}`n` is the sum of $`\log (v_p(n) + 1)` over
$`p` in {lean}`n.primeFactors`. For $`n \ne 0` this is the logarithm of
$`d(n) = \prod (v_p(n) + 1)`; at $`n = 0` the set {lean}`Nat.primeFactors 0` is empty and both sides
are zero. -/
theorem log_card_divisors (n : ℕ) :
    Real.log (#n.divisors) = ∑ p ∈ n.primeFactors, Real.log (n.factorization p + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Nat.card_divisors hn, Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_add, Nat.cast_one]
    · intro p _
      positivity

end Nat
