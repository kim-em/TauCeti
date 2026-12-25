/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.CharP.Interval
import TauCeti.Data.Int.LinearDiophantine.IntervalCount
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.PrimeCounting
import scripts.DocRoles

set_option doc.verso true

/-!
# The multiplicative energy count of Burgess's method

Let $`p` be a modulus, $`\mathcal{A}` a finite set of positive integers at most $`A` that are units
modulo $`p`, and $`I = (M, M + N]` an interval of $`N` integers. For $`x \in \operatorname{ZMod}(p)`
let $`v(x)` be the number of pairs $`(a, n) \in \mathcal{A} \times I` with
$`n \equiv a(x, \operatorname{mod}(p))`. Burgess's method for character sums needs the second moment
$`V_2 = \sum_x v(x)^2`, the multiplicative energy of $`\mathcal{A}` and $`I` modulo $`p`.

Since every $`a \in \mathcal{A}` is a unit modulo $`p`, the pair $`(a, n)` determines
$`x = n a^{-1}`, so sums over $`x` weighted by $`v(x)` are sums over the pairs. In particular
$`v(x)^2` counts the pairs $`(a_1, n_1)`, $`(a_2, n_2)` with $`n_1 \equiv a_1 x` and
$`n_2 \equiv a_2 x`, and $`V_2` counts the quadruples with
$`a_2(n_1) \equiv a_1(n_2, \operatorname{mod}(p))`. If $`(a_1 + a_2) (N - 1) < p`, which holds when
$`a_1, a_2 \le A` and $`2 A N \le p`, Treviño's count {name}`Int.card_filter_mul_eq_mul_le_max`
bounds the solutions for one pair $`(a_1, a_2)` by $`N \gcd(a_1, a_2) / \max(a_1, a_2) + 1`, and for
$`a_1 = a_2` the solutions are the $`N` pairs $`n_1 = n_2`. Summing over the pairs $`(a_1, a_2)`
bounds $`V_2`; for the primes up to $`A`, where $`\gcd(a_1, a_2) = 1` for $`a_1 \ne a_2`, this is
McGown's bound $`V_2 \le \pi(A) N + 2 N \sum_a (\pi(a) - 1) / a + 2 \sum_a (\pi(a) - 1)`, the sums
over the primes $`a \le A`. For a prime modulus $`p`, every $`a` with $`0 < a \le A` is a unit
modulo $`p` once $`2 A N \le p` and $`N > 0`.

## Main results

* {forward}`Nat.sum_sum_primesLE_filter_ne_gcd_div_max_eq`: the sum of
  $`x \gcd(a_1, a_2) / \max(a_1, a_2) + 1` over the ordered pairs of distinct primes
  $`a_1, a_2 \le n` is $`2 x \sum_a (\pi a - 1) / a + 2 \sum_a (\pi a - 1)`, with $`\pi a - 1` in
  $`\mathbb{N}`; {forward}`Nat.card_primesLE_mul_add_sum_sum_filter_ne_gcd_div_max_eq` adds
  $`\#\operatorname{primesLE}(n) \, x = \pi n \, x`, which gives McGown's expression.
* {forward}`TauCeti.burgessCount` and {forward}`TauCeti.burgessEnergy`: the count $`v(x)` and the
  energy $`V_2`.
* {forward}`TauCeti.burgessCount_pos`: $`0 < v(x)` exactly when
  $`n \equiv a(x, \operatorname{mod}(p))` for some $`a \in \mathcal{A}` and $`n \in I`;
  {forward}`TauCeti.burgessEnergy_eq_zero`: $`V_2 = 0` exactly when $`v(x) = 0` for all $`x`.
* {forward}`TauCeti.burgessCount_eq_card_filter`: if $`I` casts injectively to
  {forward_lean}`ZMod p`, $`v(x)` is the number of $`a \in \mathcal{A}` with
  $`n \equiv a(x, \operatorname{mod}(p))` for some $`n \in I`. Hence the trivial bound
  {forward}`TauCeti.burgessCount_le_card`, $`v(x) \le \#\mathcal{A}`, its case
  {forward}`TauCeti.burgessCount_Ioc_le_card` for $`(M, M + N]` with $`N \le p`, and the value
  {forward}`TauCeti.burgessCount_singleton_left` for $`\mathcal{A} = \{a\}`.
* {forward}`TauCeti.sum_burgessCount_smul`: $`\sum_x v(x) \cdot w(x)` is the sum of $`w(n a^{-1})`
  over the pairs $`(a, n) \in \mathcal{A} \times I`; {forward}`TauCeti.sum_burgessCount` is
  $`V_1 = \sum_x v(x) = \#\mathcal{A} \, \#I`.
* {forward}`TauCeti.burgessEnergy_eq_sum_sum_card`: $`V_2` is the sum over
  $`(a_1, a_2) \in \mathcal{A} \times \mathcal{A}` of the number of $`(n_1, n_2) \in I \times I`
  with $`a_2(n_1) \equiv a_1(n_2, \operatorname{mod}(p))`.
* {forward}`TauCeti.burgessEnergy_Ioc_eq_card_mul_add_sum_sum`: for $`I = (M, M + N]` with
  $`N \le p`, the pairs $`a_1 = a_2` contribute $`\#\mathcal{A} \, N` to $`V_2`.
* {forward}`TauCeti.burgessEnergy_le_of_add_mul_lt`: if $`(a_1 + a_2) (N - 1) < p` for all
  $`a_1, a_2 \in \mathcal{A}`, then
  $`V_2 \le \#\mathcal{A} \, N + \sum_{a_1 \ne a_2} (N \gcd(a_1, a_2) / \max(a_1, a_2) + 1)`;
  {forward}`TauCeti.burgessEnergy_le` is the case $`a \le A` and $`2 A N \le p`, and
  {forward}`TauCeti.burgessEnergy_le_of_prime` is its case of a prime modulus.
* {forward}`TauCeti.burgessEnergy_primesLE_le`: McGown's bound for the primes up to $`A`;
  {forward}`TauCeti.burgessEnergy_primesLE_le_of_prime` is the case of a prime modulus.

The bounds take values in any linear ordered semifield, and $`\pi(a) - 1` is the subtraction in
$`\mathbb{N}`, which is the usual one since $`\pi(a) \ge 1` for a prime $`a`.

## References

* K. McGown, _Norm-Euclidean cyclic fields of prime degree_, Int. J. Number Theory 8 (2012),
  Lemmas A.6 and A.7.
* E. Treviño, _The Burgess inequality and the least k-th power non-residue_, Int. J. Number
  Theory 11 (2015), Lemma 5.
-/

public section

open Finset

namespace Nat

/-- The sum over the ordered pairs of distinct primes $`a_1, a_2 \le n` of
$`x \gcd(a_1, a_2) / \max(a_1, a_2) + 1`: distinct primes are coprime, and $`\pi a - 1` of the
primes up to {lean}`n` are below a prime $`a \le n`, so it is
$`2 x \sum_a (\pi a - 1) / a + 2 \sum_a (\pi a - 1)`, the sums over the primes $`a \le n`. -/
theorem sum_sum_primesLE_filter_ne_gcd_div_max_eq {K : Type*} [DivisionSemiring K] (n : ℕ)
    (x : K) :
    ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, (x * Nat.gcd a₁ a₂ / max a₁ a₂ + 1) =
      2 * x * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) / a +
        2 * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) := by
  -- Each term is `(π a - 1) (x / a + 1) = x (π a - 1) / a + (π a - 1)`; the natural number
  -- `π a - 1` commutes with `x`.
  have hterm (a : ℕ) : (primeCounting a - 1) • (x / a + 1) =
      x * (((primeCounting a - 1 : ℕ) : K) / a) + ((primeCounting a - 1 : ℕ) : K) := by
    rw [nsmul_eq_mul, mul_add, mul_one, ← mul_div_assoc, ← mul_div_assoc, Nat.cast_comm]
  calc ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, (x * Nat.gcd a₁ a₂ / max a₁ a₂ + 1)
      = ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁,
          (fun m : ℕ ↦ x / m + 1) (max a₁ a₂) := by
        refine sum_congr rfl fun a₁ ha₁ ↦ sum_congr rfl fun a₂ ha₂ ↦ ?_
        obtain ⟨ha₂, hne⟩ := mem_filter.mp ha₂
        rw [(coprime_primes (prime_of_mem_primesLE ha₁) (prime_of_mem_primesLE ha₂)).mpr
          hne.symm, cast_one, mul_one]
    _ = 2 • ∑ a ∈ primesLE n, (primeCounting a - 1) • (x / a + 1) :=
        sum_sum_primesLE_filter_ne_max_eq n fun m : ℕ ↦ x / m + 1
    _ = 2 * x * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) / a +
          2 * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) := by
        simp only [hterm, sum_add_distrib, ← mul_sum, nsmul_eq_mul, cast_ofNat, mul_add, mul_assoc]

/-- McGown's expression for the primes up to {lean}`n`: {lean}`#(primesLE n) * x` plus the sum over
the ordered pairs of distinct primes $`a_1, a_2 \le n` of $`x \gcd(a_1, a_2) / \max(a_1, a_2) + 1`
is $`\pi n \, x + 2 x \sum_a (\pi a - 1) / a + 2 \sum_a (\pi a - 1)`, the sums over the primes
$`a \le n`. -/
theorem card_primesLE_mul_add_sum_sum_filter_ne_gcd_div_max_eq {K : Type*} [DivisionSemiring K]
    (n : ℕ) (x : K) :
    #(primesLE n) * x +
        ∑ a₁ ∈ primesLE n, ∑ a₂ ∈ primesLE n with a₂ ≠ a₁, (x * Nat.gcd a₁ a₂ / max a₁ a₂ + 1) =
      primeCounting n * x + 2 * x * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) / a +
        2 * ∑ a ∈ primesLE n, ((primeCounting a - 1 : ℕ) : K) := by
  rw [primesLE_card_eq_primeCounting, sum_sum_primesLE_filter_ne_gcd_div_max_eq, add_assoc]

end Nat

namespace TauCeti

variable {p : ℕ} {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The count $`v(x)`: the number of pairs $`(a, n) \in \mathcal{A} \times I` with
$`n \equiv a(x, \operatorname{mod}(p))`. -/
def burgessCount (p : ℕ) (𝒜 : Finset ℕ) (I : Finset ℤ) (x : ZMod p) : ℕ :=
  #{y ∈ 𝒜 ×ˢ I | (y.2 : ZMod p) = y.1 * x}

/-- The definition of {name}`burgessCount`. -/
theorem burgessCount_def (𝒜 : Finset ℕ) (I : Finset ℤ) (x : ZMod p) :
    burgessCount p 𝒜 I x = #{y ∈ 𝒜 ×ˢ I | (y.2 : ZMod p) = y.1 * x} :=
  (rfl)

/-- The count $`v(x)` is positive exactly when some $`a \in \mathcal{A}` and $`n \in I` satisfy
$`n \equiv a(x, \operatorname{mod}(p))`. -/
@[simp, grind =]
theorem burgessCount_pos {𝒜 : Finset ℕ} {I : Finset ℤ} {x : ZMod p} :
    0 < burgessCount p 𝒜 I x ↔ ∃ a ∈ 𝒜, ∃ n ∈ I, (n : ZMod p) = a * x := by
  simp only [burgessCount_def, card_pos, filter_nonempty_iff, mem_product, Prod.exists]
  exact ⟨fun ⟨a, n, ⟨ha, hn⟩, h⟩ ↦ ⟨a, ha, n, hn, h⟩, fun ⟨a, ha, n, hn, h⟩ ↦ ⟨a, n, ⟨ha, hn⟩, h⟩⟩

/-- Without multipliers the count $`v(x)` is zero. -/
@[simp]
theorem burgessCount_empty_left (I : Finset ℤ) (x : ZMod p) : burgessCount p ∅ I x = 0 := by
  simp [burgessCount_def]

/-- On the empty interval the count $`v(x)` is zero. -/
@[simp]
theorem burgessCount_empty_right (𝒜 : Finset ℕ) (x : ZMod p) : burgessCount p 𝒜 ∅ x = 0 := by
  simp [burgessCount_def]

/-- If the cast {lean}`ℤ → ZMod p` is injective on {lean}`I`, each multiplier $`a` has at most one
$`n \in I` with $`n \equiv a(x, \operatorname{mod}(p))`, so $`v(x)` is the number of
$`a \in \mathcal{A}` for which some $`n \in I` satisfies $`n \equiv a(x, \operatorname{mod}(p))`. -/
theorem burgessCount_eq_card_filter (𝒜 : Finset ℕ) {I : Finset ℤ}
    (hI : Set.InjOn (Int.cast : ℤ → ZMod p) I) (x : ZMod p) :
    burgessCount p 𝒜 I x = #{a ∈ 𝒜 | ∃ n ∈ I, (n : ZMod p) = ((a : ℕ) : ZMod p) * x} := by
  rw [burgessCount_def]
  refine card_nbij Prod.fst (fun y hy ↦ ?_) (fun y hy z hz hyz ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨⟨ha, hn⟩, hy⟩ := mem_filter.1 hy |>.imp_left mem_product.1
    exact mem_filter.2 ⟨ha, y.2, hn, hy⟩
  · simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hy hz
    exact Prod.ext hyz (hI hy.1.2 hz.1.2 (by rw [hy.2, hz.2, hyz]))
  · obtain ⟨ha, n, hn, hnx⟩ := mem_filter.1 (mem_coe.1 ha)
    exact ⟨(a, n), mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨ha, hn⟩, hnx⟩), rfl⟩

/-- If the cast {lean}`ℤ → ZMod p` is injective on {lean}`I`, then $`v(x) \le \#\mathcal{A}`. -/
theorem burgessCount_le_card (𝒜 : Finset ℕ) {I : Finset ℤ}
    (hI : Set.InjOn (Int.cast : ℤ → ZMod p) I) (x : ZMod p) : burgessCount p 𝒜 I x ≤ #𝒜 := by
  rw [burgessCount_eq_card_filter 𝒜 hI]
  exact card_filter_le _ _

/-- If $`N \le p`, then the count $`v(x)` of {lean}`𝒜` and $`(M, M + N]` is at most {lean}`#𝒜`. -/
theorem burgessCount_Ioc_le_card (𝒜 : Finset ℕ) (M : ℤ) {N : ℕ} (h : N ≤ p) (x : ZMod p) :
    burgessCount p 𝒜 (Ioc M (M + N)) x ≤ #𝒜 := by
  obtain rfl | hN := N.eq_zero_or_pos
  · simp
  have : NeZero p := ⟨by omega⟩
  exact burgessCount_le_card 𝒜 (by rw [coe_Ioc, CharP.intCast_injOn_Ioc_iff (ZMod p) p]; omega) x

/-- For one multiplier {lean}`a`, if the cast {lean}`ℤ → ZMod p` is injective on {lean}`I`, then
$`v(x)` is $`1` if some $`n \in I` satisfies $`n \equiv a(x, \operatorname{mod}(p))`, and $`0`
otherwise. -/
theorem burgessCount_singleton_left (a : ℕ) {I : Finset ℤ}
    (hI : Set.InjOn (Int.cast : ℤ → ZMod p) I) (x : ZMod p) :
    burgessCount p {a} I x = if ∃ n ∈ I, (n : ZMod p) = a * x then 1 else 0 := by
  rw [burgessCount_eq_card_filter _ hI, filter_singleton]
  split_ifs <;> simp

/-- The multiplicative energy $`V_2 = \sum_x v(x)^2` of {lean}`𝒜` and {lean}`I` modulo {lean}`p`. -/
def burgessEnergy (p : ℕ) [NeZero p] (𝒜 : Finset ℕ) (I : Finset ℤ) : ℕ :=
  ∑ x : ZMod p, burgessCount p 𝒜 I x ^ 2

/-- The definition of {name}`burgessEnergy`. -/
theorem burgessEnergy_def [NeZero p] (𝒜 : Finset ℕ) (I : Finset ℤ) :
    burgessEnergy p 𝒜 I = ∑ x : ZMod p, burgessCount p 𝒜 I x ^ 2 :=
  (rfl)

/-- The energy $`V_2` is zero exactly when the count $`v(x)` is zero for every $`x`. -/
@[simp]
theorem burgessEnergy_eq_zero [NeZero p] {𝒜 : Finset ℕ} {I : Finset ℤ} :
    burgessEnergy p 𝒜 I = 0 ↔ ∀ x, burgessCount p 𝒜 I x = 0 := by
  simp [burgessEnergy_def, sum_eq_zero_iff]

/-- Without multipliers the energy $`V_2` is zero. -/
@[simp]
theorem burgessEnergy_empty_left [NeZero p] (I : Finset ℤ) : burgessEnergy p ∅ I = 0 := by
  simp [burgessEnergy_def]

/-- On the empty interval the energy $`V_2` is zero. -/
@[simp]
theorem burgessEnergy_empty_right [NeZero p] (𝒜 : Finset ℕ) : burgessEnergy p 𝒜 ∅ = 0 := by
  simp [burgessEnergy_def]

/-- *The weighted first moment.* If every $`a \in \mathcal{A}` is a unit modulo {lean}`p`, each pair
$`(a, n) \in \mathcal{A} \times I` has exactly one $`x = n a^{-1}` with
$`n \equiv a(x, \operatorname{mod}(p))`, so $`\sum_x v(x) \cdot w(x)` is the sum of $`w(n a^{-1})`
over the pairs $`(a, n) \in \mathcal{A} \times I`. -/
theorem sum_burgessCount_smul [NeZero p] {M : Type*} [AddCommMonoid M] (𝒜 : Finset ℕ)
    (I : Finset ℤ) (h𝒜 : ∀ a ∈ 𝒜, IsUnit (a : ZMod p)) (w : ZMod p → M) :
    ∑ x : ZMod p, burgessCount p 𝒜 I x • w x =
      ∑ y ∈ 𝒜 ×ˢ I, w ((y.2 : ZMod p) * (y.1 : ZMod p)⁻¹) := by
  rw [← sum_fiberwise' (𝒜 ×ˢ I) (fun y : ℕ × ℤ ↦ (y.2 : ZMod p) * (y.1 : ZMod p)⁻¹) w]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_const, burgessCount_def]
  congr 1
  refine congr_arg card (filter_congr fun y hy ↦ ?_)
  rw [ZMod.mul_inv_eq_iff_eq_mul_of_isUnit (h𝒜 _ (mem_product.1 hy).1), mul_comm x]

/-- *The first moment.* If every $`a \in \mathcal{A}` is a unit modulo {lean}`p`, then
$`V_1 = \sum_x v(x) = \#\mathcal{A} \, \#I`. -/
theorem sum_burgessCount [NeZero p] (𝒜 : Finset ℕ) (I : Finset ℤ)
    (h𝒜 : ∀ a ∈ 𝒜, IsUnit (a : ZMod p)) : ∑ x : ZMod p, burgessCount p 𝒜 I x = #𝒜 * #I := by
  simpa [card_product] using sum_burgessCount_smul 𝒜 I h𝒜 fun _ ↦ (1 : ℕ)

/-- *The energy as a count of quadruples.* If every $`a \in \mathcal{A}` is a unit modulo {lean}`p`,
then $`V_2 = \sum_x v(x)^2` is the sum over $`(a_1, a_2) \in \mathcal{A} \times \mathcal{A}` of the
number of $`(n_1, n_2) \in I \times I` with $`a_2(n_1) \equiv a_1(n_2, \operatorname{mod}(p))`. -/
theorem burgessEnergy_eq_sum_sum_card [NeZero p] (𝒜 : Finset ℕ) (I : Finset ℤ)
    (h𝒜 : ∀ a ∈ 𝒜, IsUnit (a : ZMod p)) :
    burgessEnergy p 𝒜 I =
      ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜, #{n ∈ I ×ˢ I | (a₂ : ZMod p) * n.1 = a₁ * n.2} := by
  calc burgessEnergy p 𝒜 I
      = ∑ y ∈ 𝒜 ×ˢ I, burgessCount p 𝒜 I ((y.2 : ZMod p) * (y.1 : ZMod p)⁻¹) := by
        rw [burgessEnergy_def, ← sum_burgessCount_smul 𝒜 I h𝒜]
        simp only [sq, smul_eq_mul]
    -- `(a₂, n₂)` is counted at `x = n₁ a₁⁻¹` exactly when `a₂ n₁ ≡ a₁ n₂`.
    _ = ∑ y ∈ 𝒜 ×ˢ I, #{z ∈ 𝒜 ×ˢ I | (z.1 : ZMod p) * y.2 = y.1 * z.2} := by
        refine sum_congr rfl fun y hy ↦ ?_
        rw [burgessCount_def]
        refine congr_arg card (filter_congr fun z _ ↦ ?_)
        rw [← mul_assoc, eq_comm,
          ZMod.mul_inv_eq_iff_eq_mul_of_isUnit (h𝒜 _ (mem_product.1 hy).1), mul_comm (z.2 : ZMod p)]
    _ = ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜, #{n ∈ I ×ˢ I | (a₂ : ZMod p) * n.1 = a₁ * n.2} := by
        simp only [card_filter, sum_product]
        exact sum_congr rfl fun a₁ _ ↦ sum_comm

/-- *The diagonal and the off-diagonal part of the energy.* If every $`a \in \mathcal{A}` is a unit
modulo {lean}`p` and $`N \le p`, the pairs $`a_1 = a_2` contribute $`\#\mathcal{A} \, N` to the
energy $`V_2` of {lean}`𝒜` and $`(M, M + N]`, so $`V_2` is $`\#\mathcal{A} \, N` plus the sum over
$`a_1 \ne a_2` of the number of $`(n_1, n_2) \in (M, M + N]^2` with
$`a_2(n_1) \equiv a_1(n_2, \operatorname{mod}(p))`. -/
theorem burgessEnergy_Ioc_eq_card_mul_add_sum_sum [NeZero p] (𝒜 : Finset ℕ)
    (hu : ∀ a ∈ 𝒜, IsUnit (a : ZMod p)) (M : ℤ) {N : ℕ} (h : N ≤ p) :
    burgessEnergy p 𝒜 (Ioc M (M + N)) = #𝒜 * N + ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜 with a₂ ≠ a₁,
      #{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} := by
  rw [burgessEnergy_eq_sum_sum_card 𝒜 _ hu, card_eq_sum_ones, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a₁ ha₁ ↦ ?_
  rw [one_mul, ← add_sum_erase _ _ ha₁, filter_ne',
    Int.card_filter_mul_eq_mul_self_of_isUnit (hu a₁ ha₁) M h]

/-- *The multiplicative energy count, pairwise form.* Let {lean}`𝒜` be a finite set of positive
integers that are units modulo {lean}`p`. If $`(a_1 + a_2) (N - 1) < p` for all
$`a_1, a_2 \in \mathcal{A}`, then the energy $`V_2` of {lean}`𝒜` and $`(M, M + N]` satisfies
$`V_2 \le \#\mathcal{A} \, N + \sum_{a_1 \ne a_2} (N \gcd(a_1, a_2) / \max(a_1, a_2) + 1)`. -/
theorem burgessEnergy_le_of_add_mul_lt [NeZero p] (𝒜 : Finset ℕ) (h𝒜 : ∀ a ∈ 𝒜, 0 < a)
    (hu : ∀ a ∈ 𝒜, IsUnit (a : ZMod p)) (M : ℤ) (N : ℕ)
    (h : ∀ a₁ ∈ 𝒜, ∀ a₂ ∈ 𝒜, (a₁ + a₂) * (N - 1) < p) :
    (burgessEnergy p 𝒜 (Ioc M (M + N)) : K) ≤
      #𝒜 * N + ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜 with a₂ ≠ a₁, ((N * Nat.gcd a₁ a₂ / max a₁ a₂ : K) + 1) := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  -- `N ≤ p`, since `2 (N - 1) ≤ (a₀ + a₀) (N - 1) < p` and `0 < p`.
  have hN : N ≤ p := by
    have h₀ := h a₀ ha₀ a₀ ha₀
    have h₂ : 2 * (N - 1) ≤ (a₀ + a₀) * (N - 1) :=
      Nat.mul_le_mul_right _ (by have := h𝒜 a₀ ha₀; omega)
    have := NeZero.pos p
    omega
  calc (burgessEnergy p 𝒜 (Ioc M (M + N)) : K)
      = #𝒜 * N + ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜 with a₂ ≠ a₁,
          (#{n ∈ Ioc M (M + N) ×ˢ Ioc M (M + N) | (a₂ : ZMod p) * n.1 = a₁ * n.2} : K) := by
        rw [burgessEnergy_Ioc_eq_card_mul_add_sum_sum 𝒜 hu M hN]
        norm_cast
    _ ≤ _ := by
        gcongr with a₁ ha₁ a₂ ha₂
        have ha₂' := (mem_filter.1 ha₂).1
        exact Int.card_filter_mul_eq_mul_le_max (lt_max_of_lt_right (h𝒜 a₂ ha₂')) M
          fun _ ↦ h a₁ ha₁ a₂ ha₂'

/-- *The multiplicative energy count.* Let {lean}`𝒜` be a finite set of positive integers at most
{lean}`A` that are units modulo {lean}`p`. If $`2 A N \le p`, then the energy $`V_2` of {lean}`𝒜`
and $`(M, M + N]` satisfies
$`V_2 \le \#\mathcal{A} \, N + \sum_{a_1 \ne a_2} (N \gcd(a_1, a_2) / \max(a_1, a_2) + 1)`. -/
theorem burgessEnergy_le [NeZero p] (𝒜 : Finset ℕ) {A : ℕ} (h𝒜 : ∀ a ∈ 𝒜, 0 < a ∧ a ≤ A)
    (hu : ∀ a ∈ 𝒜, IsUnit (a : ZMod p)) (M : ℤ) (N : ℕ) (h : 2 * A * N ≤ p) :
    (burgessEnergy p 𝒜 (Ioc M (M + N)) : K) ≤
      #𝒜 * N + ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜 with a₂ ≠ a₁, ((N * Nat.gcd a₁ a₂ / max a₁ a₂ : K) + 1) := by
  refine burgessEnergy_le_of_add_mul_lt 𝒜 (fun a ha ↦ (h𝒜 a ha).1) hu M N fun a₁ ha₁ a₂ ha₂ ↦ ?_
  -- Two multipliers `a₁, a₂ ≤ A` satisfy `(a₁ + a₂) (N - 1) < (a₁ + a₂) N ≤ 2 A N ≤ p`.
  have hle : (a₁ + a₂) * N ≤ p :=
    (Nat.mul_le_mul_right N (by have := (h𝒜 a₁ ha₁).2; have := (h𝒜 a₂ ha₂).2; omega)).trans h
  rcases N.eq_zero_or_pos with rfl | hN₀
  · simpa using NeZero.pos p
  · exact (Nat.mul_lt_mul_of_pos_left (by omega) (by have := (h𝒜 a₁ ha₁).1; omega)).trans_le hle

/-- *The multiplicative energy count for a prime modulus.* Let {lean}`p` be prime and {lean}`𝒜` a
finite set of positive integers at most {lean}`A`. If $`2 A N \le p`, then the energy $`V_2` of
{lean}`𝒜` and $`(M, M + N]` satisfies
$`V_2 \le \#\mathcal{A} \, N + \sum_{a_1 \ne a_2} (N \gcd(a_1, a_2) / \max(a_1, a_2) + 1)`.
-/
theorem burgessEnergy_le_of_prime [Fact p.Prime] (𝒜 : Finset ℕ) {A : ℕ}
    (h𝒜 : ∀ a ∈ 𝒜, 0 < a ∧ a ≤ A) (M : ℤ) (N : ℕ) (h : 2 * A * N ≤ p) :
    (burgessEnergy p 𝒜 (Ioc M (M + N)) : K) ≤
      #𝒜 * N + ∑ a₁ ∈ 𝒜, ∑ a₂ ∈ 𝒜 with a₂ ≠ a₁, ((N * Nat.gcd a₁ a₂ / max a₁ a₂ : K) + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, add_zero, Ioc_self, burgessEnergy_empty_right]
    positivity
  -- Every multiplier is a unit modulo `p`, since `0 < a ≤ A < p`.
  refine burgessEnergy_le 𝒜 h𝒜 (fun a ha ↦ ?_) M N h
  rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  refine Nat.not_dvd_of_pos_of_lt (h𝒜 a ha).1 ?_
  have := Nat.mul_le_mul_left (2 * A) hN
  nlinarith [(h𝒜 a ha).1, (h𝒜 a ha).2]

/-- *McGown's bound for prime multipliers.* Let $`v(x)` be the number of pairs $`(a, n)` of a prime
$`a \le A` and $`n \in (M, M + N]` with $`n \equiv a(x, \operatorname{mod}(p))`. If the primes
$`a \le A` are units modulo {lean}`p` and $`2 A N \le p`, then
$`\sum_x v(x)^2 \le \pi(A) N + 2 N \sum_a (\pi(a) - 1) / a + 2 \sum_a (\pi(a) - 1)`, the sums over
the primes $`a \le A`, with $`\pi(a) - 1` in $`\mathbb{N}`. -/
theorem burgessEnergy_primesLE_le [NeZero p] {A : ℕ}
    (hu : ∀ a ∈ A.primesLE, IsUnit (a : ZMod p)) (M : ℤ) (N : ℕ) (h : 2 * A * N ≤ p) :
    (burgessEnergy p A.primesLE (Ioc M (M + N)) : K) ≤
      A.primeCounting * N + 2 * N * ∑ a ∈ A.primesLE, ((a.primeCounting - 1 : ℕ) : K) / a +
        2 * ∑ a ∈ A.primesLE, ((a.primeCounting - 1 : ℕ) : K) :=
  (burgessEnergy_le _ (fun _ ha ↦ ⟨(Nat.prime_of_mem_primesLE ha).pos, Nat.le_of_mem_primesLE ha⟩)
    hu M N h).trans_eq (Nat.card_primesLE_mul_add_sum_sum_filter_ne_gcd_div_max_eq A (N : K))

/-- *McGown's bound for prime multipliers and a prime modulus.* Let {lean}`p` be prime and let
$`v(x)` be the number of pairs $`(a, n)` of a prime $`a \le A` and $`n \in (M, M + N]` with
$`n \equiv a(x, \operatorname{mod}(p))`. If $`2 A N \le p`, then
$`\sum_x v(x)^2 \le \pi(A) N + 2 N \sum_a (\pi(a) - 1) / a + 2 \sum_a (\pi(a) - 1)`, the sums over
the primes $`a \le A`, with $`\pi(a) - 1` in $`\mathbb{N}`. -/
theorem burgessEnergy_primesLE_le_of_prime [Fact p.Prime] {A : ℕ} (M : ℤ) (N : ℕ)
    (h : 2 * A * N ≤ p) :
    (burgessEnergy p A.primesLE (Ioc M (M + N)) : K) ≤
      A.primeCounting * N + 2 * N * ∑ a ∈ A.primesLE, ((a.primeCounting - 1 : ℕ) : K) / a +
        2 * ∑ a ∈ A.primesLE, ((a.primeCounting - 1 : ℕ) : K) :=
  (burgessEnergy_le_of_prime _
    (fun _ ha ↦ ⟨(Nat.prime_of_mem_primesLE ha).pos, Nat.le_of_mem_primesLE ha⟩) M N h).trans_eq
    (Nat.card_primesLE_mul_add_sum_sum_filter_ne_gcd_div_max_eq A (N : K))

end TauCeti
