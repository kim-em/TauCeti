/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Data.Nat.Periodic
import TauCeti.Algebra.BigOperators.Finset.Range
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and sums of periodic families over ranges and intervals

A product of an $`l`-periodic family $`f : \mathbb{N} \to M` over
{forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range (n₁ * l + n₀)` is the $`n_1`-th
power of the product over one period times the product over
{forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range n₀`. For instance, the generating
polynomials $`\prod_{j < n} (1 + q^{2j} X)` of the quantum binomial coefficients factor this way
when $`q^2` is a root of unity of order $`l`, which proves the quantum Lucas theorem.

Sequences arising from arithmetic functions regrouped by norm or extended by identity at $`0`
satisfy $`a(k + N) = a(k)` only for $`1 \le k`, since $`a(0)` need not agree with $`a(N)`. Because
only indices $`j \ge 1` enter
{forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`Icc (m + 1) (m + N)` and
{forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`Icc 1 n`, shifting $`j \mapsto 1 + i`
reduces products and sums over positive intervals to genuinely $`N`-periodic families on
$`\mathbb{N}`. When the period product $`\prod_{j \in \operatorname{Icc}(1, N)} a(j)` is $`1`
(additively, when $`\sum_{j \in \operatorname{Icc}(1, N)} a(j) = 0`), the partial products
$`m \mapsto \prod_{j \in \operatorname{Icc}(1, m)} a(j)` are $`N`-periodic on all of $`\mathbb{N}`
and depend only on $`m \bmod N`.

For an endomorphism $`\tau` of a commutative monoid (or additive monoid), the product (or sum) over
a full period {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range p` of a
$`\tau`-orbit $`a(i + 1) = \tau(a(i))` with $`a(p) = a(0)` is fixed by $`\tau`; in particular, norms
$`\prod_{i \in \operatorname{range}(p)} \tau^{[i]}(x)` of periodic points and ring-endomorphism
orbit products $`\prod_{i \in \operatorname{range}(p)} (\sigma^i)(x)` (for $`\sigma^p = 1`) are
fixed by the endomorphism.

## Main results

* {forward}`Finset.prod_range_mul_add_of_periodic`, {forward}`Finset.sum_range_mul_add_of_periodic`:
  a product or sum of an $`l`-periodic family over
  {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range (n₁ * l + n₀)` in terms of one
  period and a remainder.
* {forward}`Finset.prod_Ico_add_of_periodic`, {forward}`Finset.sum_Ico_add_of_periodic`: a product
  or sum of an $`l`-periodic family over $`\operatorname{Ico}(m, m + l)` equals that over
  {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range l`.
* {forward}`Finset.prod_range_add_mod`, {forward}`Finset.sum_range_add_mod`: a cyclic rotation of
  the first $`l` terms of a sequence has the same product or sum.
* {forward}`Finset.prod_range_mul_eq_pow_of_periodic`,
  {forward}`Finset.sum_range_mul_eq_nsmul_of_periodic`: a product or sum of $`k` full periods of an
  $`l`-periodic family, starting at any index, is the $`k`-th power or $`k`-fold multiple of the
  product or sum over one period.
* {forward}`Finset.prod_Icc_shift_eq_of_periodic`, {forward}`Finset.sum_Icc_shift_eq_of_periodic`:
  if $`a(k + N) = a(k)` for all $`1 \le k`, every block
  {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`Icc (m + 1) (m + N)` has the same
  product or sum as {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`Icc 1 N`.
* {forward}`Finset.prod_Icc_add_right_of_periodic`, {forward}`Finset.sum_Icc_add_right_of_periodic`
  and {forward}`Finset.prod_Icc_mul_eq_pow_of_periodic`,
  {forward}`Finset.sum_Icc_mul_eq_nsmul_of_periodic`: extending
  {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`Icc 1 m` by one period or taking $`m`
  full periods {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`Icc 1 (m * N)`.
* {forward}`Finset.periodic_prod_Icc_of_prod_eq_one`,
  {forward}`Finset.periodic_sum_Icc_of_sum_eq_zero` and
  {forward}`Finset.prod_Icc_eq_prod_Icc_mod_of_prod_eq_one`,
  {forward}`Finset.sum_Icc_eq_sum_Icc_mod_of_sum_eq_zero`: when the period product is $`1` (or
  period sum is $`0`), $`m \mapsto \prod_{j \in \operatorname{Icc}(1, m)} a(j)` is $`N`-periodic on
  all of $`\mathbb{N}` and agrees with its value at $`m \bmod N`.
* {forward}`Finset.map_prod_range_eq_self_of_periodic`,
  {forward}`Finset.map_sum_range_eq_self_of_periodic`,
  {forward}`Finset.isFixedPt_prod_range_iterate_of_isPeriodicPt`,
  {forward}`Finset.isFixedPt_sum_range_iterate_of_isPeriodicPt`, and
  {forward}`Finset.isFixedPt_prod_range_pow_apply`: an endomorphism fixes the product or sum over
  {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range p` of any $`p`-periodic orbit.
* {forward}`Finset.isPeriodicPt_of_isFixedPt_prod_range_iterate`,
  {forward}`Finset.isPeriodicPt_of_isFixedPt_sum_range_iterate`: conversely, over a
  left-cancellative commutative monoid (or additive monoid), an endomorphism fixing the orbit
  product or sum over {forward_lean (ns := Finset.sum_Icc_add_right_of_periodic)}`range p` of $`x`
  has $`x` as a $`p`-periodic point; in particular
  {forward}`RingHom.pow_apply_eq_self_of_sum_range_pow_apply_eq_one`:
  $`\sum_{i \in \operatorname{range}(p)} (\sigma^i)(c) = 1` implies $`(\sigma^p) c = c`.
-/

public section

namespace Finset

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- A product over {lean}`range (n₁ * l + n₀)` of an {lean}`l`-periodic family is the {lean}`n₁`-th
power of the product over one period times the product over {lean}`range n₀`. -/
@[to_additive sum_range_mul_add_of_periodic
  /-- A sum over `range (n₁ * l + n₀)` of an `l`-periodic family is `n₁` times the sum over one
  period plus the sum over `range n₀`. -/]
theorem prod_range_mul_add_of_periodic {f : ℕ → M} {l : ℕ}
    (hf : Function.Periodic f l) (n₁ n₀ : ℕ) :
    ∏ j ∈ range (n₁ * l + n₀), f j = (∏ j ∈ range l, f j) ^ n₁ * ∏ j ∈ range n₀, f j := by
  have h (j i : ℕ) : f (l * j + i) = f i := by simpa [mul_comm l, add_comm] using hf.nat_mul j i
  rw [prod_range_add, mul_comm n₁, prod_range_mul_eq_prod_prod]
  simp only [h, prod_const, card_range]

/-- A product over {lean}`Ico m (m + l)` of an {lean}`l`-periodic family equals its product over
{lean}`range l`. -/
@[to_additive
  /-- A sum over `Ico m (m + l)` of an `l`-periodic family equals its sum over `range l`. -/]
theorem prod_Ico_add_of_periodic {f : ℕ → M} {l : ℕ} (hf : Function.Periodic f l) (m : ℕ) :
    ∏ j ∈ Ico m (m + l), f j = ∏ j ∈ range l, f j := by
  rw [← Nat.image_Ico_mod m l, prod_image (Nat.mod_injOn_Ico m l)]
  exact prod_congr rfl fun j _ ↦ (hf.map_mod_nat j).symm

/-- A cyclic rotation {lean}`f (r % l)`, {lean}`f ((r + 1) % l)`, …, {lean}`f ((r + l - 1) % l)` of
the first {lean}`l` terms of a sequence has the same product. -/
@[to_additive
  /-- A cyclic rotation `f (r % l), f ((r + 1) % l), …, f ((r + l - 1) % l)` of the first `l` terms
  of a sequence has the same sum. -/]
theorem prod_range_add_mod (f : ℕ → M) (l r : ℕ) :
    ∏ i ∈ range l, f ((r + i) % l) = ∏ i ∈ range l, f i := by
  have h := prod_Ico_add_of_periodic (f := fun i ↦ f (i % l)) (l := l) (fun i ↦ by simp) r
  rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left] at h
  rw [h]
  exact prod_congr rfl fun i hi ↦ by rw [Nat.mod_eq_of_lt (mem_range.1 hi)]

/-- A product over {lean}`range (l * k)` of an {lean}`l`-periodic family, read from any index
{lean}`j` on, is the {lean}`k`-th power of its product over one period {lean}`range l`. -/
@[to_additive sum_range_mul_eq_nsmul_of_periodic
  /-- A sum over `range (l * k)` of an `l`-periodic family, read from any index `j` on, is `k`
  times its sum over one period `range l`. -/]
theorem prod_range_mul_eq_pow_of_periodic {f : ℕ → M} {l : ℕ} (hf : Function.Periodic f l)
    (j k : ℕ) : ∏ m ∈ range (l * k), f (j + m) = (∏ m ∈ range l, f m) ^ k := by
  have hj : Function.Periodic (fun m ↦ f (j + m)) l := fun m ↦ by
    simp only [← add_assoc, hf (j + m)]
  have h1 : ∏ m ∈ range l, f (j + m) = ∏ m ∈ range l, f m := by
    rw [← prod_Ico_add_of_periodic hf j, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
  simpa [mul_comm l k, h1] using prod_range_mul_add_of_periodic hj k 0

section PositivePeriodic

variable {a : ℕ → M} {N : ℕ}

/-- *Periodicity of block products.* If $`a(k + N) = a(k)` for every $`k \ge 1`, every block of
{lean}`N` consecutive positive indices has the same product as {lean}`Icc 1 N`. -/
@[to_additive
  /-- *Periodicity of block sums.* If `a (k + N) = a k` for every `k ≥ 1`, every block of `N`
  consecutive positive indices has the same sum as `Icc 1 N`. -/]
theorem prod_Icc_shift_eq_of_periodic (hper : ∀ k, 1 ≤ k → a (k + N) = a k) (m : ℕ) :
    ∏ j ∈ Icc (m + 1) (m + N), a j = ∏ j ∈ Icc 1 N, a j := by
  let b : ℕ → M := fun i ↦ a (1 + i)
  have hb : Function.Periodic b N := fun i ↦ by
    simpa [b, add_assoc] using hper (1 + i) (Nat.le_add_right 1 i)
  have hlhs : ∏ j ∈ Icc (m + 1) (m + N), a j = ∏ i ∈ Ico m (m + N), b i := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, prod_Ico_eq_prod_range]
    simp [b, add_assoc, add_left_comm, add_comm]
  have hrhs : ∏ j ∈ Icc 1 N, a j = ∏ i ∈ range N, b i := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [b]
  rw [hlhs, hrhs, prod_Ico_add_of_periodic hb m]

/-- Extending {lean}`Icc 1 m` by one period {lean}`N` multiplies by {lean}`∏ j ∈ Icc 1 N, a j`. -/
@[to_additive
  /-- Extending `Icc 1 m` by one period `N` adds `∑ j ∈ Icc 1 N, a j`. -/]
theorem prod_Icc_add_right_of_periodic (hper : ∀ k, 1 ≤ k → a (k + N) = a k) (m : ℕ) :
    ∏ j ∈ Icc 1 (m + N), a j = (∏ j ∈ Icc 1 m, a j) * ∏ j ∈ Icc 1 N, a j := by
  let b : ℕ → M := fun i ↦ a (1 + i)
  have hb : Function.Periodic b N := fun i ↦ by
    simpa [b, add_assoc] using hper (1 + i) (Nat.le_add_right 1 i)
  have hIcc (k : ℕ) : ∏ j ∈ Icc 1 k, a j = ∏ i ∈ range k, b i := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [b]
  rw [hIcc (m + N), hIcc m, hIcc N, show m + N = 1 * N + m by omega,
    prod_range_mul_add_of_periodic hb 1 m, pow_one, mul_comm]

/-- Taking the product over {lean}`m` full periods {lean}`Icc 1 (m * N)` gives the {lean}`m`-th
power of the period product {lean}`∏ j ∈ Icc 1 N, a j`. -/
@[to_additive sum_Icc_mul_eq_nsmul_of_periodic
  /-- Summing `m` full periods `Icc 1 (m * N)` gives `m` times the period sum
  `∑ j ∈ Icc 1 N, a j`. -/]
theorem prod_Icc_mul_eq_pow_of_periodic (hper : ∀ k, 1 ≤ k → a (k + N) = a k) (m : ℕ) :
    ∏ j ∈ Icc 1 (m * N), a j = (∏ j ∈ Icc 1 N, a j) ^ m := by
  let b : ℕ → M := fun i ↦ a (1 + i)
  have hb : Function.Periodic b N := fun i ↦ by
    simpa [b, add_assoc] using hper (1 + i) (Nat.le_add_right 1 i)
  have hIcc (k : ℕ) : ∏ j ∈ Icc 1 k, a j = ∏ i ∈ range k, b i := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [b]
  simpa using (hIcc (m * N)).trans
    ((prod_range_mul_add_of_periodic hb m 0).trans (by simp [hIcc N]))

/-- *Partial products of a unit-period sequence are periodic on all of $`\mathbb{N}`.* Even when
$`a(k + N) = a(k)` holds only for $`1 \le k`, triviality of the period product
{lean}`∏ j ∈ Icc 1 N, a j = 1` makes $`m \mapsto \prod_{j \in \operatorname{Icc}(1, m)} a(j)`
periodic of period {lean}`N` for every $`m \ge 0`. -/
@[to_additive
  /-- *Partial sums of a zero-mean periodic sequence are periodic on all of `ℕ`.* Even when
  `a (k + N) = a k` holds only for `1 ≤ k`, vanishing of the period sum `∑ j ∈ Icc 1 N, a j = 0`
  makes `m ↦ ∑ j ∈ Icc 1 m, a j` periodic of period `N` for every `m ≥ 0`. -/]
theorem periodic_prod_Icc_of_prod_eq_one (hper : ∀ k, 1 ≤ k → a (k + N) = a k)
    (hprod : ∏ j ∈ Icc 1 N, a j = 1) :
    Function.Periodic (fun m ↦ ∏ j ∈ Icc 1 m, a j) N := fun m ↦ by
  simp only [prod_Icc_add_right_of_periodic hper m, hprod, mul_one]

/-- If {lean}`a` is {lean}`N`-periodic on $`k \ge 1` with period product $`1`, the partial product
up to {lean}`m` depends only on {lean}`m % N`. -/
@[to_additive
  /-- If `a` is `N`-periodic on `k ≥ 1` with vanishing period sum, the partial sum up to `m`
  depends only on `m % N`. -/]
theorem prod_Icc_eq_prod_Icc_mod_of_prod_eq_one (hper : ∀ k, 1 ≤ k → a (k + N) = a k)
    (hprod : ∏ j ∈ Icc 1 N, a j = 1) (m : ℕ) :
    ∏ j ∈ Icc 1 m, a j = ∏ j ∈ Icc 1 (m % N), a j :=
  ((periodic_prod_Icc_of_prod_eq_one hper hprod).map_mod_nat m).symm

end PositivePeriodic

/-- If a monoid endomorphism {lean}`τ` shifts a periodic sequence {lean}`a` by
$`a(i + 1) = \tau(a(i))` with {lean}`a p = a 0`, then {lean}`τ` fixes the product
{lean}`∏ i ∈ range p, a i`. -/
@[to_additive
  /-- If an additive monoid endomorphism `τ` shifts a periodic sequence `a` by
  `a (i + 1) = τ (a i)` with `a p = a 0`, then `τ` fixes the sum `∑ i ∈ range p, a i`. -/]
theorem map_prod_range_eq_self_of_periodic {p : ℕ} (τ : M →* M) (a : ℕ → M)
    (h_period : a p = a 0) (h_succ : ∀ i : ℕ, a (i + 1) = τ (a i)) :
    τ (∏ i ∈ range p, a i) = ∏ i ∈ range p, a i := by
  cases p with
  | zero => simp
  | succ p =>
    calc
      τ (∏ i ∈ range (p + 1), a i) = ∏ i ∈ range (p + 1), a (i + 1) := by
        simp only [map_prod, h_succ]
      _ = (∏ i ∈ range p, a (i + 1)) * a (p + 1) := prod_range_succ _ p
      _ = ∏ i ∈ range (p + 1), a i := by rw [h_period, prod_range_succ']

/-- If {lean}`x` is {lean}`p`-periodic under a monoid endomorphism {lean}`τ`, then {lean}`τ` fixes
the orbit product {lean}`∏ i ∈ range p, τ^[i] x`. -/
@[to_additive
  /-- If `x` is `p`-periodic under an additive monoid endomorphism `τ`, then `τ` fixes the orbit
  sum `∑ i ∈ range p, τ^[i] x`. -/]
theorem isFixedPt_prod_range_iterate_of_isPeriodicPt {p : ℕ} {τ : M →* M} {x : M}
    (hx : Function.IsPeriodicPt τ p x) :
    Function.IsFixedPt τ (∏ i ∈ range p, τ^[i] x) :=
  map_prod_range_eq_self_of_periodic τ (fun i ↦ τ^[i] x) hx fun i ↦
    Function.iterate_succ_apply' τ i x

end CommMonoid

section LeftCancel

variable {M : Type*} [CommMonoid M] [IsLeftCancelMul M]

/-- Conversely, in a left-cancellative commutative monoid, if a monoid endomorphism {lean}`τ` fixes
the orbit product {lean}`∏ i ∈ range p, τ^[i] x`, then {lean}`x` is {lean}`p`-periodic under
{lean}`τ`. -/
@[to_additive
  /-- Conversely, in a left-cancellative commutative additive monoid, if an additive monoid
  endomorphism `τ` fixes the orbit sum `∑ i ∈ range p, τ^[i] x`, then `x` is `p`-periodic
  under `τ`. -/]
theorem isPeriodicPt_of_isFixedPt_prod_range_iterate {p : ℕ} {τ : M →* M} {x : M}
    (hx : Function.IsFixedPt τ (∏ i ∈ range p, τ^[i] x)) : Function.IsPeriodicPt τ p x := by
  have hτ : ∏ i ∈ range p, τ^[i + 1] x = ∏ i ∈ range p, τ^[i] x := by
    simpa only [Function.IsFixedPt, map_prod, Function.iterate_succ_apply'] using hx
  have h := (prod_range_succ (fun i ↦ τ^[i] x) p).symm.trans
    (prod_range_succ' (fun i ↦ τ^[i] x) p)
  rw [hτ] at h
  exact mul_left_cancel h

end LeftCancel

/-- If the orbit sum {lean}`∑ i ∈ range p, (σ ^ i) c` of {lean}`c` under a ring endomorphism
{lean}`σ` is $`1`, then $`\sigma^p` fixes {lean}`c`: {lean}`σ` fixes the orbit sum, since
{lean}`σ 1 = 1`. -/
theorem _root_.RingHom.pow_apply_eq_self_of_sum_range_pow_apply_eq_one {R : Type*}
    [NonAssocSemiring R] [IsLeftCancelAdd R] (σ : R →+* R) {p : ℕ} {c : R}
    (hc : ∑ i ∈ range p, (σ ^ i) c = 1) : (σ ^ p) c = c := by
  have hfix : Function.IsFixedPt (σ : R →+ R) (∑ i ∈ range p, (σ : R →+ R)^[i] c) := by
    simp only [AddMonoidHom.coe_ofClass, ← RingHom.coe_pow, hc, Function.IsFixedPt, map_one]
  have hper := isPeriodicPt_of_isFixedPt_sum_range_iterate hfix
  rw [AddMonoidHom.coe_ofClass] at hper
  -- `Function.IsPeriodicPt σ p c` unfolds to `σ^[p] c = c`.
  rw [RingHom.coe_pow]
  exact hper

/-- If a ring endomorphism {lean}`σ` satisfies $`\sigma^p = 1`, then {lean}`σ` fixes the norm
product {lean}`∏ i ∈ range p, (σ ^ i) x` for every {lean}`x`. -/
theorem isFixedPt_prod_range_pow_apply {R : Type*} [CommSemiring R] {σ : R →+* R} {p : ℕ}
    (hσ : σ ^ p = 1) (x : R) :
    Function.IsFixedPt σ (∏ i ∈ range p, (σ ^ i) x) :=
  map_prod_range_eq_self_of_periodic (σ : R →* R) (fun i ↦ (σ ^ i) x)
    (by rw [hσ, pow_zero]) fun i ↦ by simp [pow_succ']

end Finset
