/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.PowSubPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Valuations of geometric sums of power length

In a ring $`R` with a valuation $`v`, an element $`\alpha` with $`v \alpha \le 1` satisfies
$`v (\alpha^k - 1) \le v (\alpha - 1)` for every $`k : \mathbb{N}`, so the geometric sum
$`\sum_{i \in \operatorname{range}(d)} \alpha^i` differs from $`d` by an element of valuation at
most $`v (\alpha - 1)`. Hence
$`v\left(\sum_{i \in \operatorname{range}(d)} \alpha^i\right) \le \max(v(\alpha - 1), v((d : R)))`.
Factoring $`\sum_{i \in \operatorname{range}(d^n)} \alpha^i` inductively via
{name}`TauCeti.geom_sum_range_mul` yields the $`n`-th power bound
$`v\left(\sum_{i \in \operatorname{range}(d^n)} \alpha^i\right) \le \max(v(\alpha - 1), v((d : R)))^n`,
together with its {name}`AddValuation` counterpart and the induced divisibility criterion whenever
$`v` (for example a pullback {name}`Valuation.comap` of $`v'` along $`f`) reflects divisibility by
$`(d : R)^m`. Applied to $`1 + x`, the power-length bound controls $`(1 + x)^{d^n} - 1` by factoring
it as the geometric sum times $`x`.

## Main results

* {forward}`Valuation.map_geom_sum_le_max`:
  $`v\left(\sum_{i \in \operatorname{range}(d)} \alpha^i\right) \le \max(v(\alpha - 1), v((d : R)))`
  when $`v \alpha \le 1`.
* {forward}`Valuation.map_geom_sum_pow_le`:
  $`v\left(\sum_{i \in \operatorname{range}(d^n)} \alpha^i\right) \le \max(v(\alpha - 1), v((d : R)))^n`
  when $`v \alpha \le 1`.
* {forward}`Valuation.map_one_add_pow_pow_sub_one_le`:
  $`v((1 + x)^{p^n} - 1) \le v(x) \cdot \max(v((p : R)), v(x))^n` when $`v x \le 1`.
* {forward}`Valuation.pow_dvd_geom_sum_pow`: divisibility
  $`(d : R)^m \mid \sum_{i \in \operatorname{range}(d^n)} \alpha^i` whenever $`v` reflects
  divisibility by $`(d : R)^m` and $`\max (v (\alpha - 1)) (v (d : R))^n \le v (d : R)^m`.
* {forward}`AddValuation.min_le_map_geom_sum`,
  {forward}`AddValuation.nsmul_min_le_map_geom_sum_pow`, and
  {forward}`AddValuation.pow_dvd_geom_sum_pow`: additive-valuation counterparts.

## Provenance

Adapted from the source's Gauss-valuation geometric-sum lemma in
[grh/src/Lib/General/NumberTheory/GaussValuation.lean][GaussValuation] and
the source's geometric-sum divisibility lemma in
[grh/src/Lib/General/NumberTheory/CoefficientInclusion.lean][CoefficientInclusion] of
https://github.com/lsernau/grh-lean (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized from $`\operatorname{intQpBar}(\mathcal{l})` and prime $`\mathcal{l}` to arbitrary
valuations and additive valuations on rings and arbitrary base $`d : \mathbb{N}`.

[GaussValuation]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/GaussValuation.lean
[CoefficientInclusion]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/CoefficientInclusion.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- For a valuation {lean}`v` on a ring {lean}`R` and $`\alpha : R` with {lean}`v α ≤ 1`, the
geometric sum of length {lean}`d` has valuation at most {lean}`max (v (α - 1)) (v (d : R))`. -/
theorem map_geom_sum_le_max (v : Valuation R Γ₀) {α : R} (hα : v α ≤ 1) (d : ℕ) :
    v (∑ i ∈ Finset.range d, α ^ i) ≤ max (v (α - 1)) (v (d : R)) := by
  have hsplit : ∑ i ∈ Finset.range d, α ^ i = (∑ i ∈ Finset.range d, (α ^ i - 1)) + (d : R) := by
    simp
  have hdiff : v (∑ i ∈ Finset.range d, (α ^ i - 1)) ≤ v (α - 1) :=
    v.map_sum_le fun i _ ↦ v.map_pow_sub_one_le hα i
  rw [hsplit]
  exact (v.map_add _ _).trans (max_le_max hdiff le_rfl)

/-- For a valuation {lean}`v` on a ring {lean}`R` and $`\alpha : R` with {lean}`v α ≤ 1`, the
geometric sum of length $`d^n` has valuation at most {lean}`max (v (α - 1)) (v (d : R)) ^ n`. -/
theorem map_geom_sum_pow_le (v : Valuation R Γ₀) {α : R} (hα : v α ≤ 1) (d n : ℕ) :
    v (∑ i ∈ Finset.range (d ^ n), α ^ i) ≤ max (v (α - 1)) (v (d : R)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hαpow : v (α ^ d ^ n) ≤ 1 := (v.map_pow α (d ^ n)).trans_le (pow_le_one hα _)
    have hsub : v (α ^ d ^ n - 1) ≤ v (α - 1) := v.map_pow_sub_one_le hα (d ^ n)
    have hstep : v (∑ j ∈ Finset.range d, (α ^ d ^ n) ^ j) ≤ max (v (α - 1)) (v (d : R)) :=
      (v.map_geom_sum_le_max hαpow d).trans (max_le_max hsub le_rfl)
    rw [pow_succ, TauCeti.geom_sum_range_mul, map_mul, pow_succ]
    exact mul_le_mul' ih hstep

/-- Taking the $`p^n`-th power of an element $`1 + x` of the closed unit ball contracts its
distance from $`1` by a factor bounded by {lean}`(max (v p) (v x))^n`. -/
theorem map_one_add_pow_pow_sub_one_le (v : Valuation R Γ₀) {x : R} (hx : v x ≤ 1)
    (p n : ℕ) : v ((1 + x) ^ p ^ n - 1) ≤ v x * max (v (p : R)) (v x) ^ n := by
  have hval : v (1 + x) ≤ 1 := (v.map_add 1 x).trans (by simp [hx])
  rw [← geom_sum_mul, add_sub_cancel_left, map_mul, mul_comm]
  exact mul_le_mul_right (by simpa [max_comm] using v.map_geom_sum_pow_le hval p n) _

/-- If a valuation {lean}`v` on {lean}`R` reflects divisibility by $`(d : R)^m` and
{lean}`max (v (α - 1)) (v (d : R)) ^ n ≤ v (d : R) ^ m`, then $`(d : R)^m` divides
{lean}`∑ i ∈ Finset.range (d ^ n), α ^ i` in {lean}`R`. -/
theorem pow_dvd_geom_sum_pow (v : Valuation R Γ₀) {α : R} {d m n : ℕ}
    (hv : ∀ z' : R, v z' ≤ v ((d : R) ^ m) → (d : R) ^ m ∣ z')
    (h : max (v (α - 1)) (v (d : R)) ^ n ≤ v (d : R) ^ m) :
    (d : R) ^ m ∣ ∑ i ∈ Finset.range (d ^ n), α ^ i := by
  refine hv _ ?_
  rw [v.map_pow]
  rcases n with _ | n
  · simpa only [pow_zero, Finset.range_one, Finset.sum_singleton, map_one] using h
  · rcases le_or_gt (v α) 1 with hα | hα
    · exact (v.map_geom_sum_pow_le hα d (n + 1)).trans h
    · have hsub : v (α - 1) = v α := v.map_sub_eq_of_lt_left (v.map_one.symm ▸ hα)
      have hmax : 1 < max (v (α - 1)) (v (d : R)) :=
        hα.trans_le (hsub ▸ le_max_left _ _)
      have hpow := one_lt_pow hmax n.succ_ne_zero
      exact absurd ((hpow.trans_le h).trans_le (pow_le_one (v.map_natCast_le_one d) m))
        (lt_irrefl 1)

end Valuation

-- `AddValuation R Γ₀` is definitionally `Valuation R (Multiplicative Γ₀ᵒᵈ)`.
-- Thus `toValuation` reverses inequalities, turns `min` into `max`, and turns
-- additive zero and natural multiples into multiplicative one and powers.
namespace AddValuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedAddCommMonoidWithTop Γ₀]

/-- Additive-valuation form of {name}`Valuation.map_geom_sum_le_max`: if {lean}`0 ≤ v α`, then
{lean}`min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range d, α ^ i)`. -/
theorem min_le_map_geom_sum (v : AddValuation R Γ₀) {α : R} (hα : 0 ≤ v α) (d : ℕ) :
    min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range d, α ^ i) :=
  v.toValuation.map_geom_sum_le_max hα d

/-- Additive-valuation form of {name}`Valuation.map_geom_sum_pow_le`: if {lean}`0 ≤ v α`, then
{lean}`n • min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range (d ^ n), α ^ i)`. -/
theorem nsmul_min_le_map_geom_sum_pow (v : AddValuation R Γ₀) {α : R} (hα : 0 ≤ v α) (d n : ℕ) :
    n • min (v (α - 1)) (v (d : R)) ≤ v (∑ i ∈ Finset.range (d ^ n), α ^ i) :=
  v.toValuation.map_geom_sum_pow_le hα d n

/-- Additive-valuation form of {name}`Valuation.pow_dvd_geom_sum_pow`: if {lean}`v` reflects
divisibility by $`(d : R)^m` and {lean}`m • v (d : R) ≤ n • min (v (α - 1)) (v (d : R))`, then
$`(d : R)^m` divides {lean}`∑ i ∈ Finset.range (d ^ n), α ^ i` in {lean}`R`. -/
theorem pow_dvd_geom_sum_pow (v : AddValuation R Γ₀) {α : R} {d m n : ℕ}
    (hv : ∀ z' : R, v ((d : R) ^ m) ≤ v z' → (d : R) ^ m ∣ z')
    (h : m • v (d : R) ≤ n • min (v (α - 1)) (v (d : R))) :
    (d : R) ^ m ∣ ∑ i ∈ Finset.range (d ^ n), α ^ i :=
  v.toValuation.pow_dvd_geom_sum_pow hv h

end AddValuation
