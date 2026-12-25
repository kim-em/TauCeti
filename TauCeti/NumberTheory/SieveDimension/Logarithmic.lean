/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.AbelSummation
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic sieve dimension

A density $`g : \mathbb{N} \to \mathbb{R}` on a set $`P` of natural numbers has _logarithmic sieve
dimension_ $`\kappa` with constant $`C` if
$`\sum_{p \in P,\ p \text{ prime},\ p \le z} g(p) \log p \le \kappa \log z + C` for every real
$`z \ge 2`. This is the hypothesis under which the sieve of Eratosthenes, with Rankin's trick, gives
an estimate of the right order: in the classical applications $`g(p) = \omega(p) / p` for a number
$`\omega(p)` of excluded residue classes modulo $`p`.

In the formulas of this file, an index $`p \in P \text{ prime},\ p \le z` means the primes
$`p \le z` in $`P`: the sums and products run over
$`\{p \in \operatorname{primesLE}(\lfloor z \rfloor) \mid p \in P\}`, and composite members of $`P`
play no role.

The predicate records only the displayed inequality. Under it the sum of $`g(p)` over the selected
primes up to $`z`, and the tilted sum of $`g(p) p^{1 / \log z}`, are at most
$`\kappa \log \log z + O(1)`, with no sign condition on $`g`, $`\kappa` or $`C`; and when its
factors are nonnegative the finite Euler product $`\prod (1 + g(p) p^{1 / \log z})` over the same
primes is $`O((\log z)^{\kappa})`. The constants are explicit. No theorem on the distribution of
primes is used: the bounds follow from the hypothesis by summation by parts.

## Main definitions

* {forward_lean}`TauCeti.HasLogSieveDimension P g κ C`: the bound
  $`\sum_{p \in P,\ p \text{ prime},\ p \le z} g(p) \log p \le \kappa \log z + C` for every real
  $`z \ge 2`.

## Main results

* {forward}`TauCeti.HasLogSieveDimension.mono_const`,
  {forward}`TauCeti.HasLogSieveDimension.mono_dim`,
  {forward}`TauCeti.HasLogSieveDimension.mono_density`: monotonicity in the constant, the dimension
  and the density.
* {forward}`TauCeti.hasLogSieveDimension_congr`: the predicate depends only on the primes of $`P`.
* {forward}`TauCeti.HasLogSieveDimension.dim_nonneg`: for a density nonnegative at the primes of
  $`P` the dimension is nonnegative.
* {forward}`TauCeti.hasLogSieveDimension_empty_iff`: on the empty set the predicate holds exactly
  when $`0 \le \kappa` and $`0 \le \kappa \log 2 + C`.
* {forward}`TauCeti.HasLogSieveDimension.sum_le_mul_log_log_add`: for $`z \ge 2`, with no sign
  condition on $`g`, $`\kappa` or $`C`, the sum of $`g(p)` over the primes $`p \le z` in $`P` is at
  most $`\kappa \log \log z + (\kappa - \kappa \log \log 2 + C / \log 2)`.
* {forward}`TauCeti.HasLogSieveDimension.sum_mul_rpow_le`: for $`z \ge 2`, with no sign condition on
  $`g`, $`\kappa` or $`C`, the sum of $`g(p) p^{1 / \log z}` over the primes $`p \le z` in $`P` is
  at most $`\kappa \log \log z + A`, where
  $`A = \kappa - \kappa \log \log 2 + C / \log 2 + 2 (|\kappa| + \max C 0 / \log 2)`.
* {forward}`TauCeti.HasLogSieveDimension.prod_one_add_mul_rpow_le`: for $`z \ge 2`, if the factors
  $`1 + g(p) p^{1 / \log z}` at the primes $`p \le z` in $`P` are nonnegative, their product is at
  most $`\exp A (\log z)^{\kappa}`.
* {forward}`TauCeti.HasLogSieveDimension.exists_prod_one_add_mul_rpow_le`: if $`g(p) \ge -\exp (-1)`
  at the primes of $`P`, the same bound for every $`z \ge 2` with an unspecified constant $`K > 0`
  in place of $`\exp A`.

## References

* K. S. Kedlaya, _Notes on analytic number theory_, Chapter 11, §11.4: the hypothesis is
  (11.4.1), and the Euler product bound is the step of Exercise 11.6.1 after Rankin's trick.
-/

public section

open Finset

namespace TauCeti

variable {P : Set ℕ} {g g' : ℕ → ℝ} {κ κ' C C' z : ℝ}

open Classical in
/-- A density {lean}`g` on a set {lean}`P` of naturals has logarithmic sieve dimension {lean}`κ`
with constant {lean}`C` if $`\sum g(p) \log p \le \kappa \log z + C` for every real $`z \ge 2`, the
sum being over the primes $`p \le z` in {lean}`P`. No sign condition on {lean}`g`, {lean}`κ` or
{lean}`C` is part of the predicate. -/
def HasLogSieveDimension (P : Set ℕ) (g : ℕ → ℝ) (κ C : ℝ) : Prop :=
  ∀ z : ℝ, 2 ≤ z →
    ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p * Real.log p ≤ κ * Real.log z + C

open Classical in
/-- The defining property of {name}`TauCeti.HasLogSieveDimension`. -/
theorem hasLogSieveDimension_def :
    HasLogSieveDimension P g κ C ↔ ∀ z : ℝ, 2 ≤ z →
      ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p * Real.log p ≤ κ * Real.log z + C :=
  Iff.rfl

open Classical in
/-- The bound of a logarithmic sieve dimension at a cutoff $`z \ge 2`. -/
theorem HasLogSieveDimension.sum_le (h : HasLogSieveDimension P g κ C) (hz : 2 ≤ z) :
    ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p * Real.log p ≤ κ * Real.log z + C :=
  h z hz

/-- The constant of a logarithmic sieve dimension can be increased. -/
theorem HasLogSieveDimension.mono_const (h : HasLogSieveDimension P g κ C) (hC : C ≤ C') :
    HasLogSieveDimension P g κ C' :=
  hasLogSieveDimension_def.mpr fun _ hz ↦ (h.sum_le hz).trans (add_le_add_right hC _)

/-- The dimension of a logarithmic sieve dimension can be increased. -/
theorem HasLogSieveDimension.mono_dim (h : HasLogSieveDimension P g κ C) (hκ : κ ≤ κ') :
    HasLogSieveDimension P g κ' C :=
  hasLogSieveDimension_def.mpr fun _ hz ↦ (h.sum_le hz).trans <| add_le_add_left
    (mul_le_mul_of_nonneg_right hκ (Real.log_nonneg (by linarith))) _

/-- A density that is smaller at the selected primes has the same logarithmic sieve dimension. -/
theorem HasLogSieveDimension.mono_density (h : HasLogSieveDimension P g κ C)
    (hle : ∀ p ∈ P, p.Prime → g' p ≤ g p) : HasLogSieveDimension P g' κ C := by
  classical
  refine hasLogSieveDimension_def.mpr fun z hz ↦ (sum_le_sum fun p hp ↦ ?_).trans (h.sum_le hz)
  obtain ⟨hp, hpP⟩ := mem_filter.1 hp
  exact mul_le_mul_of_nonneg_right (hle p hpP (Nat.mem_primesLE.1 hp).2)
    (Real.log_natCast_nonneg p)

open Classical in
/-- The logarithmic sieve dimension depends only on the primes of the set: two sets with the same
primes have the same dimensions and constants. -/
theorem hasLogSieveDimension_congr {Q : Set ℕ} (hPQ : ∀ p : ℕ, p.Prime → (p ∈ P ↔ p ∈ Q)) :
    HasLogSieveDimension P g κ C ↔ HasLogSieveDimension Q g κ C := by
  simp only [hasLogSieveDimension_def]
  refine forall₂_congr fun z _ ↦ ?_
  rw [filter_congr fun p hp ↦ hPQ p (Nat.mem_primesLE.1 hp).2]

/-- For a density that is nonnegative at the selected primes, the dimension is nonnegative:
otherwise the bound $`\kappa \log z + C` would be negative for large $`z`. -/
theorem HasLogSieveDimension.dim_nonneg (h : HasLogSieveDimension P g κ C)
    (hg : ∀ p ∈ P, p.Prime → 0 ≤ g p) : 0 ≤ κ := by
  classical
  by_contra hκ
  rw [not_le] at hκ
  set z : ℝ := max 2 (Real.exp ((C + 1) / -κ))
  have hsum : 0 ≤ ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p * Real.log p :=
    sum_nonneg fun p hp ↦ mul_nonneg
      (hg p (mem_filter.1 hp).2 (Nat.mem_primesLE.1 (mem_filter.1 hp).1).2)
      (Real.log_natCast_nonneg p)
  have hlog : (C + 1) / -κ ≤ Real.log z := by
    rw [← Real.log_exp ((C + 1) / -κ)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have h1 : κ * Real.log z ≤ κ * ((C + 1) / -κ) := mul_le_mul_of_nonpos_left hlog hκ.le
  have hκ0 : κ ≠ 0 := hκ.ne
  have h2 : κ * ((C + 1) / -κ) = -(C + 1) := by
    field_simp
  linarith [h.sum_le (z := z) (le_max_left _ _)]

/-- On the empty set, a density has logarithmic sieve dimension {lean}`κ` with constant {lean}`C`
exactly when $`0 \le \kappa` and $`0 \le \kappa \log 2 + C`: the sum is empty, and
$`\kappa \log z + C` is nonnegative for every $`z \ge 2` exactly under these two conditions. -/
@[simp]
theorem hasLogSieveDimension_empty_iff (g : ℕ → ℝ) :
    HasLogSieveDimension ∅ g κ C ↔ 0 ≤ κ ∧ 0 ≤ κ * Real.log 2 + C := by
  refine ⟨fun h ↦ ⟨h.dim_nonneg fun p hp _ ↦ absurd hp (Set.notMem_empty p), ?_⟩,
    fun ⟨hκ, hC⟩ ↦ hasLogSieveDimension_def.mpr fun z hz ↦ ?_⟩
  · simpa using h.sum_le (z := 2) le_rfl
  · have hlog : Real.log 2 ≤ Real.log z := Real.log_le_log two_pos hz
    simpa using hC.trans (add_le_add_left (mul_le_mul_of_nonneg_left hlog hκ) C)

open Classical in
/-- A sum of $`g(p) w(p)` over the primes $`p \le N` in {lean}`P` is the sum over $`2 \le k \le N`
of the sequence equal to $`g(k) \log k` at the primes of {lean}`P` and to $`0` elsewhere, weighted
by $`w(k) / \log k`. -/
private theorem sum_primesLE_filter_mem_mul_eq (P : Set ℕ) (g w : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ (Nat.primesLE N).filter (· ∈ P), g p * w p =
      ∑ k ∈ Icc 2 N,
        (if k.Prime ∧ k ∈ P then g k * Real.log k else 0) * (w k / Real.log k) := by
  rw [Nat.primesLE_eq_filter_Icc_two, filter_filter, sum_filter]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 < k := Nat.lt_of_lt_of_le one_lt_two (mem_Icc.1 hk).1
  have hk0 : Real.log k ≠ 0 := (Real.log_pos (Nat.one_lt_cast.2 hk1)).ne'
  split_ifs
  · field_simp
  · rw [zero_mul]

open Classical in
/-- Under a logarithmic sieve dimension, the partial sums from $`2` of the sequence equal to
$`g(k) \log k` at the primes of {lean}`P` and to $`0` elsewhere are at most $`\kappa \log t + C`. -/
private theorem HasLogSieveDimension.sum_Icc_ite_le (h : HasLogSieveDimension P g κ C) {t : ℝ}
    (ht : 2 ≤ t) :
    ∑ k ∈ Icc 2 ⌊t⌋₊, (if k.Prime ∧ k ∈ P then g k * Real.log k else 0) ≤
      κ * Real.log t + C := by
  have ht' := h.sum_le ht
  rwa [Nat.primesLE_eq_filter_Icc_two, filter_filter, sum_filter] at ht'

open Classical in
/-- *The density sum under a logarithmic sieve dimension.* If {lean}`g` has logarithmic sieve
dimension {lean}`κ` with constant {lean}`C` on {lean}`P`, then
$`\sum_{p \in P \text{ prime},\ p \le z} g(p) \le \kappa \log \log z + (\kappa - \kappa \log \log 2 + C / \log 2)`
for every real $`z \ge 2`. No sign condition on {lean}`g`, {lean}`κ` or {lean}`C` is needed. -/
theorem HasLogSieveDimension.sum_le_mul_log_log_add (h : HasLogSieveDimension P g κ C)
    (hz : 2 ≤ z) :
    ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p ≤
      κ * Real.log (Real.log z) + (κ - κ * Real.log (Real.log 2) + C / Real.log 2) := by
  have hdiv := sum_primesLE_filter_mem_mul_eq P g (fun _ ↦ 1) ⌊z⌋₊
  simp only [mul_one, mul_one_div] at hdiv
  rw [hdiv]
  exact sum_Icc_div_log_le_of_forall_sum_Icc_le hz fun t ht _ ↦ h.sum_Icc_ite_le ht

open Classical in
/-- *The tilted density sum under a logarithmic sieve dimension.* If {lean}`g` has logarithmic sieve
dimension {lean}`κ` with constant {lean}`C` on {lean}`P`, then for every real $`z \ge 2`
$`\sum_{p \in P \text{ prime},\ p \le z} g(p) p^{1 / \log z} \le \kappa \log \log z + A`, where
$`A = \kappa - \kappa \log \log 2 + C / \log 2 + 2 (|\kappa| + \max C 0 / \log 2)`. No sign
condition on {lean}`g`, {lean}`κ` or {lean}`C` is needed. -/
theorem HasLogSieveDimension.sum_mul_rpow_le (h : HasLogSieveDimension P g κ C) (hz : 2 ≤ z) :
    ∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p * (p : ℝ) ^ (1 / Real.log z) ≤
      κ * Real.log (Real.log z) +
        (κ - κ * Real.log (Real.log 2) + C / Real.log 2 +
          2 * (|κ| + max C 0 / Real.log 2)) := by
  have hdiv := sum_primesLE_filter_mem_mul_eq P g (fun k ↦ (k : ℝ) ^ (1 / Real.log z)) ⌊z⌋₊
  rw [hdiv]
  refine sum_Icc_mul_rpow_div_log_le_of_forall_sum_Icc_le hz fun n hn _ ↦ ?_
  simpa only [Nat.floor_natCast] using h.sum_Icc_ite_le (t := n) (by exact_mod_cast hn)

open Classical in
/-- *The tilted Euler product under a logarithmic sieve dimension.* If {lean}`g` has logarithmic
sieve dimension {lean}`κ` with constant {lean}`C` on {lean}`P`, $`z \ge 2`, and every factor
$`1 + g(p) p^{1 / \log z}` at the primes $`p \le z` in {lean}`P` is nonnegative, then
$`\prod_{p \in P \text{ prime},\ p \le z} (1 + g(p) p^{1 / \log z}) \le \exp A \, (\log z)^{\kappa}`,
where $`A = \kappa - \kappa \log \log 2 + C / \log 2 + 2 (|\kappa| + \max C 0 / \log 2)`. -/
theorem HasLogSieveDimension.prod_one_add_mul_rpow_le (h : HasLogSieveDimension P g κ C)
    (hz : 2 ≤ z)
    (hfac : ∀ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P),
      0 ≤ 1 + g p * (p : ℝ) ^ (1 / Real.log z)) :
    ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), (1 + g p * (p : ℝ) ^ (1 / Real.log z)) ≤
      Real.exp (κ - κ * Real.log (Real.log 2) + C / Real.log 2 +
        2 * (|κ| + max C 0 / Real.log 2)) * Real.log z ^ κ := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hprod : ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P),
      (1 + g p * (p : ℝ) ^ (1 / Real.log z)) ≤
      Real.exp (∑ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), g p * (p : ℝ) ^ (1 / Real.log z)) := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ hfac fun p _ ↦ (add_comm _ _).trans_le (Real.add_one_le_exp _)
  have hpow : Real.log z ^ κ = Real.exp (κ * Real.log (Real.log z)) := by
    rw [Real.rpow_def_of_pos hlz, mul_comm]
  refine hprod.trans ((Real.exp_le_exp.2 (h.sum_mul_rpow_le hz)).trans_eq ?_)
  rw [Real.exp_add, hpow, mul_comm]

open Classical in
/-- *The tilted Euler product is $`O((\log z)^{\kappa})`.* If {lean}`g` has logarithmic sieve
dimension {lean}`κ` on {lean}`P` and $`g(p) \ge -\exp (-1)` at the primes of {lean}`P`, then there
is a constant $`K > 0` with
$`\prod_{p \in P \text{ prime},\ p \le z} (1 + g(p) p^{1 / \log z}) \le K (\log z)^{\kappa}` for
every real $`z \ge 2`. The lower bound on {lean}`g` makes every factor nonnegative, since
$`p^{1 / \log z} \le \exp 1` for $`p \le z`. -/
theorem HasLogSieveDimension.exists_prod_one_add_mul_rpow_le (h : HasLogSieveDimension P g κ C)
    (hg : ∀ p ∈ P, p.Prime → -Real.exp (-1) ≤ g p) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 2 ≤ z →
      ∏ p ∈ (Nat.primesLE ⌊z⌋₊).filter (· ∈ P), (1 + g p * (p : ℝ) ^ (1 / Real.log z)) ≤
        K * Real.log z ^ κ := by
  refine ⟨_, Real.exp_pos _, fun z hz ↦ h.prod_one_add_mul_rpow_le hz fun p hp ↦ ?_⟩
  obtain ⟨hp, hpP⟩ := mem_filter.1 hp
  obtain ⟨hpz, hpp⟩ := Nat.mem_primesLE.1 hp
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hpp.pos
  have hpow0 : 0 ≤ (p : ℝ) ^ (1 / Real.log z) := Real.rpow_nonneg hp0.le _
  have hpow : (p : ℝ) ^ (1 / Real.log z) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hp0, Real.exp_le_exp, mul_one_div]
    exact (div_le_one hlz).2 (Real.log_le_log hp0 ((Nat.le_floor_iff (by linarith)).1 hpz))
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [mul_le_mul_of_nonneg_right (hg p hpP hpp) hpow0,
    mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-1)).le]

/-! ### Examples -/

/-- The empty set with `κ = C = 0`: the sum is empty. -/
example (g : ℕ → ℝ) : HasLogSieveDimension ∅ g 0 0 :=
  (hasLogSieveDimension_empty_iff g).2 ⟨le_rfl, by simp⟩

/-- The empty set with `κ = 0` and `C = -1` fails: the empty sum is not at most `-1`. -/
example (g : ℕ → ℝ) : ¬HasLogSieveDimension ∅ g 0 (-1) := fun h ↦ by
  have h2 := ((hasLogSieveDimension_empty_iff g).1 h).2
  norm_num at h2

/-- `P = {2}` with `g(2) = 1 / 2`, `κ = 0` and `C = log 2 / 2`: equality at every cutoff. -/
example : HasLogSieveDimension {2} (fun _ ↦ 1 / 2) 0 (Real.log 2 / 2) := by
  refine hasLogSieveDimension_def.mpr fun z hz ↦ ?_
  have hfl : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  rw [Nat.primesLE_eq_filter_Icc_two, filter_filter, sum_filter]
  refine (sum_eq_single 2 (fun k _ hk ↦ ?_) fun hnot ↦ ?_).trans_le ?_
  · exact ite_eq_right fun hk' ↦ hk (Set.mem_singleton_iff.1 hk'.2)
  · exact absurd (mem_Icc.2 ⟨le_rfl, hfl⟩) hnot
  · simp only [Nat.prime_two, Set.mem_singleton_iff, and_self, ite_true, Nat.cast_ofNat, zero_mul,
      zero_add]
    exact (one_div_mul_eq_div _ _).le

end TauCeti
