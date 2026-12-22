/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums in modules: summation by parts and centring at a weighted mean

Mathlib's {name}`Finset.sum_range_by_parts'` differences the module factor in
$`\sum_{i \in \operatorname{range}(n)} f(i) \bullet g(i)`. Arithmetic sums over
{forward_lean (ns := Finset)}`Icc 1 (m + 1)` index their partial sums from $`1` rather than $`0`;
reindexing {forward_lean (ns := Finset)}`range (m + 1)` along $`i \mapsto 1 + i` transfers
{name}`Finset.sum_range_by_parts'` directly to {forward_lean (ns := Finset)}`Icc 1 (m + 1)`.
Iterating on {forward_lean (ns := Finset)}`Icc 1 (m + 2)` — optionally after subtracting a constant
shift $`\mu` from the first partial sums so that zero-mean periodic sequences retain bounded
iterated partial sums — expresses $`\sum_{i \in \operatorname{Icc}(1, m + 2)} f(i) \bullet g(i)` in
terms of the second forward differences of $`g`.

## Main results

* {forward}`Finset.sum_Icc_succ_by_parts'`: summation by parts on
  {forward_lean (ns := Finset)}`Icc 1 (m + 1)`, differencing the module factor $`g` against the
  partial sums $`i \mapsto \sum_{j \in \operatorname{Icc}(1, i)} f(j)`.
* {forward}`Finset.sum_Icc_add_two_by_parts'_sub` and {forward}`Finset.sum_Icc_add_two_by_parts'`:
  second-order summation by parts on {forward_lean (ns := Finset)}`Icc 1 (m + 2)` with and without a
  constant shift $`\mu` subtracted from the first partial sums.
* {forward}`TauCeti.sum_smul_sub_sum_smul`: weights summing to one centre points at their weighted
  mean, $`\sum_j p_j \bullet (x_j - \sum_l p_l \bullet x_l) = 0`.
* {forward}`TauCeti.sum_mul_map_sub_smul_sub_sum_smul`: in the sum
  $`\sum_j (p_j f(x_j - c)) \bullet (x_j - \mu)` with $`\mu = \sum_l p_l \bullet x_l` and $`f`
  linear, the centre $`c` can be replaced by $`\mu`.
-/

public section

namespace Finset

/-- *Summation by parts* on {lean}`Icc 1 (m + 1)`, differencing the second (module) factor against
the partial sums $`\sum_{j \in \operatorname{Icc}(1, i)} f(j)`: the {lean}`Icc 1`-indexed
counterpart of {name}`Finset.sum_range_by_parts'`. -/
theorem sum_Icc_succ_by_parts' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 1), f i • g i =
      (∑ j ∈ Icc 1 (m + 1), f j) • g (m + 1) -
        ∑ i ∈ Icc 1 m, (∑ j ∈ Icc 1 i, f j) • (g (i + 1) - g i) := by
  simp_rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.add_assoc] using
    sum_range_by_parts' (fun i ↦ f (1 + i)) (fun i ↦ g (1 + i)) (m + 1)

/-- *Shifted second-order summation by parts* on {lean}`Icc 1 (m + 2)`, expressing
{lean}`∑ i ∈ Icc 1 (m + 2), f i • g i` in terms of the second forward differences of {lean}`g` and
the partial sums {lean}`fun i ↦ ∑ j ∈ Icc 1 i, ((∑ k ∈ Icc 1 j, f k) - μ)` of the {lean}`μ`-shifted
first partial sums of {lean}`f`. -/
theorem sum_Icc_add_two_by_parts'_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (μ : R) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), f i • g i =
      (∑ j ∈ Icc 1 (m + 2), f j) • g (m + 2) - μ • (g (m + 2) - g 1) -
        (∑ j ∈ Icc 1 (m + 1), ((∑ k ∈ Icc 1 j, f k) - μ)) • (g (m + 2) - g (m + 1)) +
        ∑ i ∈ Icc 1 m,
          (∑ j ∈ Icc 1 i, ((∑ k ∈ Icc 1 j, f k) - μ)) •
            ((g (i + 2) - g (i + 1)) - (g (i + 1) - g i)) := by
  have hsbp1 := sum_Icc_succ_by_parts' f g (m + 1)
  have hsplit : ∑ i ∈ Icc 1 (m + 1), (∑ k ∈ Icc 1 i, f k) • (g (i + 1) - g i) =
      ∑ i ∈ Icc 1 (m + 1), ((∑ k ∈ Icc 1 i, f k) - μ) • (g (i + 1) - g i) +
        μ • (g (m + 2) - g 1) := by
    have h_eq (i : ℕ) : (∑ k ∈ Icc 1 i, f k) • (g (i + 1) - g i) =
        ((∑ k ∈ Icc 1 i, f k) - μ) • (g (i + 1) - g i) + μ • (g (i + 1) - g i) := by
      rw [← add_smul, sub_add_cancel]
    simp_rw [h_eq, sum_add_distrib, ← smul_sum, sum_Icc_sub (Nat.le_add_left 1 m) g]
  have hsbp2 := sum_Icc_succ_by_parts'
    (fun j ↦ (∑ k ∈ Icc 1 j, f k) - μ) (fun i ↦ g (i + 1) - g i) m
  rw [hsbp1, hsplit, hsbp2]
  abel

/-- *Second-order summation by parts* on {lean}`Icc 1 (m + 2)`, differencing the module factor
{lean}`g` twice against the iterated partial sums {lean}`fun i ↦ ∑ j ∈ Icc 1 i, ∑ k ∈ Icc 1 j, f k`.
-/
theorem sum_Icc_add_two_by_parts' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), f i • g i =
      (∑ j ∈ Icc 1 (m + 2), f j) • g (m + 2) -
        (∑ j ∈ Icc 1 (m + 1), ∑ k ∈ Icc 1 j, f k) • (g (m + 2) - g (m + 1)) +
        ∑ i ∈ Icc 1 m,
          (∑ j ∈ Icc 1 i, ∑ k ∈ Icc 1 j, f k) •
            ((g (i + 2) - g (i + 1)) - (g (i + 1) - g i)) := by
  simpa using sum_Icc_add_two_by_parts'_sub f g 0 m

end Finset

namespace TauCeti

variable {ι R M : Type*} [Fintype ι] [AddCommGroup M]

/-- Weights summing to one centre points at their weighted mean:
$`\sum_j p_j \bullet (x_j - \sum_l p_l \bullet x_l) = 0`. -/
theorem sum_smul_sub_sum_smul [Semiring R] [Module R M] {p : ι → R} (hp : ∑ j, p j = 1)
    (x : ι → M) :
    ∑ j, p j • (x j - ∑ l, p l • x l) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul, sub_self]

/-- For weights summing to one and a linear form {lean}`f`, the centre {lean}`c` in
$`\sum_j (p_j f(x_j - c)) \bullet (x_j - \mu)` can be replaced by the weighted mean
$`\mu = \sum_l p_l \bullet x_l`: the difference $`f(\mu - c) \bullet \sum_j p_j \bullet (x_j - \mu)`
vanishes. -/
theorem sum_mul_map_sub_smul_sub_sum_smul [CommSemiring R] [Module R M] {p : ι → R}
    (hp : ∑ j, p j = 1) (x : ι → M) (f : M →ₗ[R] R) (c : M) :
    ∑ j, (p j * f (x j - c)) • (x j - ∑ l, p l • x l) =
      ∑ j, (p j * f (x j - ∑ l, p l • x l)) • (x j - ∑ l, p l • x l) := by
  have h (j : ι) : (p j * f (x j - c)) • (x j - ∑ l, p l • x l) =
      (p j * f (x j - ∑ l, p l • x l)) • (x j - ∑ l, p l • x l) +
        f (∑ l, p l • x l - c) • (p j • (x j - ∑ l, p l • x l)) := by
    rw [smul_smul, ← add_smul, ← mul_comm (p j), ← mul_add, ← map_add, sub_add_sub_cancel]
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, sum_smul_sub_sum_smul hp, smul_zero,
    add_zero]

end TauCeti
