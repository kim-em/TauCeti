/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Log.MulExpLtOne
import TauCeti.Combinatorics.Additive.AP.Three.Behrend
import TauCeti.Combinatorics.Additive.LinearEquation.Convex.Bound
import scripts.DocRoles

set_option doc.verso true

/-!
# Behrend's construction for convex linear equations

Let $`a_1, \ldots, a_k` be positive integers with sum $`b`. The equation
$`a_1 x_1 + \cdots + a_k x_k = b y` expresses $`y` as a weighted mean of $`x_1, \ldots, x_k`, and
Behrend's sphere construction gives large sets of integers in which it has only the trivial
solutions $`x_1 = \cdots = x_k = y`.

The points $`v` of $`\{0, \ldots, d - 1\}^n` with $`\sum_j v_j^2 = R`
({forward_lean}`Behrend.sphere n d R`) are read as base-$`D` digits by
{forward_lean}`Behrend.map D`, where $`b(d - 1) < D`. If $`\sum_i a_i x_i = b y` for the readings
$`x_i` of $`v_i` and $`y` of $`w`, then every $`v_i = w` ({name}`Behrend.eq_of_sum_mul_map_eq`):
both sides are readings of digit vectors with entries at most $`b(d - 1) < D`, so
$`\sum_i a_i v_i = b w`, and then $`\sum_i a_i \|v_i - w\|^2 = b R - 2 b R + b R = 0`. A sphere with
at least $`d^n / (n d^2)` points ({name}`Behrend.exists_large_sphere`) gives the combinatorial form
{forward}`TauCeti.exists_forall_eq_of_sum_mul_eq_of_mul_lt`. The choice of $`n` and $`d` in
{name}`TauCeti.exists_mul_sub_one_add_one_pow_le_and_mul_exp_le` then gives the bound
$`|A| \ge N \exp(-3 \sqrt{2 \log(2 b)} \sqrt{\log N})` for $`A \subseteq [0, N)`; when
$`\log N < (3 \sqrt{2 \log(2 b)})^2` this bound is at most $`1`, and when $`b < 2` the equation is
$`x_1 = y` (or empty), so all of $`[0, N)` qualifies.

## Main declarations

* {forward}`TauCeti.exists_forall_eq_of_sum_mul_eq_of_mul_lt`: for $`k \ne 0` and
  $`(\sum_i a_i)(d - 1) < D`, some $`A \subseteq [0, D^n)` with $`|A| \ge d^n / (n d^2)` in which
  $`\sum_i a_i x_i = (\sum_i a_i) y` forces every $`x_i = y`.
* {forward}`TauCeti.exists_forall_eq_of_sum_mul_eq`: for every $`N`, such a set
  $`A \subseteq [0, N)` with $`|A| \ge N \exp(-3 \sqrt{2 \log(2 \sum_i a_i)} \sqrt{\log N})`.

## References

* F. A. Behrend, _On sets of integers which contain no three terms in arithmetical progression_,
  Proc. Nat. Acad. Sci. 32 (1946), 331–332.
* T. Schoen and O. Sisask, *Roth's theorem for four variables and additive structures in sums of
  sparse sets*, arXiv:1408.2568v1 (2014), §1, after (1.1): the extension of Behrend's argument
  to these equations.
* Y. Zhao, _Graph Theory and Additive Combinatorics: Exploring Structure and Randomness_,
  Cambridge University Press (2023), Theorem 2.5.1 and its proof (the equation $`x + z = 2 y`)
  and Exercise 2.5.4 (the equation $`x + y + z = 3 w`).
-/

public section

open Finset

namespace TauCeti

/-- *Behrend's construction for convex equations*, combinatorial form. Let $`a_1, \ldots, a_k` be
positive integers, $`k \ne 0`, with sum $`b`, and let $`b(d - 1) < D`. Some $`A \subseteq [0, D^n)`
with $`|A| \ge d^n / (n d^2)` has the property that $`a_1 x_1 + \cdots + a_k x_k = b y` with all
variables in $`A` forces $`x_1 = \cdots = x_k = y`. -/
theorem exists_forall_eq_of_sum_mul_eq_of_mul_lt {k n d D : ℕ} (a : Fin k → ℕ)
    (ha : ∀ i, 0 < a i) (hk : k ≠ 0) (hD : (∑ i, a i) * (d - 1) < D) :
    ∃ A ⊆ range (D ^ n),
      (∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) →
        ∑ i, a i * x i = (∑ i, a i) * y → ∀ i, x i = y) ∧
      ((d ^ n : ℕ) / (n * d ^ 2 : ℕ) : ℝ) ≤ #A := by
  obtain ⟨R, hR⟩ := Behrend.exists_large_sphere n d
  have hb : 1 ≤ ∑ i, a i := (ha ⟨0, Nat.pos_of_ne_zero hk⟩).trans_le
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hlt (x : Fin n → ℕ) (hx : x ∈ Behrend.sphere n d R) (j : Fin n) : x j < D :=
    ((Nat.le_sub_one_of_lt (Behrend.mem_box.1 (Behrend.sphere_subset_box hx) j)).trans
      (Nat.le_mul_of_pos_left _ hb)).trans_lt hD
  have hinj : Set.InjOn (Behrend.map D) (Behrend.sphere n d R) :=
    Behrend.map_injOn.mono fun x hx => hlt x hx
  refine ⟨(Behrend.sphere n d R).image (Behrend.map D), fun y hy => ?_, ?_,
    by rwa [card_image_of_injOn hinj]⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact mem_range.2 (Behrend.map_lt_pow (hlt x hx))
  intro x y hy hx h
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
  choose v hv hvx using fun i => mem_image.1 (hx i)
  intro i
  rw [← hvx i]
  exact congrArg _ (Behrend.eq_of_sum_mul_map_eq ha hD hv hw (by simpa only [hvx] using h) i)

/-- With positive coefficients of sum $`b < 2` (so $`k \le 1`), the equation
$`a_1 x_1 + \cdots + a_k x_k = b y` forces every $`x_i = y`. -/
private theorem forall_eq_of_sum_lt_two {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i)
    (hb : ∑ i, a i < 2) (x : Fin k → ℕ) (y : ℕ) (h : ∑ i, a i * x i = (∑ i, a i) * y) (i : Fin k) :
    x i = y := by
  have hsub (j : Fin k) (hji : j ≠ i) : False := by
    have := sum_le_sum_of_subset (f := a) (subset_univ {i, j})
    rw [sum_pair hji.symm] at this
    have := ha i
    have := ha j
    omega
  rw [Fintype.sum_eq_single i fun j hj => (hsub j hj).elim,
    Fintype.sum_eq_single i fun j hj => (hsub j hj).elim] at h
  exact Nat.eq_of_mul_eq_mul_left (ha i) h

/-- *Behrend's construction for convex equations.* Let $`a_1, \ldots, a_k` be positive integers with
sum $`b`. For every {lean}`N` there is $`A \subseteq [0, N)` in which
$`a_1 x_1 + \cdots + a_k x_k = b y` forces $`x_1 = \cdots = x_k = y`, with
$`|A| \ge N \exp(-3 \sqrt{2 \log(2 b)} \sqrt{\log N})`. -/
theorem exists_forall_eq_of_sum_mul_eq {k : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 0 < a i) (N : ℕ) :
    ∃ A ⊆ range N,
      (∀ x : Fin k → ℕ, ∀ y ∈ A, (∀ i, x i ∈ A) →
        ∑ i, a i * x i = (∑ i, a i) * y → ∀ i, x i = y) ∧
      (N : ℝ) * Real.exp (-(3 * √(2 * Real.log (2 * ∑ i, (a i : ℝ)))) * √(Real.log N)) ≤
        #A := by
  have hcast : ((∑ i, a i : ℕ) : ℝ) = ∑ i, (a i : ℝ) := Nat.cast_sum _ _
  have hC : 0 ≤ 3 * √(2 * Real.log (2 * ∑ i, (a i : ℝ))) := by positivity
  rcases lt_or_ge (∑ i, a i) 2 with hb | hb
  · refine ⟨range N, subset_rfl, fun x y _ _ => forall_eq_of_sum_lt_two ha hb x y, ?_⟩
    rw [card_range]
    refine mul_le_of_le_one_right (Nat.cast_nonneg N) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hC) (Real.sqrt_nonneg _)
  rcases lt_or_ge (Real.log N) ((3 * √(2 * Real.log (2 * ∑ i, (a i : ℝ)))) ^ 2) with hN | hN
  · rcases N.eq_zero_or_pos with rfl | hN0
    · exact ⟨∅, empty_subset _, by simp, by simp⟩
    refine ⟨{0}, singleton_subset_iff.2 (mem_range.2 hN0), ?_, ?_⟩
    · simp only [mem_singleton]
      intro x y hy hx _ i
      rw [hx i, hy]
    · simpa only [card_singleton, Nat.cast_one] using Real.mul_exp_neg_mul_sqrt_log_le_one hC hN.le
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hb
  have hbound := exists_mul_sub_one_add_one_pow_le_and_mul_exp_le (N := N) hb
  rw [hcast] at hbound
  obtain ⟨n, d, hD, hNd⟩ := hbound hN
  obtain ⟨A, hA, hsol, hcard⟩ :=
    exists_forall_eq_of_sum_mul_eq_of_mul_lt (n := n) a ha hk (Nat.lt_succ_self _)
  exact ⟨A, hA.trans (range_subset_range.2 hD), hsol, hNd.trans hcard⟩

end TauCeti
