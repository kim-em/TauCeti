/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Topology.Bases
import scripts.DocRoles

set_option doc.verso true

/-!
# The ultrametric inequality for quotients and differences

In an ultrametric seminormed group, $`\|x / y\| \le \max \|x\| \|y\|`; additively,
$`\|x - y\| \le \max \|x\| \|y\|`, and likewise for $`\|\cdot\|_+`. These are the companions of
Mathlib's {name}`IsUltrametricDist.norm_mul_le_max` and {name}`IsUltrametricDist.norm_add_le_max`.
Measured from a common point $`y`, the triangle inequality reads
$`\|x - z\| \le \max \|x - y\| \|z - y\|`. If $`\|x - y\| < \|x\|` then $`\|x\| = \|y\|`: an element
and a strictly smaller perturbation of it have the same norm, and if $`x` and $`y - x` both have
norm at most $`C`, so does $`y`. Consequently a dense subset attains every nonzero norm
({forward}`IsUltrametricDist.exists_norm_eq_of_denseRange'`, additively
{forward}`IsUltrametricDist.exists_norm_eq_of_denseRange`): passing to a completion adds no new
nonzero norms. Likewise $`\max \|x\| r = \max \|y\| r` whenever $`\|x - y\| \le r`
({forward}`IsUltrametricDist.max_norm_eq_of_norm_sub_le`). In a commutative ultrametric group, a
common weighted bound $`\|f(i)\| \cdot w \le B` ($`w, B \ge 0`) passes to a finite product or sum
without dividing by $`w` ({forward}`IsUltrametricDist.norm_prod_mul_le_of_forall_le`, additively
{forward}`IsUltrametricDist.norm_sum_mul_le_of_forall_le`). A convergent series with constant term
$`0` and linear term $`z` has sum of norm $`\|z\|` if, for some $`q < 1`, the term at index $`n + 2`
has norm at most $`\|z\| \cdot q^{n + 1}` ({forward}`HasSum.norm_eq_of_geometric_tail`).

A separable ultrametric additive group with a strictly decreasing sequence of norms $`\|c_n\|`
bounded away from $`0` is not spherically complete: there are decreasing closed balls of radii
$`\|c_n\|` with empty intersection
({forward}`IsUltrametricDist.exists_antitone_closedBall_iInter_eq_empty`). Enumerate a dense
sequence $`x_n` and choose the $`(n + 1)`-st ball to avoid $`x_n`, keeping the centre when it is
already far from $`x_n` and moving it by $`c_n` otherwise. A common point $`b` of the balls would
have all of them containing the ball of radius $`\inf \|c_n\| > 0` about $`b`, hence some $`x_n`.
For $`\mathbb{C}_p` this is the classical construction of a decreasing sequence of discs without a
common point; see A. M. Robert, _A Course in p-adic Analysis_, Graduate Texts in Mathematics 198,
Springer, 2000, Chapter 3.

For continuous $`h` between ultrametric seminormed additive groups and $`r \ne 0`, the set
$`\{y \mid \|y\| \le r \to \|h(y)\| < s\}` is closed
({forward}`IsUltrametricDist.isClosed_setOf_norm_le_imp_norm_lt`), since nonzero closed balls are
open and open balls are closed.

Iterates of a non-expanding additive map $`f` move each point by at most the first step,
$`\|f^N x - x\| \le \|f x - x\|` ({forward}`IsUltrametricDist.norm_iterate_sub_le`).
-/

public section

namespace IsUltrametricDist

variable {S : Type*} [SeminormedGroup S] [IsUltrametricDist S]

/-- The ultrametric inequality for a quotient: $`\|x / y\| \le \max \|x\| \|y\|`. -/
@[to_additive /-- The ultrametric inequality for a difference: $`\|x - y\| \le \max \|x\| \|y\|`.
-/]
theorem norm_div_le_max (x y : S) : ‖x / y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [div_eq_mul_inv] using norm_mul_le_max x y⁻¹

/-- The ultrametric inequality for a quotient: {lean}`‖x / y‖₊ ≤ max ‖x‖₊ ‖y‖₊`. -/
@[to_additive /-- The ultrametric inequality for a difference: {lean}`‖x - y‖₊ ≤ max ‖x‖₊ ‖y‖₊`. -/]
theorem nnnorm_div_le_max (x y : S) : ‖x / y‖₊ ≤ max ‖x‖₊ ‖y‖₊ := by
  simpa [div_eq_mul_inv] using nnNorm_mul_le_max x y⁻¹

/-- In an ultrametric group, if $`\|x / y\| < \|x\|` then {lean}`x` and {lean}`y` have the same
norm. -/
@[to_additive /-- In an ultrametric additive group, if $`\|x - y\| < \|x\|` then {lean}`x` and
{lean}`y` have the same norm. -/]
theorem norm_eq_of_norm_div_lt_left {x y : S} (h : ‖x / y‖ < ‖x‖) : ‖x‖ = ‖y‖ := by
  have h' := norm_eq_of_mul_norm_lt_max (x := x) (y := y⁻¹)
    ((div_eq_mul_inv x y ▸ h).trans_le (le_max_left _ _))
  rwa [norm_inv'] at h'

/-- In an ultrametric group, if {lean}`x` and the quotient $`y / x` both have norm at most
{lean}`C`, so does {lean}`y`. -/
@[to_additive /-- In an ultrametric additive group, if {lean}`x` and the difference $`y - x` both
have norm at most {lean}`C`, so does {lean}`y`. -/]
theorem norm_le_of_norm_div_le {x y : S} {C : ℝ} (hx : ‖x‖ ≤ C) (h : ‖y / x‖ ≤ C) : ‖y‖ ≤ C := by
  rw [← div_mul_cancel y x]
  exact (norm_mul_le_max _ _).trans (max_le h hx)

/-- The ultrametric triangle inequality for quotients, measured from a common point {lean}`y`:
$`\|x / z\| \le \max \|x / y\| \|z / y\|`. -/
@[to_additive /-- The ultrametric triangle inequality for differences, measured from a common
point {lean}`y`: $`\|x - z\| \le \max \|x - y\| \|z - y\|`. -/]
theorem norm_div_le_max_norm_div (x y z : S) : ‖x / z‖ ≤ max ‖x / y‖ ‖z / y‖ := by
  rw [norm_div_rev z y, ← div_mul_div_cancel x y z]
  exact norm_mul_le_max _ _

/-- In an ultrametric group, $`\max \|x\| r` does not change when {lean}`x` moves by at most
{lean}`r`: if $`\|x / y\| \le r` then $`\max \|x\| r = \max \|y\| r`. -/
@[to_additive /-- In an ultrametric additive group, $`\max \|x\| r` does not change when {lean}`x`
moves by at most {lean}`r`: if $`\|x - y\| \le r` then $`\max \|x\| r = \max \|y\| r`. -/]
theorem max_norm_eq_of_norm_div_le {x y : S} {r : ℝ} (h : ‖x / y‖ ≤ r) :
    max ‖x‖ r = max ‖y‖ r := by
  have key {a b : S} (h : ‖a / b‖ ≤ r) : max ‖a‖ r ≤ max ‖b‖ r :=
    max_le (norm_le_of_norm_div_le (le_max_left _ _) (h.trans (le_max_right _ _)))
      (le_max_right _ _)
  exact le_antisymm (key h) (key (norm_div_rev x y ▸ h))

/-- *A dense subset attains every nonzero norm* of an ultrametric group: if {lean}`f` has dense
range and $`\|y\| \ne 0`, then $`\|f a\| = \|y\|` for some $`a`. -/
@[to_additive exists_norm_eq_of_denseRange /-- *A dense subset attains every nonzero norm* of an
ultrametric additive group: if {lean}`f` has dense range and $`\|y\| \ne 0`, then $`\|f a\| = \|y\|`
for some $`a`. -/]
theorem exists_norm_eq_of_denseRange' {α : Type*} {f : α → S} (hf : DenseRange f) {y : S}
    (hy : ‖y‖ ≠ 0) : ∃ a, ‖f a‖ = ‖y‖ := by
  obtain ⟨a, ha⟩ := hf.exists_dist_lt y ((norm_nonneg' y).lt_of_ne' hy)
  rw [dist_eq_norm_inv_mul] at ha
  refine ⟨a, ?_⟩
  rw [← mul_inv_cancel_left y (f a), norm_mul_eq_max_of_norm_ne_norm ha.ne', max_eq_left ha.le]

section CommGroup

variable {M ι : Type*} [SeminormedCommGroup M] [IsUltrametricDist M]

/-- Weighted ultrametric inequality for finite products: if $`0 \le w`, $`0 \le B`, and
$`\|f(i)\| \cdot w \le B` for every $`i \in s`, then {lean}`‖∏ i ∈ s, f i‖ * w ≤ B` without dividing
by {lean}`w`. -/
@[to_additive norm_sum_mul_le_of_forall_le /-- Weighted ultrametric inequality for finite sums: if
$`0 \le w`, $`0 \le B`, and $`\|f(i)\| \cdot w \le B` for every $`i \in s`, then
{lean}`‖∑ i ∈ s, f i‖ * w ≤ B` without dividing by {lean}`w`. -/]
theorem norm_prod_mul_le_of_forall_le {s : Finset ι} {f : ι → M} {w B : ℝ}
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ * w ≤ B) :
    ‖∏ i ∈ s, f i‖ * w ≤ B := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hB
  · obtain ⟨i, hi, hle⟩ := exists_norm_finsetProd_le_of_nonempty hs f
    exact (mul_le_mul_of_nonneg_right hle hw).trans (hf i hi)

end CommGroup

section SphericalCompleteness

open Metric

variable {E : Type*} [SeminormedAddGroup E] [IsUltrametricDist E]

/-- *A separable ultrametric group is not spherically complete* once its norms take a strictly
decreasing sequence of values $`\|c_n\|` bounded below by some $`\rho > 0`: there are decreasing
closed balls of radii $`\|c_n\|`, starting at any centre {lean}`a₀`, with empty intersection. -/
theorem exists_antitone_closedBall_iInter_eq_empty [TopologicalSpace.SeparableSpace E]
    {c : ℕ → E} (hc : StrictAnti fun n ↦ ‖c n‖) {ρ : ℝ} (hρ : 0 < ρ) (hcρ : ∀ n, ρ ≤ ‖c n‖)
    (a₀ : E) :
    ∃ a : ℕ → E, a 0 = a₀ ∧ Antitone (fun n ↦ closedBall (a n) ‖c n‖) ∧
      ⋂ n, closedBall (a n) ‖c n‖ = ∅ := by
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq E
  -- the next centre stays at `b` if `b` is far from `xₙ`, and moves by `cₙ` otherwise
  let step (n : ℕ) (b : E) : E := if ‖c (n + 1)‖ < dist (x n) b then b else b + c n
  have hstep (n : ℕ) (b : E) :
      dist b (step n b) ≤ ‖c n‖ ∧ ‖c (n + 1)‖ < dist (x n) (step n b) := by
    by_cases h : ‖c (n + 1)‖ < dist (x n) b
    · simp [step, h]
    · rw [dist_eq_norm_neg_add] at h
      have hlt : ‖-x n + b‖ < ‖c n‖ := (not_lt.mp h).trans_lt (hc n.lt_succ_self)
      simpa [step, h, dist_eq_norm_neg_add, ← add_assoc, norm_add_eq_max_of_norm_ne_norm hlt.ne,
        hlt.le] using hc n.lt_succ_self
  let a (n : ℕ) : E := Nat.rec a₀ step n
  refine ⟨a, rfl, antitone_nat_of_succ_le fun n ↦ ?_, Set.eq_empty_of_forall_notMem fun b hb ↦ ?_⟩
  · -- the `(n + 1)`-st centre lies in the `n`-th ball, which it therefore also centres
    rw [closedBall_eq_of_mem (mem_closedBall'.mpr (hstep n (a n)).1)]
    exact closedBall_subset_closedBall (hc n.lt_succ_self).le
  · -- a common point `b` is close to some `xₘ`, which then lies in the `(m + 1)`-st ball
    rw [Set.mem_iInter] at hb
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hx b ρ hρ
    exact (hstep m (a m)).2.not_ge <| (dist_triangle_max _ b _).trans <|
      max_le (by rw [dist_comm]; exact hm.le.trans (hcρ _)) (mem_closedBall.mp (hb (m + 1)))

end SphericalCompleteness

/-- In ultrametric seminormed additive groups {lean}`C` and {lean}`D`, for any continuous
$`h : C \to D`, $`r \ne 0`, and $`s : \mathbb{R}`, the set {lean}`{y : C | ‖y‖ ≤ r → ‖h y‖ < s}` is
closed. -/
theorem isClosed_setOf_norm_le_imp_norm_lt {C D : Type*} [SeminormedAddGroup C]
    [IsUltrametricDist C] [SeminormedAddGroup D] [IsUltrametricDist D] {h : C → D}
    (hh : Continuous h) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    IsClosed {y : C | ‖y‖ ≤ r → ‖h y‖ < s} := by
  have heq : {y : C | ‖y‖ ≤ r → ‖h y‖ < s} =
      (Metric.closedBall (0 : C) r)ᶜ ∪ h ⁻¹' Metric.ball (0 : D) s := by
    ext y
    simp [Metric.mem_closedBall, Metric.mem_ball, imp_iff_not_or]
  rw [heq]
  exact (IsUltrametricDist.isOpen_closedBall (0 : C) hr).isClosed_compl.union
    ((IsUltrametricDist.isClosed_ball (0 : D) s).preimage hh)

/-- Iterates of a non-expanding additive map {lean}`f` of an ultrametric group move each point by at
most the first step: {lean}`‖f^[N] x - x‖ ≤ ‖f x - x‖`. -/
theorem norm_iterate_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (f : E →+ E) (hf : ∀ v, ‖f v‖ ≤ ‖v‖) (N : ℕ) (x : E) :
    ‖f^[N] x - x‖ ≤ ‖f x - x‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', show f (f^[N] x) - x = f (f^[N] x - x) + (f x - x) by
      rw [map_sub]; abel]
    exact (norm_add_le_max _ _).trans (max_le ((hf _).trans ih) le_rfl)

end IsUltrametricDist

/-- In an ultrametric group, if a convergent series starts with $`0` and {lean}`z`, and its
remaining terms have norms bounded by $`\|z\| \cdot q^{n + 1}` for $`q < 1`, its sum has norm
$`\|z\|`. -/
theorem HasSum.norm_eq_of_geometric_tail {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] {t : ℕ → E} {s z : E} {q : ℝ} (hs : HasSum t s)
    (h0 : t 0 = 0) (h1 : t 1 = z) (hq : q < 1)
    (ht : ∀ n, ‖t (n + 2)‖ ≤ ‖z‖ * q ^ (n + 1)) : ‖s‖ = ‖z‖ := by
  have htail := (hasSum_nat_add_iff' (f := t) 2).mpr hs
  rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1, _root_.zero_add] at htail
  have hq₀ : 0 ≤ ‖z‖ * q := (norm_nonneg _).trans
    (by simpa only [_root_.zero_add, pow_one] using ht 0)
  have hT : ‖s - z‖ ≤ ‖z‖ * q := by
    refine le_of_tendsto' htail.norm fun u ↦
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hq₀ fun n _ ↦ ?_
    by_cases hz : ‖z‖ = 0
    · simpa only [hz, zero_mul] using ht n
    have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact (ht n).trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (nonneg_of_mul_nonneg_right hq₀ hzpos) hq.le (by omega)) hzpos.le)
  by_cases hz : ‖z‖ = 0
  · have hT₀ : ‖s - z‖ ≤ ‖z‖ := by simpa only [hz, zero_mul] using hT
    exact (IsUltrametricDist.norm_le_of_norm_sub_le le_rfl hT₀).antisymm (hz ▸ norm_nonneg _)
  have hlt : ‖s - z‖ < ‖z‖ := hT.trans_lt
    (mul_lt_of_lt_one_right (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hq)
  exact (IsUltrametricDist.norm_eq_of_norm_sub_lt_left ((norm_sub_rev z s).trans_lt hlt)).symm
