/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The regularized $`{}_1F_2(1; b_1, b_2; x)` as a function of its parameters

The regularized hypergeometric function $`\mathbf{F}_{12}(b_1, b_2; x)` (that is,
{name}`Complex.regularizedHGFun` with upper parameters $`\{1\}` and lower parameters $`\{b_1, b_2\}`
at $`x`) $`= \sum_n x^n / (\Gamma(b_1 + n) \Gamma(b_2 + n))` underlies the Struve and Lommel
functions. Because $`1 / \Gamma` is entire, every term of the series is entire in $`(b_1, b_2, x)`,
and the series converges locally uniformly in all three variables, so
$`\mathbf{F}_{12}(b_1, b_2; x)` is jointly analytic in its parameters and its argument. When a lower
parameter is $`1 - n` with $`n \in \mathbb{N}`, the first $`n` coefficients vanish and the series
reduces to a $`{}_0F_1`.

## Main results

* {forward}`Complex.analyticAt_uncurry_regularizedHGFun_one_pair`,
  {forward}`AnalyticAt.regularizedHGFun_one_pair`: $`\mathbf{F}_{12}(b_1, b_2; x)` is jointly
  analytic in $`(b_1, b_2, x) \in \mathbb{C} \times \mathbb{C} \times \mathbb{C}`, and so is its
  composition with analytic maps.
* {forward}`Complex.regularizedHGFun_one_pair_one_sub_natCast`:
  $`\mathbf{F}_{12}(1 - n, c; x) = x^n \, {}_0F_1(; c + n; x)`.

The joint analyticity is the case $`p = 1`, $`q = 2` of
{name}`Complex.analyticOnNhd_uncurry_regularizedHGFun`; the reduction is adapted from B. Braams,
[lean-DLMF](https://github.com/bjbraams/lean-DLMF), {url}`https://github.com/bjbraams/lean-DLMF`,
file
[DLMF/Struve/Lommel.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Struve/Lommel.lean)
(the source's lemma on differentiability in the parameters, the source's reduction lemma for a lower
parameter $`1 - n`).
-/

public section

noncomputable section

open Filter Set
open scoped Nat Topology

namespace Complex

/-- $`\mathbf{F}_{12}(b_1, b_2; x) = \operatorname{regularizedHGFun}(\{1\}, \{b_1, b_2\}, x)` is
jointly analytic in the parameters $`b_1`, $`b_2` and the argument $`x`, at every point of
$`\mathbb{C} \times \mathbb{C} \times \mathbb{C}`. -/
theorem analyticAt_uncurry_regularizedHGFun_one_pair (p : ℂ × ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => regularizedHGFun {1} {q.1, q.2.1} q.2.2) p := by
  -- The `p = 1`, `q = 2` case of the joint holomorphy of the generalized series.
  refine (AnalyticAt.regularizedHGFun_map_univ (f := fun _ => ![1])
    (g := fun q : ℂ × ℂ × ℂ => ![q.1, q.2.1]) (by omega) analyticAt_const
    (.pi (Fin.forall_fin_two.2 ⟨analyticAt_fst, analyticAt_fst.comp analyticAt_snd⟩))
    (analyticAt_snd.comp analyticAt_snd) (by simp)).congr
    (Eventually.of_forall fun q => by simp [← Multiset.cons_coe])

/-- $`\mathbf{F}_{12}(b_1, b_2; x)` composed with three functions analytic at {lean}`y` is analytic
at {lean}`y`.
-/
@[fun_prop]
theorem _root_.AnalyticAt.regularizedHGFun_one_pair {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f₁ f₂ g : E → ℂ} {y : E} (h₁ : AnalyticAt ℂ f₁ y)
    (h₂ : AnalyticAt ℂ f₂ y) (hg : AnalyticAt ℂ g y) :
    AnalyticAt ℂ (fun w => regularizedHGFun {1} {f₁ w, f₂ w} (g w)) y :=
  AnalyticAt.comp (f := fun w => (f₁ w, f₂ w, g w))
    (analyticAt_uncurry_regularizedHGFun_one_pair (f₁ y, f₂ y, g y)) (h₁.prod (h₂.prod hg))

/-- When the first lower parameter is $`1 - n` with $`n \in \mathbb{N}`, the first {lean}`n`
coefficients of $`\mathbf{F}_{12}(1 - n, c; x)` vanish, and
$`\mathbf{F}_{12}(1 - n, c; x) = x^n \, {}_0F_1(; c + n; x)`, for all complex {lean}`c` and
{lean}`x`. -/
theorem regularizedHGFun_one_pair_one_sub_natCast (n : ℕ) (c x : ℂ) :
    regularizedHGFun {1} {1 - (n : ℂ), c} x = x ^ n * regularizedHGFun 0 {c + n} x := by
  have hS := hasSum_regularizedHGFun (a := {1}) (b := {1 - (n : ℂ), c}) (by simp) x
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add n, Finset.sum_eq_zero, zero_add,
    ← (hasSum_regularizedHGFun (a := 0) (b := {c + n}) (by simp) x).tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun k => ?_
    have h₁ : 1 - (n : ℂ) + ↑(k + n) = k + 1 := by push_cast; ring
    have h₂ : c + ↑(k + n) = c + n + k := by push_cast; ring
    rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
      regularizedHGFunCoeff_zero_singleton, h₁, h₂, Gamma_nat_eq_factorial, pow_add, mul_inv]
    ring
  · intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have h : -(k : ℂ) - ↑(n - k - 1) = 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [regularizedHGFunCoeff_eq_zero_right {1} {1 - (n : ℂ), c} k (n - k - 1) (by simp [h]),
      zero_mul]

end Complex
