/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Growth
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chebyshev residual polynomial of an interval and its min-max property

For real $`\alpha < \beta` and $`k : \mathbb{N}`, {forward_lean}`TauCeti.chebyshevResidual α β k` is
the polynomial $`t \mapsto T_k((\beta + \alpha - 2t)/(\beta - \alpha)) / T_k(\mu)` with
$`\mu = (\beta + \alpha)/(\beta - \alpha)`, where $`T_k` is the Chebyshev polynomial of the first
kind. For $`0 \le \alpha < \beta` the affine map $`t \mapsto (\beta + \alpha - 2t)/(\beta - \alpha)`
sends $`[\alpha, \beta]` into $`[-1, 1]` and $`0` to $`\mu \ge 1`.

## Main definitions

* {forward}`TauCeti.chebyshevResidual`: the Chebyshev residual polynomial of degree at most $`k` for
  $`[\alpha, \beta]`.

## Main statements

* {forward}`TauCeti.chebyshevResidual_spec`: for $`0 \le \alpha < \beta`, the residual polynomial
  has degree at most $`k`, value $`1` at $`0`, and absolute value at most $`1/T_k(\mu)` on
  $`[\alpha, \beta]`.
* {forward}`TauCeti.eval_zero_le_eval_T_of_abs_le_one`: for $`0 \le \alpha < \beta`, a real
  polynomial of degree at most $`k` with absolute value at most $`1` on $`[\alpha, \beta]` has value
  at most $`T_k(\mu)` at $`0`.
* {forward}`TauCeti.exists_inv_eval_T_le_abs_eval`: the min-max property. For
  $`0 \le \alpha < \beta`, every real polynomial $`p` of degree at most $`k` with $`p(0) = 1` has
  $`1/T_k(\mu) \le |p(t)|` at some $`t \in [\alpha, \beta]`.
* {forward}`TauCeti.inv_eval_T_le_two_mul_pow`: the closed-form bound
  $`1/T_k(\mu) \le 2 ((\sqrt{\kappa} - 1)/(\sqrt{\kappa} + 1))^k` for $`0 < \alpha < \beta` and
  $`\kappa = \beta/\alpha`.

## References

* Yousef Saad, _Iterative Methods for Sparse Linear Systems_, second edition, SIAM, 2003:
  Theorem 6.25, p. 209; the derivation of (6.128), pp. 214-215; §12.3.2, p. 397.
-/

public section

noncomputable section

open Polynomial Real

namespace TauCeti

/-- The Chebyshev residual polynomial of degree at most {lean}`k` for the interval
$`[\alpha, \beta]`:
$`T_k((\beta + \alpha - 2t)/(\beta - \alpha)) / T_k((\beta + \alpha)/(\beta - \alpha))`. For
$`\alpha = \beta` the convention $`x / 0 = 0` gives the constant polynomial $`T_k(0)^{-1} T_k(0)`:
$`1` for even {lean}`k` and $`0` for odd {lean}`k`. -/
def chebyshevResidual (α β : ℝ) (k : ℕ) : ℝ[X] :=
  C ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
    (Chebyshev.T ℝ k).comp (C ((β + α) / (β - α)) - C (2 / (β - α)) * X)

/-- The defining formula of {name}`TauCeti.chebyshevResidual`. -/
theorem chebyshevResidual_def (α β : ℝ) (k : ℕ) :
    chebyshevResidual α β k = C ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
      (Chebyshev.T ℝ k).comp (C ((β + α) / (β - α)) - C (2 / (β - α)) * X) :=
  (rfl)

/-- The value of the Chebyshev residual polynomial at {lean}`t`. -/
@[simp]
theorem eval_chebyshevResidual (α β : ℝ) (k : ℕ) (t : ℝ) :
    (chebyshevResidual α β k).eval t = ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ *
      (Chebyshev.T ℝ k).eval ((β + α) / (β - α) - 2 / (β - α) * t) := by
  simp [chebyshevResidual_def, eval_comp]

/-- The Chebyshev residual polynomial {lean}`chebyshevResidual α β k` has degree at most {lean}`k`.
-/
theorem natDegree_chebyshevResidual_le (α β : ℝ) (k : ℕ) :
    (chebyshevResidual α β k).natDegree ≤ k := by
  rw [chebyshevResidual_def]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_C_sub_C_mul_X_le _ _ _).trans ?_)
  rw [Chebyshev.natDegree_T, Int.natAbs_natCast]

/-- For $`0 \le \alpha < \beta`, the Chebyshev polynomial $`T_k` is at least $`1` at
$`(\beta + \alpha)/(\beta - \alpha)`. -/
theorem one_le_eval_T_add_div_sub {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    1 ≤ (Chebyshev.T ℝ k).eval ((β + α) / (β - α)) :=
  Chebyshev.one_le_eval_T_real _ ((one_le_div (sub_pos.2 hαβ)).2 (by linarith))

/-- The affine map $`t \mapsto (\beta + \alpha - 2t)/(\beta - \alpha)` sends $`[\alpha, \beta]` into
$`[-1, 1]`. For $`\alpha = \beta` the map is $`0`, by the convention $`x / 0 = 0`. -/
theorem abs_add_div_sub_sub_div_mul_le_one {α β t : ℝ} (ht : t ∈ Set.Icc α β) :
    |(β + α) / (β - α) - 2 / (β - α) * t| ≤ 1 := by
  rcases (ht.1.trans ht.2).lt_or_eq with hαβ | rfl
  · have h : 0 < β - α := sub_pos.2 hαβ
    rw [div_mul_eq_mul_div, div_sub_div_same, abs_div, abs_of_pos h, div_le_one h, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · simp

/-- For $`0 \le \alpha < \beta`, the Chebyshev residual polynomial has value $`1` at $`0`. -/
@[simp high]
theorem eval_zero_chebyshevResidual {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    (chebyshevResidual α β k).eval 0 = 1 := by
  rw [eval_chebyshevResidual, mul_zero, sub_zero,
    inv_mul_cancel₀ (one_pos.trans_le (one_le_eval_T_add_div_sub hα hαβ k)).ne']

/-- For $`0 \le \alpha < \beta`, the Chebyshev residual polynomial has absolute value at most
$`1/T_k((\beta + \alpha)/(\beta - \alpha))` on $`[\alpha, \beta]`. -/
theorem abs_eval_chebyshevResidual_le {α β t : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ)
    (ht : t ∈ Set.Icc α β) :
    |(chebyshevResidual α β k).eval t| ≤ ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ := by
  have hT := one_pos.trans_le (one_le_eval_T_add_div_sub hα hαβ k)
  rw [eval_chebyshevResidual, abs_mul, abs_inv, abs_of_pos hT]
  exact mul_le_of_le_one_right (inv_nonneg.2 hT.le)
    (Chebyshev.abs_eval_T_real_le_one _ (abs_add_div_sub_sub_div_mul_le_one ht))

/-- For $`0 \le \alpha < \beta` the Chebyshev residual polynomial has degree at most {lean}`k`,
value $`1` at $`0`, and absolute value at most $`1 / T_k((\beta + \alpha)/(\beta - \alpha))` on
$`[\alpha, \beta]`. -/
theorem chebyshevResidual_spec {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    (chebyshevResidual α β k).natDegree ≤ k ∧ (chebyshevResidual α β k).eval 0 = 1 ∧
      ∀ t ∈ Set.Icc α β, |(chebyshevResidual α β k).eval t| ≤
        ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ :=
  ⟨natDegree_chebyshevResidual_le α β k, eval_zero_chebyshevResidual hα hαβ k,
    fun _ ht => abs_eval_chebyshevResidual_le hα hαβ k ht⟩

/-- For $`0 \le \alpha < \beta`, a real polynomial of degree at most {lean}`k` with absolute value
at most $`1` on $`[\alpha, \beta]` has value at most $`T_k((\beta + \alpha)/(\beta - \alpha))` at
$`0`. -/
theorem eval_zero_le_eval_T_of_abs_le_one {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) {k : ℕ}
    {p : ℝ[X]} (hp : p.natDegree ≤ k) (hp1 : ∀ t ∈ Set.Icc α β, |p.eval t| ≤ 1) :
    p.eval 0 ≤ (Chebyshev.T ℝ k).eval ((β + α) / (β - α)) := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  -- `q` is `p` after the affine change of variable that sends `[-1, 1]` onto `[α, β]`.
  set q : ℝ[X] := p.comp (C ((β + α) / 2) - C ((β - α) / 2) * X) with hq
  have hqeval (s : ℝ) : q.eval s = p.eval ((β + α) / 2 - (β - α) / 2 * s) := by
    simp [hq, eval_comp]
  have hdeg : q.degree ≤ k :=
    degree_le_of_natDegree_le ((natDegree_comp_C_sub_C_mul_X_le _ _ _).trans hp)
  have hbound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |q.eval s| ≤ 1 := fun s hs => by
    rw [hqeval]
    refine hp1 _ ⟨?_, ?_⟩
    · nlinarith [mul_nonneg hβα.le (sub_nonneg.2 hs.2)]
    · nlinarith [mul_nonneg hβα.le (neg_le_iff_add_nonneg.1 hs.1)]
  have h0 : (β + α) / 2 - (β - α) / 2 * ((β + α) / (β - α)) = 0 := by
    field_simp
    ring
  have h := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 0)
    ((one_le_div hβα).2 (by linarith : β - α ≤ β + α)) hdeg hbound
  simpa only [Function.iterate_zero, id_eq, hqeval, h0] using h

/-- The min-max property: for $`0 \le \alpha < \beta`, every real polynomial of degree at most
{lean}`k` with value $`1` at $`0` has absolute value at least
$`1 / T_k((\beta + \alpha)/(\beta - \alpha))` somewhere on $`[\alpha, \beta]`. -/
theorem exists_inv_eval_T_le_abs_eval {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) {k : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ k) (hp0 : p.eval 0 = 1) :
    ∃ t ∈ Set.Icc α β, ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ ≤ |p.eval t| := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hαβ.le)
    (p.continuous.abs.continuousOn)
  have hmax' : ∀ s ∈ Set.Icc α β, |p.eval s| ≤ |p.eval t| := isMaxOn_iff.1 hmax
  refine ⟨t, ht, ?_⟩
  -- The maximum `c = |p t|` is positive: otherwise `p` vanishes on `[α, β]`, so `p = 0`.
  have hc : 0 < |p.eval t| := by
    refine (abs_nonneg _).lt_of_ne fun h => ?_
    have hzero : p = 0 := p.eq_zero_of_infinite_isRoot ((Set.Icc_infinite hαβ).mono
      fun s hs => IsRoot.def.2 (abs_eq_zero.1 (le_antisymm ((hmax' s hs).trans_eq h.symm)
        (abs_nonneg _))))
    rw [hzero, eval_zero] at hp0
    exact zero_ne_one hp0
  have h := eval_zero_le_eval_T_of_abs_le_one hα hαβ
    ((natDegree_C_mul_le (|p.eval t|)⁻¹ p).trans hp) fun s hs => by
      rw [eval_mul, eval_C, abs_mul, abs_inv, abs_abs, inv_mul_le_iff₀ hc, mul_one]
      exact hmax' s hs
  rw [eval_mul, eval_C, hp0, mul_one] at h
  exact inv_le_of_inv_le₀ hc h

/-- The closed-form bound: for $`0 < \alpha < \beta` and $`\kappa = \beta/\alpha`,
$`1 / T_k((\beta + \alpha)/(\beta - \alpha)) \le 2 ((\sqrt{\kappa} - 1)/(\sqrt{\kappa} + 1))^k`. -/
theorem inv_eval_T_le_two_mul_pow {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (k : ℕ) :
    ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ ≤
      2 * ((√(β / α) - 1) / (√(β / α) + 1)) ^ k := by
  set r := √(β / α) with hr
  have hr1 : 1 < r := by
    rw [hr, ← sqrt_one]
    exact sqrt_lt_sqrt zero_le_one ((one_lt_div hα).2 hαβ)
  have hβ : β = α * r ^ 2 := by
    rw [hr, sq_sqrt (div_pos (hα.trans hαβ) hα).le]
    field_simp
  have hρ : 0 < (r + 1) / (r - 1) := div_pos (by linarith) (by linarith)
  -- `μ = (ρ + ρ⁻¹)/2 = cosh (log ρ)` with `ρ = (r + 1)/(r - 1)`.
  have hμ : (β + α) / (β - α) = ((r + 1) / (r - 1) + ((r + 1) / (r - 1))⁻¹) / 2 := by
    have h1 : r - 1 ≠ 0 := by linarith
    have h2 : r + 1 ≠ 0 := by linarith
    have h4 : r ^ 2 - 1 ≠ 0 := (by nlinarith [hr1] : (0 : ℝ) < r ^ 2 - 1).ne'
    rw [hβ]
    field_simp
    ring
  have h := Chebyshev.pow_div_two_le_eval_T_real k hρ
  rw [← hμ] at h
  calc ((Chebyshev.T ℝ k).eval ((β + α) / (β - α)))⁻¹ ≤ (((r + 1) / (r - 1)) ^ k / 2)⁻¹ :=
        inv_anti₀ (by positivity) h
    _ = 2 * ((r - 1) / (r + 1)) ^ k := by
      rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div]

end TauCeti
