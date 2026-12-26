/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of $`L^2` boosting

In a real inner product space, let $`r` be a residual and $`h` a base learner with $`\|h\| \ne 0`,
whose absolute correlation with $`r` is at least $`\gamma \ge 0`, that is
$`\gamma \|r\| \|h\| \le |\langle r, h \rangle|`. The least-squares coefficient of $`r` on $`h` is
$`\langle r, h \rangle / \|h\|^2`, and the step with shrinkage $`\nu \in [0, 2]` replaces $`r` by
$`r - \nu (\langle r, h \rangle / \|h\|^2) h`. The identity
$`\|r - \nu (\langle r, h \rangle / \|h\|^2) h\|^2 = \|r\|^2 - \nu (2 - \nu) \langle r, h \rangle^2 / \|h\|^2`
and the inequality $`\langle r, h \rangle^2 \ge \gamma^2 \|r\|^2 \|h\|^2` give the bound
$`\|r'\|^2 \le (1 - \nu (2 - \nu) \gamma^2) \|r\|^2`. The factor $`1 - \nu (2 - \nu) \gamma^2` is at
most $`1`, and less than $`1` when $`0 < \gamma` and $`0 < \nu < 2`. Along an iteration of such
steps, $`\|r(m)\|^2` is at most the $`m`-th power of this factor times $`\|r(0)\|^2`. The one-step
bound is {name}`TauCeti.norm_sub_mul_inner_div_smul_sq_le`.

When $`r(m) = f^* - f(m)` in $`L^2` of the law of the features, with $`f(m)` the current fit of a
target $`f^*`, this is the descent of gradient boosting for the squared loss.

## Main results

* {forward}`TauCeti.boosting_descent`: along the iteration, each step multiplies the squared
  residual by at most this factor, and hence
  $`\|r(m)\|^2 \le (1 - \nu (2 - \nu) \gamma^2)^m \|r(0)\|^2`.

## References

* P. Bühlmann and B. Yu, _Boosting with the $`L_2` loss: regression and classification_,
  J. Amer. Statist. Assoc. 98 (2003), 324–339.
* J. H. Friedman, _Greedy function approximation: a gradient boosting machine_, Ann. Statist. 29
  (2001), 1189–1232.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *Descent of $`L^2` boosting.* Let the residuals $`r(m)` and the base learners $`h(m)`, with
$`\|h m\| \ne 0`, satisfy the correlation bound {lean}`∀ m, γ * ‖r m‖ * ‖h m‖ ≤ |⟪r m, h m⟫_ℝ|` for
a fixed $`\gamma \ge 0`, and the shrunken least-squares step
$`r(m + 1) = r(m) - \nu (\langle r(m), h(m) \rangle / \|h(m)\|^2) h(m)` with $`0 \le \nu \le 2`.
Then each step multiplies the squared residual by at most the factor $`1 - \nu (2 - \nu) \gamma^2`,
and $`\|r(m)\|^2 \le (1 - \nu (2 - \nu) \gamma^2)^m \|r(0)\|^2`. The factor is at most $`1`, and
less than $`1` when $`0 < \gamma` and $`0 < \nu < 2`. -/
theorem boosting_descent (r h : ℕ → E) {γ ν : ℝ} (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hν2 : ν ≤ 2)
    (hcorr : ∀ m, γ * ‖r m‖ * ‖h m‖ ≤ |⟪r m, h m⟫_ℝ|) (hh : ∀ m, ‖h m‖ ≠ 0)
    (hstep : ∀ m, r (m + 1) = r m - (ν * (⟪r m, h m⟫_ℝ / ‖h m‖ ^ 2)) • h m) :
    (∀ m, ‖r (m + 1)‖ ^ 2 ≤ (1 - ν * (2 - ν) * γ ^ 2) * ‖r m‖ ^ 2) ∧
      ∀ m, ‖r m‖ ^ 2 ≤ (1 - ν * (2 - ν) * γ ^ 2) ^ m * ‖r 0‖ ^ 2 := by
  have hone : ∀ m, ‖r (m + 1)‖ ^ 2 ≤ (1 - ν * (2 - ν) * γ ^ 2) * ‖r m‖ ^ 2 := fun m ↦ by
    rw [hstep m]
    exact norm_sub_mul_inner_div_smul_sq_le hγ hν hν2 (hcorr m) (hh m)
  refine ⟨hone, ?_⟩
  by_cases hq : 0 ≤ 1 - ν * (2 - ν) * γ ^ 2
  · exact fun m ↦ le_geom (u := fun n ↦ ‖r n‖ ^ 2) hq m (fun k _ ↦ hone k)
  · -- A negative factor forces every squared residual to vanish, so both sides are `0`.
    have hr0 : ‖r 0‖ ^ 2 = 0 :=
      le_antisymm (by nlinarith [hone 0, sq_nonneg ‖r 1‖, sq_nonneg ‖r 0‖]) (sq_nonneg _)
    intro m
    rw [hr0, mul_zero]
    cases m with
    | zero => exact hr0.le
    | succ m => nlinarith [hone m, sq_nonneg ‖r m‖]

end TauCeti
