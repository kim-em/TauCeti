/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative-norm-squared formulas on $`L^2` products and subsingleton spaces

Records {forward}`QuadraticForm.withLpProd_eq_neg_norm_sq`, showing that an orthogonal-sum quadratic
form $`Q (v, w) = Q_1 v + Q_2 w` on {forward_lean}`WithLp 2 (V × W)` equals $`-\|x\|^2` when $`Q_1`
and $`Q_2` do, and {forward}`QuadraticForm.eq_neg_norm_sq_of_subsingleton`, showing that any
quadratic form on a subsingleton seminormed real module equals $`-\|u\|^2`.

## Main results

* {forward}`QuadraticForm.withLpProd_eq_neg_norm_sq`: $`L^2` negative-norm-squared formula on
  {forward_lean}`WithLp 2 (V × W)`.
* {forward}`QuadraticForm.eq_neg_norm_sq_of_subsingleton`: any quadratic form on a subsingleton
  seminormed real module satisfies $`Q u = -\|u\|^2`.
-/

public section

namespace QuadraticForm

/-- Any quadratic form on a subsingleton seminormed real module satisfies {lean}`Q u = -‖u‖ ^ 2`. -/
theorem eq_neg_norm_sq_of_subsingleton
    {U : Type*} [SeminormedAddCommGroup U] [Module ℝ U] [Subsingleton U]
    (Q : QuadraticForm ℝ U) (u : U) : Q u = -‖u‖ ^ 2 := by
  simp [Subsingleton.elim u 0]

/-- If {lean}`Q` on {lean}`WithLp 2 (V × W)` decomposes as $`Q (v, w) = Q_1 v + Q_2 w` with
$`Q_1 v = -\|v\|^2` and $`Q_2 w = -\|w\|^2`, then {lean}`Q x = -‖x‖ ^ 2`. -/
theorem withLpProd_eq_neg_norm_sq
    {V W : Type*} [SeminormedAddCommGroup V] [Module ℝ V]
    [SeminormedAddCommGroup W] [Module ℝ W]
    {Q₁ : QuadraticForm ℝ V} {Q₂ : QuadraticForm ℝ W} {Q : QuadraticForm ℝ (WithLp 2 (V × W))}
    (hQ : ∀ x, Q x = Q₁ (WithLp.ofLp x).1 + Q₂ (WithLp.ofLp x).2)
    (hQ₁ : ∀ v, Q₁ v = -‖v‖ ^ 2) (hQ₂ : ∀ w, Q₂ w = -‖w‖ ^ 2)
    (x : WithLp 2 (V × W)) : Q x = -‖x‖ ^ 2 := by
  rw [hQ x, hQ₁, hQ₂, WithLp.prod_norm_sq_eq_of_L2]
  dsimp only [WithLp.fst, WithLp.snd]
  ring

end QuadraticForm
