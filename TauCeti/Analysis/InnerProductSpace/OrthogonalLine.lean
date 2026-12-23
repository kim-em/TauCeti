/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import scripts.DocRoles

set_option doc.verso true

/-!
# Covectors and graphs over an orthogonal hyperplane

Let $`e` be a unit vector of a real inner product space and $`v` a vector of the orthogonal
hyperplane $`(\mathbb{R} \cdot e)^{\perp}` with $`\|v\| \le 1`. By Pythagoras in orthogonal line
coordinates ({name}`TauCeti.norm_add_smul_sq`), the vectors $`\pm\sqrt{1 - \|v\|^2}\, e - v` have
norm one, so every covector $`L` satisfies $`\sqrt{1 - \|v\|^2}\, |L(e)| - L(v) \le \|L\|`. This
pointwise bound is what lets the variation of a function along $`e`, weighted by
$`\sqrt{1 - \|v\|^2}`, be combined with its variation in the transverse direction $`-v` without
exceeding its total variation.

Orthogonal line coordinates {name}`TauCeti.orthogonalLineEquiv` also identify the graph
$`\{(w : E) + g(w) \cdot v \mid w \in (\mathbb{R} \cdot v)^{\perp}\}` of a scalar function
$`g : (\mathbb{R} \cdot v)^{\perp} \to \mathbb{R}` over the orthogonal hyperplane of a unit vector
$`v` with the image of $`\operatorname{graph}(g)`: when $`g` is continuous (and in particular when
$`g` is Lipschitz), this graph is closed in $`E`, and when $`g` is $`K`-Lipschitz the
parametrization $`w \mapsto (w : E) + g w \cdot v` is $`(1 + K)`-Lipschitz.

## Main results

* {forward}`TauCeti.sqrt_mul_abs_apply_sub_apply_le`:
  $`\sqrt{1 - \|v\|^2}\, |L(e)| - L(v) \le \|L\|` for a covector $`L`, a unit vector $`e` and
  $`v \bot e` with $`\|v\| \le 1`.
* {forward}`TauCeti.lipschitzWith_coe_add_smul`: $`w \mapsto (w : E) + g w \cdot v` is
  $`(1 + K)`-Lipschitz when $`\|v\| = 1` and $`g : (\mathbb{R} \cdot v)^{\perp} \to \mathbb{R}` is
  $`K`-Lipschitz.
* {forward}`TauCeti.isClosed_range_add_smul_of_continuous` and
  {forward}`TauCeti.isClosed_range_add_smul_of_lipschitzWith`: a continuous or globally Lipschitz
  graph over $`(\mathbb{R} \cdot v)^{\perp}` ($`\|v\| = 1`) is closed.
-/

public section

open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A covector {lean}`L` and a vector $`v \bot e` with $`\|v\| \le 1` satisfy
$`\sqrt{1 - \|v\|^2}\, |L(e)| - L(v) \le \|L\|`: the left side is {lean}`L` applied to
$`\pm\sqrt{1 - \|v\|^2}\, e - v`, a vector of norm one by {name}`TauCeti.norm_add_smul_sq`. -/
theorem sqrt_mul_abs_apply_sub_apply_le (e : E) (he : ‖e‖ = 1) (L : E →L[ℝ] ℝ)
    {v : (ℝ ∙ e)ᗮ} (hv : ‖v‖ ≤ 1) :
    √(1 - ‖v‖ ^ 2) * |L e| - L v ≤ ‖L‖ := by
  have key (σ : ℝ) (hσ : σ ^ 2 = 1) : σ * √(1 - ‖v‖ ^ 2) * L e - L v ≤ ‖L‖ := by
    set z : E := ((-v : (ℝ ∙ e)ᗮ) : E) + (σ * √(1 - ‖v‖ ^ 2)) • e
    have hz : ‖z‖ ^ 2 = 1 := by
      rw [norm_add_smul_sq e he, norm_neg, mul_pow, hσ,
        Real.sq_sqrt (by nlinarith [norm_nonneg v])]
      ring
    calc σ * √(1 - ‖v‖ ^ 2) * L e - L v = L z := by simp [z, sub_eq_neg_add]
      _ ≤ ‖L‖ * 1 := (le_abs_self _).trans (L.le_opNorm_of_le (by nlinarith [norm_nonneg z]))
      _ = ‖L‖ := mul_one _
  rcases le_total 0 (L e) with h | h
  · simpa [abs_of_nonneg h] using key 1 (by norm_num)
  · simpa [abs_of_nonpos h] using key (-1) (by norm_num)

/-- The graph map $`w \mapsto (w : E) + g w \cdot v` over {lean}`(ℝ ∙ v)ᗮ` along a unit vector
{lean}`v` is $`(1 + K)`-Lipschitz when {lean}`g` is {lean}`K`-Lipschitz. -/
theorem lipschitzWith_coe_add_smul {v : E} (hv : ‖v‖ = 1) {K : ℝ≥0} {g : (ℝ ∙ v)ᗮ → ℝ}
    (hg : LipschitzWith K g) :
    LipschitzWith (1 + K) (fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) := by
  simpa using (ℝ ∙ v)ᗮ.subtypeₗᵢ.lipschitzWith.add
    ((LinearIsometry.toSpanSingleton ℝ E hv).lipschitzWith.comp hg)

/-- The graph {lean}`Set.range (fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v)` over the orthogonal
complement of a unit vector {lean}`v` is closed whenever {lean}`g` is continuous (in particular
whenever {lean}`g` is Lipschitz). -/
theorem isClosed_range_add_smul_of_continuous {v : E} (hv : ‖v‖ = 1) {g : (ℝ ∙ v)ᗮ → ℝ}
    (hg : Continuous g) :
    IsClosed (Set.range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) := by
  have heq : (Set.range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) =
      orthogonalLineEquiv v hv '' g.graph := by
    ext z
    simp [Function.graph, eq_comm]
  rw [heq]
  exact (orthogonalLineEquiv v hv).toHomeomorph.isClosed_image.mpr hg.isClosed_graph

/-- A globally Lipschitz graph over {lean}`(ℝ ∙ v)ᗮ` ($`\|v\| = 1`) is closed. -/
theorem isClosed_range_add_smul_of_lipschitzWith {v : E} (hv : ‖v‖ = 1) {K : ℝ≥0}
    {g : (ℝ ∙ v)ᗮ → ℝ} (hg : LipschitzWith K g) :
    IsClosed (Set.range fun w : (ℝ ∙ v)ᗮ => (w : E) + g w • v) :=
  isClosed_range_add_smul_of_continuous hv hg.continuous

end TauCeti
