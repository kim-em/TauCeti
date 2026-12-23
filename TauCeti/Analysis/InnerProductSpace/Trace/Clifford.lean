/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Clifford contractions of bilinear maps

Let $`W` be a finite-dimensional real inner product space acting on a real vector space $`U` through
a linear map $`c : W \to \operatorname{End} U`, such as the Clifford multiplication of a Clifford
module. The Clifford contraction of a bilinear map $`B : W \to W \to U` in an orthonormal basis
$`e_i` of $`W` is $`\sum_i \sum_j c(e_i) c(e_j) B(e_i, e_j)`. It is the iterated metric contraction
$`\operatorname{metricTraceCompl_2}(c)(\operatorname{metricTraceCompl_2}(c) \circ B)`
({name}`LinearMap.metricTraceCompl₂`, {name}`LinearMap.BilinMap.metricTrace_eq_sum`), so it does not
depend on the orthonormal basis. No Clifford relation is needed.

## Main results

* {forward}`LinearMap.sum_sum_clifford_eq_metricTraceCompl₂`: in every orthonormal basis $`e_i`, the
  Clifford contraction is the iterated metric contraction
  $`\operatorname{metricTraceCompl_2}(c)(\operatorname{metricTraceCompl_2}(c) \circ B)`.
* {forward}`LinearMap.sum_sum_clifford_eq_sum_sum`: the Clifford contraction
  $`\sum_i \sum_j c(e_i) c(e_j) B(e_i, e_j)` does not depend on the orthonormal basis $`e_i`.
-/

public section

namespace LinearMap

variable {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [AddCommMonoid U] [Module ℝ U]

/-- The Clifford contraction $`\sum_i \sum_j c(e_i) c(e_j) B(e_i, e_j)` of a bilinear map
$`B : W \to W \to U` in an orthonormal basis $`e_i` of {lean}`W` is the iterated metric contraction
{lean}`c.metricTraceCompl₂ (c.metricTraceCompl₂ ∘ₗ B)`. -/
theorem sum_sum_clifford_eq_metricTraceCompl₂ {ι : Type*} [Fintype ι]
    (c : W →ₗ[ℝ] Module.End ℝ U) (B : W →ₗ[ℝ] W →ₗ[ℝ] U) (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, c (b i) (c (b j) (B (b i) (b j))) =
      c.metricTraceCompl₂ (c.metricTraceCompl₂ ∘ₗ B) := by
  simp only [metricTraceCompl₂_apply, BilinMap.metricTrace_eq_sum _ b,
    compl₂_apply, comp_apply, map_sum]

/-- The Clifford contraction $`\sum_i \sum_j c(e_i) c(e_j) B(e_i, e_j)` of a bilinear map
$`B : W \to W \to U`, for a linear map $`c : W \to \operatorname{End} U`, does not depend on the
orthonormal basis $`e_i` of {lean}`W`. -/
theorem sum_sum_clifford_eq_sum_sum {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (c : W →ₗ[ℝ] Module.End ℝ U) (B : W →ₗ[ℝ] W →ₗ[ℝ] U)
    (b : OrthonormalBasis ι ℝ W) (b' : OrthonormalBasis ι' ℝ W) :
    ∑ i, ∑ j, c (b i) (c (b j) (B (b i) (b j))) =
      ∑ i, ∑ j, c (b' i) (c (b' j) (B (b' i) (b' j))) :=
  (sum_sum_clifford_eq_metricTraceCompl₂ c B b).trans
    (sum_sum_clifford_eq_metricTraceCompl₂ c B b').symm

end LinearMap
