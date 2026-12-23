/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Analyticity of products of principal minors

Since a matrix-valued map whose entries are analytic at a point has an analytic determinant
({name}`AnalyticAt.matrix_det`), the product of principal minors {name}`Matrix.principalMinorProd`
of such a map is analytic at every point where the matrix is invertible
({forward}`Matrix.analyticAt_principalMinorProd`), the analytic counterpart of
{name (scope := "TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.PrincipalMinorProd")}`Matrix.continuous_principalMinorProd`.
Likewise, the diagonal character {name}`Matrix.diagChar` is analytic wherever the diagonal entries
of the map are analytic and nonzero ({forward}`Matrix.analyticAt_diagChar`).

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0): {forward}`Matrix.analyticAt_principalMinorProd` follows the source's lemma on the
  analyticity of weight minors in
  [src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean][HighestVectorExtension], with the
  source's weight-minor function replaced by {name}`Matrix.principalMinorProd`.

[HighestVectorExtension]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean
-/

public section

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

namespace Matrix

/-- Products of principal minors are analytic on invertible matrices: if every entry of {lean}`f` is
analytic at {lean}`x` and {lean}`f x` is invertible, then {lean}`fun y ↦ (f y).principalMinorProd w`
is analytic at {lean}`x`. -/
theorem analyticAt_principalMinorProd {f : E → Matrix ι ι 𝕜} {x : E}
    (hf : ∀ a c, AnalyticAt 𝕜 (fun y ↦ f y a c) x) (hx : (f x).det ≠ 0) (w : ι → ℤ) :
    AnalyticAt 𝕜 (fun y ↦ (f y).principalMinorProd w) x := by
  simp only [principalMinorProd_def, principalMinor_def]
  refine Finset.analyticAt_fun_prod _ fun t _ ↦
    (AnalyticAt.matrix_det fun a c ↦ hf _ _).div ?_ ?_
  · split_ifs
    · exact AnalyticAt.matrix_det hf
    · exact analyticAt_const
  · split_ifs
    · exact hx
    · exact one_ne_zero

omit [DecidableEq ι] in
/-- The diagonal character {name}`Matrix.diagChar` at $`w` is analytic wherever the diagonal entries
of {lean}`f` are analytic and nonzero at {lean}`x`. -/
theorem analyticAt_diagChar {f : E → Matrix ι ι 𝕜} {x : E}
    (hf : ∀ i, AnalyticAt 𝕜 (fun y ↦ f y i i) x) (hx : ∀ i, f x i i ≠ 0) (w : ι → ℤ) :
    AnalyticAt 𝕜 (fun y ↦ diagChar w (f y)) x := by
  simp only [diagChar_def]
  exact Finset.analyticAt_fun_prod _ fun i _ ↦ (hf i).zpow (hx i)

end Matrix
