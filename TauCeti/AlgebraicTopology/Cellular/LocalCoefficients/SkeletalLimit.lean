/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Chains
public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Tower
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Colimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Cochains of a CW complex with values in a local system as a limit over its skeleta

Let $`C` be a relative CW complex in a Hausdorff space and $`L` a local coefficient system on $`C`.
The skeleta $`\operatorname{skeletonLT}(C, n)` of $`C`, with their inclusions into $`C`
({name}`TauCeti.skeletonCocone`), are embedded subspaces, and every compact subset of $`C` lies in
one of them ({name}`TauCeti.exists_subset_range_skeletonCocone_ι_app`), even when $`C` is
infinite-dimensional. So the singular cochains of $`C` with values in $`L` are the inverse limit of
the singular cochains of its skeleta with values in the restrictions of $`L`
({forward}`TauCeti.isLimitSkeletonCochainComplexCone`), and the cohomology of $`C` with values in
$`L` sits in the Milnor sequence

$`0 \to \lim^1_n H^k(C^n; L) \to H^{k+1}(C; L) \to \lim_n H^{k+1}(C^n; L) \to 0`

where $`C^n` is the skeleton $`\operatorname{skeletonLT}(C, n)`. Its maps are
{name}`TauCeti.LocalCoefficientSystem.limOneToCohomology` and
{name}`TauCeti.LocalCoefficientSystem.cohomologyToLim`, applied with the hypotheses
{name}`TauCeti.isEmbedding_skeletonCocone_ι_app` and
{name}`TauCeti.exists_subset_range_skeletonCocone_ι_app`. The restriction of $`L` to the $`n`-th
stage of the tower is {name}`TauCeti.skeletonSystem` of $`C`, $`L` and $`n`
({forward}`TauCeti.cochainComplexTower_skeletonCocone_obj`), the coefficients used by the cellular
cochain complex
{name (scope := "TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Cochains")}`TauCeti.directCellularCochainComplex`.
So statements about the cohomology of the finite-dimensional skeleta, such as a comparison of
cellular and singular cohomology there, reach the whole complex through this sequence once the
relevant $`\lim^1` terms vanish.

## References

* A. Hatcher, _Algebraic Topology_, Proposition A.1 (compact subsets of CW complexes), Section 3.F
  (the Milnor sequence for the skeleta of a CW complex) and Section 3.H (cohomology with local
  coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u v w

namespace TauCeti

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]

variable {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of C))

/-- *The cochains of a CW complex with values in a local system are the inverse limit of the
cochains of its skeleta.* The cochain complex of a relative CW complex {lean}`C` with values in
{lean}`L`, with the restrictions to the skeleta, is the limit of the tower of cochain complexes of
the skeleta with values in the restrictions {lean}`fun n : ℕ ↦ TauCeti.skeletonSystem C L n` of
{lean}`L`. -/
def isLimitSkeletonCochainComplexCone :
    IsLimit (LocalCoefficientSystem.cochainComplexCone (skeletonCocone C) L) :=
  LocalCoefficientSystem.isLimitCochainComplexCone L (isEmbedding_skeletonCocone_ι_app C)
    fun _ hK ↦ exists_subset_range_skeletonCocone_ι_app C hK

/-- The {lean}`n`-th term of the tower of cochain complexes of the skeleta is the cochain complex of
the stage {lean}`skeletonLT C n` with values in {lean}`TauCeti.skeletonSystem C L n`. -/
lemma cochainComplexTower_skeletonCocone_obj (n : ℕ) :
    (LocalCoefficientSystem.cochainComplexTower (skeletonCocone C) L).obj (Opposite.op n) =
      LocalCoefficientSystem.cochainComplex (skeletonSystem C L n) :=
  (rfl)

end TauCeti
