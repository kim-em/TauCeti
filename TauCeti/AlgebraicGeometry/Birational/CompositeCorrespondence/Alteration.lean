/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.CompositeCorrespondence.Degree
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Alteration
import scripts.DocRoles

set_option doc.verso true

/-!
# $`(q_Y, q_Z)` is an alteration

Let $`f : X \dashrightarrow Y` be dominant and $`g : Y \dashrightarrow Z` a rational map over a
separated base $`S`, with $`W_{f,g}` the correspondence of the composite and
$`(q_Y, q_Z) : W_{f,g} \to \Gamma_g` its morphism to the graph of $`g`. For integral schemes proper
over $`S`, $`(q_Y, q_Z)` is proper of topological degree $`e(f)`
({name}`AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_compositeCorrespondenceToGraphYZ`).
When $`e(f) \ne 0` it is therefore an alteration of generic degree $`e(f)`
({name}`AlgebraicGeometry.Scheme.Hom.isAlteration_of_topologicalDegree_ne_zero`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.isAlteration_compositeCorrespondenceToGraphYZ`: for
  $`e(f) \ne 0`, $`(q_Y, q_Z) : W_{f,g} \to \Gamma_g` is an alteration; it is generically finite of
  generic degree $`e(f)`.

## References

* N.-B. Dang, _Degrees of iterates of rational maps on normal projective varieties_, Proc. London
  Math. Soc. 121 (2020), [arXiv:1701.07760](https://arxiv.org/abs/1701.07760), §5 and
  diagram (5.1).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.RationalMap

universe u

variable {S X Y Z : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S) (sZ : Z ⟶ S)
  [IsIntegral X] [IsIntegral Y] [Y.IsSeparated] [Z.IsSeparated]
  (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z)
  [S.IsSeparated] [f.IsOver sX sY] [(f.comp g).IsOver sX sZ]

/-- *$`(q_Y, q_Z)` is generically finite.* Let {lean}`f : X ⤏ Y` be dominant and {lean}`g : Y ⤏ Z` a
rational map over a separated base {lean}`S`, with {lean}`X`, {lean}`Y` integral and {lean}`X`,
{lean}`Y`, {lean}`Z` proper over {lean}`S`, and the inclusions of {lean}`compositeDomain f g` and of
the domain of definition of {lean}`f` and $`\gamma_g` quasi-compact (the quasi-compactness
hypotheses hold when {lean}`X` and {lean}`Y` are Noetherian). If $`e(f) \ne 0`, then
$`(q_Y, q_Z) : W_{f,g} \to \Gamma_g` is an alteration: proper, surjective and finite over a nonempty
open of $`\Gamma_g`, of topological degree $`e(f)`
({name}`topologicalDegree_compositeCorrespondenceToGraphYZ`). -/
theorem isAlteration_compositeCorrespondenceToGraphYZ [IsProper sX] [IsProper sY] [IsProper sZ]
    [QuasiCompact (compositeDomain f g).ι] [QuasiCompact f.domain.ι] [QuasiCompact (graphLift g)]
    (h : f.topologicalDegree ≠ 0) :
    IsAlteration (compositeCorrespondenceToGraphYZ sX sY sZ f g) :=
  Hom.isAlteration_of_topologicalDegree_ne_zero _
    (by rwa [topologicalDegree_compositeCorrespondenceToGraphYZ])

end AlgebraicGeometry.Scheme.RationalMap
