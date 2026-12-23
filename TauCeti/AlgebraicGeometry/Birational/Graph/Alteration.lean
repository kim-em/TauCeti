/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.Graph.Degree
public import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Alteration
import scripts.DocRoles

set_option doc.verso true

/-!
# The second projection of a graph is an alteration

The second projection $`\pi_2 : \Gamma_f \to Y` of the graph of a dominant rational map $`f` is
proper when $`X` is proper over the base, and has topological degree $`e(f)`. When $`e(f) \ne 0` it
is therefore an alteration of generic degree $`e(f)`
({name}`AlgebraicGeometry.Scheme.Hom.isAlteration_of_topologicalDegree_ne_zero`). For integral
schemes locally of finite type over a field, $`e(f) \ne 0` exactly when the dimensions agree
({name}`AlgebraicGeometry.Scheme.RationalMap.topologicalDegree_pos_iff`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.isProper_graphSnd`: $`\pi_2` is proper when $`X` is
  proper over the base.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isAlteration_graphSnd`: for $`e(f) \ne 0`, $`\pi_2`
  is an alteration.

## References

* T.-C. Dinh and N. Sibony, *Une borne supérieure pour l'entropie topologique d'une application
  rationnelle*, Ann. of Math. 161 (2005), [arXiv:math/0303271](https://arxiv.org/abs/math/0303271),
  the graph of a rational map and its projections.
* N.-B. Dang, _Degrees of iterates of rational maps on normal projective varieties_, Proc. London
  Math. Soc. 121 (2020), [arXiv:1701.07760](https://arxiv.org/abs/1701.07760), the generic degree
  of the second projection.
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : X ⤏ Y) (sX : X ⟶ S) (sY : Y ⟶ S)

omit [IsIntegral X] [IsIntegral Y] in
/-- *The second projection of a graph is proper* when {lean}`X` is proper over a separated base
{lean}`S` over which {lean}`f` is defined, for {lean}`X` reduced. -/
theorem isProper_graphSnd [IsReduced X] [S.IsSeparated] [f.IsOver sX sY] [IsProper sX] :
    IsProper (graphSnd f) := by
  obtain ⟨g, _, rfl⟩ := f.exists_partialMap_over sX sY
  -- `Γ_f` is a closed subscheme of `X ×_S Y`, whose projection to `Y` is a base change of `sX`.
  rw [← graphIsoGraphClosure_hom_graphClosureSnd g.toRationalMap sX sY g rfl]
  infer_instance

/-- *The second projection of a graph is an alteration.* For a dominant rational map
{lean}`f : X ⤏ Y` of integral schemes over a separated base {lean}`S` with {lean}`X` proper over
{lean}`S`, if $`e(f) \ne 0` then $`\pi_2 : \Gamma_f \to Y` is an alteration, of topological degree
$`e(f)` ({name}`topologicalDegree_graphSnd`). -/
theorem isAlteration_graphSnd [f.IsDominant] [S.IsSeparated] [f.IsOver sX sY]
    [IsProper sX] (h : f.topologicalDegree ≠ 0) : IsAlteration (graphSnd f) :=
  have := isProper_graphSnd f sX sY
  Hom.isAlteration_of_topologicalDegree_ne_zero _ (by rwa [topologicalDegree_graphSnd])

end AlgebraicGeometry.Scheme.RationalMap
