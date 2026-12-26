/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Commensurable
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Discreteness of the commensurator, from $`\operatorname{PSL}(n, \mathbb{R})` to
$`\operatorname{PGL}(n, \mathbb{R})`

For a subgroup $`\Gamma` of $`\operatorname{PSL}(n, \mathbb{R})`, the commensurator in
$`\operatorname{PGL}(n, \mathbb{R})` of the image of $`\Gamma` meets the image of
$`\operatorname{PSL}(n, \mathbb{R})` in the image of the commensurator of $`\Gamma`
({name}`Subgroup.Commensurable.map_commensurator`). The map
$`\operatorname{PSL}(n, \mathbb{R}) \to \operatorname{PGL}(n, \mathbb{R})` is an open injective
homomorphism ({name}`Matrix.ProjectiveSpecialLinearGroup.isOpenEmbedding_toPGL`), so if the
commensurator of $`\Gamma` is discrete, then so is the commensurator of its image
({forward}`Matrix.ProjectiveSpecialLinearGroup.discreteTopology_commensurator_map_toPGL`). This is
the topological half of comparing commensurators of Fuchsian groups in
$`\operatorname{PSL}(2, \mathbb{R})` and in $`\operatorname{PGL}(2, \mathbb{R})`. The algebraic
half, finite index, is {name}`Subgroup.IsFiniteRelIndex.map_commensurator` applied to
{name}`Matrix.ProjectiveSpecialLinearGroup.toPGL_injective`: its hypothesis on the range of
{name (full := Matrix.ProjectiveSpecialLinearGroup.toPGL)}`toPGL` is the instance
{name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet")}`Matrix.ProjectiveSpecialLinearGroup.isFiniteRelIndex_range_toPGL`
from {module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet`.

## References

* S. Katok, _Fuchsian Groups_, University of Chicago Press, 1992, Chapter 1.
* J. Voight, _Quaternion Algebras_, Graduate Texts in Mathematics 288, Springer, 2021, §33.
-/

public section

open Subgroup.Commensurable

namespace Matrix.ProjectiveSpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If the commensurator of a subgroup {lean}`Γ` of $`\operatorname{PSL}(n, \mathbb{R})` is
discrete, then so is the commensurator in $`\operatorname{PGL}(n, \mathbb{R})` of the image of
{lean}`Γ`. -/
theorem discreteTopology_commensurator_map_toPGL {Γ : Subgroup (ProjectiveSpecialLinearGroup n ℝ)}
    [DiscreteTopology (commensurator Γ)] :
    DiscreteTopology (commensurator (Γ.map toPGL)) := by
  have : DiscreteTopology ((commensurator (Γ.map toPGL)).comap toPGL) := by
    rwa [comap_commensurator_map toPGL_injective]
  exact isOpenMap_toPGL.discreteTopology_of_subgroup_comap

end Matrix.ProjectiveSpecialLinearGroup
