/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.CategoryTheory.Category.Cat.Colimit
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.FilteredColimit
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.FilteredColimit
import scripts.DocRoles

set_option doc.verso true

/-!
# Homology of classifying spaces commutes with filtered colimits

Let $`D : J \to \mathbf{Cat}` be a filtered diagram of small categories. The singular homology of
the classifying space of its colimit is the colimit of the singular homology of the classifying
spaces $`B(D(j))`: for every $`n` and every coefficient object $`R` of an abelian category in which
colimits of shape $`J` are exact, such as a module over a ring, the comparison map
$`\operatorname{colim}_j H_n(B(D(j)); R) \to H_n(B(\operatorname{colim} D); R)` is an isomorphism
({forward}`TauCeti.CategoryTheory.classifyingSpace_filteredColimit_homology`). Equivalently, the
functor $`\mathcal{C} \mapsto H_n(B\mathcal{C}; R)` preserves colimits of shape $`J`
({forward}`TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology`),
so the classifying spaces of any colimit cocone over $`D`, not only the chosen colimit, induce a
colimit cocone in homology.

This combines two facts: the nerve commutes with filtered colimits of categories
({name}`CategoryTheory.nerveFunctor.createsColimitsOfShape`), and the singular homology of geometric
realizations commutes with filtered colimits of simplicial sets
({name}`SSet.preservesColimitsOfShape_toTop_comp_singularHomology`), since a singular simplex of the
realization of a filtered colimit lies in the realization of a finite subcomplex, which comes from
the diagram.

The categories have their objects and morphisms in one universe $`u`, the setting in which
{name}`CategoryTheory.Cat` with objects and morphisms in universe $`u` has colimits and the nerve
creates filtered colimits. Their classifying spaces lie in {forward_lean}`TopCat.{u}`, so the
coefficients have coproducts indexed by types in {forward_lean}`Type u`, as singular chains need,
and the diagram is indexed by a category that is small in {forward_lean}`Type u`. For modules this
means the category of $`A`-modules with carriers in {forward_lean}`Type u`,
over a ring $`A` in any universe.

## Main results

* {forward}`TauCeti.CategoryTheory.preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology`:
  $`\mathcal{C} \mapsto H_n(B\mathcal{C}; R)` preserves filtered colimits of shape $`J` when they
  are exact in the coefficients.
* {forward}`TauCeti.CategoryTheory.classifyingSpace_filteredColimit_homology`: the comparison map
  from $`\operatorname{colim}_j H_n(B(D(j)); R)` to $`H_n(B(\operatorname{colim} D); R)` is an
  isomorphism.

## References

* D. Quillen, _Higher algebraic K-theory: I_, in _Algebraic K-theory I_, Lecture Notes in Math.
  341, Springer, 1973, §1, Proposition 3 and its proof, p. 92.
* C. A. Weibel, _The K-book_, Grad. Stud. Math. 145, AMS, 2013, Chapter IV, Exercise 3.5.
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe u

namespace TauCeti.CategoryTheory

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ)
  {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J C]
  [HasExactColimitsOfShape J C]

/-- *Homology of classifying spaces preserves filtered colimits.* For a small filtered category
{lean}`J` whose colimits are exact in an abelian category {lean}`C`, the {lean}`n`-th singular
homology $`H_n(B\mathcal{C}; R)` of the classifying space of a small category $`\mathcal{C}`, with
coefficients in $`R : C`, preserves colimits of shape {lean}`J`. -/
instance preservesColimitsOfShape_classifyingSpaceFunctor_comp_singularHomology :
    PreservesColimitsOfShape J
      (classifyingSpaceFunctor.{u, u} ⋙ (singularHomologyFunctor C n).obj R) :=
  -- `classifyingSpaceFunctor` is the nerve followed by geometric realization.
  inferInstanceAs (PreservesColimitsOfShape J
    (nerveFunctor.{u, u} ⋙ SSet.toTop ⋙ (singularHomologyFunctor C n).obj R))

/-- *Homology of classifying spaces commutes with filtered colimits.* For a filtered diagram
{lean}`D` of small categories, indexed by a small category {lean}`J` whose colimits are exact in an
abelian category {lean}`C`, the comparison map
$`\operatorname{colim}_j H_n(B(D(j)); R) \to H_n(B(\operatorname{colim} D); R)`, induced by the
classifying spaces of the colimit inclusions, is an isomorphism for every coefficient object
$`R : C` and every degree {lean}`n`. -/
theorem classifyingSpace_filteredColimit_homology (D : J ⥤ Cat.{u, u}) :
    IsIso (colimit.post D (classifyingSpaceFunctor ⋙ (singularHomologyFunctor C n).obj R)) :=
  inferInstance

end TauCeti.CategoryTheory
