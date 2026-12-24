/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Zariski.Descent

set_option doc.verso true

/-!
# Coefficient maps supported on the points of a functor

Let $`X : C \to \mathrm{Type}_w` be a functor and $`\beta : F \longrightarrow G` a morphism of
coefficient functors $`F, G : C \to \mathrm{AddCommGrp}_w`. If $`\beta_c` is bijective at every
object $`c` of $`C` where $`X(c)` is nonempty, then the whiskering $`\beta \pi` of $`\beta` along
{name}`CategoryTheory.Functor.Elements.π` is an isomorphism on the category of elements
{name}`CategoryTheory.Functor.Elements` of $`X`. Passing through the slice cohomology bijections of
{module}`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Elements` gives bijectivity of
pushforward along $`\beta` on $`\operatorname{Ext}^n(\mathbb{Z}[X], -)`, on relative cohomology
$`\operatorname{Ext}^n(\mathbb{Z}[X] / \mathbb{Z}[U], -)`, and on
$`\operatorname{Ext}^n(N \otimes \mathbb{Z}[X], -)`. Applying this to $`0 : F \longrightarrow F`
shows that cohomology vanishes whenever $`F` vanishes at all objects where $`X` has a point (in
particular, when $`F` has partitions and $`\iota` produces the zero ring wherever $`X` has a
point).

## Main results

* {forward}`CategoryTheory.Functor.isIso_whiskerLeft_elementsπ_of_points`: if $`\beta_c` is
  bijective whenever $`X(c)` is nonempty, then the whiskering $`\beta \pi` is an isomorphism.
* {forward}`CategoryTheory.Functor.bijective_postcomp_free_of_points`: $`\beta` induces bijections
  $`\operatorname{Ext}^n(\mathbb{Z}[X], F) \to \operatorname{Ext}^n(\mathbb{Z}[X], G)` in every
  degree $`n`.
* {forward}`CategoryTheory.Functor.bijective_postcomp_relFree_of_points` and
  {forward}`CategoryTheory.Functor.bijective_postcomp_tensor_free_of_points`: the relative and
  tensor variants.
* {forward}`CategoryTheory.Functor.subsingleton_ext_free_of_subsingleton_points` and
  {forward}`CategoryTheory.HasPartitions.subsingleton_ext_free_of_subsingleton_ring`: vanishing of
  $`\operatorname{Ext}^n(\mathbb{Z}[X], F)` when $`F` (or the ring $`\iota`) is subsingleton at all
  objects with a point of $`X`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], file
  [src/Lib/Cohomology/Etale/DenseSubfunctors.lean][DenseSubfunctors]
  ([New.Variety.H.push\_bijective\_of\_points][DenseSubfunctors-298],
  [New.Variety.HasPartitions.eq\_zero\_of\_zero\_ring][DenseSubfunctors-358]);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Proved here via the category of elements rather than
  universal points.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[DenseSubfunctors]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean
[DenseSubfunctors-298]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean#L298
[DenseSubfunctors-358]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean#L358
-/

public section

open CategoryTheory Abelian Limits

universe t t' w w' v u v' u'

namespace CategoryTheory.Functor

section Points

variable {C : Type u} [Category.{v} C] (X : C ⥤ Type w)

/-- If $`\beta : F \longrightarrow G` is bijective at every object $`c` where $`X(c)` is nonempty,
then {lean}`(Elements.π X).whiskerLeft β` is an isomorphism. -/
theorem isIso_whiskerLeft_elementsπ_of_points {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G)
    (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) :
    IsIso ((Elements.π X).whiskerLeft β) := by
  have : ∀ p : X.Elements, IsIso (((Elements.π X).whiskerLeft β).app p) :=
    fun p ↦ (ConcreteCategory.isIso_iff_bijective _).mpr (hβ p.obj p.val)
  exact NatIso.isIso_of_isIso_app _

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]

/-- *Pushforward bijectivity from points.* If $`\beta : F \longrightarrow G` is bijective at every
object $`c` at which {lean}`X` has a point, then {lean}`β` induces bijections
$`\operatorname{Ext}^n(\mathbb{Z}[X], F) \to \operatorname{Ext}^n(\mathbb{Z}[X], G)` for all
{lean}`n`. -/
theorem bijective_postcomp_free_of_points {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G)
    (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) (n : ℕ) :
    Function.Bijective ((Ext.mk₀ β).postcomp (X ⋙ AddCommGrpCat.free) (add_zero n)) := by
  have := isIso_whiskerLeft_elementsπ_of_points X β hβ
  exact bijective_postcomp_of_extComparison_bijective (Elements.π X) _ β n
    (bijective_extComparison_tautologicalSection X F n)
    (bijective_extComparison_tautologicalSection X G n)

/-- Relative version of {name}`bijective_postcomp_free_of_points` for
$`\mathbb{Z}[X] / \mathbb{Z}[U]`. -/
theorem bijective_postcomp_relFree_of_points (U : Subfunctor X) {F G : C ⥤ AddCommGrpCat.{w}}
    (β : F ⟶ G) (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) (n : ℕ) :
    Function.Bijective
      ((Ext.mk₀ β).postcomp (cokernel (whiskerRight U.ι AddCommGrpCat.free)) (add_zero n)) := by
  have := isIso_whiskerLeft_elementsπ_of_points X β hβ
  exact bijective_postcomp_of_extComparison_bijective (Elements.π X) _ β n
    (bijective_extComparison_relTautologicalSection X U F n)
    (bijective_extComparison_relTautologicalSection X U G n)

/-- Tensor version of {name}`bijective_postcomp_free_of_points` for $`N \otimes \mathbb{Z}[X]`. -/
theorem bijective_postcomp_tensor_free_of_points (N : C ⥤ AddCommGrpCat.{w})
    {F G : C ⥤ AddCommGrpCat.{w}} (β : F ⟶ G)
    (hβ : ∀ c : C, X.obj c → Function.Bijective (β.app c)) (n : ℕ) :
    Function.Bijective
      ((Ext.mk₀ β).postcomp (((objectwiseTensor C).obj N).obj (X ⋙ AddCommGrpCat.free))
        (add_zero n)) := by
  have := isIso_whiskerLeft_elementsπ_of_points X β hβ
  exact bijective_postcomp_of_extComparison_bijective (Elements.π X) _ β n
    (bijective_extComparison_tensorTautologicalSection X N F n)
    (bijective_extComparison_tensorTautologicalSection X N G n)

/-- If $`F(c)` is subsingleton at every object $`c` where {lean}`X` has a point, then
$`\operatorname{Ext}^n(\mathbb{Z}[X], F)` is subsingleton for every {lean}`n`. -/
theorem subsingleton_ext_free_of_subsingleton_points {F : C ⥤ AddCommGrpCat.{w}}
    (hF : ∀ c : C, X.obj c → Subsingleton (F.obj c)) (n : ℕ) :
    Subsingleton (Ext.{t} (X ⋙ AddCommGrpCat.free) F n) := by
  have hbij := bijective_postcomp_free_of_points X (0 : F ⟶ F)
    (fun c hc ↦ have := hF c hc; Function.bijective_of_subsingleton _) n
  refine subsingleton_of_forall_eq 0 fun x ↦ hbij.injective ?_
  simp [Ext.postcomp, Ext.mk₀_zero]

end Points

end CategoryTheory.Functor

namespace CategoryTheory.HasPartitions

variable {C : Type u} [Category.{v} C] {ι : C ⥤ CommRingCat.{w'}} {F : C ⥤ AddCommGrpCat.{w}}

/-- If {lean}`F` has partitions for {lean}`ι` and $`\iota(c)` is the zero ring whenever $`X(c)` is
nonempty, then $`\operatorname{Ext}^n(\mathbb{Z}[X], F)` vanishes for every {lean}`n`. -/
theorem subsingleton_ext_free_of_subsingleton_ring (hF : HasPartitions ι F) (X : C ⥤ Type w)
    [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [HasExt.{t'} (X.Elements ⥤ AddCommGrpCat.{w})]
    (hzero : ∀ c : C, X.obj c → Subsingleton (ι.obj c)) (n : ℕ) :
    Subsingleton (Ext.{t} (X ⋙ AddCommGrpCat.free) F n) :=
  Functor.subsingleton_ext_free_of_subsingleton_points X
    (fun c hc ↦ have := hzero c hc; hF.subsingleton) n

end CategoryTheory.HasPartitions
