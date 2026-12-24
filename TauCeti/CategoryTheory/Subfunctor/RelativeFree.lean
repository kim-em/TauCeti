/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.CategoryTheory.Subfunctor.Image
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subfunctor.Pushout
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative free abelian functors

For a functor $`V : C \to \operatorname{Type} w` and a subfunctor
$`U : \operatorname{Subfunctor}(V)`, the relative free abelian functor
$`\mathbb{Z}[V] / \mathbb{Z}[U]` is the {name}`CategoryTheory.Limits.cokernel` of
{name}`CategoryTheory.Functor.whiskerRight` applied to {name}`CategoryTheory.Subfunctor.ι` of $`U`
and {name}`AddCommGrpCat.free`. A morphism $`u : V' \longrightarrow V` carrying
$`U' : \operatorname{Subfunctor}(V')` into $`U` induces a morphism
$`\operatorname{relativeFreeMap}(U', U, u, h) : \mathbb{Z}[V'] / \mathbb{Z}[U'] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]`,
functorially in maps of pairs.

For instance, for nested subfunctors $`W \le U \le V`, the maps of pairs
$`(U, W) \longrightarrow (V, W) \longrightarrow (V, U)` induce the two arrows
$`\mathbb{Z}[U] / \mathbb{Z}[W] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[W] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]`
of the exact sequence of the triple $`(V, U, W)`: the case $`u = \iota_U` of
{forward}`CategoryTheory.Subfunctor.shortExact_relativeFreeMap`.

## Main results

* {forward}`CategoryTheory.Subfunctor.relativeFreeMap`,
  {forward}`CategoryTheory.Subfunctor.π_comp_relativeFreeMap`: the induced morphism, characterized
  on the cokernel projection.
* {forward}`CategoryTheory.Subfunctor.relativeFreeMap_id`,
  {forward}`CategoryTheory.Subfunctor.relativeFreeMap_comp`: functoriality for maps of pairs
  $`(V', U') \longrightarrow (V, U)`.
* {forward}`CategoryTheory.Subfunctor.shortExact_relativeFreeMap`: for $`u : V' \longrightarrow V`
  injective off $`u^{-1} U` (e.g. a monomorphism), the sequence
  $`0 \longrightarrow \mathbb{Z}[V'] / \mathbb{Z}[u^{-1} U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[\operatorname{range}(u) \sqcup U] \longrightarrow 0`
  is short exact.
* {forward}`CategoryTheory.Subfunctor.isColimitCokernelCoforkHomOfLe`: for $`U' \le A` with the same
  preimage in $`A` as $`U`, $`\mathbb{Z}[A] / \mathbb{Z}[U \cap A]` is the cokernel of
  $`\mathbb{Z}[U'] \longrightarrow \mathbb{Z}[A]`.

## References

The construction follows the source's relative free abelian map, and the short exact sequence
[`New.Variety.relFreeAb.shortExact_triple`][grh-lean-299], in the grh-lean repository
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), and a first Tau Ceti formalization by weiwensangsang
(https://github.com/TauCetiProject/TauCeti/pull/53079), whose proof of short exactness through a
pushout square is followed here.

[grh-lean-299]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/RelativeChains.lean#L299
-/

public section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Subfunctor

/-- For a morphism $`u : V' \longrightarrow V` carrying {lean}`U' : Subfunctor V'` into
{lean}`U : Subfunctor V`, the induced morphism
$`\mathbb{Z}[V'] / \mathbb{Z}[U'] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U]` on relative free
abelian functors. -/
noncomputable def relativeFreeMap {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel (Functor.whiskerRight U'.ι AddCommGrpCat.free) ⟶
      cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  have hsq : (homOfLe h ≫ U.fromPreimage u) ≫ U.ι = U'.ι ≫ u := by simp [fromPreimage_ι]
  cokernel.map _ _ (Functor.whiskerRight (homOfLe h ≫ U.fromPreimage u) AddCommGrpCat.free)
    (Functor.whiskerRight u AddCommGrpCat.free) <| by
      simpa only [Functor.whiskerRight_comp] using
        congrArg (Functor.whiskerRight · AddCommGrpCat.free) hsq

/-- {lean}`U'.relativeFreeMap U u h` is induced by
$`\mathbb{Z}[u] : \mathbb{Z}[V'] \longrightarrow \mathbb{Z}[V]` on cokernels. -/
@[reassoc (attr := simp)]
lemma π_comp_relativeFreeMap {V' V : C ⥤ Type w} (U' : Subfunctor V') (U : Subfunctor V)
    (u : V' ⟶ V) (h : U' ≤ U.preimage u) :
    cokernel.π (Functor.whiskerRight U'.ι AddCommGrpCat.free) ≫ U'.relativeFreeMap U u h =
      Functor.whiskerRight u AddCommGrpCat.free ≫
        cokernel.π (Functor.whiskerRight U.ι AddCommGrpCat.free) :=
  cokernel.π_desc _ _ _

/-- The identity of {lean}`V` induces the identity of $`\mathbb{Z}[V] / \mathbb{Z}[U]`. -/
@[simp]
lemma relativeFreeMap_id {V : C ⥤ Type w} (U : Subfunctor V) :
    U.relativeFreeMap U (𝟙 V) U.preimage_id.ge = 𝟙 _ := by
  simp only [relativeFreeMap, Functor.whiskerRight_id']
  exact cokernel.map_id _ _ _

/-- {name}`Subfunctor.relativeFreeMap` is compatible with composition of maps of pairs. -/
@[reassoc (attr := simp)]
lemma relativeFreeMap_comp {V'' V' V : C ⥤ Type w} (U'' : Subfunctor V'') (U' : Subfunctor V')
    (U : Subfunctor V) (v : V'' ⟶ V') (u : V' ⟶ V) (h₁ : U'' ≤ U'.preimage v)
    (h₂ : U' ≤ U.preimage u) :
    U''.relativeFreeMap U' v h₁ ≫ U'.relativeFreeMap U u h₂ =
      U''.relativeFreeMap U (v ≫ u)
        (by simpa only [preimage_comp] using h₁.trans (U'.preimage_mono h₂ v)) :=
  (cancel_epi (cokernel.π _)).1 (by simp [Functor.whiskerRight_comp])

/-- The composite
$`\mathbb{Z}[V'] / \mathbb{Z}[u^{-1} U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[\operatorname{range}(u) \sqcup U]`
vanishes. -/
@[reassoc (attr := simp high)]
lemma relativeFreeMap_comp_relativeFreeMap_range_sup_eq_zero {V' V : C ⥤ Type w}
    (U : Subfunctor V) (u : V' ⟶ V) :
    (U.preimage u).relativeFreeMap U u le_rfl ≫
      U.relativeFreeMap (range u ⊔ U) (𝟙 V) (le_sup_right.trans (preimage_id _).ge) = 0 := by
  refine (cancel_epi (cokernel.π _)).1 ?_
  simp only [relativeFreeMap_comp, π_comp_relativeFreeMap, Category.comp_id, comp_zero]
  have hu := congrArg (Functor.whiskerRight · AddCommGrpCat.free)
    (lift_ι u (le_sup_left : range u ≤ range u ⊔ U))
  rw [← hu, Functor.whiskerRight_comp, Category.assoc, cokernel.condition, comp_zero]

/-- For {lean}`U : Subfunctor V` and $`u : V' \longrightarrow V` injective off $`u^{-1} U` (e.g. a
monomorphism), the sequence
$`0 \longrightarrow \mathbb{Z}[V'] / \mathbb{Z}[u^{-1} U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[U] \longrightarrow \mathbb{Z}[V] / \mathbb{Z}[\operatorname{range}(u) \sqcup U] \longrightarrow 0`
is short exact. -/
theorem shortExact_relativeFreeMap {V' V : C ⥤ Type w} (U : Subfunctor V) (u : V' ⟶ V)
    (hu : ∀ c, Set.InjOn (u.app c) ((U.preimage u).obj c)ᶜ) :
    (ShortComplex.mk ((U.preimage u).relativeFreeMap U u le_rfl)
      (U.relativeFreeMap (range u ⊔ U) (𝟙 V) (le_sup_right.trans (preimage_id _).ge))
      (relativeFreeMap_comp_relativeFreeMap_range_sup_eq_zero U u)).ShortExact := by
  let a := Functor.whiskerRight (homOfLe (le_sup_right : U ≤ range u ⊔ U)) AddCommGrpCat.free
  let b := Functor.whiskerRight (range u ⊔ U).ι AddCommGrpCat.free
  have hab : a ≫ b = Functor.whiskerRight U.ι AddCommGrpCat.free := by
    rw [← Functor.whiskerRight_comp, homOfLe_ι]
  have sq :=
    (U.isPushout_preimage u hu).map ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free)
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := ShortComplex.mk _ _ (relativeFreeMap_comp_relativeFreeMap_range_sup_eq_zero U u))
    (S₂ := TauCeti.cokernelCompSequence a b)
    (@asIso _ _ _ _ _ (isIso_cokernel_map_of_isPushout sq))
    (cokernelIsoOfEq hab.symm) (Iso.refl _) ?_ ?_).symm
    (TauCeti.cokernelCompSequence_shortExact a b)
  · exact coequalizer.hom_ext (by simp [a, b, ← Functor.whiskerRight_comp_assoc])
  · exact coequalizer.hom_ext (by simp [b])

/-- If $`U' \le A` has the same preimage in {lean}`A` as {lean}`U`, the map
$`\mathbb{Z}[U'] \longrightarrow \mathbb{Z}[A]` dies in $`\mathbb{Z}[A] / \mathbb{Z}[U \cap A]`. -/
@[reassoc]
lemma whiskerRight_homOfLe_comp_cokernel_π_eq_zero {V : C ⥤ Type w} {U A U' : Subfunctor V}
    (h : U' ≤ A) (hU : U'.preimage A.ι = U.preimage A.ι) :
    Functor.whiskerRight (homOfLe h) AddCommGrpCat.free ≫
      cokernel.π (Functor.whiskerRight (U.preimage A.ι).ι AddCommGrpCat.free) = 0 := by
  rw [← lift_ι (homOfLe h) ((range_homOfLe h).trans hU).le, Functor.whiskerRight_comp,
    Category.assoc, cokernel.condition, comp_zero]

/-- If $`U' \le A` has the same preimage in {lean}`A` as {lean}`U`, then
$`\mathbb{Z}[A] / \mathbb{Z}[U \cap A]` is a cokernel of
$`\mathbb{Z}[U'] \longrightarrow \mathbb{Z}[A]`. -/
noncomputable def isColimitCokernelCoforkHomOfLe {V : C ⥤ Type w} {U A U' : Subfunctor V}
    (h : U' ≤ A) (hU : U'.preimage A.ι = U.preimage A.ι) :
    IsColimit (CokernelCofork.ofπ _ (whiskerRight_homOfLe_comp_cokernel_π_eq_zero h hU)) :=
  isCokernelEpiComp (cokernelIsCokernel _)
    (Functor.whiskerRight (isoOfRangeEq (homOfLe h) ((range_homOfLe h).trans hU)).hom
      AddCommGrpCat.free) (by rw [← Functor.whiskerRight_comp, isoOfRangeEq_hom_ι])

end Subfunctor

end CategoryTheory
