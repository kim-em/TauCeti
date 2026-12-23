/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit laws for inverse image on the small étale site

The inverse-image functors $`f^*` (with values in $`A`) of small étale sheaves come with the
comparisons {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackId`,
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackComp` and
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackCongr`. This file proves the
unit laws relating them: along $`𝟙 Y \gg p = p` and $`p \gg 𝟙 X = p`, the composition comparison is
the unitor whiskered by {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackId`,
as for a pseudofunctor. They follow from the unit laws
{name (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp_id_comp)}`smallEtaleBaseChangeComp_id_comp`
and
{name (full := AlgebraicGeometry.Scheme.Hom.smallEtaleBaseChangeComp_comp_id)}`smallEtaleBaseChangeComp_comp_id`
of small étale base change through
{name (full := CategoryTheory.Functor.sheafPullbackComp')}`Functor.sheafPullbackComp'`.

As a consequence, the comparison
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackSquareIso` of the identity
square $`𝟙 Y \gg p = p \gg 𝟙 X` is the composite of the two unit isomorphisms
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_id`).

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.sheafPullbackComp'_smallEtaleBaseChangeComp`: along an
  arbitrary factorization $`fg = f \gg g`, the sheaf pullback comparison of
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtaleBaseChangeComp` is
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackComp` followed by
  {forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackCongr`.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_id_left`,
  {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_id_right`: the unit laws.
* {forward}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_id`: the square comparison of
  the identity square.
-/

public section

universe u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (A : Type*) [Category* A]

/-- Along an arbitrary factorization $`fg = f \gg g`, the sheaf pullback comparison induced by
{lean}`smallEtaleBaseChangeComp f g fg hfg` is {lean}`smallEtalePullbackComp f g` followed by
{name}`smallEtalePullbackCongr`. -/
theorem sheafPullbackComp'_smallEtaleBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) [(f.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(fg.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] :
    sheafPullbackComp' (f.smallEtaleBaseChangeComp g fg hfg).symm A
        (smallEtaleTopology Z) (smallEtaleTopology Y) (smallEtaleTopology X) =
      (f.smallEtalePullbackComp g A).symm ≪≫ smallEtalePullbackCongr hfg.symm A := by
  subst hfg
  simp

/-- *Left unit law* for inverse image along $`𝟙 Y \gg p = p`: the composite of $`p^*` and
$`(\mathbb{1}_Y)^*` is identified with $`p^*` through {lean}`smallEtalePullbackId Y`. -/
theorem smallEtalePullbackComp_id_left (p : Y ⟶ X) [(p.smallEtalePushforward A).IsRightAdjoint]
    [((𝟙 Y ≫ p).smallEtalePushforward A).IsRightAdjoint] :
    (smallEtalePullbackComp (𝟙 Y) p A).symm =
      isoWhiskerLeft (p.smallEtalePullback A) (smallEtalePullbackId Y A) ≪≫ rightUnitor _ ≪≫
        smallEtalePullbackCongr (Category.id_comp p).symm A := by
  have h := sheafPullbackComp'_smallEtaleBaseChangeComp A (𝟙 Y) p p (Category.id_comp p).symm
  have hV (V : X.Etale) :
      (smallEtaleBaseChangeComp (𝟙 Y) p p (Category.id_comp p).symm).symm.inv.app V ≫
        (smallEtaleBaseChangeId Y).hom.app (p.smallEtaleBaseChange.obj V) = 𝟙 _ :=
    smallEtaleBaseChangeComp_id_comp p (Category.id_comp p).symm V
  rw [sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId' _ (smallEtaleBaseChangeId Y) A _ _
    hV] at h
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, smallEtalePullbackCongr_trans]
  simp

/-- *Right unit law* for inverse image along $`p \gg 𝟙 X = p`: the composite of $`(\mathbb{1}_X)^*`
and $`p^*` is identified with $`p^*` through {lean}`smallEtalePullbackId X`. -/
theorem smallEtalePullbackComp_id_right (p : Y ⟶ X) [(p.smallEtalePushforward A).IsRightAdjoint]
    [((p ≫ 𝟙 X).smallEtalePushforward A).IsRightAdjoint] :
    (p.smallEtalePullbackComp (𝟙 X) A).symm =
      isoWhiskerRight (smallEtalePullbackId X A) (p.smallEtalePullback A) ≪≫ leftUnitor _ ≪≫
        smallEtalePullbackCongr (Category.comp_id p).symm A := by
  have h := sheafPullbackComp'_smallEtaleBaseChangeComp A p (𝟙 X) p (Category.comp_id p).symm
  rw [sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId' _ (smallEtaleBaseChangeId X) A _ _
    (fun V ↦ smallEtaleBaseChangeComp_comp_id p (Category.comp_id p).symm V)] at h
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, smallEtalePullbackCongr_trans]
  simp

/-- *The identity square.* For the square $`𝟙 Y \gg p = p \gg 𝟙 X`, the comparison
$`p^* \ggg (\mathbb{1}_Y)^* \cong (\mathbb{1}_X)^* \ggg p^*` is the composite of the unit
isomorphisms {lean}`smallEtalePullbackId Y` and {lean}`smallEtalePullbackId X` with the unitors. -/
theorem smallEtalePullbackSquareIso_id (p : Y ⟶ X) [(p.smallEtalePushforward A).IsRightAdjoint]
    (w : 𝟙 Y ≫ p = p ≫ 𝟙 X) :
    smallEtalePullbackSquareIso (𝟙 X) p (𝟙 Y) p A w =
      isoWhiskerLeft (p.smallEtalePullback A) (smallEtalePullbackId Y A) ≪≫ rightUnitor _ ≪≫
        (leftUnitor _).symm ≪≫
          isoWhiskerRight (smallEtalePullbackId X A).symm (p.smallEtalePullback A) := by
  have := isRightAdjoint_smallEtalePushforward_comp (𝟙 Y) p A
  have := p.isRightAdjoint_smallEtalePushforward_comp (𝟙 X) A
  have h₂ := congrArg Iso.symm (smallEtalePullbackComp_id_right A p)
  rw [Iso.symm_symm_eq] at h₂
  have hc : (smallEtalePullbackCongr (Category.id_comp p).symm A).hom ≫
      (smallEtalePullbackCongr w A).hom ≫
        (smallEtalePullbackCongr (Category.comp_id p).symm A).inv = 𝟙 _ := by simp
  rw [smallEtalePullbackSquareIso_def, smallEtalePullbackComp_id_left, h₂]
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, reassoc_of% hc,
    ← isoWhiskerRight_symm]

end AlgebraicGeometry.Scheme.Hom
