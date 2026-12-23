/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Cover.Action
public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback.Unit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cover.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms of covers act on étale cohomology

Let $`p : Y \longrightarrow X` and $`p' : Y' \longrightarrow X'` be morphisms of schemes and
$`g : X' \longrightarrow X`, $`h : Y' \longrightarrow Y` morphisms with $`h \gg p = p' \gg g`. For
an abelian sheaf $`F` on the small étale site of $`X`, the square induces a map on étale cohomology

$`h^\sharp`, the additive group homomorphism from $`H^n(Y, p^{-1} F)` to
$`H^n(Y', p'^{-1} g^{-1} F)`,

the cohomology pullback along $`h^{-1}` followed by the coefficient identification
$`e_h : h^{-1} p^{-1} \cong (h \gg p)^{-1} = (p' \gg g)^{-1} \cong p'^{-1} g^{-1}` (de Jong–van der
Put, §3.6). This is {forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap`, the instance on
small étale sites of the general construction {name}`CategoryTheory.Sheaf.H.coverMap`, with $`e_h`
the square comparison {name}`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso` of inverse
images and the constant sheaves identified through
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackConstantSheafIso`. No fibre
product is assumed.

The map is natural in $`F` ({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_naturality`)
and commutes with the connecting homomorphisms of short exact sequences of sheaves on $`X`
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_δ`). The identity square acts by the
identification $`(𝟙 X)^{-1} F \cong F` on coefficients
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_id`), so
$`\operatorname{id}^\sharp = \operatorname{id}` once $`(𝟙 X)^{-1}` is identified with the identity
functor. More generally, over the identity of $`X` the map of an endomorphism
$`a : Y \longrightarrow Y` over $`X`, the square $`a \gg p = p \gg 𝟙 X`, is the action $`a^\natural`
= {name}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverAction` followed by the same identification
({forward}`AlgebraicGeometry.Scheme.Hom.smallEtaleCoverMap_eq_map_smallEtaleCoverAction`): the
coefficient comparison of the square, composed with $`(𝟙 X)^{-1} \cong 𝟭`, is
{forward_lean (ns := AlgebraicGeometry.Scheme.Hom)}`smallEtalePullbackOverIso`
({forward (full := AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId)}`smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId`).

## References

* A. J. de Jong and M. van der Put, _Étale cohomology of rigid analytic spaces_, Documenta Math.
  1 (1996), §3.6.
-/

public section

universe w u

open CategoryTheory Limits Abelian

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y X' Y' : Scheme.{u}} (p : Y ⟶ X) (p' : Y' ⟶ X') (g : X' ⟶ X) (h : Y' ⟶ Y)
  (w : h ≫ p = p' ≫ g)
  [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})]

noncomputable section

omit [HasExt.{w} (Sheaf (smallEtaleTopology Y) AddCommGrpCat.{u})]
  [HasExt.{w} (Sheaf (smallEtaleTopology Y') AddCommGrpCat.{u})] in
/-- Over the identity of {lean}`X`, the coefficient comparison of the square $`a \gg p = p \gg 𝟙 X`,
followed by the identification $`(𝟙 X)^{-1} \cong 𝟭` of {name}`smallEtalePullbackId`, is the
comparison {lean}`smallEtalePullbackOverIso p a ha A` of $`a^\natural`, an isomorphism
$`p^{-1} ⋙ a^{-1} \cong p^{-1}`. -/
theorem smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId (a : Y ⟶ Y)
    (ha : a ≫ p = p) (A : Type*) [Category* A]
    [(p.smallEtalePushforward A).IsRightAdjoint] [(a.smallEtalePushforward A).IsRightAdjoint] :
    smallEtalePullbackSquareIso (𝟙 X) p a p A (ha.trans (Category.comp_id p).symm) ≪≫
        Functor.isoWhiskerRight (smallEtalePullbackId X A) (p.smallEtalePullback A) =
      p.smallEtalePullbackOverIso a ha A ≪≫
        (Functor.leftUnitor (p.smallEtalePullback A)).symm := by
  have := p.isRightAdjoint_smallEtalePushforward_comp (𝟙 X) A
  have := a.isRightAdjoint_smallEtalePushforward_comp p A
  have h₂ := congrArg Iso.symm (smallEtalePullbackComp_id_right A p)
  rw [Iso.symm_symm_eq] at h₂
  rw [smallEtalePullbackSquareIso_def, h₂, smallEtalePullbackOverIso_eq_sheafPullbackComp',
    sheafPullbackComp'_smallEtaleBaseChangeComp]
  refine Iso.ext ?_
  have hc : (smallEtalePullbackCongr (ha.trans (Category.comp_id p).symm) A).hom ≫
      (smallEtalePullbackCongr (Category.comp_id p).symm A).inv =
        (smallEtalePullbackCongr ha A).hom := by
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, reassoc_of% hc]

/-- *Morphisms of covers act on étale cohomology.* For a commutative square $`h \gg p = p' \gg g` of
schemes and an abelian sheaf {lean}`F` on the small étale site of {lean}`X`, the additive map
$`h^\sharp \colon H^n(Y, p^{-1} F) \to H^n(Y', p'^{-1} g^{-1} F)`: the cohomology pullback along
{lean}`h`, followed by the identification
$`h^{-1} p^{-1} F \cong p'^{-1} g^{-1} F` of {name}`smallEtalePullbackSquareIso` (de
Jong–van der Put, §3.6). The constant sheaves $`\mathbb{Z}` are identified through
{name}`smallEtalePullbackConstantSheafIso`. -/
def smallEtaleCoverMap (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n →+
      Sheaf.H ((p'.smallEtalePullback AddCommGrpCat.{u}).obj
        ((g.smallEtalePullback AddCommGrpCat.{u}).obj F)) n :=
  Sheaf.H.coverMap (p.smallEtalePullback AddCommGrpCat.{u})
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (p'.smallEtalePullback AddCommGrpCat.{u})
    (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (g.smallEtalePullback AddCommGrpCat.{u})
    (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
    (h.smallEtalePullback AddCommGrpCat.{u})
    (g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w) F n

/-- $`h^\sharp` is the general map {name}`CategoryTheory.Sheaf.H.coverMap` of the square of inverse
images with comparison {name}`smallEtalePullbackSquareIso`. -/
lemma smallEtaleCoverMap_eq_coverMap (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})
    (n : ℕ) :
    smallEtaleCoverMap p p' g h w F n =
      Sheaf.H.coverMap (p.smallEtalePullback AddCommGrpCat.{u})
        (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
        (p'.smallEtalePullback AddCommGrpCat.{u})
        (p'.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u}
          (AddCommGrpCat.of (ULift ℤ))).symm
        (g.smallEtalePullback AddCommGrpCat.{u})
        (g.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} (AddCommGrpCat.of (ULift ℤ))).symm
        (h.smallEtalePullback AddCommGrpCat.{u})
        (g.smallEtalePullbackSquareIso p h p' AddCommGrpCat.{u} w) F n :=
  (rfl)

/-- $`h^\sharp` is natural in the coefficient sheaf on {lean}`X`. -/
theorem smallEtaleCoverMap_naturality {F₁ F₂ : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}}
    (f : F₁ ⟶ F₂) {n : ℕ} (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F₁) n) :
    smallEtaleCoverMap p p' g h w F₂ n
        (Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map f) n x) =
      Sheaf.H.map ((p'.smallEtalePullback AddCommGrpCat.{u}).map
          ((g.smallEtalePullback AddCommGrpCat.{u}).map f)) n
        (smallEtaleCoverMap p p' g h w F₁ n x) :=
  Sheaf.H.coverMap_naturality _ _ _ _ _ _ _ _ f x

/-- $`h^\sharp` commutes with the connecting homomorphisms of a short exact sequence of abelian
sheaves on {lean}`X`, pulled back to {lean}`Y` and to {lean}`Y'`. -/
theorem smallEtaleCoverMap_δ
    {S : ShortComplex (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})} (hS : S.ShortExact)
    (n₀ n₁ : ℕ) (hn : n₀ + 1 = n₁)
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj S.X₃) n₀) :
    smallEtaleCoverMap p p' g h w S.X₁ n₁
        (Sheaf.H.δ (hS.map_of_exact (p.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ hn x) =
      Sheaf.H.δ (hS.map_of_exact (g.smallEtalePullback AddCommGrpCat.{u} ⋙
          p'.smallEtalePullback AddCommGrpCat.{u})) n₀ n₁ hn
        (smallEtaleCoverMap p p' g h w S.X₃ n₀ x) :=
  Sheaf.H.coverMap_δ _ _ _ _ _ _ _ _ _ _ n₀ n₁ hn x

/-- *For $`g = 𝟙 X`, the map of a cover endomorphism is $`a^\natural`.* For
$`a : Y \longrightarrow Y` over {lean}`X`, the map $`a^\sharp`, the additive group homomorphism from
$`H^n(Y, p^{-1} F)` to $`H^n(Y, p^{-1} (𝟙 X)^{-1} F)`, of the square $`a \gg p = p \gg 𝟙 X` is
$`a^\natural`, the additive group homomorphism from $`H^n(Y, p^{-1} F)` to itself, followed by the
identification $`F \cong (𝟙 X)^{-1} F` of {name}`smallEtalePullbackId` on coefficients. -/
theorem smallEtaleCoverMap_eq_map_smallEtaleCoverAction (a : Y ⟶ Y) (ha : a ≫ p = p)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p (𝟙 X) a (ha.trans (Category.comp_id p).symm) F n x =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).inv.app F)) n
        (p.smallEtaleCoverAction a ha F n x) := by
  let P := p.smallEtalePullback AddCommGrpCat.{u}
  let ψ := smallEtalePullbackId X AddCommGrpCat.{u}
  let M := AddCommGrpCat.of (ULift.{u} ℤ)
  have hεG : (smallEtalePullbackConstantSheafIso (𝟙 X) AddCommGrpCat.{u} M).symm ≪≫
      ψ.app ((constantSheaf (smallEtaleTopology X) AddCommGrpCat.{u}).obj M) = Iso.refl _ := by
    rw [smallEtalePullbackConstantSheafIso_id, Iso.symm_self_id]
  have key := Sheaf.H.coverMap_congr_base P
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm P
    (p.smallEtalePullbackConstantSheafIso AddCommGrpCat.{u} M).symm
    (smallEtalePullback (𝟙 X) AddCommGrpCat.{u})
    (smallEtalePullbackConstantSheafIso (𝟙 X) AddCommGrpCat.{u} M).symm
    (a.smallEtalePullback AddCommGrpCat.{u})
    (smallEtalePullbackSquareIso (𝟙 X) p a p AddCommGrpCat.{u}
      (ha.trans (Category.comp_id p).symm)) ψ F x
  rw [hεG, smallEtalePullbackSquareIso_trans_isoWhiskerRight_smallEtalePullbackId p a ha _,
    ← Sheaf.H.coverAction_eq_coverMap, ← smallEtaleCoverAction_eq_coverAction] at key
  rw [key, smallEtaleCoverMap_eq_coverMap, ← Sheaf.H.map_comp_apply, ← Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Sheaf.H.map_id_apply]

/-- *The identity square acts by the identity*, up to the identification $`(𝟙 X)^{-1} F \cong F` of
{name}`smallEtalePullbackId`: for $`g = 𝟙 X`, $`h = 𝟙 Y` and $`p' = p`, the map of additive groups
from $`H^n(Y, p^{-1} F)` to $`H^n(Y, p^{-1} (𝟙 X)^{-1} F)` is induced by $`F \cong (𝟙 X)^{-1} F` on
coefficients. -/
theorem smallEtaleCoverMap_id (w : 𝟙 Y ≫ p = p ≫ 𝟙 X)
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}) {n : ℕ}
    (x : Sheaf.H ((p.smallEtalePullback AddCommGrpCat.{u}).obj F) n) :
    smallEtaleCoverMap p p (𝟙 X) (𝟙 Y) w F n x =
      Sheaf.H.map ((p.smallEtalePullback AddCommGrpCat.{u}).map
        ((smallEtalePullbackId X AddCommGrpCat.{u}).inv.app F)) n x := by
  rw [smallEtaleCoverMap_eq_map_smallEtaleCoverAction p (𝟙 Y) (Category.id_comp p),
    smallEtaleCoverAction_id, AddMonoidHom.id_apply]

end

end AlgebraicGeometry.Scheme.Hom
