/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal cone of a base change inside the pulled-back normal bundle

Let $`i : X \longrightarrow Y` be a closed regular immersion of codimension $`d`, with conormal
sheaf $`I/I^2`, let $`f : Y' \longrightarrow Y` be any morphism, and let
$`i' : X' \longrightarrow Y'` be the base change of $`i` along $`f`, with projection
$`g : X' \longrightarrow X`. The normal cone of $`i` is the normal bundle
$`N = \mathbb{V}((I/I^2)^\vee)`
({name (full := AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.normalConeOverIsoTotalSpaceScheme)}`IsRegularImmersion.normalConeOverIsoTotalSpaceScheme`),
and the normal cone of $`i'` embeds in the base change of the normal cone of $`i`
({name (full := AlgebraicGeometry.Scheme.Hom.normalConeToPullback)}`Scheme.Hom.normalConeToPullback`).
Since the total space of a vector bundle commutes with base change
({name (full := TauCeti.AlgebraicGeometry.totalSpaceSchemeBaseChangeIso)}`totalSpaceSchemeBaseChangeIso`),
this gives the closed immersion

$`C_{X'} Y' \longrightarrow \mathbb{V}(g^* (I/I^2)^\vee) = g^* N`

over $`X'`: the normal cone of the base change is a closed cone in the pulled-back normal bundle
(Fulton, _Intersection Theory_, §6.1). This is the embedding along which the refined Gysin map
of $`i` specialises a class on $`Y'`; no hypothesis on $`f` is needed.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.normalConeToPullbackNormalBundle` $`hi`
  $`h`: for a closed regular immersion $`i` and a pullback square $`h`, the morphism
  $`C_{X'} Y' \longrightarrow \mathbb{V}(g^* (I/I^2)^\vee)`, a closed immersion
  ({forward (full := AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.isClosedImmersion_normalConeToPullbackNormalBundle)}`isClosedImmersion_normalConeToPullbackNormalBundle`)
  over $`X'`
  ({forward (full := AlgebraicGeometry.Scheme.Hom.IsRegularImmersion.normalConeToPullbackNormalBundle_hom)}`normalConeToPullbackNormalBundle_hom`).

## References

* W. Fulton, _Intersection Theory_, 2nd ed., §6.1.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom.IsRegularImmersion

open TauCeti.AlgebraicGeometry

noncomputable section

variable {X Y X' Y' : Scheme.{u}} {i : X ⟶ Y} {i' : X' ⟶ Y'} {g : X' ⟶ X} {f : Y' ⟶ Y}
  [IsClosedImmersion i] [IsClosedImmersion i'] {d : ℕ}

/-- For a closed regular immersion {lean}`i`, the base change $`X' \times_X C_X Y` of its normal
cone along $`g : X' \longrightarrow X` is the total space of the pulled-back dual conormal sheaf
$`g^* (I/I^2)^\vee`, as affine schemes over {lean}`X'`: the base change of
{name}`normalConeOverIsoTotalSpaceScheme`, followed by the compatibility of total spaces with base
change. -/
def pullbackNormalConeOverIsoTotalSpaceScheme (hi : i.IsRegularImmersion d) (g : X' ⟶ X) :
    (baseChangeAffineSchemeOver g).obj i.normalConeOver ≅
      (totalSpaceScheme X').obj ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj) :=
  (baseChangeAffineSchemeOver g).mapIso hi.normalConeOverIsoTotalSpaceScheme ≪≫
    ((totalSpaceSchemeBaseChangeIso g).app hi.normalBundle.obj).symm

/-- The identification of the base-changed normal cone with the pulled-back normal bundle is the
base change of {name}`normalConeOverIsoTotalSpaceScheme`, followed by the inverse of
{name}`totalSpaceSchemeBaseChangeIso`. -/
theorem pullbackNormalConeOverIsoTotalSpaceScheme_def (hi : i.IsRegularImmersion d)
    (g : X' ⟶ X) :
    hi.pullbackNormalConeOverIsoTotalSpaceScheme g =
      (baseChangeAffineSchemeOver g).mapIso hi.normalConeOverIsoTotalSpaceScheme ≪≫
        ((totalSpaceSchemeBaseChangeIso g).app hi.normalBundle.obj).symm :=
  (rfl)

/-- The identification of the base-changed normal cone with the pulled-back normal bundle is
compatible with the projections to $`C_X Y` and to $`\mathbb{V}((I/I^2)^\vee)`: followed by the
projection {name}`totalSpacePullbackFst`, it is the first projection of $`X' \times_X C_X Y`
followed by {name}`normalConeOverIsoTotalSpaceScheme`. -/
@[reassoc]
theorem pullbackNormalConeOverIsoTotalSpaceScheme_hom_left_totalSpacePullbackFst
    (hi : i.IsRegularImmersion d) (g : X' ⟶ X) :
    (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left ≫
        (totalSpacePullbackFst g hi.normalBundle.obj).left =
      pullback.fst i.normalConeOver.hom g ≫ hi.normalConeOverIsoTotalSpaceScheme.hom.left := by
  rw [pullbackNormalConeOverIsoTotalSpaceScheme_def, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom]
  -- `rw [Category.assoc]` fails here: `@IsAffineHom` only has type `MorphismProperty Scheme`
  -- after unfolding, so the goal is not type-correct at implicit transparency.
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (totalSpaceSchemeBaseChangeIso_inv_app_left_totalSpacePullbackFst g _)).trans
      (baseChangeAffineSchemeOver_map_left_fst g _))

/-- *The normal cone of a base change lies in the pulled-back normal bundle.* For a closed regular
immersion $`i : X \longrightarrow Y` and a pullback square {lean}`h` exhibiting the closed immersion
$`i' : X' \longrightarrow Y'` as the base change of {lean}`i` along $`f : Y' \longrightarrow Y`,
with projection $`g : X' \longrightarrow X`, the morphism
$`C_{X'} Y' \longrightarrow \mathbb{V}(g^* (I/I^2)^\vee)` from the normal cone of {lean}`i'` to the
pullback of the normal bundle of {lean}`i`: the closed immersion
$`C_{X'} Y' \longrightarrow X' \times_X C_X Y` ({name}`normalConeToPullback`) followed by
{name}`pullbackNormalConeOverIsoTotalSpaceScheme`. It is a closed immersion
({forward}`isClosedImmersion_normalConeToPullbackNormalBundle`) over {lean}`X'`
({forward}`normalConeToPullbackNormalBundle_hom`). -/
def normalConeToPullbackNormalBundle (hi : i.IsRegularImmersion d) (h : IsPullback i' g f i) :
    i'.normalCone ⟶ ((totalSpaceScheme X').obj
      ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj)).left :=
  normalConeToPullback h ≫ (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left

/-- The morphism from the normal cone of the base change to the pulled-back normal bundle is
{name}`normalConeToPullback` followed by {name}`pullbackNormalConeOverIsoTotalSpaceScheme`. -/
theorem normalConeToPullbackNormalBundle_def (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    hi.normalConeToPullbackNormalBundle h =
      normalConeToPullback h ≫ (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left :=
  (rfl)

/-- The morphism from the normal cone of the base change to the pulled-back normal bundle lies
over {lean}`X'`. -/
@[reassoc (attr := simp)]
theorem normalConeToPullbackNormalBundle_hom (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    hi.normalConeToPullbackNormalBundle h ≫ ((totalSpaceScheme X').obj
        ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj)).hom =
      i'.normalConeToBase := by
  have hw : (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left ≫ ((totalSpaceScheme X').obj
      ((FiniteLocallyFreeSheaf.pullback g).obj hi.normalBundle.obj)).hom = pullback.snd _ _ :=
    MorphismProperty.Over.w _
  rw [normalConeToPullbackNormalBundle_def]
  -- `rw [Category.assoc]` fails here: `@IsAffineHom` only has type `MorphismProperty Scheme`
  -- after unfolding, so the goal is not type-correct at implicit transparency.
  exact (Category.assoc _ _ _).trans ((congrArg _ hw).trans (normalConeToPullback_snd h))

/-- The morphism from the normal cone of the base change to the pulled-back normal bundle, followed
by the projection {name}`totalSpacePullbackFst` to $`\mathbb{V}((I/I^2)^\vee)`, is
{name}`normalConeToPullback` followed by the projection to $`C_X Y` and by
{name}`normalConeOverIsoTotalSpaceScheme`. -/
@[reassoc]
theorem normalConeToPullbackNormalBundle_totalSpacePullbackFst (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    hi.normalConeToPullbackNormalBundle h ≫
        (totalSpacePullbackFst g hi.normalBundle.obj).left =
      normalConeToPullback h ≫ pullback.fst i.normalConeOver.hom g ≫
        hi.normalConeOverIsoTotalSpaceScheme.hom.left := by
  rw [normalConeToPullbackNormalBundle_def]
  -- Associativity as a term, as in `normalConeToPullbackNormalBundle_hom`.
  exact (Category.assoc _ _ _).trans
    (congrArg _ (hi.pullbackNormalConeOverIsoTotalSpaceScheme_hom_left_totalSpacePullbackFst g))

/-- *The normal cone of a base change is a closed cone in the pulled-back normal bundle* (Fulton,
_Intersection Theory_, §6.1): for a closed regular immersion {lean}`i` and a pullback square of
closed immersions, $`C_{X'} Y' \longrightarrow \mathbb{V}(g^* (I/I^2)^\vee)` is a closed immersion.
-/
instance isClosedImmersion_normalConeToPullbackNormalBundle (hi : i.IsRegularImmersion d)
    (h : IsPullback i' g f i) :
    IsClosedImmersion (hi.normalConeToPullbackNormalBundle h) := by
  rw [normalConeToPullbackNormalBundle_def]
  -- Instance search fails on the unfolded composite, so both factors are named.
  have hI : IsClosedImmersion (hi.pullbackNormalConeOverIsoTotalSpaceScheme g).hom.left :=
    inferInstance
  exact @IsClosedImmersion.comp _ _ _ _ _ inferInstance hI

end

end AlgebraicGeometry.Scheme.Hom.IsRegularImmersion
