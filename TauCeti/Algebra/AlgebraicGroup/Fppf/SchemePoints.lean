/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.Algebra.Category.CommAlgCat.Fppf
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine-group points and fppf sheaves of points of relative schemes

For a commutative ring $`R` and a commutative $`R`-Hopf algebra $`H`,
{name}`TauCeti.CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf` identifies the
convolution-points presheaf
{name (full := TauCeti.HopfAlgebra.pointsPresheaf)}`HopfAlgebra.pointsPresheaf` $`H` with
relative-spectrum morphisms into $`\operatorname{Spec} H` via
{name}`AlgebraicGeometry.Spec.mapMulEquiv`. Together with full faithfulness of the fppf
sheaf-of-points functor
({name}`TauCeti.CommAlgCat.fullyFaithfulPointsSheafFunctor`), this identifies $`R`-scheme morphisms
$`\operatorname{Spec} H \longrightarrow Y` for an arbitrary $`Y` in
{name (full := CategoryTheory.Over)}`Over` $`(\operatorname{Spec} R)` with natural transformations
from universe-lifted convolution points of $`H` to the presheaf underlying
{name (full := TauCeti.CommAlgCat.pointsSheaf)}`CommAlgCat.pointsSheaf` $`Y`.

## Main declarations

* {forward}`CommHopfAlgCat.pointsPresheafUliftIsoPointsSheaf`: natural isomorphism between
  universe-lifted convolution points of $`H` and the fppf sheaf of points of
  $`\operatorname{Spec} H` over $`\operatorname{Spec} R`.
* {forward}`CommHopfAlgCat.specPointsHomEquiv`: equivalence between $`R`-scheme morphisms
  $`\operatorname{Spec} H \longrightarrow Y` and natural transformations
  from {name (full := TauCeti.HopfAlgebra.pointsPresheaf)}`HopfAlgebra.pointsPresheaf` $`H`
  composed with {name (full := CategoryTheory.uliftFunctor)}`uliftFunctor` to the presheaf
  underlying
  {name (full := TauCeti.CommAlgCat.pointsSheaf)}`pointsSheaf` $`Y`.
* {forward}`CommHopfAlgCat.over_hom_ext_of_mapMulEquiv`: extensionality for $`R`-scheme morphisms
  $`\operatorname{Spec} H \longrightarrow Y` along
  {name (full := AlgebraicGeometry.Spec.mapMulEquiv)}`Spec.mapMulEquiv` on convolution points.
* {forward}`CommHopfAlgCat.tensor_hom_ext_of_mapMulEquiv`: the same for $`R`-scheme morphisms out of
  $`\operatorname{Spec} H \otimes W`.

## References

* J. S. Milne, _Algebraic Groups_ (2017), §§2, 5.
* W. C. Waterhouse, _Introduction to Affine Group Schemes_, §§1, 14.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] (H : _root_.CommHopfAlgCat.{u} R)

/-- Universe-lifted convolution points of {lean}`H` are naturally isomorphic to the underlying
presheaf of the fppf sheaf of points of $`\operatorname{Spec} H` over $`\operatorname{Spec} R`. -/
def pointsPresheafUliftIsoPointsSheaf :
    HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ≅
      (CommAlgCat.pointsSheaf ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)))).obj :=
  Functor.isoWhiskerRight
    (TauCeti.CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf H) uliftFunctor.{u + 1, u}

/-- Forward evaluation of {name}`pointsPresheafUliftIsoPointsSheaf` applies {name}`Spec.mapMulEquiv`
inside {name}`ULift`. -/
@[simp] theorem pointsPresheafUliftIsoPointsSheaf_hom_app_apply
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (pointsPresheafUliftIsoPointsSheaf H).hom.app A (ULift.up g) =
      ULift.up (Spec.mapMulEquiv g) :=
  congrArg ULift.up
    (TauCeti.CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf_hom_app_apply H A g)

/-- Inverse evaluation of {name}`pointsPresheafUliftIsoPointsSheaf` applies the inverse of
{name}`Spec.mapMulEquiv` inside {name}`ULift`. -/
@[simp] theorem pointsPresheafUliftIsoPointsSheaf_inv_app_apply (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (p : (algSpec (CommRingCat.of R)).obj A.unop ⟶
      (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R))) :
    dsimp% (pointsPresheafUliftIsoPointsSheaf H).inv.app A (ULift.up p) =
      ULift.up (Spec.mapMulEquiv.symm p) :=
  congrArg ULift.up
    (TauCeti.CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf_inv_app_apply H A p)

/-- Natural maps from $`A`-valued convolution points of {lean}`H` to $`A`-valued points of an
{lean}`R`-scheme {lean}`Y` correspond to {lean}`R`-scheme morphisms
$`\operatorname{Spec} H \longrightarrow Y`. -/
def specPointsHomEquiv (Y : Over (Spec (CommRingCat.of R))) :
    ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶ Y) ≃
      (HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ (CommAlgCat.pointsSheaf Y).obj) :=
  (CommAlgCat.fullyFaithfulPointsSheafFunctor R).homEquiv.trans <|
    (fullyFaithfulSheafToPresheaf (CommAlgCat.fppfTopology R) (Type (u + 1))).homEquiv.trans
      (Iso.homFromEquiv (pointsPresheafUliftIsoPointsSheaf H)).symm

/-- {name}`specPointsHomEquiv` sends $`q : \operatorname{Spec} H \longrightarrow Y` to
{lean}`(pointsPresheafUliftIsoPointsSheaf H).hom` followed by
{lean}`((CommAlgCat.pointsSheafFunctor R).map q).hom`. -/
theorem specPointsHomEquiv_eq_comp {Y : Over (Spec (CommRingCat.of R))}
    (q : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶ Y) :
    specPointsHomEquiv H Y q =
      (pointsPresheafUliftIsoPointsSheaf H).hom ≫
        ((CommAlgCat.pointsSheafFunctor R).map q).hom := by
  unfold specPointsHomEquiv
  simp only [Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply, ObjectProperty.ι_map,
    Iso.homFromEquiv_symm_apply]

/-- Forward evaluation of {name}`specPointsHomEquiv` sends an {lean}`A`-point {lean}`g` of {lean}`H`
to {lean}`Spec.mapMulEquiv g ≫ q`. -/
@[simp] theorem specPointsHomEquiv_apply_app_apply {Y : Over (Spec (CommRingCat.of R))}
    (q : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶ Y)
    (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ) (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (specPointsHomEquiv H Y q).app A (ULift.up g) = ULift.up (Spec.mapMulEquiv g ≫ q) := by
  rw [specPointsHomEquiv_eq_comp]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    pointsPresheafUliftIsoPointsSheaf_hom_app_apply]
  exact CommAlgCat.pointsSheafFunctor_map_hom_app q A (Spec.mapMulEquiv g)

/-- Precomposing {lean}`(specPointsHomEquiv H Y).symm f` with {lean}`Spec.mapMulEquiv g` evaluates
{lean}`f`. -/
@[reassoc (attr := simp)] theorem comp_specPointsHomEquiv_symm {Y : Over (Spec (CommRingCat.of R))}
    (f : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ (CommAlgCat.pointsSheaf Y).obj)
    {A : CommAlgCat.{u} R} (g : HopfAlgebra.points (R := R) (H := H) A) :
    Spec.mapMulEquiv g ≫ (specPointsHomEquiv H Y).symm f =
      (f.app (op (op A)) (ULift.up g)).down := by
  have h := congrArg (fun α ↦ (α.app (op (op A)) (ULift.up g)).down)
    ((specPointsHomEquiv H Y).apply_symm_apply f)
  rwa [specPointsHomEquiv_apply_app_apply] at h

/-- {name}`specPointsHomEquiv` is natural with respect to postcomposition by {lean}`R`-scheme
morphisms. -/
@[simp] theorem specPointsHomEquiv_comp {Y Z : Over (Spec (CommRingCat.of R))}
    (q : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶ Y) (f : Y ⟶ Z) :
    specPointsHomEquiv H Z (q ≫ f) =
      specPointsHomEquiv H Y q ≫ ((CommAlgCat.pointsSheafFunctor R).map f).hom := by
  rw [specPointsHomEquiv_eq_comp, specPointsHomEquiv_eq_comp,
    Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]

/-- Inverse {name}`specPointsHomEquiv` is natural with respect to postcomposition by
{lean}`R`-scheme morphisms. -/
@[simp] theorem specPointsHomEquiv_symm_comp {Y Z : Over (Spec (CommRingCat.of R))}
    (α : HopfAlgebra.pointsPresheaf H ⋙ uliftFunctor.{u + 1, u} ⟶ (CommAlgCat.pointsSheaf Y).obj)
    (f : Y ⟶ Z) :
    (specPointsHomEquiv H Z).symm (α ≫ ((CommAlgCat.pointsSheafFunctor R).map f).hom) =
      (specPointsHomEquiv H Y).symm α ≫ f :=
  (specPointsHomEquiv H Z).injective <| by simp

omit H in
/-- Two {lean}`R`-scheme morphisms $`\operatorname{Spec} H \longrightarrow Y` are equal when they
agree after precomposition with {name}`Spec.mapMulEquiv` $`g` for every $`A`-valued convolution
point $`g` of {lean}`H`. -/
theorem over_hom_ext_of_mapMulEquiv {H : _root_.CommHopfAlgCat.{u} R}
    {Y : Over (Spec (CommRingCat.of R))}
    {q₁ q₂ : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} R) (g : HopfAlgebra.points (R := R) (H := H) A),
      Spec.mapMulEquiv g ≫ q₁ = Spec.mapMulEquiv g ≫ q₂) : q₁ = q₂ := by
  apply (specPointsHomEquiv H Y).injective; ext A ⟨g⟩
  exact (specPointsHomEquiv_apply_app_apply H q₁ A g).trans <|
    congrArg ULift.up (h A.unop.unop g) |>.trans (specPointsHomEquiv_apply_app_apply H q₂ A g).symm

omit H in
open MonoidalCategory CartesianMonoidalCategory in
/-- Two {lean}`R`-scheme morphisms $`\operatorname{Spec} H \otimes W \longrightarrow Z` are equal
when they agree on the affine points
{name (full := CategoryTheory.CartesianMonoidalCategory.lift)}`lift` of {name}`Spec.mapMulEquiv`
$`x` and $`z`, since every affine point of $`\operatorname{Spec} H` is {name}`Spec.mapMulEquiv` $`x`
for a convolution point $`x` of {lean}`H`. -/
theorem tensor_hom_ext_of_mapMulEquiv {H : _root_.CommHopfAlgCat.{u} R}
    {W Z : Over (Spec (CommRingCat.of R))}
    {f₁ f₂ : (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of R)) ⊗ W ⟶ Z}
    (h : ∀ (A : CommAlgCat.{u} R) (x : HopfAlgebra.points (R := R) (H := H) A)
      (z : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶ W),
      lift (Spec.mapMulEquiv x) z ≫ f₁ = lift (Spec.mapMulEquiv x) z ≫ f₂) :
    f₁ = f₂ :=
  CommAlgCat.over_hom_ext_of_spec fun A p ↦ by
    obtain ⟨x, hx⟩ := Spec.mapMulEquiv.surjective (p ≫ fst _ _)
    have hp : p = lift (Spec.mapMulEquiv x) (p ≫ snd _ _) :=
      CartesianMonoidalCategory.hom_ext _ _ (by rw [hx, lift_fst]) (lift_snd _ _).symm
    rw [hp]
    exact h A x _

end

end CommHopfAlgCat
