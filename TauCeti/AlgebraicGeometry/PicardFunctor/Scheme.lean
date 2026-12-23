/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Grp.RepresentableBy
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Yoneda
import scripts.DocRoles

set_option doc.verso true

/-!
# The Picard scheme

For a morphism of schemes $`f : X \longrightarrow S`, the relative Picard functor is the fppf sheaf
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativePicardFppfSheaf f` of abelian groups on
schemes over $`S`. Its representability is a property with a canonical representing object:
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`HasPicardScheme f` says that the underlying
presheaf of sets is representable (Mathlib's
{name (full := CategoryTheory.Functor.IsRepresentable)}`Functor.IsRepresentable`), and the *Picard
scheme* {forward (full := TauCeti.AlgebraicGeometry.picardScheme)}`picardScheme` of $`f`, an object
of {name (full := CategoryTheory.Over)}`Over` $`S` is the representing object chosen by Mathlib's
{name (full := CategoryTheory.Functor.reprX)}`Functor.reprX`, with the representing isomorphism
{forward (full := TauCeti.AlgebraicGeometry.picardSchemeIso)}`picardSchemeIso` $`f` of functors of
points.

Any other representing object is canonically isomorphic to
{forward (full := TauCeti.AlgebraicGeometry.picardScheme)}`picardScheme` $`f`, compatibly with the
representations
({forward (full := TauCeti.AlgebraicGeometry.picardSchemeIsoOfRepresentableBy)}`picardSchemeIsoOfRepresentableBy`),
so a construction of a representing scheme proves
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`HasPicardScheme f` and is transported along that
isomorphism.

The group law of {forward (full := TauCeti.AlgebraicGeometry.picardScheme)}`picardScheme` $`f` is
the tensor product of line-bundle classes, transported by Yoneda: the sheaf written multiplicatively
makes {forward (full := TauCeti.AlgebraicGeometry.picardScheme)}`picardScheme` $`f` a commutative
group object in {name (full := CategoryTheory.Over)}`Over` $`S` (Mathlib's
{name (full := CategoryTheory.GrpObj.ofRepresentableBy)}`GrpObj.ofRepresentableBy` and
{name (full := CategoryTheory.IsCommMonObj.ofRepresentableBy)}`IsCommMonObj.ofRepresentableBy`). The
representing isomorphism sends the unit section to the trivial class and the product of two sections
to the sum of their classes
({forward (full := TauCeti.AlgebraicGeometry.picardSchemeIso_hom_app_one)}`picardSchemeIso_hom_app_one`,
{forward (full := TauCeti.AlgebraicGeometry.picardSchemeIso_hom_app_mul)}`picardSchemeIso_hom_app_mul`).

For a morphism of bases $`g : S' \longrightarrow S`, the relative Picard fppf sheaf of the base
change $`S' \times_S X \longrightarrow S'` is the relative Picard fppf sheaf of $`f` restricted
along {name (full := CategoryTheory.Over.map)}`Over.map` $`g`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativePicardFppfSheafBaseChangeIso`, in
{module}`TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange`). As
{name (full := CategoryTheory.Over.map)}`Over.map` $`g` is left adjoint to
{name (full := CategoryTheory.Over.pullback)}`Over.pullback` $`g`, the base change of a Picard
scheme is the Picard scheme of the base change
({forward (full := TauCeti.AlgebraicGeometry.picardSchemeBaseChangeIso)}`picardSchemeBaseChangeIso`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.HasPicardScheme`: the relative Picard fppf sheaf of $`f` is
  representable;
* {forward}`TauCeti.AlgebraicGeometry.picardScheme`: its representing object;
* {forward}`TauCeti.AlgebraicGeometry.picardSchemeIso`: the representing isomorphism of functors of
  points;
* {forward}`TauCeti.AlgebraicGeometry.picardSchemeIsoOfRepresentableBy`: uniqueness of the Picard
  scheme;
* {forward}`TauCeti.AlgebraicGeometry.instGrpObjPicardScheme`,
  {forward}`TauCeti.AlgebraicGeometry.instIsCommMonObjPicardScheme`: the commutative group law;
* {forward}`TauCeti.AlgebraicGeometry.instHasPicardSchemeFstPullback`,
  {forward}`TauCeti.AlgebraicGeometry.picardSchemeBaseChangeIso`: base change of the Picard scheme.

## References

* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Sections 9.2 and 9.4; base change is Exercise 4.4 and its answer in the arXiv
  version, arXiv:math/0504020, p. 27 and pp. 65–66.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- A morphism $`f : X \longrightarrow S` *has a Picard scheme* when the presheaf of sets underlying
the relative Picard fppf sheaf {lean}`relativePicardFppfSheaf f` is representable on schemes over
{lean}`S`. The sheaf takes values in {lean}`Type (u + 1)` while morphisms of {lean}`Over S` lie in
{lean}`Type u`; {name}`Functor.RepresentableBy` allows this, so no universe is shrunk. -/
abbrev HasPicardScheme : Prop :=
  ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).IsRepresentable

/-- The *Picard scheme* of $`f : X \longrightarrow S`: the representing object of the relative
Picard fppf sheaf, as a scheme over {lean}`S`. Its group law is tensor product of line-bundle
classes, transported by Yoneda ({forward}`instGrpObjPicardScheme`). -/
def picardScheme [HasPicardScheme f] : Over S :=
  ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).reprX

/-- The representation of the relative Picard fppf sheaf by the Picard scheme: morphisms
$`T \longrightarrow \operatorname{picardScheme}(f)` of schemes over {lean}`S` are the sections of
the sheaf over $`T`. -/
-- The lemmas below about `(picardSchemeRepresentableBy f).homEquiv` are not `@[simp]`: `simp`
-- rewrites the codomain `(_ ⋙ forget AddCommGrpCat).obj (op T)` inside the type of the coercion
-- by `Functor.comp_obj`, after which their left-hand sides no longer match.
def picardSchemeRepresentableBy [HasPicardScheme f] :
    ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy (picardScheme f) :=
  Functor.representableBy _

/-- The *representing isomorphism* between the lifted functor of points of {lean}`picardScheme f`
and the relative Picard fppf sheaf. -/
def picardSchemeIso [HasPicardScheme f] :
    uliftYoneda.{u + 1}.obj (picardScheme f) ≅
      (relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat :=
  Functor.uliftYonedaReprXIso _

/-- The representing isomorphism sends a morphism
$`\varphi : T \longrightarrow \operatorname{picardScheme}(f)` to the section it corresponds to under
{lean}`picardSchemeRepresentableBy f`. -/
theorem picardSchemeIso_hom_app [HasPicardScheme f] (T : (Over S)ᵒᵖ)
    (φ : ULift.{u + 1} (T.unop ⟶ picardScheme f)) :
    (picardSchemeIso f).hom.app T φ = (picardSchemeRepresentableBy f).homEquiv φ.down :=
  (Functor.uliftYonedaReprXIso_hom_app _ T φ).trans
    ((picardSchemeRepresentableBy f).homEquiv_eq φ.down).symm

/-! ### Uniqueness -/

/-- *Uniqueness of the Picard scheme.* Any scheme {lean}`P` over {lean}`S` representing the relative
Picard fppf sheaf is canonically isomorphic to {lean}`picardScheme f`. -/
def picardSchemeIsoOfRepresentableBy [HasPicardScheme f] {P : Over S}
    (e : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P) :
    P ≅ picardScheme f :=
  e.isoReprX

/-- The isomorphism {lean}`picardSchemeIsoOfRepresentableBy f e` is compatible with the
representations: composing with it turns the representation {lean}`e` into
{lean}`picardSchemeRepresentableBy f`. -/
theorem picardSchemeRepresentableBy_homEquiv_comp_isoOfRepresentableBy_hom [HasPicardScheme f]
    {P : Over S} (e : ((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy P)
    {T : Over S} (φ : T ⟶ P) :
    (picardSchemeRepresentableBy f).homEquiv (φ ≫ (picardSchemeIsoOfRepresentableBy f e).hom) =
      e.homEquiv φ := by
  have h : (picardSchemeIsoOfRepresentableBy f e).hom =
      (picardSchemeRepresentableBy f).homEquiv.symm (e.homEquiv (𝟙 P)) := rfl
  rw [h, Functor.RepresentableBy.comp_homEquiv_symm, Equiv.apply_symm_apply,
    ← e.homEquiv_comp, Category.comp_id]

/-! ### The group law -/

/-- The representation of the relative Picard fppf sheaf by {lean}`picardScheme f`, for the sheaf
written multiplicatively. -/
def picardSchemeMulRepresentableBy [HasPicardScheme f] :
    (((relativePicardFppfSheaf f).obj ⋙ AddCommGrpCat.toCommGrp) ⋙
      forget CommGrpCat).RepresentableBy (picardScheme f) :=
  (picardSchemeRepresentableBy f).toMultiplicative

/-- The commutative group object structure on {lean}`picardScheme f` transported from the relative
Picard fppf sheaf written multiplicatively. -/
abbrev picardSchemeCommGrpObj [HasPicardScheme f] : CommGrpObj (picardScheme f) :=
  CommGrpObj.ofRepresentableBy (picardScheme f) _ (picardSchemeMulRepresentableBy f)

/-- The *group law of the Picard scheme*: tensor product of line-bundle classes, transported
by Yoneda from the relative Picard fppf sheaf written multiplicatively. -/
instance instGrpObjPicardScheme [HasPicardScheme f] : GrpObj (picardScheme f) :=
  (picardSchemeCommGrpObj f).toGrpObj

/-- The group law of the Picard scheme is commutative. -/
instance instIsCommMonObjPicardScheme [HasPicardScheme f] : IsCommMonObj (picardScheme f) :=
  (picardSchemeCommGrpObj f).toIsCommMonObj

/-- The representation {lean}`picardSchemeMulRepresentableBy f` is
{lean}`picardSchemeRepresentableBy f` followed by {name}`Multiplicative.ofAdd`. -/
theorem picardSchemeMulRepresentableBy_homEquiv' [HasPicardScheme f] {T : Over S}
    (φ : T ⟶ picardScheme f) :
    (picardSchemeMulRepresentableBy f).homEquiv' φ =
      Multiplicative.ofAdd ((picardSchemeRepresentableBy f).homEquiv φ) :=
  (picardSchemeRepresentableBy f).toMultiplicative_homEquiv' φ

/-- The unit section of the Picard scheme is the morphism representing the unit of the sheaf,
as defined by Mathlib's {name}`MonObj.ofRepresentableBy`. -/
theorem picardScheme_one_eq [HasPicardScheme f] (T : Over S) :
    (1 : T ⟶ picardScheme f) = toUnit T ≫ (picardSchemeMulRepresentableBy f).homEquiv'.symm 1 :=
  (rfl)

/-- The product of two sections of the Picard scheme is their pairing composed with the morphism
representing the product of the two projections, as defined by Mathlib's
{name}`MonObj.ofRepresentableBy`. -/
theorem picardScheme_mul_eq [HasPicardScheme f] {T : Over S} (φ ψ : T ⟶ picardScheme f) :
    φ * ψ = lift φ ψ ≫ (picardSchemeMulRepresentableBy f).homEquiv'.symm
      ((picardSchemeMulRepresentableBy f).homEquiv' (fst (picardScheme f) (picardScheme f)) *
        (picardSchemeMulRepresentableBy f).homEquiv' (snd (picardScheme f) (picardScheme f))) :=
  (rfl)

/-- The unit section of the Picard scheme corresponds to the trivial class. -/
theorem picardSchemeRepresentableBy_homEquiv_one [HasPicardScheme f] (T : Over S) :
    (picardSchemeRepresentableBy f).homEquiv (1 : T ⟶ picardScheme f) = 0 := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_zero, ← picardSchemeMulRepresentableBy_homEquiv', picardScheme_one_eq,
    Functor.RepresentableBy.homEquiv'_comp, Equiv.apply_symm_apply, map_one]
  -- Both sides are `1` of `Multiplicative` of the sections over `T`, its carrier written once
  -- through `AddCommGrpCat.toCommGrp` and once directly.
  rfl

/-- The product of two sections of the Picard scheme corresponds to the sum of their classes,
that is, to the tensor product of line-bundle classes. -/
theorem picardSchemeRepresentableBy_homEquiv_mul [HasPicardScheme f] {T : Over S}
    (φ ψ : T ⟶ picardScheme f) :
    (picardSchemeRepresentableBy f).homEquiv (φ * ψ) =
      (picardSchemeRepresentableBy f).homEquiv φ + (picardSchemeRepresentableBy f).homEquiv ψ := by
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_add, ← picardSchemeMulRepresentableBy_homEquiv',
    ← picardSchemeMulRepresentableBy_homEquiv', ← picardSchemeMulRepresentableBy_homEquiv',
    picardScheme_mul_eq, Functor.RepresentableBy.homEquiv'_comp, Equiv.apply_symm_apply, map_mul,
    ← Functor.RepresentableBy.homEquiv'_comp, ← Functor.RepresentableBy.homEquiv'_comp, lift_fst,
    lift_snd]
  -- As in `picardSchemeRepresentableBy_homEquiv_one`, the two products differ only in how the
  -- carrier of `Multiplicative` of the sections over `T` is written.
  rfl

/-- A morphism into the Picard scheme is a monoid homomorphism if its class sends the
universal product to the sum of the two projection classes. The group structure on the
Picard scheme then gives preservation of the unit. -/
theorem isMonHom_of_picardScheme_homEquiv [HasPicardScheme f] {G : Over S} [MonObj G]
    (g : G ⟶ picardScheme f)
    (hmul : (picardSchemeRepresentableBy f).homEquiv (μ[G] ≫ g) =
      (picardSchemeRepresentableBy f).homEquiv (fst G G ≫ g) +
        (picardSchemeRepresentableBy f).homEquiv (snd G G ≫ g)) :
    IsMonHom g := by
  apply (isMonHom_iff_mul_hom g).2
  apply (picardSchemeRepresentableBy f).homEquiv.injective
  rw [← lift_fst_comp_snd_comp, ← Hom.mul_def, picardSchemeRepresentableBy_homEquiv_mul]
  exact hmul

/-- Morphisms to the Picard scheme form a group isomorphic to the group of sections of the
relative Picard fppf sheaf, written multiplicatively. -/
def picardSchemeHomMulEquiv [HasPicardScheme f] (T : Over S) :
    (T ⟶ picardScheme f) ≃*
      Multiplicative (((relativePicardFppfSheaf f).obj ⋙ forget AddCommGrpCat).obj (op T)) where
  toEquiv := (picardSchemeRepresentableBy f).homEquiv.trans Multiplicative.ofAdd
  map_mul' φ ψ := congrArg Multiplicative.ofAdd (picardSchemeRepresentableBy_homEquiv_mul f φ ψ)

/-- The inverse of a section of the Picard scheme corresponds to the negative of its class. -/
theorem picardSchemeRepresentableBy_homEquiv_inv [HasPicardScheme f] {T : Over S}
    (φ : T ⟶ picardScheme f) :
    (picardSchemeRepresentableBy f).homEquiv φ⁻¹ = -(picardSchemeRepresentableBy f).homEquiv φ :=
  congrArg Multiplicative.toAdd (map_inv (picardSchemeHomMulEquiv f T) φ)

/-- The quotient of two sections of the Picard scheme corresponds to the difference of their
classes. -/
theorem picardSchemeRepresentableBy_homEquiv_div [HasPicardScheme f] {T : Over S}
    (φ ψ : T ⟶ picardScheme f) :
    (picardSchemeRepresentableBy f).homEquiv (φ / ψ) =
      (picardSchemeRepresentableBy f).homEquiv φ - (picardSchemeRepresentableBy f).homEquiv ψ :=
  congrArg Multiplicative.toAdd (map_div (picardSchemeHomMulEquiv f T) φ ψ)

/-- The representing isomorphism sends the unit section to the trivial class. -/
theorem picardSchemeIso_hom_app_one [HasPicardScheme f] (T : Over S) :
    (picardSchemeIso f).hom.app (op T) ⟨(1 : T ⟶ picardScheme f)⟩ = 0 := by
  rw [picardSchemeIso_hom_app, picardSchemeRepresentableBy_homEquiv_one]

/-- The representing isomorphism sends the group law to tensor product of line-bundle
classes. -/
theorem picardSchemeIso_hom_app_mul [HasPicardScheme f] {T : Over S}
    (φ ψ : T ⟶ picardScheme f) :
    (picardSchemeIso f).hom.app (op T) ⟨φ * ψ⟩ =
      (picardSchemeIso f).hom.app (op T) ⟨φ⟩ + (picardSchemeIso f).hom.app (op T) ⟨ψ⟩ := by
  simp only [picardSchemeIso_hom_app, picardSchemeRepresentableBy_homEquiv_mul]

/-! ### Base change -/

variable {S' : Scheme.{u}} (g : S' ⟶ S)

/-- If {lean}`f` has a Picard scheme $`P`, its base change $`P \times_S S'` along
$`g : S' \longrightarrow S` represents the relative Picard fppf sheaf of the base change
$`S' \times_S X \longrightarrow S'`: a morphism $`T \longrightarrow P \times_S S'` over {lean}`S'`
is a morphism $`T \longrightarrow P` over {lean}`S`, by the adjunction
{lean}`Over.map g ⊣ Over.pullback g`. -/
def picardSchemeBaseChangeRepresentableBy [HasPicardScheme f] :
    ((relativePicardFppfSheaf (pullback.fst g f)).obj ⋙ forget AddCommGrpCat).RepresentableBy
      ((Over.pullback g).obj (picardScheme f)) :=
  ((Over.mapPullbackAdj g).representableByComp (picardSchemeRepresentableBy f)).ofIso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        ((sheafToPresheaf _ _).mapIso (relativePicardFppfSheafBaseChangeIso f g)).symm _)

/-- The base-change representation sends a point to the inverse Picard comparison of the
class of its adjoint point. -/
@[simp↓]
theorem picardSchemeBaseChangeRepresentableBy_homEquiv_apply [HasPicardScheme f]
    {T : Over S'} (ψ : T ⟶ (Over.pullback g).obj (picardScheme f)) :
    (picardSchemeBaseChangeRepresentableBy f g).homEquiv ψ =
      (relativePicardFppfSheafBaseChangeIso f g).inv.hom.app (op T)
        ((picardSchemeRepresentableBy f).homEquiv
          (((Over.mapPullbackAdj g).homEquiv T (picardScheme f)).symm ψ)) := by
  rw [picardSchemeBaseChangeRepresentableBy, Functor.RepresentableBy.ofIso_homEquiv_apply,
    Adjunction.representableByComp_homEquiv_apply]
  -- The inverse associator is the identity on components. Evaluating the whiskered
  -- inverse comparison at `T` then leaves its presheaf component through the forgetful functor.
  rfl

/-- *Base change of the Picard scheme.* If {lean}`f` has a Picard scheme, so does its base change
$`S' \times_S X \longrightarrow S'` along any $`g : S' \longrightarrow S`. -/
instance instHasPicardSchemeFstPullback [HasPicardScheme f] :
    HasPicardScheme (pullback.fst g f) :=
  (picardSchemeBaseChangeRepresentableBy f g).isRepresentable

/-- *The Picard scheme of a base change is the base change of the Picard scheme.* For
$`g : S' \longrightarrow S`, the Picard scheme of $`S' \times_S X \longrightarrow S'` is
$`\operatorname{picardScheme}(f) \times_S S'`. -/
def picardSchemeBaseChangeIso [HasPicardScheme f] :
    picardScheme (pullback.fst g f) ≅ (Over.pullback g).obj (picardScheme f) :=
  (picardSchemeIsoOfRepresentableBy _ (picardSchemeBaseChangeRepresentableBy f g)).symm

/-- The isomorphism {lean}`picardSchemeBaseChangeIso f g` is compatible with the representations of
the relative Picard fppf sheaf of the base change. -/
theorem picardSchemeRepresentableBy_homEquiv_comp_baseChangeIso_inv [HasPicardScheme f]
    {T : Over S'} (ψ : T ⟶ (Over.pullback g).obj (picardScheme f)) :
    (picardSchemeRepresentableBy (pullback.fst g f)).homEquiv
        (ψ ≫ (picardSchemeBaseChangeIso f g).inv) =
      (picardSchemeBaseChangeRepresentableBy f g).homEquiv ψ :=
  picardSchemeRepresentableBy_homEquiv_comp_isoOfRepresentableBy_hom _ _ ψ

/-- Applying the Picard comparison to a base-changed point is the class of its adjoint point. -/
@[simp↓]
theorem relativePicardFppfSheafBaseChangeIso_hom_app_homEquiv_comp_baseChangeIso_inv
    [HasPicardScheme f]
    {T : Over S'} (ψ : T ⟶ (Over.pullback g).obj (picardScheme f)) :
    (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((picardSchemeRepresentableBy (pullback.fst g f)).homEquiv
        (ψ ≫ (picardSchemeBaseChangeIso f g).inv)) =
      (picardSchemeRepresentableBy f).homEquiv
        (((Over.mapPullbackAdj g).homEquiv T (picardScheme f)).symm ψ) := by
  rw [picardSchemeRepresentableBy_homEquiv_comp_baseChangeIso_inv,
    picardSchemeBaseChangeRepresentableBy_homEquiv_apply]
  have h := Iso.inv_hom_id_app_apply
    ((sheafToPresheaf (Scheme.fppfTopology.over S') AddCommGrpCat.{u + 1}).mapIso
      (relativePicardFppfSheafBaseChangeIso f g)) (op T)
    ((picardSchemeRepresentableBy f).homEquiv
      (((Over.mapPullbackAdj g).homEquiv T (picardScheme f)).symm ψ))
  simpa only [Functor.mapIso_hom, Functor.mapIso_inv, ObjectProperty.ι_map] using h

end

end TauCeti.AlgebraicGeometry
