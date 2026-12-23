/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Free
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded
public import TauCeti.CategoryTheory.Equivalence.Trans
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear schemes over a scheme

A (quasicoherent) linear scheme over a scheme $`X` is an affine scheme $`p : V \longrightarrow X`
together with a grading $`p_* \mathcal{O}_V \cong \bigoplus_n A_n` of its function algebra by a
graded quasicoherent algebra $`A` that is freely generated in degree one, that is
$`\operatorname{Sym} A_1 \cong A` as graded algebras. Linear schemes form the full subcategory
{forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`QuasicoherentLinearScheme X`
of the category
{forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`GradedAffineSchemeOver X`
of graded affine schemes over $`X`, so their morphisms are morphisms of schemes over $`X` that
preserve the gradings.

The basic example is $`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` for a
quasicoherent sheaf $`F` (Stacks Project, tag 01M1), graded by the symmetric powers of $`F`; this is
{forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`linearSpec X`. Its
degree-one component recovers $`F`, and every linear scheme arises in this way: the functors
$`\operatorname{linearSpec}(X) : \operatorname{QuasicoherentSheaf}(X)^{\mathrm{op}} \to \operatorname{QuasicoherentLinearScheme}(X)`
and
{forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`QuasicoherentLinearScheme.degreeOne X`
are quasi-inverse equivalences
({forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`linearSpecEquiv X`).
This is the composite of the equivalence
$`\operatorname{QCoh}(X) \simeq \operatorname{FreeGrQCAlg}(X)` given by graded symmetric algebras
and of graded relative Spec restricted to algebras free in degree one
({forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`freeGradedRelativeSpecEquiv X`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme`: graded affine schemes over $`X`
  whose grading is freely generated in degree one;
* {forward}`TauCeti.AlgebraicGeometry.freeGradedRelativeSpecEquiv`: graded relative Spec is an
  anti-equivalence between graded quasicoherent algebras freely generated in degree one and
  linear schemes;
* {forward}`TauCeti.AlgebraicGeometry.linearSpec`: the linear scheme
  $`\operatorname{Spec}_X(\operatorname{Sym} F)` of a quasicoherent sheaf $`F`, contravariant in
  $`F`;
* {forward}`TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme.degreeOne`: the degree-one component
  of the grading of a linear scheme;
* {forward}`TauCeti.AlgebraicGeometry.linearSpecEquiv`: the anti-equivalence
  {forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`(QuasicoherentSheaf X)ᵒᵖ ≌ QuasicoherentLinearScheme X`
  with functor
  {forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`linearSpec X` and
  inverse
  {forward_lean (ns := TauCeti.AlgebraicGeometry.QuasicoherentLinearScheme)}`QuasicoherentLinearScheme.degreeOne X`,
  with unit the inverse of
  {forward (full := TauCeti.AlgebraicGeometry.degreeOneLinearSpecIso)}`degreeOneLinearSpecIso` and
  counit
  {forward (full := TauCeti.AlgebraicGeometry.linearSpecDegreeOneIso)}`linearSpecDegreeOneIso`.

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1) (vector bundles).
* A. Grothendieck and J. Dieudonné, _Éléments de géométrie algébrique II_, §1.7.
-/

public section

open CategoryTheory Limits CategoricalPullback Opposite _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u})

/-- A graded affine scheme over {lean}`X` is a linear scheme when its grading is freely generated in
degree one, that is, lies in the essential image of the graded symmetric algebra functor. -/
def isQuasicoherentLinearScheme : ObjectProperty (GradedAffineSchemeOver X) :=
  (gradedSymmetricAlgebra X).essImage.op.inverseImage
    (π₂ (affineFunctions X) GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.op)

variable {X} in
/-- A graded affine scheme over {lean}`X` is a linear scheme exactly when its grading lies in the
essential image of the graded symmetric algebra functor. -/
theorem isQuasicoherentLinearScheme_iff_essImage (V : GradedAffineSchemeOver X) :
    isQuasicoherentLinearScheme X V ↔ (gradedSymmetricAlgebra X).essImage V.snd.unop :=
  Iff.rfl

variable {X} in
/-- A graded affine scheme over {lean}`X` is a linear scheme exactly when its grading is isomorphic
to the graded symmetric algebra of its degree-one component. -/
theorem isQuasicoherentLinearScheme_iff (V : GradedAffineSchemeOver X) :
    isQuasicoherentLinearScheme X V ↔
      Nonempty ((gradedSymmetricAlgebra X).obj
        (GradedQuasicoherentAlgebra.degreeOne.obj V.snd.unop) ≅ V.snd.unop) :=
  essImage_gradedSymmetricAlgebra_iff V.snd.unop

/-- Being a linear scheme is invariant under isomorphism of graded affine schemes. -/
instance : (isQuasicoherentLinearScheme X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.IsClosedUnderIsomorphisms
    ((gradedSymmetricAlgebra X).essImage.op.inverseImage
      (π₂ (affineFunctions X) GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.op)))

/-- The category of (quasicoherent) linear schemes over {lean}`X`: affine schemes over {lean}`X`
with a grading of their function algebra that is freely generated in degree one. Morphisms are the
morphisms of graded affine schemes over {lean}`X`, i.e. morphisms of schemes over {lean}`X`
preserving the gradings. -/
abbrev QuasicoherentLinearScheme : Type (u + 1) :=
  (isQuasicoherentLinearScheme X).FullSubcategory

/-- Graded relative Spec, restricted to graded quasicoherent algebras freely generated in degree
one, is an anti-equivalence onto linear schemes over {lean}`X`. Its inverse reads off the grading,
its unit is the identity and its counit is that of {lean}`gradedRelativeSpecEquiv X`. -/
-- Exposed, like `gradedRelativeSpecEquiv`, so that its functor, inverse, unit and counit are
-- computed by unfolding.
@[expose]
def freeGradedRelativeSpecEquiv :
    (FreeGradedQuasicoherentAlgebra X)ᵒᵖ ≌ QuasicoherentLinearScheme X where
  functor := (isQuasicoherentLinearScheme X).lift
    ((gradedSymmetricAlgebra X).essImage.ι.op ⋙ gradedRelativeSpec X)
    fun A ↦ (isQuasicoherentLinearScheme_iff_essImage _).2 A.unop.property
  inverse := ((gradedSymmetricAlgebra X).essImage.lift
    ((isQuasicoherentLinearScheme X).ι ⋙ (gradedRelativeSpecEquiv X).inverse).leftOp
    fun V ↦ (isQuasicoherentLinearScheme_iff_essImage _).1 V.unop.property).rightOp
  unitIso := NatIso.ofComponents fun A ↦ Iso.refl A
  counitIso := NatIso.ofComponents
    (fun V ↦ (isQuasicoherentLinearScheme X).isoMk
      ((gradedRelativeSpecEquiv X).counitIso.app V.obj))
    fun f ↦ ObjectProperty.hom_ext _ ((gradedRelativeSpecEquiv X).counitIso.hom.naturality f.hom)
  functor_unitIso_comp A := ObjectProperty.hom_ext _
    ((gradedRelativeSpecEquiv X).functor_unitIso_comp (op A.unop.obj))

variable {X}

/-- The graded affine scheme underlying the linear scheme {lean}`freeGradedRelativeSpecEquiv X`
assigns to {lean}`A` is the graded relative spectrum of {lean}`A`. -/
@[simp]
theorem freeGradedRelativeSpecEquiv_functor_obj_obj (A : (FreeGradedQuasicoherentAlgebra X)ᵒᵖ) :
    ((freeGradedRelativeSpecEquiv X).functor.obj A).obj =
      (gradedRelativeSpec X).obj (op A.unop.obj) :=
  (rfl)

/-- On morphisms, the functor of {lean}`freeGradedRelativeSpecEquiv X` is graded relative Spec. -/
@[simp]
theorem freeGradedRelativeSpecEquiv_functor_map_hom {A B : (FreeGradedQuasicoherentAlgebra X)ᵒᵖ}
    (f : A ⟶ B) :
    ((freeGradedRelativeSpecEquiv X).functor.map f).hom =
      (gradedRelativeSpec X).map f.unop.hom.op :=
  (rfl)

/-- The inverse of {lean}`freeGradedRelativeSpecEquiv X` reads off the grading of a linear scheme.
-/
@[simp]
theorem freeGradedRelativeSpecEquiv_inverse_obj (V : QuasicoherentLinearScheme X) :
    (freeGradedRelativeSpecEquiv X).inverse.obj V =
      op ⟨V.obj.snd.unop, (isQuasicoherentLinearScheme_iff_essImage _).1 V.property⟩ :=
  (rfl)

/-- On morphisms, the inverse of {lean}`freeGradedRelativeSpecEquiv X` is the morphism of gradings.
-/
@[simp]
theorem freeGradedRelativeSpecEquiv_inverse_map_unop_hom {V W : QuasicoherentLinearScheme X}
    (f : V ⟶ W) :
    ((freeGradedRelativeSpecEquiv X).inverse.map f).unop.hom = f.hom.snd.unop :=
  (rfl)

/-- The unit of {lean}`freeGradedRelativeSpecEquiv X` is the identity. -/
@[simp]
theorem freeGradedRelativeSpecEquiv_unit_app (A : (FreeGradedQuasicoherentAlgebra X)ᵒᵖ) :
    (freeGradedRelativeSpecEquiv X).unit.app A = 𝟙 A :=
  (rfl)

/-- The counit of {lean}`freeGradedRelativeSpecEquiv X` is the counit of
{lean}`gradedRelativeSpecEquiv X` on the underlying graded affine scheme. -/
@[simp]
theorem freeGradedRelativeSpecEquiv_counit_app_hom (V : QuasicoherentLinearScheme X) :
    ((freeGradedRelativeSpecEquiv X).counit.app V).hom =
      (gradedRelativeSpecEquiv X).counitIso.hom.app V.obj :=
  (rfl)

variable (X)

/-- The linear scheme $`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` of a
quasicoherent sheaf $`F`: the relative spectrum of the graded symmetric algebra of $`F`, graded by
the symmetric powers of $`F`. It is contravariant in $`F`. -/
-- Exposed, like `gradedRelativeSpec`, so that its objects and morphisms are computed by unfolding.
@[expose]
def linearSpec : (QuasicoherentSheaf X)ᵒᵖ ⥤ QuasicoherentLinearScheme X :=
  ObjectProperty.lift _ ((gradedSymmetricAlgebra X).op ⋙ gradedRelativeSpec X)
    fun F ↦ (isQuasicoherentLinearScheme_iff_essImage _).2
      ((gradedSymmetricAlgebra X).obj_mem_essImage F.unop)

namespace QuasicoherentLinearScheme

/-- Forget the grading of a linear scheme, retaining its affine structure morphism. -/
abbrev forget : QuasicoherentLinearScheme X ⥤ AffineSchemeOver X :=
  (isQuasicoherentLinearScheme X).ι ⋙
    π₁ (affineFunctions X) GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.op

/-- The degree-one component $`A_1` of the grading of a linear scheme, contravariant in the linear
scheme. -/
-- Exposed, like `linearSpec`, so that its objects and morphisms are computed by unfolding.
@[expose]
def degreeOne : QuasicoherentLinearScheme X ⥤ (QuasicoherentSheaf X)ᵒᵖ :=
  (isQuasicoherentLinearScheme X).ι ⋙
    π₂ (affineFunctions X) GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.op ⋙
      GradedQuasicoherentAlgebra.degreeOne.op

variable {X}

/-- The degree-one component of a linear scheme is the degree-one component of its grading. -/
@[simp]
theorem degreeOne_obj (V : QuasicoherentLinearScheme X) :
    (degreeOne X).obj V = op (GradedQuasicoherentAlgebra.degreeOne.obj V.obj.snd.unop) :=
  (rfl)

/-- A morphism of linear schemes acts on degree-one components through the degree-one component
of its graded algebra morphism. -/
@[simp]
theorem degreeOne_map {V W : QuasicoherentLinearScheme X} (f : V ⟶ W) :
    (degreeOne X).map f = (GradedQuasicoherentAlgebra.degreeOne.map f.hom.snd.unop).op :=
  (rfl)

end QuasicoherentLinearScheme

variable {X}

/-- The graded affine scheme underlying {lean}`linearSpec X` at {lean}`F` is the graded relative
spectrum of the graded symmetric algebra of {lean}`F`. -/
@[simp]
theorem linearSpec_obj_obj (F : (QuasicoherentSheaf X)ᵒᵖ) :
    ((linearSpec X).obj F).obj =
      (gradedRelativeSpec X).obj (op ((gradedSymmetricAlgebra X).obj F.unop)) :=
  (rfl)

/-- {lean}`linearSpec X` acts on a morphism of quasicoherent sheaves through graded relative Spec of
the induced morphism of graded symmetric algebras. -/
@[simp]
theorem linearSpec_map_hom {F G : (QuasicoherentSheaf X)ᵒᵖ} (f : F ⟶ G) :
    ((linearSpec X).map f).hom =
      (gradedRelativeSpec X).map ((gradedSymmetricAlgebra X).map f.unop).op :=
  (rfl)

variable (X) in
/-- Forgetting the grading of {lean}`linearSpec X` gives the relative spectrum
$`\operatorname{Spec}_X(\bigoplus_n \operatorname{Sym}^n F)` of the direct-sum algebra of the graded
symmetric algebra. -/
def linearSpecForgetIso :
    linearSpec X ⋙ QuasicoherentLinearScheme.forget X ≅
      (gradedSymmetricAlgebra X ⋙ GradedQuasicoherentAlgebra.toQuasicoherentAlgebra).op ⋙
        relativeSpec X :=
  Iso.refl _

/-- The comparison {name}`linearSpecForgetIso` is the identity on each object. -/
@[simp]
theorem linearSpecForgetIso_hom_app (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (linearSpecForgetIso X).hom.app F = 𝟙 _ :=
  (rfl)

/-- The inverse comparison {name}`linearSpecForgetIso` is the identity on each object. -/
@[simp]
theorem linearSpecForgetIso_inv_app (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (linearSpecForgetIso X).inv.app F = 𝟙 _ :=
  (rfl)

/-- The degree-one component of {lean}`linearSpec X` at {lean}`F` recovers {lean}`F`: the
identification $`\operatorname{Sym}^1 F \cong F`. -/
def degreeOneLinearSpecIso (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (QuasicoherentLinearScheme.degreeOne X).obj ((linearSpec X).obj F) ≅ F :=
  ((gradedSymmetricAlgebraDegreeOneIso X).app F.unop).op.symm

/-- {lean}`degreeOneLinearSpecIso F` is the opposite of the inverse of
$`\operatorname{Sym}^1 F \cong F`. -/
@[simp]
theorem degreeOneLinearSpecIso_hom (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (degreeOneLinearSpecIso F).hom = ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F.unop).op :=
  (rfl)

/-- The inverse of {lean}`degreeOneLinearSpecIso F` is the opposite of
$`\operatorname{Sym}^1 F \cong F`. -/
@[simp]
theorem degreeOneLinearSpecIso_inv (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (degreeOneLinearSpecIso F).inv = ((gradedSymmetricAlgebraDegreeOneIso X).hom.app F.unop).op :=
  (rfl)

/-- Every linear scheme {lean}`V`, graded by $`A`, is the linear scheme of its degree-one component:
the isomorphism $`\mathbb{V}(A_1) = \operatorname{Spec}_X(\operatorname{Sym} A_1) \cong V` given by
graded relative Spec of the graded algebra isomorphism $`\operatorname{Sym} A_1 \cong A`, followed
by the counit of {lean}`gradedRelativeSpecEquiv X`. -/
def linearSpecDegreeOneIso (V : QuasicoherentLinearScheme X) :
    (linearSpec X).obj ((QuasicoherentLinearScheme.degreeOne X).obj V) ≅ V :=
  (isQuasicoherentLinearScheme X).isoMk <|
    (gradedRelativeSpec X).mapIso ((gradedSymmetricAlgebra X).essImage.ι.mapIso
        ((gradedSymmetricAlgebraEquiv X).counitIso.app
          ⟨V.obj.snd.unop, (isQuasicoherentLinearScheme_iff_essImage _).1 V.property⟩)).op.symm ≪≫
      (gradedRelativeSpecEquiv X).counitIso.app V.obj

/-- On underlying graded affine schemes, {lean}`linearSpecDegreeOneIso V` is graded relative Spec of
$`\operatorname{Sym} A_1 \cong A`, followed by the counit of {lean}`gradedRelativeSpecEquiv X`. -/
@[simp]
theorem linearSpecDegreeOneIso_hom_hom (V : QuasicoherentLinearScheme X) :
    (linearSpecDegreeOneIso V).hom.hom =
      (gradedRelativeSpec X).map ((gradedSymmetricAlgebraEquiv X).counitIso.inv.app
          ⟨V.obj.snd.unop, (isQuasicoherentLinearScheme_iff_essImage _).1 V.property⟩).hom.op ≫
        (gradedRelativeSpecEquiv X).counitIso.hom.app V.obj :=
  (rfl)

variable (X) in
/-- The anti-equivalence {lean}`(QuasicoherentSheaf X)ᵒᵖ ≌ QuasicoherentLinearScheme X`:
{lean}`linearSpec X` and the degree-one functor are quasi-inverse, with unit the inverse of
{name}`degreeOneLinearSpecIso` and counit {name}`linearSpecDegreeOneIso`. It is the composite of the
graded symmetric-algebra equivalence $`\operatorname{QCoh}(X) \simeq \operatorname{FreeGrQCAlg}(X)`
and of {lean}`freeGradedRelativeSpecEquiv X`. -/
-- Exposed so that the statements of the unit and counit lemmas below, which identify the functor
-- and inverse with `linearSpec X` and the degree-one functor, typecheck by unfolding.
@[expose]
def linearSpecEquiv : (QuasicoherentSheaf X)ᵒᵖ ≌ QuasicoherentLinearScheme X :=
  (gradedSymmetricAlgebraEquiv X).op.trans (freeGradedRelativeSpecEquiv X)

variable (X) in
/-- The forward functor of {lean}`linearSpecEquiv X` is {lean}`linearSpec X`. -/
@[simp]
theorem linearSpecEquiv_functor : (linearSpecEquiv X).functor = linearSpec X :=
  (rfl)

variable (X) in
/-- The inverse functor of {lean}`linearSpecEquiv X` is the degree-one functor. -/
@[simp]
theorem linearSpecEquiv_inverse :
    (linearSpecEquiv X).inverse = QuasicoherentLinearScheme.degreeOne X :=
  (rfl)

/-- The unit of {lean}`linearSpecEquiv X` at {lean}`F` is the inverse of
{lean}`degreeOneLinearSpecIso F`. -/
@[simp]
theorem linearSpecEquiv_unit_app (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (linearSpecEquiv X).unit.app F = (degreeOneLinearSpecIso F).inv := by
  refine (Equivalence.trans_unit_app _ _ F).trans ?_
  rw [freeGradedRelativeSpecEquiv_unit_app]
  -- The identity produced by the unit of `freeGradedRelativeSpecEquiv X` is typed at an object
  -- that is only definitionally equal to the source of the morphism it is mapped along, so
  -- `Functor.map_id` matches only up to unfolding.
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  -- The unit of the opposite of `gradedSymmetricAlgebraEquiv X` is, by definition of
  -- `Equivalence.op` and `NatIso.op`, the opposite of the inverse of its unit `Sym¹ F ≅ F`.
  rfl

/-- The inverse unit of {lean}`linearSpecEquiv X` at {lean}`F` is {lean}`degreeOneLinearSpecIso F`.
-/
@[simp]
theorem linearSpecEquiv_unitInv_app (F : (QuasicoherentSheaf X)ᵒᵖ) :
    (linearSpecEquiv X).unitInv.app F = (degreeOneLinearSpecIso F).hom := by
  have h : (linearSpecEquiv X).unitIso.app F = (degreeOneLinearSpecIso F).symm :=
    Iso.ext (linearSpecEquiv_unit_app F)
  -- The inverse component of a natural isomorphism is the inverse of its component iso.
  exact congrArg Iso.inv h

/-- The counit of {lean}`linearSpecEquiv X` at {lean}`V` is {lean}`linearSpecDegreeOneIso V`. -/
@[simp]
theorem linearSpecEquiv_counit_app (V : QuasicoherentLinearScheme X) :
    (linearSpecEquiv X).counit.app V = (linearSpecDegreeOneIso V).hom := by
  refine (Equivalence.trans_counit_app _ _ V).trans (ObjectProperty.hom_ext _ ?_)
  -- By definition of `Equivalence.op`, `NatIso.op` and `ObjectProperty.lift`, both sides apply
  -- graded relative Spec to the inverse counit of `gradedSymmetricAlgebraEquiv X`.
  rfl

variable (X) in
/-- {lean}`linearSpec X` is an equivalence, in particular fully faithful and essentially surjective.
-/
instance linearSpec_isEquivalence : (linearSpec X).IsEquivalence :=
  (linearSpecEquiv X).isEquivalence_functor

variable (X) in
/-- The degree-one functor of linear schemes is an equivalence. -/
instance QuasicoherentLinearScheme.degreeOne_isEquivalence :
    (QuasicoherentLinearScheme.degreeOne X).IsEquivalence :=
  (linearSpecEquiv X).isEquivalence_inverse

end

end TauCeti.AlgebraicGeometry
