/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.Fppf
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SchemePoints
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import scripts.DocRoles

set_option doc.verso true

/-!
# The points functor of an LRS-scheme

For a commutative ring $`R`, an LRS-scheme $`X` over $`\operatorname{Spec} R` defines a presheaf on
the affine site $`(\operatorname{CommAlgCat} R)^{\mathrm{op}}`: its value at an $`R`-algebra $`A` is
the type of morphisms $`\operatorname{Spec} A \longrightarrow X` over $`\operatorname{Spec} R`. This
file packages these presheaves into the LRS points functor and records its basic properties. It is a
comparison: the native functor-of-points theory does not use it.

## Main declarations

* {forward}`TauCeti.CommAlgCat.pointsFunctor`: the functor sending an LRS-scheme $`X` over
  $`\operatorname{Spec} R` to the presheaf $`A \mapsto (\operatorname{Spec} A \longrightarrow X)` on
  $`(\operatorname{CommAlgCat} R)^{\mathrm{op}}`.
* {forward}`TauCeti.CommAlgCat.pointsFunctorUliftIso`: lifting its values to
  {forward_lean}`Type (u + 1)` gives the underlying presheaf of Tau Ceti's fppf sheaf of points
  {name}`TauCeti.CommAlgCat.pointsSheaf`.
* {forward}`TauCeti.CommAlgCat.fullyFaithfulPointsFunctor`,
  {forward}`TauCeti.CommAlgCat.pointsFunctor_full`,
  {forward}`TauCeti.CommAlgCat.pointsFunctor_faithful`: an LRS-scheme over $`\operatorname{Spec} R`
  is determined by its points functor, and natural transformations of points functors come from
  morphisms.
* {forward}`TauCeti.CommAlgCat.pointsFunctor_preservesLimits`: the points functor preserves limits.
* {forward}`TauCeti.CommAlgCat.pointsFunctorAlgSpecIso`: the points functor of
  $`\operatorname{Spec} B` is the functor represented by $`B`, naturally in $`B`; pointwise this is
  {name}`TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom`.
* {forward}`TauCeti.CommAlgCat.pointsFunctor_obj_hopfSpec`: for a commutative Hopf algebra $`H`, the
  points functor of $`\operatorname{Spec} H` is {name}`TauCeti.CommHopfAlgCat.schemePointsPresheaf`
  applied to $`H`, which {name}`TauCeti.CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf`
  identifies with the presheaf of convolution points {name}`TauCeti.HopfAlgebra.pointsPresheaf`
  applied to $`H`.

## References

* [N. P. Strickland, _Formal schemes and formal groups_, §3](https://arxiv.org/abs/math/0011121)
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace TauCeti.CommAlgCat

universe w w' u

variable (R : Type u) [CommRing R]

/-- *The LRS points functor.* An LRS-scheme $`X` over $`\operatorname{Spec} R` is sent to the
presheaf on the affine site {lean}`(CommAlgCat R)ᵒᵖ` whose value at an {lean}`R`-algebra $`A` is the
type of morphisms $`\operatorname{Spec} A \longrightarrow X` over $`\operatorname{Spec} R`. It is
the Yoneda embedding of {forward_lean}`Over (Spec R)` followed by restriction along Mathlib's
relative spectrum functor {name}`algSpec`.

The body is exposed so that the points of $`X` can be computed as morphisms into $`X`. -/
@[expose] noncomputable def pointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ ((CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (algSpec (CommRingCat.of R)).op

variable {R}

/-- The {lean}`A`-valued points of {lean}`X` are the morphisms
$`\operatorname{Spec} A \longrightarrow X` over $`\operatorname{Spec} R`. -/
@[simp]
theorem pointsFunctor_obj_obj (X : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) :
    ((pointsFunctor R).obj X).obj A = ((algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :=
  (rfl)

/-- Changing the value algebra along {lean}`φ` restricts a point along the corresponding morphism of
affine schemes. -/
@[simp]
theorem pointsFunctor_obj_map_apply (X : Over (Spec (CommRingCat.of R)))
    {A B : (CommAlgCat.{u} R)ᵒᵖᵒᵖ} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :
    ((pointsFunctor R).obj X).map φ x = (algSpec (CommRingCat.of R)).map φ.unop ≫ x :=
  (rfl)

/-- A morphism of LRS-schemes over $`\operatorname{Spec} R` acts on points by postcomposition. -/
@[simp]
theorem pointsFunctor_map_app_apply {X Y : Over (Spec (CommRingCat.of R))} (f : X ⟶ Y)
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ X) :
    ((pointsFunctor R).map f).app A x = x ≫ f :=
  (rfl)

/-- Lifting the values of the points functor of {lean}`X` to {lean}`Type (u + 1)` gives the
underlying presheaf of the fppf sheaf of points {lean}`pointsSheaf X`. Both are restrictions of the
functor represented by {lean}`X`, so the isomorphism is the identity. -/
noncomputable def pointsFunctorUliftIso (X : Over (Spec (CommRingCat.of R))) :
    (pointsFunctor R).obj X ⋙ uliftFunctor.{u + 1} ≅ (pointsSheaf X).obj :=
  Iso.refl _

/-- The components of {name}`pointsFunctorUliftIso` are the identity. -/
@[simp]
theorem pointsFunctorUliftIso_hom_app (X : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : (pointsFunctorUliftIso X).hom.app A = 𝟙 _ :=
  (rfl)

/-- The components of the inverse of {name}`pointsFunctorUliftIso` are the identity. -/
@[simp]
theorem pointsFunctorUliftIso_inv_app (X : Over (Spec (CommRingCat.of R)))
    (A : (CommAlgCat.{u} R)ᵒᵖᵒᵖ) : (pointsFunctorUliftIso X).inv.app A = 𝟙 _ :=
  (rfl)

variable (R)

/-- *LRS-schemes are determined by their points functors.* The LRS points functor is fully faithful:
a natural transformation between points functors comes from a unique morphism over
$`\operatorname{Spec} R`. After lifting values to {lean}`Type (u + 1)` it is the fully faithful
functor to fppf sheaves {name}`pointsSheafFunctor`, and lifting values is faithful. -/
noncomputable def fullyFaithfulPointsFunctor : (pointsFunctor R).FullyFaithful :=
  have : ((Functor.whiskeringRight (CommAlgCat.{u} R)ᵒᵖᵒᵖ _ _).obj uliftFunctor.{u + 1}).Faithful :=
    (fullyFaithfulULiftFunctor.whiskeringRight _).faithful
  Functor.FullyFaithful.ofCompFaithful
    (G := (Functor.whiskeringRight (CommAlgCat.{u} R)ᵒᵖᵒᵖ _ _).obj uliftFunctor.{u + 1})
    ((fullyFaithfulPointsSheafFunctor R).comp (fullyFaithfulSheafToPresheaf _ _))

/-- Natural transformations between LRS points functors come from morphisms over
$`\operatorname{Spec} R`. -/
instance pointsFunctor_full : (pointsFunctor R).Full :=
  (fullyFaithfulPointsFunctor R).full

/-- Morphisms of LRS-schemes over $`\operatorname{Spec} R` are determined by their action on points.
-/
instance pointsFunctor_faithful : (pointsFunctor R).Faithful :=
  (fullyFaithfulPointsFunctor R).faithful

/-- *The points functor preserves limits.* Limits in {forward_lean}`Over (Spec R)` are sent to
pointwise limits of presheaves: evaluated at an {lean}`R`-algebra $`A`, the points functor is the
corepresentable functor of $`\operatorname{Spec} A`, which preserves all limits. -/
instance pointsFunctor_preservesLimits : PreservesLimitsOfSize.{w', w} (pointsFunctor R) := by
  apply preservesLimits_of_evaluation
  intro A
  -- `pointsFunctor R` is `yoneda ⋙ (whiskeringLeft _ _ _).obj (algSpec _).op`, so evaluating it
  -- at `A` is, by definition, the corepresentable functor `coyoneda.obj (op (Spec A))`.
  change PreservesLimitsOfSize (coyoneda.obj (op ((algSpec (CommRingCat.of R)).obj A.unop)))
  infer_instance

/-- *Points of a relative spectrum.* The points functor of $`\operatorname{Spec} B` over
$`\operatorname{Spec} R` is the functor $`h_B` represented by $`B`, naturally in $`B`: points
$`\operatorname{Spec} A \longrightarrow \operatorname{Spec} B` over $`\operatorname{Spec} R` are
{lean}`R`-algebra homomorphisms $`B \longrightarrow A`, as {name}`algSpec` is fully faithful. -/
noncomputable def pointsFunctorAlgSpecIso :
    algSpec (CommRingCat.of R) ⋙ pointsFunctor R ≅ yoneda :=
  Functor.isoWhiskerLeft (algSpec (CommRingCat.of R))
      (Functor.isoWhiskerRight uliftYonedaIsoYoneda.{u}.symm _) ≪≫
    (algSpec.fullyFaithful (R := CommRingCat.of R)).compUliftYonedaCompWhiskeringLeft ≪≫
    uliftYonedaIsoYoneda.{u}

variable {R}

/-- Pointwise, {name}`pointsFunctorAlgSpecIso` sends a point
$`\operatorname{Spec} A \longrightarrow \operatorname{Spec} B` over $`\operatorname{Spec} R` to its
algebra homomorphism {lean}`B →ₐ[R] A`, computed by
{name (full := TauCeti.AlgebraicGeometry.algSpecHomEquivAlgHom)}`algSpecHomEquivAlgHom`. -/
theorem pointsFunctorAlgSpecIso_hom_app_app_apply (A B : CommAlgCat.{u} R)
    (x : (algSpec (CommRingCat.of R)).obj (op A) ⟶ (algSpec (CommRingCat.of R)).obj (op B)) :
    ((pointsFunctorAlgSpecIso R).hom.app (op B)).app (op (op A)) x =
      (_root_.CommAlgCat.ofHom
        (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R) B A x)).op := by
  apply (algSpec.fullyFaithful (R := CommRingCat.of R)).map_injective
  rw [AlgebraicGeometry.algSpec_map_algSpecHomEquivAlgHom]
  -- The components of `uliftYonedaIsoYoneda` are `Equiv.ulift` and those of
  -- `compUliftYonedaCompWhiskeringLeft` are `homEquiv.symm` conjugated by `Equiv.ulift`, so the
  -- `ULift` wrappers cancel and the left-hand side is definitionally `preimage x`.
  exact (algSpec.fullyFaithful (R := CommRingCat.of R)).map_preimage x

/-- Pointwise, the inverse of {name}`pointsFunctorAlgSpecIso` applies {name}`algSpec`. -/
theorem pointsFunctorAlgSpecIso_inv_app_app_apply (A B : CommAlgCat.{u} R) (φ : op A ⟶ op B) :
    ((pointsFunctorAlgSpecIso R).inv.app (op B)).app (op (op A)) φ =
      (algSpec (CommRingCat.of R)).map φ :=
  -- As for the hom lemma: the `ULift` wrappers of `uliftYonedaIsoYoneda` and
  -- `compUliftYonedaCompWhiskeringLeft` cancel, leaving `homEquiv φ = (algSpec _).map φ`.
  (rfl)

/-- *Points of an affine group scheme.* For a commutative Hopf {lean}`R`-algebra {lean}`H`, the
points functor of $`\operatorname{Spec} H` over $`\operatorname{Spec} R` is the presheaf
{lean}`CommHopfAlgCat.schemePointsPresheaf H`, which
{name}`CommHopfAlgCat.pointsPresheafIsoSchemePointsPresheaf` identifies with the presheaf of
convolution points {lean}`HopfAlgebra.pointsPresheaf H`. -/
theorem pointsFunctor_obj_hopfSpec (H : _root_.CommHopfAlgCat.{u} R) :
    (pointsFunctor R).obj ((hopfSpec (CommRingCat.of R)).obj (op H)).X =
      CommHopfAlgCat.schemePointsPresheaf H :=
  (rfl)

end TauCeti.CommAlgCat
