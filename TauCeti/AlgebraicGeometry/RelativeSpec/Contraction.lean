/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.AffineSpace.Ring
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Scaling
public import TauCeti.AlgebraicGeometry.RelativeSpec.UniversalProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# The contraction action on the relative spectrum of a graded algebra

Let $`A = (A_n)_n` be a graded quasicoherent algebra on a scheme $`X`. The relative spectrum
$`C = \operatorname{Spec}_X(\bigoplus_n A_n)` carries an action of the multiplicative monoid of the
affine line $`\mathbb{A}^1_X = \mathbb{A}(\operatorname{PUnit}; X)`, the _contraction_: a point
$`t : T \longrightarrow C` over $`X` pulls back regular functions along an algebra map
$`\bigoplus_n A_n \longrightarrow q_* \mathcal{O}_T`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecHomIso`), and for a function
$`c : T \longrightarrow \mathbb{A}^1_X` the point $`c \cdot t` is the one whose algebra map is
multiplied by $`c^n` on the summand $`A_n`
({name (full := TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.scaleHom)}`GradedQuasicoherentAlgebra.scaleHom`).
On an affine open $`\operatorname{Spec} R` of $`X` this is the coaction
$`\bigoplus_n A_n \to R[t] \otimes_R \bigoplus_n A_n`, $`a \mapsto t^n \otimes a` for $`a` of degree
$`n`. When $`A` is a cone algebra, $`C` is a cone in the sense of Fulton and of Behrend–Fantechi,
and this is its $`\mathbb{A}^1`-action.

By the Yoneda lemma the contraction is a morphism $`\mathbb{A}^1_X \times_X C \longrightarrow C`
over $`X`
({forward (full := TauCeti.AlgebraicGeometry.gradedRelativeSpecSMul)}`gradedRelativeSpecSMul`), an
action of the monoid object $`\mathbb{A}^1_X` of {name}`CategoryTheory.Over` $`X` (Mathlib's
{name}`CategoryTheory.ModObj`). Morphisms of graded algebras induce equivariant morphisms of
relative spectra.

When the unit $`\mathcal{O}_X \longrightarrow A_0` is an isomorphism, for instance for a cone
algebra, $`C` has a _vertex_ $`X \longrightarrow C` over $`X`
({forward (full := TauCeti.AlgebraicGeometry.gradedRelativeSpecVertex)}`gradedRelativeSpecVertex`),
the relative spectrum of the augmentation $`\bigoplus_n A_n \longrightarrow A_0 = \mathcal{O}_X`.
Contracting any point by $`0` lands on the vertex, the vertex is fixed by the action, and morphisms
of graded algebras preserve vertices. For $`A = \operatorname{Sym} F` the contraction is the scalar
multiplication of the linear scheme $`\operatorname{Spec}_X(\operatorname{Sym} F)` and the vertex is
its zero section
({name (scope := "TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module")}`TauCeti.AlgebraicGeometry.gradedRelativeSpecSMul_gradedSymmetricAlgebra`
and
{name (scope := "TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Grading")}`TauCeti.AlgebraicGeometry.gradedRelativeSpecVertex_gradedSymmetricAlgebra`,
proved where the linear structure is available).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.gradedRelativeSpecSMul`: the contraction
  $`\mathbb{A}^1_X \times_X \operatorname{Spec}_X(\bigoplus_n A_n) \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)`,
  characterized on points by
  {forward (full := TauCeti.AlgebraicGeometry.relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul)}`relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul`;
* {forward}`TauCeti.AlgebraicGeometry.modObjGradedRelativeSpec`: it is an action of the monoid
  object $`\mathbb{A}^1_X`;
* {forward}`TauCeti.AlgebraicGeometry.isModHom_relativeSpec_map_toQuasicoherentAlgebra_map`:
  morphisms of graded algebras induce equivariant morphisms;
* {forward}`TauCeti.AlgebraicGeometry.gradedRelativeSpecVertex`: the vertex, characterized on points
  by
  {forward (full := TauCeti.AlgebraicGeometry.relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecVertex)}`relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecVertex`;
* {forward}`TauCeti.AlgebraicGeometry.lift_zero_comp_gradedRelativeSpecSMul`: $`0 \cdot t` is the
  vertex;
* {forward}`TauCeti.AlgebraicGeometry.lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul`:
  the vertex is fixed by the action;
* {forward}`TauCeti.AlgebraicGeometry.gradedRelativeSpecVertex_comp_relativeSpec_map`: morphisms of
  graded algebras preserve vertices.

## References

* W. Fulton, _Intersection Theory_, 2nd ed., Appendix B.5 (cones).
* K. Behrend and B. Fantechi, _The intrinsic normal cone_, Invent. Math. 128 (1997), §1.
* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1), for the linear case.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

universe u

noncomputable section

variable {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X)

/-- *The contraction action.* The morphism
$`\mathbb{A}^1_X \times_X \operatorname{Spec}_X(\bigoplus_n A_n) \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)`
over {lean}`X` whose algebra map is that of the second projection multiplied by $`c^n` on the
summand $`A_n`, where $`c` is the function given by the first projection. -/
def gradedRelativeSpecSMul :
    𝔸(PUnit.{u + 1}; X).asOver X ⊗ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))) :=
  ((relativeSpecHomIso X).inv.app _).app _
    (scaleHom A _ (((relativeSpecHomIso X).hom.app _).app _ (snd _ _))
      (AffineSpace.homAsOverEquiv _ (fst _ _) .unit))

/-- The algebra map of the contraction is the scaled algebra map of the second projection. -/
theorem relativeSpecHomIso_hom_app_app_gradedRelativeSpecSMul :
    ((relativeSpecHomIso X).hom.app _).app _ (gradedRelativeSpecSMul A) =
      scaleHom A _ (((relativeSpecHomIso X).hom.app _).app _ (snd _ _))
        (AffineSpace.homAsOverEquiv _ (fst _ _) .unit) :=
  relativeSpecHomIso_hom_app_app_inv_app_app _ _ _

/-- The algebra map of a morphism {lean}`f` into
$`\mathbb{A}^1_X \times_X \operatorname{Spec}_X(\bigoplus_n A_n)` followed by the contraction is the
algebra map of its second component scaled by its first component. -/
theorem relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecSMul {T : Over X}
    (f : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X ⊗ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) :
    ((relativeSpecHomIso X).hom.app _).app (op T) (f ≫ gradedRelativeSpecSMul A) =
      scaleHom A T.hom (((relativeSpecHomIso X).hom.app _).app (op T) (f ≫ snd _ _))
        (AffineSpace.homAsOverEquiv T (f ≫ fst _ _) .unit) := by
  rw [relativeSpecHomIso_hom_app_app_comp, relativeSpecHomIso_hom_app_app_gradedRelativeSpecSMul]
  refine (scaleHom_comp_pushforwardStructureAlgebraMap A _ _ _ f.left (Over.w f)).trans ?_
  exact congrArg₂ (scaleHom A T.hom) (relativeSpecHomIso_hom_app_app_comp _ f (snd _ _)).symm
    (AffineSpace.homAsOverEquiv_comp f (fst _ _) .unit).symm

open scoped CommRingObj in
/-- *$`\operatorname{Spec}_X(\bigoplus_n A_n)` is acted on by the affine line.* The contraction
{name}`gradedRelativeSpecSMul` is an action of the multiplicative monoid object $`\mathbb{A}^1_X` of
{lean}`Over X`. -/
instance modObjGradedRelativeSpec :
    ModObj (𝔸(PUnit.{u + 1}; X).asOver X) ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) where
  smul := gradedRelativeSpecSMul A
  one_smul := by
    dsimp only [selfLeftAction_actionHomLeft, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso]
    apply relativeSpecHomIso_hom_app_app_injective
    -- the scalar component of `η ▷ Spec_X (⨁ₙ Aₙ)` is the function `1`
    have h : fst (𝟙_ (Over X)) ((MorphismProperty.Over.forget _ _ X).obj
          ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) ≫
        η[𝔸(PUnit.{u + 1}; X).asOver X] = 1 := by
      rw [Hom.one_def, toUnit_unique (fst _ _) (toUnit _)]
    rw [relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecSMul, whiskerRight_fst,
      whiskerRight_snd, h, AffineSpace.homAsOverEquiv_one, Pi.one_apply, leftUnitor_hom]
    exact scaleHom_one A _ _
  mul_smul := by
    dsimp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionObj, selfLeftAction_actionAssocIso]
    apply relativeSpecHomIso_hom_app_app_injective
    -- the scalar component of `μ ▷ Spec_X (⨁ₙ Aₙ)` is the product of the two scalar components
    have h : fst (𝔸(PUnit.{u + 1}; X).asOver X ⊗ 𝔸(PUnit.{u + 1}; X).asOver X)
          ((MorphismProperty.Over.forget _ _ X).obj
            ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) ≫
        μ[𝔸(PUnit.{u + 1}; X).asOver X] =
          fst _ _ ≫ fst _ _ * fst _ _ ≫ snd _ _ := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
    simp only [← Category.assoc, relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecSMul]
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_snd]
    simp only [← Category.assoc, relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecSMul]
    simp only [Category.assoc, whiskerLeft_fst, associator_hom_fst, associator_hom_snd_fst,
      associator_hom_snd_snd, h, AffineSpace.homAsOverEquiv_mul, Pi.mul_apply]
    exact (scaleHom_scaleHom A _ _ _ _).symm

/-- The action of $`\mathbb{A}^1_X` on $`\operatorname{Spec}_X(\bigoplus_n A_n)` is
{name}`gradedRelativeSpecSMul`. -/
@[simp]
lemma smul_gradedRelativeSpec :
    γ[𝔸(PUnit.{u + 1}; X).asOver X, (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))] =
      gradedRelativeSpecSMul A :=
  (rfl)

/-- *Contracting points.* For a scheme $`q : T \longrightarrow X` over {lean}`X`, a function
$`a : T \longrightarrow \mathbb{A}^1_X` and a point
$`t : T \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)`, the algebra map of $`a \cdot t` is
that of {lean}`t` multiplied by $`a^n` on the summand $`A_n`. -/
theorem relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) :
    ((relativeSpecHomIso X).hom.app _).app (op T) (lift a t ≫ gradedRelativeSpecSMul A) =
      scaleHom A T.hom (((relativeSpecHomIso X).hom.app _).app (op T) t)
        (AffineSpace.homAsOverEquiv T a .unit) := by
  rw [relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecSMul, lift_fst, lift_snd]

/-- *Morphisms of graded algebras are equivariant.* For a morphism $`f : A \longrightarrow A'` of
graded quasicoherent algebras, the induced morphism
$`\operatorname{Spec}_X(\bigoplus_n A'_n) \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)`
commutes with the contractions. -/
instance isModHom_relativeSpec_map_toQuasicoherentAlgebra_map {A' : GradedQuasicoherentAlgebra X}
    (f : A ⟶ A') :
    IsModHom (𝔸(PUnit.{u + 1}; X).asOver X) ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map (toQuasicoherentAlgebra.map f).op)) where
  smul_hom := by
    dsimp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj]
    rw [smul_gradedRelativeSpec, smul_gradedRelativeSpec]
    apply relativeSpecHomIso_hom_app_app_injective
    rw [relativeSpecHomIso_hom_app_app_comp_relativeSpec_map,
      relativeSpecHomIso_hom_app_app_gradedRelativeSpecSMul,
      relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecSMul, whiskerLeft_fst,
      whiskerLeft_snd, relativeSpecHomIso_hom_app_app_comp_relativeSpec_map]
    exact toQuasicoherentAlgebra_map_comp_scaleHom A _ _ f _

section Vertex

variable [IsIso A.obj.toMon.one]

/-- *The vertex.* If the unit $`\mathcal{O}_X \longrightarrow A_0` is an isomorphism, the section
$`X \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)` over {lean}`X` given by the augmentation
$`\bigoplus_n A_n \longrightarrow A_0 = \mathcal{O}_X`, which kills every summand of positive
degree. -/
def gradedRelativeSpecVertex : 𝟙_ (Over X) ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A))) :=
  ((relativeSpecHomIso X).inv.app _).app _
    (augmentation A (𝟙_ (Over X)).hom.pushforwardStructureAlgebra)

-- Not a `simp` lemma: `simp` rewrites `op (𝟙_ (Over X))` in the left-hand side to the tensor
-- unit of `(Over X)ᵒᵖ`, so the left-hand side is not in simp-normal form.
/-- The algebra map of the vertex is the augmentation. -/
theorem relativeSpecHomIso_hom_app_app_gradedRelativeSpecVertex :
    ((relativeSpecHomIso X).hom.app _).app _ (gradedRelativeSpecVertex A) =
      augmentation A (𝟙_ (Over X)).hom.pushforwardStructureAlgebra :=
  relativeSpecHomIso_hom_app_app_inv_app_app _ _ _

/-- For a scheme $`q : T \longrightarrow X` over {lean}`X`, the algebra map of the point
$`T \longrightarrow X \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)` through the vertex is
the augmentation $`\bigoplus_n A_n \longrightarrow q_* \mathcal{O}_T`. -/
theorem relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecVertex {T : Over X}
    (g : T ⟶ 𝟙_ (Over X)) :
    ((relativeSpecHomIso X).hom.app _).app (op T) (g ≫ gradedRelativeSpecVertex A) =
      augmentation A T.hom.pushforwardStructureAlgebra := by
  rw [relativeSpecHomIso_hom_app_app_comp]
  exact (congrArg (· ≫ _) (relativeSpecHomIso_hom_app_app_gradedRelativeSpecVertex A)).trans
    (augmentation_comp A _)

open scoped CommRingObj in
/-- *Contracting by zero gives the vertex.* For every point
$`t : T \longrightarrow \operatorname{Spec}_X(\bigoplus_n A_n)`, the point $`0 \cdot t` factors
through the vertex. -/
@[simp]
theorem lift_zero_comp_gradedRelativeSpecSMul {T : Over X}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op (toQuasicoherentAlgebra.obj A)))) :
    lift 0 t ≫ gradedRelativeSpecSMul A = toUnit T ≫ gradedRelativeSpecVertex A := by
  apply relativeSpecHomIso_hom_app_app_injective
  have h : AffineSpace.homAsOverEquiv T (0 : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) .unit = 0 := by
    rw [← AffineSpace.homAsOverRingEquiv_apply, map_zero, Pi.zero_apply]
  rw [relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul, h,
    relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecVertex]
  exact scaleHom_zero A _ _

/-- *The vertex is fixed by the contraction.* -/
@[simp]
theorem lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X) :
    lift a (toUnit T ≫ gradedRelativeSpecVertex A) ≫ gradedRelativeSpecSMul A =
      toUnit T ≫ gradedRelativeSpecVertex A := by
  apply relativeSpecHomIso_hom_app_app_injective
  rw [relativeSpecHomIso_hom_app_app_lift_comp_gradedRelativeSpecSMul,
    relativeSpecHomIso_hom_app_app_comp_gradedRelativeSpecVertex]
  exact scaleHom_augmentation A _ _

/-- *Morphisms of graded algebras preserve vertices.* -/
@[reassoc (attr := simp)]
theorem gradedRelativeSpecVertex_comp_relativeSpec_map {A' : GradedQuasicoherentAlgebra X}
    [IsIso A'.obj.toMon.one] (f : A ⟶ A') :
    gradedRelativeSpecVertex A' ≫ (MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map (toQuasicoherentAlgebra.map f).op) = gradedRelativeSpecVertex A := by
  apply relativeSpecHomIso_hom_app_app_injective
  rw [relativeSpecHomIso_hom_app_app_comp_relativeSpec_map,
    relativeSpecHomIso_hom_app_app_gradedRelativeSpecVertex,
    relativeSpecHomIso_hom_app_app_gradedRelativeSpecVertex]
  exact toQuasicoherentAlgebra_map_comp_augmentation A f

end Vertex

end

end TauCeti.AlgebraicGeometry
