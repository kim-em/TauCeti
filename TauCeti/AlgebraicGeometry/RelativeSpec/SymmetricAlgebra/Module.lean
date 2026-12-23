/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GlobalSectionsSmul
public import TauCeti.AlgebraicGeometry.RelativeSpec.Contraction
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import TauCeti.CategoryTheory.Monoidal.Cartesian.SMulVAddDistrib
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar multiplication on $`\operatorname{Spec}_X(\operatorname{Sym} F)`

For a quasicoherent sheaf $`F` on a scheme $`X`, the points of
$`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` over a scheme
$`q : T \longrightarrow X` are the module maps $`F \longrightarrow q_* \mathcal{O}_T`
({forward_lean (ns := TauCeti.AlgebraicGeometry)}`relativeSpecSymmetricAlgebraHomEquiv`), and these
form a module over the ring $`\Gamma(T, \top)` of global functions on $`T`: a function $`c` acts by
composing with the pushforward of multiplication by $`c` on $`\mathcal{O}_T`. Pulling back along a
morphism over $`X` is semilinear for the pullback of functions, and the points of the affine line
$`\mathbb{A}^1_X = \mathbb{A}(\operatorname{PUnit}; X)` over $`T` are exactly the global functions
on $`T` ({name}`AlgebraicGeometry.AffineSpace.homAsOverRingEquiv`). By the Yoneda lemma this gives
the scalar multiplication $`\mathbb{A}^1_X \times_X \mathbb{V}(F) \longrightarrow \mathbb{V}(F)`
(Stacks Project, Tag 01M1, and EGA II, 1.7).

Together with the additive group structure of $`\mathbb{V}(F)`
({name}`TauCeti.AlgebraicGeometry.addGrpObjRelativeSpecSymmetricAlgebra`), this makes
$`\mathbb{V}(F)` a module scheme over the ring scheme $`\mathbb{A}^1_X`: the action is unital and
associative (Mathlib's {name}`CategoryTheory.ModObj` for the multiplicative monoid object
$`\mathbb{A}^1_X`), it distributes over the addition of $`\mathbb{A}^1_X` and over the addition of
$`\mathbb{V}(F)`, and the morphism $`\mathbb{V}(F) \longrightarrow \mathbb{V}(F')` induced by a map
$`F' \longrightarrow F` is $`\mathbb{A}^1_X`-linear.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraSMul` and
  {forward}`TauCeti.AlgebraicGeometry.modObjRelativeSpecSymmetricAlgebra`: the scalar multiplication
  $`\mathbb{A}^1_X \times_X \operatorname{Spec}_X(\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)`,
  an action of the monoid object $`\mathbb{A}^1_X`;
* {forward}`TauCeti.AlgebraicGeometry.gradedRelativeSpecSMul_gradedSymmetricAlgebra`: it is the
  contraction action of the affine line on the relative spectrum of the graded algebra
  $`\operatorname{Sym} F`, from which the action laws are inherited;
* {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraHomEquiv_lift_comp_smul`: the
  module map of a scalar multiple $`a \cdot t` is the module map of $`t` multiplied by the function
  $`a`, and
  {forward}`TauCeti.AlgebraicGeometry.relativeSpecSymmetricAlgebraPullbackHomEquiv_lift_comp_smul`:
  the same for linear functionals $`q^* F \longrightarrow \mathcal{O}_T`;
* {forward}`TauCeti.AlgebraicGeometry.lift_add_right_comp_relativeSpecSymmetricAlgebraSMul` and
  {forward}`TauCeti.AlgebraicGeometry.lift_add_left_comp_relativeSpecSymmetricAlgebraSMul`:
  distributivity over the addition of points and of scalars;
* {forward}`TauCeti.AlgebraicGeometry.isModHom_relativeSpec_map`: the morphism induced by
  $`F' \longrightarrow F` is $`\mathbb{A}^1_X`-linear;
* {forward}`TauCeti.AlgebraicGeometry.smulVAddDistribClass_relativeSpecSymmetricAlgebra` and
  {forward}`TauCeti.AlgebraicGeometry.smulVAddDistribClass_relativeSpecSymmetricAlgebra_map`:
  translation of $`\mathbb{V}(F)` on itself, and on $`\mathbb{V}(F')` through the morphism induced
  by $`F' \longrightarrow F`, distributes over the scalar multiplication
  ({name}`TauCeti.CategoryTheory.SMulVAddDistribClass`).

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
* A. Grothendieck, J. Dieudonné, _Éléments de géométrie algébrique II_, 1.7.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} (F : QuasicoherentSheaf X)

/-- The scalar multiplication
$`\mathbb{A}^1_X \times_X \operatorname{Spec}_X(\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)`:
the point of $`\operatorname{Spec}_X(\operatorname{Sym} F)` whose module map is the module map of
the second projection multiplied by the function given by the first projection. -/
def relativeSpecSymmetricAlgebraSMul :
    𝔸(PUnit.{u + 1}; X).asOver X ⊗ (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))) :=
  (relativeSpecSymmetricAlgebraHomEquiv F _).symm
    (relativeSpecSymmetricAlgebraHomEquiv F _ (snd _ _) ≫
      (Scheme.Modules.pushforward _).map (Scheme.Modules.globalSectionsSmul _
        (AffineSpace.homAsOverEquiv _ (fst _ _) .unit)))

/-- The module map of a morphism {lean}`f` into
$`\mathbb{A}^1_X \times_X \operatorname{Spec}_X(\operatorname{Sym} F)` followed by the scalar
multiplication is the module map of its second component multiplied by its first component. -/
lemma relativeSpecSymmetricAlgebraHomEquiv_comp_smul {T : Over X}
    (f : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X ⊗ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomEquiv F T (f ≫ relativeSpecSymmetricAlgebraSMul F) =
      relativeSpecSymmetricAlgebraHomEquiv F T (f ≫ snd _ _) ≫
        (Scheme.Modules.pushforward T.hom).map (Scheme.Modules.globalSectionsSmul _
          (AffineSpace.homAsOverEquiv T (f ≫ fst _ _) .unit)) := by
  rw [relativeSpecSymmetricAlgebraHomEquiv_comp, relativeSpecSymmetricAlgebraSMul,
    Equiv.apply_symm_apply, relativeSpecSymmetricAlgebraHomEquiv_comp,
    AffineSpace.homAsOverEquiv_comp]
  -- pulling back along `f` commutes with multiplication by the scalar component; associativity
  -- is applied by hand since these composites mix the `X.Modules` and `SheafOfModules` category
  -- instances, on which `rw [Category.assoc]` cannot build its motive
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Scheme.Hom.globalSectionsSmul_pushforwardStructureAlgebraMap f.left (Over.w f) _)).trans
      (Category.assoc _ _ _).symm)

/-- *Scalar multiples of points of $`\operatorname{Spec}_X(\operatorname{Sym} F)`.* For a scheme
$`q : T \longrightarrow X` over {lean}`X`, a function $`a : T \longrightarrow \mathbb{A}^1_X` and a
point $`t : T \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F)`, the module map
$`F \longrightarrow q_* \mathcal{O}_T` of the scalar multiple $`a \cdot t` is that of {lean}`t`
composed with the pushforward of multiplication by {lean}`a` on $`\mathcal{O}_T`. -/
lemma relativeSpecSymmetricAlgebraHomEquiv_lift_comp_smul {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraHomEquiv F T (lift a t ≫ relativeSpecSymmetricAlgebraSMul F) =
      relativeSpecSymmetricAlgebraHomEquiv F T t ≫
        (Scheme.Modules.pushforward T.hom).map (Scheme.Modules.globalSectionsSmul _
          (AffineSpace.homAsOverEquiv T a .unit)) := by
  rw [relativeSpecSymmetricAlgebraHomEquiv_comp_smul, lift_fst, lift_snd]

/-- *Scalar multiples of points of $`\operatorname{Spec}_X(\operatorname{Sym} F)` as linear
functionals.* The linear functional $`q^* F \longrightarrow \mathcal{O}_T` of the scalar multiple
$`a \cdot t` is that of {lean}`t` followed by multiplication by {lean}`a` on $`\mathcal{O}_T`. -/
lemma relativeSpecSymmetricAlgebraPullbackHomEquiv_lift_comp_smul {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv F T
        (lift a t ≫ relativeSpecSymmetricAlgebraSMul F) =
      relativeSpecSymmetricAlgebraPullbackHomEquiv F T t ≫
        Scheme.Modules.globalSectionsSmul _ (AffineSpace.homAsOverEquiv T a .unit) := by
  rw [relativeSpecSymmetricAlgebraPullbackHomEquiv_apply,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_apply,
    relativeSpecSymmetricAlgebraHomEquiv_lift_comp_smul]
  exact Adjunction.homEquiv_naturality_right_symm _ _ _

/-- *The scalar multiplication of $`\operatorname{Spec}_X(\operatorname{Sym} F)` is a contraction.*
The scalar multiplication {lean}`relativeSpecSymmetricAlgebraSMul F` is the contraction action
{name}`gradedRelativeSpecSMul` of the affine line on the relative spectrum of the graded algebra
$`\operatorname{Sym} F = \bigoplus_n \operatorname{Sym}^n F`, which multiplies functions of degree
$`n` by the $`n`-th power of the scalar.
-/
@[simp]
theorem gradedRelativeSpecSMul_gradedSymmetricAlgebra :
    gradedRelativeSpecSMul ((gradedSymmetricAlgebra X).obj F) =
      relativeSpecSymmetricAlgebraSMul F := by
  apply relativeSpecHomIso_hom_app_app_injective
  rw [relativeSpecHomIso_hom_app_app_gradedRelativeSpecSMul]
  refine CommMon.hom_ext _ _
    (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra_hom_ext fun n ↦ ?_)
  refine (GradedQuasicoherentAlgebra.ιTotal_scaleHom _ _ _ _ n).trans ?_
  -- Both algebra maps extend module maps `F ⟶ q_* 𝒪`, and scaling the module map by `c` scales
  -- the extended algebra map by `cⁿ` in degree `n`. The composites mix the `X.Modules` and
  -- `SheafOfModules` category instances, on which `rw` cannot build its motive, so the
  -- equations are applied as terms.
  have h₁ := relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift (F := F)
    (snd (𝔸(PUnit.{u + 1}; X).asOver X) _)
  have h₂ := relativeSpecHomIso_hom_app_app_eq_symmetricAlgebraLift
    (relativeSpecSymmetricAlgebraSMul F)
  have h₃ : relativeSpecSymmetricAlgebraHomEquiv F _ (relativeSpecSymmetricAlgebraSMul F) =
      relativeSpecSymmetricAlgebraHomEquiv F _ (snd _ _) ≫
        (Scheme.Modules.pushforward _).map (Scheme.Modules.globalSectionsSmul _
          (AffineSpace.homAsOverEquiv _ (fst _ _) .unit)) := by
    rw [relativeSpecSymmetricAlgebraSMul, Equiv.apply_symm_apply]
  exact (congrArg (fun ψ ↦ GradedQuasicoherentAlgebra.ιTotal _ n ≫ ψ.hom.hom ≫ _) h₁).trans
    ((ιTotal_symmetricAlgebraLift_comp_globalSectionsSmul _ _ _ n).symm.trans
      (congrArg (fun ψ ↦ GradedQuasicoherentAlgebra.ιTotal _ n ≫ ψ.hom.hom)
        (h₂.trans (congrArg (symmetricAlgebraLift (B := _)) h₃)).symm))

/-- *$`\operatorname{Spec}_X(\operatorname{Sym} F)` is a module over the affine line.* Its scalar
multiplication {name}`relativeSpecSymmetricAlgebraSMul` is an action of the multiplicative monoid
object $`\mathbb{A}^1_X` of {lean}`Over X`: it is the contraction action of the graded algebra
$`\operatorname{Sym} F` ({name}`gradedRelativeSpecSMul_gradedSymmetricAlgebra`). -/
instance modObjRelativeSpecSymmetricAlgebra :
    ModObj (𝔸(PUnit.{u + 1}; X).asOver X) ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :=
  modObjGradedRelativeSpec ((gradedSymmetricAlgebra X).obj F)

-- Not a `simp` lemma: `simp` proves it through `smul_gradedRelativeSpec` and
-- `gradedRelativeSpecSMul_gradedSymmetricAlgebra`.
/-- The action of $`\mathbb{A}^1_X` on $`\operatorname{Spec}_X(\operatorname{Sym} F)` is
{name}`relativeSpecSymmetricAlgebraSMul`. -/
lemma smul_relativeSpecSymmetricAlgebra :
    γ[𝔸(PUnit.{u + 1}; X).asOver X, (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))] =
      relativeSpecSymmetricAlgebraSMul F :=
  gradedRelativeSpecSMul_gradedSymmetricAlgebra F

open scoped AddMonObj

/-- The scalar multiplication of $`\operatorname{Spec}_X(\operatorname{Sym} F)` distributes over the
addition of points: $`a \cdot (t_1 + t_2) = a \cdot t_1 + a \cdot t_2`. -/
lemma lift_add_right_comp_relativeSpecSymmetricAlgebraSMul {T : Over X}
    (a : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (t₁ t₂ : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    lift a (t₁ + t₂) ≫ relativeSpecSymmetricAlgebraSMul F =
      lift a t₁ ≫ relativeSpecSymmetricAlgebraSMul F +
        lift a t₂ ≫ relativeSpecSymmetricAlgebraSMul F := by
  apply (relativeSpecSymmetricAlgebraHomEquiv F T).injective
  simp only [relativeSpecSymmetricAlgebraHomEquiv_add,
    relativeSpecSymmetricAlgebraHomEquiv_lift_comp_smul]
  exact Preadditive.add_comp (C := X.Modules) _ _ _ _ _ _

/-- The scalar multiplication of $`\operatorname{Spec}_X(\operatorname{Sym} F)` distributes over the
addition of scalars: $`(a_1 + a_2) \cdot t = a_1 \cdot t + a_2 \cdot t`. -/
lemma lift_add_left_comp_relativeSpecSymmetricAlgebraSMul {T : Over X}
    (a₁ a₂ : T ⟶ 𝔸(PUnit.{u + 1}; X).asOver X)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :
    lift (a₁ + a₂) t ≫ relativeSpecSymmetricAlgebraSMul F =
      lift a₁ t ≫ relativeSpecSymmetricAlgebraSMul F +
        lift a₂ t ≫ relativeSpecSymmetricAlgebraSMul F := by
  apply (relativeSpecSymmetricAlgebraHomEquiv F T).injective
  simp only [relativeSpecSymmetricAlgebraHomEquiv_add,
    relativeSpecSymmetricAlgebraHomEquiv_lift_comp_smul, AffineSpace.homAsOverEquiv_add,
    Pi.add_apply, Scheme.Modules.globalSectionsSmul_add, (Scheme.Modules.pushforward T.hom).map_add]
  exact Preadditive.comp_add (C := X.Modules) _ _ _ _ _ _

/-- *Morphisms of linear schemes are linear.* For a map $`a : F' \longrightarrow F` of quasicoherent
sheaves, the induced morphism
$`\operatorname{Spec}_X(\operatorname{Sym} F) \longrightarrow \operatorname{Spec}_X(\operatorname{Sym} F')`
commutes with the scalar multiplications by $`\mathbb{A}^1_X`. -/
instance isModHom_relativeSpec_map {F' F : QuasicoherentSheaf X} (a : F' ⟶ F) :
    IsModHom (𝔸(PUnit.{u + 1}; X).asOver X) ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map ((symmetricAlgebra X).map a).op)) :=
  isModHom_relativeSpec_map_toQuasicoherentAlgebra_map _ ((gradedSymmetricAlgebra X).map a)

section Linear

open TauCeti.CategoryTheory

attribute [local instance] AddModObj.regular in
/-- *Translation on a linear scheme is a morphism of cones.* The action of the group scheme
$`\mathbb{V}(F) = \operatorname{Spec}_X(\operatorname{Sym} F)` on itself by addition distributes
over the scalar multiplication by the affine line $`\mathbb{A}^1_X`:
$`c \cdot (e + e') = c \cdot e + c \cdot e'`. -/
instance smulVAddDistribClass_relativeSpecSymmetricAlgebra (F : QuasicoherentSheaf X) :
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F)))) :=
  (smulVAddDistribClass_regular_iff _ _).2 fun _ c e e' ↦ by
    simpa only [Hom.smul_def, smul_relativeSpecSymmetricAlgebra] using
      lift_add_right_comp_relativeSpecSymmetricAlgebraSMul F c e e'

/-- *Vector bundles act on abelian cones through linear maps.* For a map $`a : G \longrightarrow F`
of quasicoherent sheaves, the linear scheme $`\mathbb{V}(F)` acts on $`\mathbb{V}(G)` by translation
through the induced homomorphism $`\mathbb{V}(F) \longrightarrow \mathbb{V}(G)`, and this action is
a morphism of cones. -/
theorem smulVAddDistribClass_relativeSpecSymmetricAlgebra_map {G F : QuasicoherentSheaf X}
    (a : G ⟶ F) :
    letI := AddModObj.regular ((MorphismProperty.Over.forget _ _ X).obj
      ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))))
    letI := AddMod.scalarRestriction ((MorphismProperty.Over.forget _ _ X).map
      ((relativeSpec X).map ((symmetricAlgebra X).map a).op))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))))
    SMulVAddDistribClass (𝔸(PUnit.{u + 1}; X).asOver X)
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj F))))
      ((MorphismProperty.Over.forget _ _ X).obj
        ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G)))) :=
  letI := AddModObj.regular ((MorphismProperty.Over.forget _ _ X).obj
    ((relativeSpec X).obj (op ((symmetricAlgebra X).obj G))))
  SMulVAddDistribClass.scalarRestriction _

end Linear

end

end TauCeti.AlgebraicGeometry
