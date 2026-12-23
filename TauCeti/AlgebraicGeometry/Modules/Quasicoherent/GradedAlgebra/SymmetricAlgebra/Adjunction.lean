/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.GradedMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The universal property of the graded symmetric algebra

For a quasicoherent sheaf $`F` on a scheme $`X` and a graded quasicoherent algebra
$`A = \bigoplus_n A_n`, a morphism of quasicoherent sheaves $`\varphi : F \longrightarrow A_1`
extends uniquely to a morphism of graded quasicoherent algebras
$`\operatorname{Sym} F \longrightarrow A`. In other words, the graded symmetric algebra functor is
left adjoint to the degree-one functor:

{forward_lean (ns := TauCeti.AlgebraicGeometry)}`(gradedSymmetricAlgebraAdjunction X : gradedSymmetricAlgebra X ⊣ GradedQuasicoherentAlgebra.degreeOne)`.

Its counit $`\operatorname{Sym} A_1 \longrightarrow A` extends the identity of $`A_1`
({forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraAdjunction_counit_app)}`gradedSymmetricAlgebraAdjunction_counit_app`).
Its unit is the identification $`F \cong \operatorname{Sym}^1 F`
({forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraAdjunction_unit)}`gradedSymmetricAlgebraAdjunction_unit`),
an isomorphism, matching the fact that
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`gradedSymmetricAlgebra X` is fully faithful: it
identifies quasicoherent sheaves with its essential image, the graded quasicoherent algebras freely
generated in degree one. Under graded relative $`\operatorname{Spec}` these are the coordinate
algebras of the linear schemes $`\operatorname{Spec}_X \operatorname{Sym} F` over $`X`.

The extension $`\operatorname{Sym}^n F \longrightarrow A_n` is built over each open $`U` from the
universal property of the symmetric algebra of the $`\Gamma(X, U)`-module $`\Gamma(F, U)`, with
values in the graded ring $`\bigoplus n, \Gamma(A_n, U)` of sections of $`A`, and then sheafified
({name}`TauCeti.SheafOfModules.symmetricPowerLift`); its compatibility with the unit and the
multiplication is checked on sections and transported along the monoidal sheafification adjunction.
Uniqueness holds because $`\operatorname{Sym} F` is generated in degree one
({name (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_hom_ext)}`gradedSymmetricAlgebra_hom_ext`).

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraLift`: the morphism
  $`\operatorname{Sym} F \longrightarrow A` of graded quasicoherent algebras extending
  $`\varphi : F \longrightarrow A_1`, characterized by
  {forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift)}`gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift`,
  and natural on both sides
  ({forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraLift_comp)}`gradedSymmetricAlgebraLift_comp`,
  {forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_map_comp_lift)}`gradedSymmetricAlgebra_map_comp_lift`);
* {forward}`TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraAdjunction`: the adjunction
  {forward_lean (ns := TauCeti.AlgebraicGeometry)}`gradedSymmetricAlgebra X ⊣ GradedQuasicoherentAlgebra.degreeOne`,
  whose unit is the identification $`F \cong \operatorname{Sym}^1 F`
  ({forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraAdjunction_unit)}`gradedSymmetricAlgebraAdjunction_unit`)
  and whose counit $`\operatorname{Sym} A_1 \longrightarrow A` extends the identity of $`A_1`
  ({forward (full := TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraAdjunction_counit_app)}`gradedSymmetricAlgebraAdjunction_counit_app`).

## References

* The Stacks Project, [Tag 01M1](https://stacks.math.columbia.edu/tag/01M1).
-/

public section

open CategoryTheory MonoidalCategory Opposite DirectSum

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry CategoryTheory.CommMon GradedQuasicoherentAlgebra

universe u

noncomputable section

section Sections

/-! ### The extension on sections -/

variable {X : Scheme.{u}} {F : X.Modules} {A : CommMon (GradedObject ℕ X.Modules)}

/-- Over an open {lean}`U`, the algebra map
$`\operatorname{Sym} \Gamma(F, U) \to \bigoplus n, \Gamma(A_n, U)` extending the sections
$`\Gamma(F, U) \to \Gamma(A_1, U)` of {lean}`φ` into degree one. -/
private def sectionsLift (φ : F ⟶ A.X 1) (U : X.Opens) :
    SymmetricAlgebra Γ(X, U) (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U))
      →ₐ[Γ(X, U)] ⨁ n, Γ(A.X n, U) :=
  SymmetricAlgebra.lift ((DirectSum.lof Γ(X, U) ℕ (fun n ↦ Γ(A.X n, U)) 1) ∘ₗ
    ((Scheme.Modules.sectionsFunctor U).map φ).hom)

private lemma sectionsLift_ι (φ : F ⟶ A.X 1) (U : X.Opens)
    (m : PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)) :
    sectionsLift φ U (SymmetricAlgebra.ι _ _ m) =
      DirectSum.of (fun n ↦ Γ(A.X n, U)) 1 (φ.app U m) :=
  SymmetricAlgebra.lift_ι_apply _ m

/-- The degree-{lean}`n` part $`\operatorname{Sym}^n \Gamma(F, U) \to \Gamma(A_n, U)` of the
extension on sections. -/
private def presheafLiftApp (φ : F ⟶ A.X 1) (n : ℕ) (U : X.Opens) :
    (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)).symmetricPower n ⟶
      (Scheme.Modules.sectionsFunctor U).obj (A.X n) :=
  ConcreteCategory.ofHom (C := ModuleCat (X.presheaf.obj (op U)))
    (DirectSum.component (X.presheaf.obj (op U)) ℕ (fun n ↦ Γ(A.X n, U)) n ∘ₗ
    (sectionsLift φ U).toLinearMap ∘ₗ
      (SymmetricAlgebra.homogeneousSubmodule Γ(X, U)
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)) n).subtype)

private lemma presheafLiftApp_apply (φ : F ⟶ A.X 1) (n : ℕ) (U : X.Opens)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)).symmetricPower n) :
    presheafLiftApp φ n U x = sectionsLift φ U x.val n :=
  (rfl)

/-- The extension on sections commutes with restriction. -/
private lemma sectionsLift_restrict (φ : F ⟶ A.X 1) {U V : X.Opens} (f : V ⟶ U) :
    (sectionsLift φ V : SymmetricAlgebra Γ(X, V)
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op V)) →+* _).comp
      (SymmetricAlgebra.mapₛₗ
        ((ModuleCat.semilinearMapAddEquiv (X.presheaf.map f.op).hom _ _).symm
          (PresheafOfModulesOfCommRing.map (R := X.presheaf) F.val f.op))) =
      (A.restrictGradedSections f).comp (sectionsLift φ U : SymmetricAlgebra Γ(X, U)
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val (op U)) →+* _) := by
  refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r ↦ ?_) fun m ↦ ?_
  · simp
  · simp only [RingHom.comp_apply, SymmetricAlgebra.mapₛₗ_ι]
    -- The restricted generator lives in the sections over `V` written through the semilinear
    -- restriction map; `sectionsLift_ι` sees them only up to unfolding that map.
    erw [sectionsLift_ι, sectionsLift_ι, restrictGradedSections_of]
    exact congrArg _ (PresheafOfModules.naturality_apply φ.val f.op m)

/-- The degree-{lean}`n` part of the extension, as a morphism of presheaves of modules
$`\operatorname{Sym}^n F \longrightarrow A_n` of underlying presheaves out of the presheaf symmetric
power. -/
private def presheafLift (φ : F ⟶ A.X 1) (n : ℕ) :
    (PresheafOfModulesOfCommRing.symmetricPower (R := X.presheaf) n).obj F.val ⟶ (A.X n).val :=
  PresheafOfModulesOfCommRing.homMk (fun U ↦ presheafLiftApp φ n U.unop)
    (fun {U V} f ↦ by
      ext x
      -- Restriction of scalars and the sections of the presheaves are `rfl`-wrappers that `rw`
      -- does not see through.
      erw [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply, ModuleCat.comp_apply,
        presheafLiftApp_apply, presheafLiftApp_apply,
        PresheafOfModulesOfCommRing.coe_symmetricPower_obj_map_apply]
      exact (congrArg (· n) (RingHom.congr_fun (sectionsLift_restrict φ f.unop) x.val)).trans
        (A.restrictGradedSections_apply f.unop _ n))

private lemma presheafLift_app_apply (φ : F ⟶ A.X 1) (n : ℕ) (U : X.Opensᵒᵖ)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val U).symmetricPower n) :
    (presheafLift φ n).app U x = sectionsLift φ U.unop x.val n :=
  (rfl)

variable (X) in
/-- The inclusion of $`\mathcal{O}_X`-modules into presheaves of modules over the commutative
structure presheaf, the form in which its lax monoidal structure is used here. -/
private abbrev forgetPresheaf : X.Modules ⥤ PresheafOfModulesOfCommRing.{u} X.presheaf :=
  SheafOfModules.forget _

private instance : (forgetPresheaf X).LaxMonoidal :=
  TauCeti.SheafOfModules.forgetLaxMonoidal X.sheaf

/-- On a pure tensor $`x \otimes y` of sections over {lean}`U`, the tensor product of the
degree-{lean}`i` and degree-{lean}`j` parts of the extension, followed by the multiplication of
{lean}`A`, is the multiplication of {lean}`A` applied to the tensor product of the homogeneous
components of the images of {lean}`x` and {lean}`y` (their product in the graded ring of sections,
by {name}`sections_gMul_def`). -/
private lemma presheafLift_tensorHom_comp_mul_app_tmul (φ : F ⟶ A.X 1) (i j : ℕ)
    (U : X.Opensᵒᵖ)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val U).symmetricPower i)
    (y : (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val U).symmetricPower j) :
    ((presheafLift φ i ⊗ₘ presheafLift φ j) ≫
        Functor.LaxMonoidal.μ (forgetPresheaf X) (A.X i) (A.X j) ≫
          (forgetPresheaf X).map (A.toMon.mul i j)).app U (x ⊗ₜ y) =
      (A.toMon.mul i j).app U.unop
        (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U.unop) _ _
          (sectionsLift φ U.unop x.val i ⊗ₜ sectionsLift φ U.unop y.val j)) :=
  (rfl)

/-- The extension is multiplicative on sections. -/
private lemma presheafLift_mul (φ : F ⟶ A.X 1) (i j : ℕ) :
    (presheafLift φ i ⊗ₘ presheafLift φ j) ≫
        Functor.LaxMonoidal.μ (forgetPresheaf X) (A.X i) (A.X j) ≫
          (forgetPresheaf X).map (A.toMon.mul i j) =
      PresheafOfModulesOfCommRing.symmetricPowerMul F.val i j ≫ presheafLift φ (i + j) := by
  ext1 U
  refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
  have hx : sectionsLift φ U.unop x.val = DirectSum.of _ i (sectionsLift φ U.unop x.val i) :=
    SymmetricAlgebra.lift_lof_comp_apply_of_mem_homogeneousSubmodule _ _ _ x.property
  have hy : sectionsLift φ U.unop y.val = DirectSum.of _ j (sectionsLift φ U.unop y.val j) :=
    SymmetricAlgebra.lift_lof_comp_apply_of_mem_homogeneousSubmodule _ _ _ y.property
  refine (presheafLift_tensorHom_comp_mul_app_tmul φ i j U x y).trans ?_
  refine Eq.trans ?_ (presheafLift_app_apply φ (i + j) U
    ((PresheafOfModulesOfCommRing.symmetricPowerMul F.val i j).app U (x ⊗ₜ y))).symm
  rw [← sections_gMul_def]
  -- The sections of the presheaf symmetric power are those of `ModuleCat.symmetricPower` only up
  -- to `rfl`.
  conv_rhs => erw [PresheafOfModulesOfCommRing.symmetricPowerMul_app,
    ModuleCat.symmetricPower.coe_mul_tmul, map_mul, hx, hy, DirectSum.of_mul_of]
  exact (DirectSum.of_eq_same (β := fun n ↦ Γ(A.X n, U.unop)) _ _).symm

/-- The extension is unital on sections. -/
private lemma presheafLift_one (φ : F ⟶ A.X 1) :
    (PresheafOfModulesOfCommRing.symmetricPowerZeroIso X.presheaf).inv.app F.val ≫
        presheafLift φ 0 =
      A.toMon.one.val := by
  ext1 U
  -- `PresheafOfModulesOfCommRing.symmetricPowerZeroIso` is stated over `X.presheaf`, the
  -- composite over the ring presheaf of `X.ringCatSheaf`.
  erw [PresheafOfModules.comp_app, PresheafOfModulesOfCommRing.symmetricPowerZeroIso_inv_app_app]
  ext
  refine Eq.trans (presheafLift_app_apply φ 0 U _) ?_
  refine (congrArg (fun z ↦ sectionsLift φ U.unop z 0)
    (ModuleCat.symmetricPower.coe_iso₀_inv_apply _ 1)).trans ?_
  rw [map_one, map_one, DirectSum.one_def, DirectSum.of_eq_same, sections_gOne_def,
    Scheme.Modules.sectionsFunctor_ε]
  exact Scheme.Modules.Hom.app_apply A.toMon.one U.unop _

/-- In degree one, the extension restricts to {lean}`φ` along the identification
$`\operatorname{Sym}^1 F \cong F` of underlying presheaves. -/
private lemma presheafLift_degreeOne (φ : F ⟶ A.X 1) :
    (PresheafOfModulesOfCommRing.symmetricPowerOneIso X.presheaf).inv.app F.val ≫
        presheafLift φ 1 = φ.val := by
  ext1 U
  -- As in `presheafLift_one`.
  erw [PresheafOfModules.comp_app, PresheafOfModulesOfCommRing.symmetricPowerOneIso_inv_app_app]
  ext m
  refine Eq.trans (presheafLift_app_apply φ 1 U _) ?_
  refine (congrArg (fun z ↦ sectionsLift φ U.unop z 1)
    (ModuleCat.symmetricPower.coe_iso₁_inv_apply
      (PresheafOfModulesOfCommRing.obj (R := X.presheaf) F.val U) m)).trans ?_
  refine (congrArg (· 1) (sectionsLift_ι φ U.unop m)).trans ?_
  rw [DirectSum.of_eq_same]
  exact Scheme.Modules.Hom.app_apply φ U.unop m

variable (F) in
/-- The symmetric power $`\operatorname{Sym}^n F`, typed as an $`\mathcal{O}_X`-module so that the
monoidal structure of {lean}`X.Modules` applies to it. -/
private abbrev symPow (n : ℕ) : X.Modules :=
  (SheafOfModules.symmetricPower X.sheaf n).obj F

variable (F) in
/-- The multiplication
$`\operatorname{Sym}^i F \otimes \operatorname{Sym}^j F \longrightarrow \operatorname{Sym}^{i+j} F`,
typed in {lean}`X.Modules`. -/
private abbrev symPowMul (i j : ℕ) : symPow F i ⊗ symPow F j ⟶ symPow F (i + j) :=
  SheafOfModules.symmetricPowerMul F i j

/-- The degree-{lean}`n` component $`\operatorname{Sym}^n F \longrightarrow A_n` of the extension of
{lean}`φ`. -/
private def liftDegree (φ : F ⟶ A.X 1) (n : ℕ) : symPow F n ⟶ A.X n :=
  TauCeti.SheafOfModules.symmetricPowerLift (R := X.sheaf) (presheafLift φ n)

private lemma liftDegree_mul (φ : F ⟶ A.X 1) (i j : ℕ) :
    (liftDegree φ i ⊗ₘ liftDegree φ j) ≫ A.toMon.mul i j =
      symPowMul F i j ≫ liftDegree φ (i + j) :=
  TauCeti.SheafOfModules.symmetricPowerLift_mul (R := X.sheaf) (presheafLift φ) A.toMon.mul
    (presheafLift_mul φ) i j

private lemma liftDegree_one (φ : F ⟶ A.X 1) :
    ((SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app F : 𝟙_ X.Modules ⟶ symPow F 0) ≫
      liftDegree φ 0 = A.toMon.one :=
  TauCeti.SheafOfModules.symmetricPowerZeroIso_inv_app_comp_symmetricPowerLift (R := X.sheaf)
    (presheafLift_one φ)

/-- In degree one, the extension of {lean}`φ` restricts to {lean}`φ` along
$`F \cong \operatorname{Sym}^1 F`. It is stated for {lean}`φ` followed by an identification
{lean}`h` of its target with $`A_1`, the form in which {forward}`gradedSymmetricAlgebraLift` uses
it. -/
private lemma liftDegree_degreeOne {M : X.Modules} (φ : F ⟶ M) (h : M = A.X 1) :
    ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F : F ⟶ symPow F 1) ≫
      liftDegree (φ ≫ eqToHom h) 1 ≫ eqToHom h.symm = φ := by
  subst h
  -- `symPow F 1` is a module over `ringCatSheaf X.sheaf`, identified with an object of
  -- `X.Modules` only by unfolding, so the identity laws are rewritten up to that unfolding.
  erw [eqToHom_refl, Category.comp_id, Category.comp_id]
  exact TauCeti.SheafOfModules.symmetricPowerOneIso_inv_app_comp_symmetricPowerLift
    (R := X.sheaf) (presheafLift_degreeOne φ)

end Sections

/-! ### The universal property -/

variable {X : Scheme.{u}}

/-- The morphism of graded quasicoherent algebras $`\operatorname{Sym} F \longrightarrow A`
extending a morphism $`\varphi : F \longrightarrow A_1` of quasicoherent sheaves into the degree-one
component of {lean}`A`
({forward}`gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift`). -/
def gradedSymmetricAlgebraLift {F : QuasicoherentSheaf X} {A : GradedQuasicoherentAlgebra X}
    (φ : F ⟶ degreeOne.obj A) : (gradedSymmetricAlgebra X).obj F ⟶ A :=
  homMkOfEq (funext (gradedSymmetricAlgebra_obj_obj_X F)) rfl (one_gradedSymmetricAlgebra F)
    (Category.comp_id _).symm (mul_gradedSymmetricAlgebra F)
    (fun i j ↦ by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
      exact (Category.comp_id _).symm)
    (liftDegree (A := A.obj) (φ.hom ≫ eqToHom (degree_obj_obj A 1)))
    (liftDegree_one _) (liftDegree_mul _)

/-- The degree-{lean}`n` component of {lean}`gradedSymmetricAlgebraLift φ` is {name}`liftDegree`, up
to the identification {name}`gradedSymmetricAlgebra_obj_obj_X`. -/
private lemma gradedSymmetricAlgebraLift_hom_hom_hom {F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} (φ : F ⟶ degreeOne.obj A) (n : ℕ) :
    (gradedSymmetricAlgebraLift φ).hom.hom.hom n =
      eqToHom (gradedSymmetricAlgebra_obj_obj_X F n) ≫
        liftDegree (A := A.obj) (φ.hom ≫ eqToHom (degree_obj_obj A 1)) n ≫ eqToHom rfl :=
  homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n

/-- The degree-{lean}`n` component of {lean}`gradedSymmetricAlgebraLift φ`, as a morphism of
quasicoherent sheaves, is {name}`liftDegree`, up to the identifications
{name}`degree_obj_gradedSymmetricAlgebra_obj` and {name}`degree_obj_obj`. -/
private lemma degree_map_gradedSymmetricAlgebraLift_hom {F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} (φ : F ⟶ degreeOne.obj A) (n : ℕ) :
    ((degree n).map (gradedSymmetricAlgebraLift φ)).hom =
      eqToHom (degree_obj_gradedSymmetricAlgebra_obj F n) ≫
        liftDegree (A := A.obj) (φ.hom ≫ eqToHom (degree_obj_obj A 1)) n ≫
        eqToHom (degree_obj_obj A n).symm := by
  rw [degree_map_hom, gradedSymmetricAlgebraLift_hom_hom_hom]
  -- As in `degree_map_gradedSymmetricAlgebra_map_hom`, the transports are composed partly in
  -- `SheafOfModules X.ringCatSheaf` and partly in `X.Modules`, whose instances `simp` does not
  -- identify, so they are removed up to heterogeneous equality.
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

/-- The degree-one component of {lean}`gradedSymmetricAlgebraLift φ` is {lean}`φ`, through the
identification $`F \cong \operatorname{Sym}^1 F`. -/
@[reassoc (attr := simp)]
theorem gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift
    {F : QuasicoherentSheaf X} {A : GradedQuasicoherentAlgebra X} (φ : F ⟶ degreeOne.obj A) :
    (gradedSymmetricAlgebraDegreeOneIso X).inv.app F ≫
      degreeOne.map (gradedSymmetricAlgebraLift φ) = φ := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom,
    gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, degree_map_gradedSymmetricAlgebraLift_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact liftDegree_degreeOne _ _

variable (X) in
/-- The graded symmetric algebra functor is left adjoint to the degree-one functor: morphisms of
graded quasicoherent algebras $`\operatorname{Sym} F \longrightarrow A` correspond to morphisms of
quasicoherent sheaves $`F \longrightarrow A_1`, by restriction to degree one along
$`F \cong \operatorname{Sym}^1 F` and by {name}`gradedSymmetricAlgebraLift`. -/
def gradedSymmetricAlgebraAdjunction :
    gradedSymmetricAlgebra X ⊣ (degreeOne : GradedQuasicoherentAlgebra X ⥤ QuasicoherentSheaf X) :=
  Adjunction.mkOfHomEquiv
    { homEquiv F A :=
        { toFun f := (gradedSymmetricAlgebraDegreeOneIso X).inv.app F ≫ degreeOne.map f
          invFun := gradedSymmetricAlgebraLift
          left_inv f := gradedSymmetricAlgebra_hom_ext (by
            rw [← cancel_epi ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F),
              gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift])
          right_inv := gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift }
      homEquiv_naturality_left_symm {F' F A} g φ := by
        refine gradedSymmetricAlgebra_hom_ext ?_
        simp only [Equiv.coe_fn_symm_mk]
        rw [← cancel_epi ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F'),
          gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift, Functor.map_comp,
          ← Functor.comp_map, ← NatTrans.naturality_assoc, Functor.id_map,
          gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift]
      homEquiv_naturality_right f g := by
        simp only [Equiv.coe_fn_mk, Functor.map_comp, Category.assoc] }

/-- The bijection of {name}`gradedSymmetricAlgebraAdjunction` restricts a morphism
$`\operatorname{Sym} F \longrightarrow A` to degree one. -/
@[simp]
theorem gradedSymmetricAlgebraAdjunction_homEquiv_apply {F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} (f : (gradedSymmetricAlgebra X).obj F ⟶ A) :
    (gradedSymmetricAlgebraAdjunction X).homEquiv F A f =
      (gradedSymmetricAlgebraDegreeOneIso X).inv.app F ≫ degreeOne.map f := by
  simp only [gradedSymmetricAlgebraAdjunction, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]

/-- The inverse bijection of {name}`gradedSymmetricAlgebraAdjunction` is
{name}`gradedSymmetricAlgebraLift`. -/
@[simp]
theorem gradedSymmetricAlgebraAdjunction_homEquiv_symm_apply {F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} (φ : F ⟶ degreeOne.obj A) :
    ((gradedSymmetricAlgebraAdjunction X).homEquiv F A).symm φ = gradedSymmetricAlgebraLift φ := by
  simp only [gradedSymmetricAlgebraAdjunction, Adjunction.mkOfHomEquiv_homEquiv,
    Equiv.coe_fn_symm_mk]

/-- Postcomposing {lean}`gradedSymmetricAlgebraLift φ` with a morphism {lean}`f` of graded
quasicoherent algebras extends {lean}`φ` followed by the degree-one component of {lean}`f`. -/
@[simp, reassoc]
theorem gradedSymmetricAlgebraLift_comp {F : QuasicoherentSheaf X}
    {A B : GradedQuasicoherentAlgebra X} (φ : F ⟶ degreeOne.obj A) (f : A ⟶ B) :
    gradedSymmetricAlgebraLift φ ≫ f = gradedSymmetricAlgebraLift (φ ≫ degreeOne.map f) := by
  rw [← gradedSymmetricAlgebraAdjunction_homEquiv_symm_apply,
    ← gradedSymmetricAlgebraAdjunction_homEquiv_symm_apply,
    Adjunction.homEquiv_naturality_right_symm]

/-- Precomposing {lean}`gradedSymmetricAlgebraLift φ` with the map
$`\operatorname{Sym} F' \longrightarrow \operatorname{Sym} F` induced by a morphism
$`g : F' \longrightarrow F` extends $`g \gg \varphi`. -/
@[simp, reassoc]
theorem gradedSymmetricAlgebra_map_comp_lift {F' F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} (g : F' ⟶ F) (φ : F ⟶ degreeOne.obj A) :
    (gradedSymmetricAlgebra X).map g ≫ gradedSymmetricAlgebraLift φ =
      gradedSymmetricAlgebraLift (g ≫ φ) := by
  rw [← gradedSymmetricAlgebraAdjunction_homEquiv_symm_apply,
    ← gradedSymmetricAlgebraAdjunction_homEquiv_symm_apply,
    Adjunction.homEquiv_naturality_left_symm]

variable (X) in
/-- The unit of {name}`gradedSymmetricAlgebraAdjunction` is the identification
$`F \cong \operatorname{Sym}^1 F`. -/
theorem gradedSymmetricAlgebraAdjunction_unit :
    (gradedSymmetricAlgebraAdjunction X).unit = (gradedSymmetricAlgebraDegreeOneIso X).inv := by
  ext F : 2
  rw [← Adjunction.homEquiv_id, gradedSymmetricAlgebraAdjunction_homEquiv_apply,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The counit of {name}`gradedSymmetricAlgebraAdjunction` at {lean}`A` is the morphism
$`\operatorname{Sym} A_1 \longrightarrow A` extending the identity of the degree-one component
$`A_1`. -/
@[simp]
theorem gradedSymmetricAlgebraAdjunction_counit_app (A : GradedQuasicoherentAlgebra X) :
    (gradedSymmetricAlgebraAdjunction X).counit.app A =
      gradedSymmetricAlgebraLift (𝟙 (degreeOne.obj A)) := by
  rw [← gradedSymmetricAlgebraAdjunction_homEquiv_symm_apply, Adjunction.homEquiv_counit,
    CategoryTheory.Functor.map_id, Category.id_comp]

end

end TauCeti.AlgebraicGeometry
