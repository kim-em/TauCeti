/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasi-coherent modules on an affine scheme

The category of quasi-coherent modules on an affine scheme $`X` is abelian and has enough
injectives. Pullback along {name}`AlgebraicGeometry.Scheme.isoSpec` of $`X` and Mathlib's tilde
equivalence identify it with $`\operatorname{ModuleCat}(\Gamma(X, \top))`. These are the category
theoretic inputs for deriving exact global sections.

Under the tilde equivalence, pullback along $`\operatorname{Spec} \varphi` for a ring map
$`\varphi : R \longrightarrow S` is extension of scalars along $`\varphi`
({forward (full := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.tildeEquivFunctorCompPullbackIso)}`tildeEquivFunctorCompPullbackIso`).
Hence pullback along $`\operatorname{Spec} \varphi` preserves finite limits when $`\varphi` is flat
({forward (full := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.preservesFiniteLimits_pullback_specMap)}`preservesFiniteLimits_pullback_specMap`)
and reflects isomorphisms when $`\varphi` is faithfully flat
({forward (full := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.reflectsIsomorphisms_pullback_specMap)}`reflectsIsomorphisms_pullback_specMap`).
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

universe u

namespace QuasicoherentSheaf

/-- Quasi-coherent modules on an affine scheme are equivalent to modules over its global
sections. -/
noncomputable def affineEquiv (X : Scheme.{u}) [IsAffine X] :
    QuasicoherentSheaf X ≌ ModuleCat Γ(X, ⊤) :=
  (equivOfIso X.isoSpec).symm.trans (tildeEquiv (R := Γ(X, ⊤))).symm

/-- The forward functor of the affine equivalence is pullback to the spectrum followed by
global sections. -/
@[simp]
theorem affineEquiv_functor (X : Scheme.{u}) [IsAffine X] :
    (affineEquiv X).functor =
      pullback X.isoSpec.inv ⋙ (tildeEquiv (R := Γ(X, ⊤))).inverse := by
  simp [affineEquiv]

/-- The inverse functor of the affine equivalence is tilde followed by pullback to the
affine scheme. -/
@[simp]
theorem affineEquiv_inverse (X : Scheme.{u}) [IsAffine X] :
    (affineEquiv X).inverse =
      (tildeEquiv (R := Γ(X, ⊤))).functor ⋙ pullback X.isoSpec.hom := by
  simp [affineEquiv]

/-- Quasi-coherent modules on an affine scheme form an abelian category. -/
noncomputable instance (X : Scheme.{u}) [IsAffine X] : Abelian (QuasicoherentSheaf X) := by
  let e := affineEquiv X
  letI : Limits.HasFiniteProducts (QuasicoherentSheaf X) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  exact abelianOfEquivalence e.functor

/-- Quasi-coherent modules on an affine scheme admit injective resolutions. -/
noncomputable instance (X : Scheme.{u}) [IsAffine X] :
    EnoughInjectives (QuasicoherentSheaf X) := by
  let : EnoughInjectives (ModuleCat Γ(X, ⊤)) := ModuleCat.enoughInjectives _
  exact EnoughInjectives.of_equivalence (affineEquiv X).functor

section Pullback

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Under Mathlib's equivalence {name}`tildeEquiv` between modules and quasi-coherent modules on the
spectrum, pullback along $`\operatorname{Spec} \varphi` is extension of scalars along {lean}`φ`: the
pullback of $`\widetilde{M}` is $`\widetilde{S \otimes_R M}`, naturally in the {lean}`R`-module
$`M`. This is {name}`TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso` for quasi-coherent
modules. -/
noncomputable def tildeEquivFunctorCompPullbackIso :
    (tildeEquiv (R := R)).functor ⋙ pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ (tildeEquiv (R := S)).functor :=
  ((_root_.SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).fullyFaithfulι.whiskeringRight
    _).preimageIso
      (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tildeEquiv (R := R)).functor (pullbackCompιIso (Spec.map φ)) ≪≫
        TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ)

/-- The underlying morphism of {name}`tildeEquivFunctorCompPullbackIso` is
{name}`TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso`. -/
@[simp]
theorem tildeEquivFunctorCompPullbackIso_hom_app_hom (M : ModuleCat.{u} R) :
    ((tildeEquivFunctorCompPullbackIso φ).hom.app M).hom =
      eqToHom (pullback_obj_obj (Spec.map φ) ((tildeEquiv (R := R)).functor.obj M)) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom.app M := by
  have h := NatTrans.congr_app (Functor.FullyFaithful.map_preimage
    ((_root_.SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).fullyFaithfulι.whiskeringRight
      (ModuleCat.{u} R)) (X := (tildeEquiv (R := R)).functor ⋙ pullback (Spec.map φ))
    (Y := ModuleCat.extendScalars φ.hom ⋙ (tildeEquiv (R := S)).functor)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tildeEquiv (R := R)).functor (pullbackCompιIso (Spec.map φ)) ≪≫
      TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom) M
  refine h.trans ?_
  -- The associator is an identity, and the composite mixes the categories `SheafOfModules` and
  -- `Scheme.Modules`, so neither `simp` nor `rw` applies; the first factor is the identity and
  -- the second is `pullbackCompιIso` by definition of the composite natural transformation.
  exact (Category.id_comp _).trans (congrArg (· ≫ _)
    (pullbackCompιIso_hom_app (Spec.map φ) ((tildeEquiv (R := R)).functor.obj M)))

@[simp]
theorem tildeEquivFunctorCompPullbackIso_inv_app_hom (M : ModuleCat.{u} R) :
    ((tildeEquivFunctorCompPullbackIso φ).inv.app M).hom =
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).inv.app M ≫
        eqToHom (pullback_obj_obj (Spec.map φ) ((tildeEquiv (R := R)).functor.obj M)).symm := by
  have h := NatTrans.congr_app (Functor.FullyFaithful.map_preimage
    ((_root_.SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).fullyFaithfulι.whiskeringRight
      (ModuleCat.{u} R)) (X := ModuleCat.extendScalars φ.hom ⋙ (tildeEquiv (R := S)).functor)
    (Y := (tildeEquiv (R := R)).functor ⋙ pullback (Spec.map φ))
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tildeEquiv (R := R)).functor (pullbackCompιIso (Spec.map φ)) ≪≫
      TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).inv) M
  refine h.trans ?_
  exact (congrArg (_ ≫ ·) ((Category.comp_id _).trans
    (pullbackCompιIso_inv_app (Spec.map φ) ((tildeEquiv (R := R)).functor.obj M))))

/-- Pullback of quasi-coherent modules along $`\operatorname{Spec} \varphi` is extension of scalars
along {lean}`φ`, conjugated by {name}`tildeEquiv`. -/
private noncomputable def extendScalarsConjIso :
    (tildeEquiv (R := R)).inverse ⋙ ModuleCat.extendScalars φ.hom ⋙
      (tildeEquiv (R := S)).functor ≅ pullback (Spec.map φ) :=
  Functor.isoWhiskerLeft _ (tildeEquivFunctorCompPullbackIso φ).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tildeEquiv (R := R)).counitIso _ ≪≫ Functor.leftUnitor _

/-- For a flat ring map {lean}`φ`, pullback of quasi-coherent modules along
$`\operatorname{Spec} \varphi` preserves finite limits, as extension of scalars along {lean}`φ`
does. -/
theorem preservesFiniteLimits_pullback_specMap (hφ : φ.hom.Flat) :
    Limits.PreservesFiniteLimits (pullback (Spec.map φ)) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hφ
  exact Limits.preservesFiniteLimits_of_natIso (extendScalarsConjIso φ)

/-- For a faithfully flat ring map {lean}`φ`, pullback of quasi-coherent modules along
$`\operatorname{Spec} \varphi` reflects isomorphisms, as extension of scalars along {lean}`φ` does.
-/
theorem reflectsIsomorphisms_pullback_specMap (hφ : φ.hom.FaithfullyFlat) :
    (pullback (Spec.map φ)).ReflectsIsomorphisms := by
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hφ
  exact reflectsIsomorphisms_of_iso (extendScalarsConjIso φ)

end Pullback

end QuasicoherentSheaf

end AlgebraicGeometry

end TauCeti
