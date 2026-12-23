/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The big-site module of the structure sheaf

Let $`S` be a scheme. The big-site module
$`(\mathcal{O}_S)^a : (T, h) \mapsto \Gamma(T, h^* \mathcal{O}_S)` of the structure sheaf
({name}`AlgebraicGeometry.Scheme.Modules.bigSheaf`) is the unit module over the big structure sheaf
$`T \mapsto \Gamma(T, \mathcal{O}_T)`: the identifications $`h^* \mathcal{O}_S \cong \mathcal{O}_T`
({name (full := AlgebraicGeometry.Scheme.Modules.pullbackObjUnitIso)}`Scheme.Modules.pullbackObjUnitIso`)
are compatible with the restriction maps of the big site.

The isomorphism is built from the global section $`1` of the unit module: its image is the family of
sections $`(h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1} 1 \in \Gamma(T, h^* \mathcal{O}_S)`, which
is compatible with restriction
({name}`AlgebraicGeometry.Scheme.Modules.bigSectionsRestrict_pullbackObjUnitIso_inv_one`), and on
$`\Gamma(T, \mathcal{O}_T)` the induced map is the linear isomorphism
$`(h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1}` on global sections.

## Main declarations

* {forward}`AlgebraicGeometry.Scheme.bigSheafUnitSection`: the global section $`(1)_T` of
  $`(\mathcal{O}_S)^a`.
* {forward}`AlgebraicGeometry.Scheme.bigSheafUnitIso`:
  $`(\mathcal{O}_S)^a \cong \operatorname{unit}`, the big-site module of the structure sheaf is the
  unit module over the big structure sheaf.
* {forward}`AlgebraicGeometry.Scheme.bigSheafUnitObjLinearEquiv`:
  $`(\mathcal{O}_S)^a(T) = \Gamma(T, \mathcal{O}_T)` as $`\Gamma(T, \mathcal{O}_T)`-modules, for
  every $`S`-scheme $`T`.
* {forward}`AlgebraicGeometry.Scheme.bigSheafUnitObjSpecEquiv`:
  $`(\mathcal{O}_S)^a(\operatorname{Spec} R) = R`, semilinearly along
  $`\Gamma(\operatorname{Spec} R, \mathcal{O}) \cong R`, for every affine $`S`-scheme
  $`\operatorname{Spec} R`.
-/

public section

open CategoryTheory Opposite MonoidalCategory

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

universe u

namespace AlgebraicGeometry.Scheme

/-- The global section $`(1)_T = (h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1} 1` of the big-site
module $`(\mathcal{O}_S)^a` of the structure sheaf. -/
noncomputable def bigSheafUnitSection (S : Scheme.{u}) :
    (Modules.bigSheaf (𝟙_ S.Modules)).val.sections :=
  PresheafOfModules.sectionsMk
    (fun T ↦ (Modules.pullbackObjUnitIso T.unop.hom).inv.app ⊤ (1 : Γ(T.unop.left, ⊤)))
    fun _ _ f ↦ Modules.bigSectionsRestrict_pullbackObjUnitIso_inv_one f.unop

/-- Over an {lean}`S`-scheme {lean}`T`, the section {lean}`bigSheafUnitSection S` is
$`(h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1} 1`. -/
@[simp]
lemma bigSheafUnitSection_eval (S : Scheme.{u}) (T : Over S) :
    (bigSheafUnitSection S).eval (op T) =
      (Modules.pullbackObjUnitIso T.hom).inv.app ⊤ (1 : Γ(T.left, ⊤)) :=
  (rfl)

/-- The morphism from the unit module over the big structure sheaf to the big-site module of the
structure sheaf $`\mathcal{O}_S` sending $`1` to the section
$`(h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1} 1`. -/
noncomputable def unitToBigSheafUnit (S : Scheme.{u}) :
    SheafOfModules.unit (bigRingCatSheaf S) ⟶ Modules.bigSheaf (𝟙_ S.Modules) :=
  (Modules.bigSheaf (𝟙_ S.Modules)).unitHomEquiv.symm (bigSheafUnitSection S)

/-- On $`\Gamma(T, \mathcal{O}_T)`, the morphism {lean}`unitToBigSheafUnit S` is the inverse of the
identification $`h^* \mathcal{O}_S \cong \mathcal{O}_T` on global sections. -/
lemma unitToBigSheafUnit_val_app_apply (S : Scheme.{u}) (T : Over S) (r : Γ(T.left, ⊤)) :
    (unitToBigSheafUnit S).val.app (op T) r = (Modules.pullbackObjUnitIso T.hom).inv.app ⊤ r := by
  -- The unit module of `T` has the sections of `𝒪_T` as its sections, so `r • 1 = r * 1 = r`.
  exact (TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (bigSheafUnitSection S) (op T) r).trans
    ((Modules.Hom.app_smul (Modules.pullbackObjUnitIso T.hom).inv r _).symm.trans
      (congrArg _ (mul_one r)))

/-- On each {lean}`S`-scheme {lean}`T`, the morphism {lean}`unitToBigSheafUnit S` is bijective: it
is the inverse of the identification $`h^* \mathcal{O}_S \cong \mathcal{O}_T` on global sections. -/
lemma bijective_unitToBigSheafUnit_val_app (S : Scheme.{u}) (T : Over S) :
    Function.Bijective ((unitToBigSheafUnit S).val.app (op T)) := by
  rw [funext (unitToBigSheafUnit_val_app_apply S T)]
  exact ConcreteCategory.bijective_of_isIso ((Modules.pullbackObjUnitIso T.hom).inv.app ⊤)

/-- The morphism {lean}`unitToBigSheafUnit S` is an isomorphism. -/
instance isIso_unitToBigSheafUnit (S : Scheme.{u}) : IsIso (unitToBigSheafUnit S) :=
  TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (bigSheafUnitSection S) fun T ↦
    bijective_unitToBigSheafUnit_val_app S T.unop

/-- The big-site module $`(\mathcal{O}_S)^a : (T, h) \mapsto \Gamma(T, h^* \mathcal{O}_S)` of the
structure sheaf is the unit module over the big structure sheaf
$`T \mapsto \Gamma(T, \mathcal{O}_T)`, through the identifications
$`h^* \mathcal{O}_S \cong \mathcal{O}_T`. -/
noncomputable def bigSheafUnitIso (S : Scheme.{u}) :
    Modules.bigSheaf (𝟙_ S.Modules) ≅ SheafOfModules.unit (bigRingCatSheaf S) :=
  (asIso (unitToBigSheafUnit S)).symm

/-- The inverse of {lean}`bigSheafUnitIso S` is {lean}`unitToBigSheafUnit S`, which sends $`1` to
the section $`(h^* \mathcal{O}_S \cong \mathcal{O}_T)^{-1} 1`. -/
@[simp]
lemma bigSheafUnitIso_inv (S : Scheme.{u}) : (bigSheafUnitIso S).inv = unitToBigSheafUnit S :=
  (rfl)

/-- On $`\Gamma(T, h^* \mathcal{O}_S)`, the isomorphism {lean}`bigSheafUnitIso S` is the
identification $`h^* \mathcal{O}_S \cong \mathcal{O}_T` on global sections. -/
lemma bigSheafUnitIso_hom_val_app_apply (S : Scheme.{u}) (T : Over S)
    (x : Γ((Modules.pullback T.hom).obj (𝟙_ S.Modules), ⊤)) :
    (bigSheafUnitIso S).hom.val.app (op T) x = (Modules.pullbackObjUnitIso T.hom).hom.app ⊤ x := by
  apply (bijective_unitToBigSheafUnit_val_app S T).injective
  refine (congr(($((bigSheafUnitIso S).hom_inv_id)).val.app (op T) x)).trans ?_
  exact (congr(Modules.Hom.app $((Modules.pullbackObjUnitIso T.hom).hom_inv_id) ⊤ x)).symm.trans
    (unitToBigSheafUnit_val_app_apply S T _).symm

/-- *$`(\mathcal{O}_S)^a(T) = \Gamma(T, \mathcal{O}_T)`.* The value of the big-site module of the
structure sheaf on an {lean}`S`-scheme {lean}`T`, as a module over the value
$`\Gamma(T, \mathcal{O}_T)` of the big structure sheaf, through {name}`bigSheafUnitIso`. -/
noncomputable def bigSheafUnitObjLinearEquiv (S : Scheme.{u}) (T : Over S) :
    (Modules.bigSheaf (𝟙_ S.Modules)).val.obj (op T) ≃ₗ[(bigRingCatSheaf S).obj.obj (op T)]
      (bigRingCatSheaf S).obj.obj (op T) :=
  ((SheafOfModules.evaluation _ (op T)).mapIso (bigSheafUnitIso S)).toLinearEquiv

/-- On sections, {name}`bigSheafUnitObjLinearEquiv` is the identification
$`h^* \mathcal{O}_S \cong \mathcal{O}_T` on global sections. -/
lemma bigSheafUnitObjLinearEquiv_apply (S : Scheme.{u}) (T : Over S)
    (x : Γ((Modules.pullback T.hom).obj (𝟙_ S.Modules), ⊤)) :
    bigSheafUnitObjLinearEquiv S T x = (Modules.pullbackObjUnitIso T.hom).hom.app ⊤ x :=
  bigSheafUnitIso_hom_val_app_apply S T x

/-- The inverse of {name}`bigSheafUnitObjLinearEquiv` is the inverse of the identification
$`h^* \mathcal{O}_S \cong \mathcal{O}_T` on global sections. -/
lemma bigSheafUnitObjLinearEquiv_symm_apply (S : Scheme.{u}) (T : Over S) (r : Γ(T.left, ⊤)) :
    (bigSheafUnitObjLinearEquiv S T).symm r = (Modules.pullbackObjUnitIso T.hom).inv.app ⊤ r :=
  unitToBigSheafUnit_val_app_apply S T r

/-- *$`(\mathcal{O}_S)^a(\operatorname{Spec} R) = R`.* On an affine test scheme
{lean}`h : Spec R ⟶ S`, the big-site module of the structure sheaf has value {lean}`R`, semilinearly
along {name}`bigRingCatSheafObjSpecRingEquiv`. -/
noncomputable def bigSheafUnitObjSpecEquiv (S : Scheme.{u}) (R : CommRingCat.{u})
    (h : Spec R ⟶ S) :
    (Modules.bigSheaf (𝟙_ S.Modules)).val.obj (op (Over.mk h)) ≃ₛₗ[
      RingHomClass.toRingHom (bigRingCatSheafObjSpecRingEquiv S R h)] R :=
  (bigSheafUnitObjLinearEquiv S (Over.mk h)).trans
    (bigRingCatSheafObjSpecRingEquiv S R h).toSemilinearEquiv

/-- On sections, {name}`bigSheafUnitObjSpecEquiv` is the identification
$`h^* \mathcal{O}_S \cong \mathcal{O}_{\operatorname{Spec} R}` on global sections, followed by
$`\Gamma(\operatorname{Spec} R, \mathcal{O}) \cong R`. -/
lemma bigSheafUnitObjSpecEquiv_apply (S : Scheme.{u}) (R : CommRingCat.{u}) (h : Spec R ⟶ S)
    (x : Γ((Modules.pullback h).obj (𝟙_ S.Modules), ⊤)) :
    bigSheafUnitObjSpecEquiv S R h x =
      (Scheme.ΓSpecIso R).hom ((Modules.pullbackObjUnitIso h).hom.app ⊤ x) :=
  (bigRingCatSheafObjSpecRingEquiv_apply S R h _).trans
    (congrArg (Scheme.ΓSpecIso R).hom (bigSheafUnitObjLinearEquiv_apply S (Over.mk h) x))

/-- The inverse of {name}`bigSheafUnitObjSpecEquiv` is
$`R \cong \Gamma(\operatorname{Spec} R, \mathcal{O})` followed by the inverse of the identification
$`h^* \mathcal{O}_S \cong \mathcal{O}_{\operatorname{Spec} R}` on global sections. -/
lemma bigSheafUnitObjSpecEquiv_symm_apply (S : Scheme.{u}) (R : CommRingCat.{u})
    (h : Spec R ⟶ S) (r : R) :
    (bigSheafUnitObjSpecEquiv S R h).symm r =
      (Modules.pullbackObjUnitIso h).inv.app ⊤ ((Scheme.ΓSpecIso R).inv r) :=
  (congrArg (bigSheafUnitObjLinearEquiv S (Over.mk h)).symm
    (bigRingCatSheafObjSpecRingEquiv_symm_apply S R h r)).trans
    (bigSheafUnitObjLinearEquiv_symm_apply S (Over.mk h) _)

end AlgebraicGeometry.Scheme
