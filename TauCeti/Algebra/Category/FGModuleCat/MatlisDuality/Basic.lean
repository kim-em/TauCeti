/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.FiniteLength
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic
public import TauCeti.RingTheory.Artinian.FiniteLength
public import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra

import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic
import TauCeti.Algebra.Category.FGModuleCat.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# The Matlis duality between left and right modules over an Artin algebra

Let $`R` be a commutative Artinian ring with an injective hull $`E` of $`R / J(R)`, and let $`A` be
an Artin $`R`-algebra. Over $`A` the finitely generated modules are the modules of finite length
over $`R`, so the Matlis duality {name}`ModuleCat.matlisDualityOn` of
{module}`TauCeti.Algebra.Category.ModuleCat.MatlisDuality.FiniteLength` restricts to an
anti-equivalence between the finitely generated left $`A`-modules and the finitely generated right
$`A`-modules, the modules over $`A^{mop}`.

The dual of the regular right module is the left module $`D A = \operatorname{Hom}_R(A, E)`
({forward}`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDualRegular`), defined as the image of
$`A^{mop}` under the duality. Facts about projective right modules then dualize to facts about
$`D(A)`: it is an injective object of $`\operatorname{mod}(A)`, and every injective object of
$`\operatorname{mod}(A)` is a direct summand of a finite direct sum of copies of $`D(A)`.

## Main definitions

* {forward}`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality`: the anti-equivalence
  $`(\operatorname{mod}(A))^{op} \simeq \operatorname{mod}(A^{mop})`, whose unit and counit are
  evaluation.
* {forward}`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDualRegular`: the Matlis dual $`D(A)` of
  the right regular module, a finitely generated left $`A`-module.
* {forward}`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDualRegularEquiv`: the underlying module of
  $`D(A)` is the Matlis dual $`\operatorname{Hom}_R(A, E)` of the right regular module.
* {forward}`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso`:
  the Matlis dual of $`D(A)` is the right regular module, by evaluation.

## Main results

* {forward}`TauCeti.IsInjectiveEnvelope.injective_fgModuleCatMatlisDualRegular`: $`D(A)` is
  injective in $`\operatorname{mod}(A)`.
* {forward}`TauCeti.IsInjectiveEnvelope.isCoseparator_fgModuleCatMatlisDualRegular`: $`D(A)` is a
  coseparator of $`\operatorname{mod}(A)`.
* {forward}`TauCeti.IsInjectiveEnvelope.additiveClosure_fgModuleCatMatlisDualRegular_of_injective`:
  every injective object of $`\operatorname{mod}(A)` lies in $`\operatorname{add}(D(A))`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Section II.3.
-/

public section

noncomputable section

open CategoryTheory Opposite TauCeti TauCeti.MatlisDual

universe u v t

namespace TauCeti

open ModuleCat

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Small.{v} R] {f : R ⧸ Ring.jacobson R →ₗ[R] E}

section Duality

variable {A : Type t} [Ring A] [Algebra R A] [Module.Finite R A]

/-- *Matlis duality for Artin algebras.* For an injective hull {lean}`E` of $`R / J(R)`, the dual
$`D_R = \operatorname{Hom}_R(-, E)` is an anti-equivalence between the finitely generated left and
the finitely generated right modules over an Artin {lean}`R`-algebra {lean}`A`. -/
@[expose]
def IsInjectiveEnvelope.fgModuleCatMatlisDuality (hf : IsInjectiveEnvelope f) :
    (FGModuleCat.{v} A)ᵒᵖ ≌ FGModuleCat.{v} Aᵐᵒᵖ :=
  have := hf.moduleInjective
  matlisDualityOn.{u, v, v, t} hf.length_quotient_linearMap_eq_one (isFG A) (isFG Aᵐᵒᵖ)
    (fun M (_ : Module.Finite A M) ↦ isFiniteLength_of_finite_trans R A M)
    (fun N (_ : Module.Finite Aᵐᵒᵖ N) ↦ isFiniteLength_of_finite_trans R Aᵐᵒᵖ N)
    (fun M (_ : Module.Finite A M) ↦
      have := hf.finite_op_matlisDual (A := A) (N := M)
      Module.Finite.equiv (matlisDualObjEquiv R E M).symm)
    (fun N (_ : Module.Finite Aᵐᵒᵖ N) ↦
      have := hf.finite_matlisDual_of_finite_op (A := A) (N := N)
      Module.Finite.equiv (matlisDualOpObjEquiv R E N).symm)

@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_obj_obj (hf : IsInjectiveEnvelope f)
    (M : (FGModuleCat.{v} A)ᵒᵖ) :
    (hf.fgModuleCatMatlisDuality.functor.obj M).obj = matlisDualObj R E M.unop.obj :=
  rfl

@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_map_hom (hf : IsInjectiveEnvelope f)
    {M M' : (FGModuleCat.{v} A)ᵒᵖ} (g : M ⟶ M') :
    (hf.fgModuleCatMatlisDuality.functor.map g).hom = matlisDualMap R E g.unop.hom :=
  rfl

@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDuality_inverse_obj_unop_obj
    (hf : IsInjectiveEnvelope f) (N : FGModuleCat.{v} Aᵐᵒᵖ) :
    (hf.fgModuleCatMatlisDuality.inverse.obj N).unop.obj = matlisDualOpObj R E N.obj :=
  rfl

@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDuality_inverse_map_unop_hom
    (hf : IsInjectiveEnvelope f) {N N' : FGModuleCat.{v} Aᵐᵒᵖ} (g : N ⟶ N') :
    (hf.fgModuleCatMatlisDuality.inverse.map g).unop.hom = matlisDualOpMap R E g.hom :=
  rfl

/-- The unit of the Matlis duality is evaluation $`M \to D_R(D_R(M))`. -/
@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDuality_unitIso_inv_app (hf : IsInjectiveEnvelope f)
    (M : (FGModuleCat.{v} A)ᵒᵖ) :
    ((hf.fgModuleCatMatlisDuality (A := A)).unitIso.inv.app M).unop.hom =
      have := hf.moduleInjective
      (matlisDualEvalIso hf.length_quotient_linearMap_eq_one M.unop.obj
        (isFiniteLength_of_finite_trans R A M.unop.obj)).hom :=
  rfl

/-- The inverse of the counit of the Matlis duality is evaluation $`N \to D_R(D_R(N))`. -/
@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDuality_counitIso_inv_app (hf : IsInjectiveEnvelope f)
    (N : FGModuleCat.{v} Aᵐᵒᵖ) :
    ((hf.fgModuleCatMatlisDuality (A := A)).counitIso.inv.app N).hom =
      have := hf.moduleInjective
      (matlisDualEvalIsoOp (A := A) hf.length_quotient_linearMap_eq_one N.obj
        (isFiniteLength_of_finite_trans R Aᵐᵒᵖ N.obj)).hom :=
  rfl

/-- Matlis duality on finitely generated modules is additive, as is every equivalence of
preadditive categories. -/
instance IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_additive
    (hf : IsInjectiveEnvelope f) : (hf.fgModuleCatMatlisDuality (A := A)).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

end Duality

section Regular

variable {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]

/-- The Matlis dual $`D A = \operatorname{Hom}_R(A, E)` of the right regular module, as a finitely
generated left {lean}`A`-module: the image of the regular right module $`A^{mop}` under the Matlis
duality $`(\operatorname{mod}(A))^{op} \simeq \operatorname{mod}(A^{mop})` (an equivalence of
categories). Defining it through the duality, rather than as the module
$`\operatorname{Hom}_R(A, E)`, makes the statements about $`D(A)` the duals of the statements about
the regular module. -/
def IsInjectiveEnvelope.fgModuleCatMatlisDualRegular (hf : IsInjectiveEnvelope f) :
    FGModuleCat.{v} A :=
  ((hf.fgModuleCatMatlisDuality (A := A)).inverse.obj (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)).unop

theorem IsInjectiveEnvelope.fgModuleCatMatlisDualRegular_def (hf : IsInjectiveEnvelope f) :
    hf.fgModuleCatMatlisDualRegular (A := A) =
      ((hf.fgModuleCatMatlisDuality (A := A)).inverse.obj (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)).unop :=
  (rfl)

/-- The underlying module of $`D(A)` is the Matlis dual of the regular right module. -/
@[simp]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDualRegular_obj (hf : IsInjectiveEnvelope f) :
    (hf.fgModuleCatMatlisDualRegular (A := A)).obj =
      matlisDualOpObj R E (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) := by
  rw [fgModuleCatMatlisDualRegular_def, fgModuleCatMatlisDuality_inverse_obj_unop_obj]

/-- The underlying module of $`D(A)` is the Matlis dual $`\operatorname{Hom}_R(A, E)` of the right
regular module $`A^{mop}`. The two sides differ only in the {lean}`R`-action on $`A^{mop}`: through
the algebra map in $`D(A)`, and the usual one in {lean}`MatlisDual R E Aᵐᵒᵖ`. -/
def IsInjectiveEnvelope.fgModuleCatMatlisDualRegularEquiv (hf : IsInjectiveEnvelope f) :
    (hf.fgModuleCatMatlisDualRegular (A := A)).obj ≃ₗ[A] MatlisDual R E Aᵐᵒᵖ :=
  (eqToIso hf.fgModuleCatMatlisDualRegular_obj).toLinearEquiv.trans <|
    (matlisDualOpObjEquiv R E (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)).trans
      -- The `R`-action on `ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ` is passed explicitly: instance search would find
      -- the usual action on `Aᵐᵒᵖ` instead of the action through the algebra map.
      (@MatlisDual.congrOp R _ E _ _ A _ _ Aᵐᵒᵖ _ _ _ _ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) _
        (moduleOfAlgebra R _) _ (isScalarTower_moduleOfAlgebra R _) (LinearEquiv.refl _ _))

/-- {name}`IsInjectiveEnvelope.fgModuleCatMatlisDualRegularEquiv`
is {name}`ModuleCat.matlisDualOpObjEquiv` for the regular right module, read through
{name (full := TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDualRegular_obj)}`fgModuleCatMatlisDualRegular_obj`.
-/
theorem IsInjectiveEnvelope.fgModuleCatMatlisDualRegularEquiv_apply (hf : IsInjectiveEnvelope f)
    (φ : (hf.fgModuleCatMatlisDualRegular (A := A)).obj) (a : Aᵐᵒᵖ) :
    equivLinearMap R E Aᵐᵒᵖ (hf.fgModuleCatMatlisDualRegularEquiv φ) a =
      -- The `R`-action on `ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ` is passed explicitly, as in
      -- `fgModuleCatMatlisDualRegularEquiv`.
      @equivLinearMap R _ E _ _ (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) _ (moduleOfAlgebra R _)
        (matlisDualOpObjEquiv R E _ ((eqToHom hf.fgModuleCatMatlisDualRegular_obj).hom φ)) a := by
  simp [fgModuleCatMatlisDualRegularEquiv]

/-- The Matlis dual of $`D(A)` is the regular right module, by evaluation. -/
def IsInjectiveEnvelope.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso
    (hf : IsInjectiveEnvelope f) :
    (hf.fgModuleCatMatlisDuality (A := A)).functor.obj (op hf.fgModuleCatMatlisDualRegular) ≅
      FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ :=
  (hf.fgModuleCatMatlisDuality (A := A)).functor.mapIso
      (eqToIso (congrArg op hf.fgModuleCatMatlisDualRegular_def)) ≪≫
    (hf.fgModuleCatMatlisDuality (A := A)).counitIso.app (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)

/-- $`D(D(A)) \cong A^{mop}` is the counit of the Matlis duality at the regular right module. -/
theorem IsInjectiveEnvelope.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso_def
    (hf : IsInjectiveEnvelope f) :
    hf.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso (A := A) =
      (hf.fgModuleCatMatlisDuality (A := A)).functor.mapIso
          (eqToIso (congrArg op hf.fgModuleCatMatlisDualRegular_def)) ≪≫
        (hf.fgModuleCatMatlisDuality (A := A)).counitIso.app (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) :=
  (rfl)

/-- The inverse of $`D(D(A)) \cong A^{mop}` sends {lean}`a` to evaluation at {lean}`a`. A pre-simp
lemma ({attr}`simp↓`): it applies before
{name (full := TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_obj_obj)}`fgModuleCatMatlisDuality_functor_obj_obj`
rewrites the type of the morphism. -/
@[simp↓]
theorem IsInjectiveEnvelope.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso_inv_apply
    (hf : IsInjectiveEnvelope f) (a : Aᵐᵒᵖ) (φ : (hf.fgModuleCatMatlisDualRegular (A := A)).obj) :
    equivLinearMap R E _
      (matlisDualObjEquiv R E (hf.fgModuleCatMatlisDualRegular (A := A)).obj
        ((hf.fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso (A := A)).inv.hom a)) φ =
      equivLinearMap R E Aᵐᵒᵖ (hf.fgModuleCatMatlisDualRegularEquiv φ) a := by
  have := hf.moduleInjective
  simp only [fgModuleCatMatlisDualRegularEquiv_apply,
    fgModuleCatMatlisDualObjFgModuleCatMatlisDualRegularIso_def, Iso.trans_inv, Iso.app_inv,
    ObjectProperty.FullSubcategory.comp_hom, fgModuleCatMatlisDuality_counitIso_inv_app,
    Functor.mapIso_inv, eqToIso.inv, eqToHom_map]
  -- The casts along `fgModuleCatMatlisDualRegular_def` and `fgModuleCatMatlisDualRegular_obj` are
  -- identities here, where `D A` unfolds to the dual of the regular right module.
  exact ModuleCat.matlisDualEvalIsoOp_hom_apply (A := A) hf.length_quotient_linearMap_eq_one
    (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) _ a φ

/-- $`D(A)` is an injective object of $`\operatorname{mod}(A)`, as the dual of the projective right
module $`A^{mop}`. -/
instance IsInjectiveEnvelope.injective_fgModuleCatMatlisDualRegular (hf : IsInjectiveEnvelope f) :
    Injective (hf.fgModuleCatMatlisDualRegular (A := A)) := by
  have : Projective (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) := FGModuleCat.projective_of_free Aᵐᵒᵖ _
  have : Projective ((hf.fgModuleCatMatlisDuality (A := A)).inverse.obj
      (FGModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ)) :=
    (hf.fgModuleCatMatlisDuality.symm.map_projective_iff _).2 inferInstance
  exact inferInstanceAs (Injective (unop _))

/-- $`D(A)` is a coseparator of $`\operatorname{mod}(A)`, as the dual of the separator $`A^{mop}` of
$`\operatorname{mod}(A^{mop})`. -/
theorem IsInjectiveEnvelope.isCoseparator_fgModuleCatMatlisDualRegular
    (hf : IsInjectiveEnvelope f) : IsCoseparator (hf.fgModuleCatMatlisDualRegular (A := A)) := by
  rw [hf.fgModuleCatMatlisDualRegular_def, isCoseparator_unop_iff]
  exact (FGModuleCat.isSeparator Aᵐᵒᵖ).of_equivalence hf.fgModuleCatMatlisDuality.symm

/-- *Finitely generated injective modules are summands of finite sums of $`D(A)`*: an injective
object of $`\operatorname{mod}(A)` lies in $`\operatorname{add}(D(A))`. This is the case of the
coseparator $`D(A)` in {name}`CategoryTheory.IsCoseparator.additiveClosure_of_injective`. -/
theorem IsInjectiveEnvelope.additiveClosure_fgModuleCatMatlisDualRegular_of_injective
    (hf : IsInjectiveEnvelope f) (I : FGModuleCat.{v} A) [Injective I] :
    additiveClosure (hf.fgModuleCatMatlisDualRegular (A := A)) I :=
  have := IsArtinianRing.of_finite R A
  hf.isCoseparator_fgModuleCatMatlisDualRegular.additiveClosure_of_injective I

end Regular

end TauCeti
