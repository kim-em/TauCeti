/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
public import TauCeti.Algebra.Category.FGModuleCat.MatlisDuality.Basic
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.Algebra.Homology.Ext.Opposite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.Projective
import scripts.DocRoles

set_option doc.verso true

/-!
# Matlis duality on $`\operatorname{Ext}`

Let $`A` be an Artin algebra over a commutative Artinian ring $`R`, and let
$`D = \operatorname{Hom}_R(-, E)` be Matlis duality into an injective hull $`E` of $`R / J(R)`. For
finitely generated $`A`-modules $`X` and $`Y`, duality gives an isomorphism
$`\operatorname{Ext}^n_A(X, Y) \cong \operatorname{Ext}^n_{A^{mop}}(D Y, D X)`
({forward}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`). In particular one side vanishes
exactly when the other does
({forward}`TauCeti.IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff`).

The isomorphism is the composite of four identifications.

1. $`\operatorname{Ext}` between finitely generated modules may be computed in
   $`\operatorname{mod}(A) = \operatorname{FGModuleCat}(A)` ({name}`FGModuleCat.extLinearEquiv`).
2. Reversing arrows identifies $`\operatorname{Ext}^n_{\operatorname{mod}(A)}(X, Y)` with
   $`\operatorname{Ext}^n_{\operatorname{mod}(A)^{op}}(Y, X)`
   ({name}`CategoryTheory.Abelian.Ext.opAddEquiv`).
3. Matlis duality is an equivalence $`\operatorname{mod}(A)^{op} \simeq \operatorname{mod}(A^{mop})`
   ({name}`TauCeti.IsInjectiveEnvelope.fgModuleCatMatlisDuality`), hence bijective on
   $`\operatorname{Ext}` ({name}`CategoryTheory.Equivalence.extAddEquiv`).
4. As in step 1, $`\operatorname{Ext}` in $`\operatorname{mod}(A^{mop})` agrees with
   $`\operatorname{Ext}` in {forward_lean}`Mod Aᵐᵒᵖ`.

## Main definitions

* {forward}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`: the isomorphism
  $`\operatorname{Ext}^n_A(X, Y) \simeq_{+} \operatorname{Ext}^n_{A^{mop}}(D(Y), D(X))`.

## Main results

* {forward}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv_mapExactFunctor`: on a class from
  $`\operatorname{mod}(A)`, the isomorphism reverses arrows and applies $`D`.
* {forward}`TauCeti.IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff`:
  $`\operatorname{Ext}^n_{A^{mop}}(D Y, D X)` vanishes exactly when $`\operatorname{Ext}^n_A(X, Y)`
  does.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), Section II.3.
-/

public section

open CategoryTheory CategoryTheory.Abelian Opposite
open scoped ModuleCat.Algebra

universe u v t

namespace TauCeti

attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

variable {R : Type u} [CommRing R] [IsArtinianRing R] {E : Type v} [AddCommGroup E] [Module R E]
  [Small.{v} R] {f : R ⧸ Ring.jacobson R →ₗ[R] E} {A : Type t} [Ring A] [Algebra R A]
  [Module.Finite R A] [Small.{v} A]

-- `Ext` in `ModuleCat.{v} Aᵐᵒᵖ` needs `Aᵐᵒᵖ` to be `v`-small.
local instance : Small.{v} Aᵐᵒᵖ := small_of_injective MulOpposite.unop_injective

/-- The composite of the four identifications, landing in {name}`Ext` between the underlying modules
of the dual objects $`D(Y)` and $`D(X)` of $`\operatorname{mod}(A^{mop})`. -/
private noncomputable def matlisDualExtAddEquivAux (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) :
    Ext X.obj Y.obj n ≃+ Ext (hf.fgModuleCatMatlisDuality.functor.obj (op Y)).obj
      (hf.fgModuleCatMatlisDuality.functor.obj (op X)).obj n :=
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite R Aᵐᵒᵖ
  letI : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
  letI : HasExt.{v} (FGModuleCat.{v} A)ᵒᵖ := hasExt_of_enoughInjectives _
  letI : HasExt.{v} (FGModuleCat.{v} Aᵐᵒᵖ) := hasExt_of_enoughProjectives _
  (FGModuleCat.extLinearEquiv R X Y n).symm.toAddEquiv.trans <|
    (Ext.opAddEquiv X Y n).trans <| (hf.fgModuleCatMatlisDuality.extAddEquiv (op Y) (op X) n).trans
      (FGModuleCat.extLinearEquiv R _ _ n).toAddEquiv

/-- *Matlis duality on {name}`Ext`.* For an Artin {lean}`R`-algebra {lean}`A` and an injective hull
{lean}`E` of $`R / J(R)`, the dual $`D = \operatorname{Hom}_R(-, E)` induces an isomorphism
$`\operatorname{Ext}^n_A(X, Y) \cong \operatorname{Ext}^n_{A^{mop}}(D Y, D X)` for finitely
generated {lean}`A`-modules {lean}`X` and {lean}`Y`.

It is the composite of the identifications of {name}`Ext` in {lean}`Mod A` with {name}`Ext` in
$`\operatorname{mod}(A)`, of {name}`Ext` in $`\operatorname{mod}(A)` with {name}`Ext` in
$`\operatorname{mod}(A)^{op}` with the arguments exchanged, of the latter with {name}`Ext` in
$`\operatorname{mod}(A^{mop})` through the equivalence
$`D : \operatorname{mod}(A)^{op} \simeq \operatorname{mod}(A^{mop})`, and of {name}`Ext` in
$`\operatorname{mod}(A^{mop})` with {name}`Ext` in {lean}`Mod Aᵐᵒᵖ`. -/
noncomputable def IsInjectiveEnvelope.matlisDualExtAddEquiv (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) :
    Ext X.obj Y.obj n ≃+
      Ext (ModuleCat.matlisDualObj R E Y.obj) (ModuleCat.matlisDualObj R E X.obj) n :=
  -- The underlying module of `D Y` in `mod Aᵐᵒᵖ` is `D Y.obj` by the `rfl` lemma
  -- `IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_obj_obj`.
  matlisDualExtAddEquivAux hf X Y n

/-- {name}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv` is the composite
{name}`matlisDualExtAddEquivAux`; the two targets agree by the {name}`rfl` lemma
{name}`IsInjectiveEnvelope.fgModuleCatMatlisDuality_functor_obj_obj`. -/
private theorem matlisDualExtAddEquiv_apply_eq_aux (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) (x : Ext X.obj Y.obj n) :
    hf.matlisDualExtAddEquiv X Y n x = matlisDualExtAddEquivAux hf X Y n x :=
  rfl

/-- *Matlis duality preserves the vanishing of {name}`Ext`*: for finitely generated modules
{lean}`X` and {lean}`Y` over an Artin {lean}`R`-algebra {lean}`A`,
$`\operatorname{Ext}^n_{A^{mop}}(D Y, D X) = 0` exactly when $`\operatorname{Ext}^n_A(X, Y) = 0`.
This follows from the isomorphism {name}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv`. -/
theorem IsInjectiveEnvelope.subsingleton_ext_matlisDualObj_iff (hf : IsInjectiveEnvelope f)
    (X Y : FGModuleCat.{v} A) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.matlisDualObj R E Y.obj) (ModuleCat.matlisDualObj R E X.obj) n) ↔
      Subsingleton (Ext X.obj Y.obj n) :=
  (hf.matlisDualExtAddEquiv X Y n).toEquiv.subsingleton_congr.symm

section Apply

/-! ### The isomorphism on classes from $`\operatorname{mod}(A)`

To state what {forward}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv` does to a class,
{name}`Ext` in $`\operatorname{mod}(A)` and in $`\operatorname{mod}(A^{mop})` has to make sense,
which needs these categories to be abelian. Mathlib provides this for left Noetherian rings, so the
Noetherian hypotheses below are assumed as instances; for an Artin algebra they hold by the
Hopkins-Levitzki theorem. -/

variable [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]

local instance : HasExt.{v} (FGModuleCat.{v} A) := hasExt_of_enoughProjectives _
local instance : HasExt.{v} (FGModuleCat.{v} A)ᵒᵖ := hasExt_of_enoughInjectives _
local instance : HasExt.{v} (FGModuleCat.{v} Aᵐᵒᵖ) := hasExt_of_enoughProjectives _

/-- On the image of a class $`\alpha \in \operatorname{Ext}^n_{\operatorname{mod}(A)}(X, Y)`, the
isomorphism {name}`TauCeti.IsInjectiveEnvelope.matlisDualExtAddEquiv` reverses the arrows of
{lean}`α`, applies the duality $`D : \operatorname{mod}(A)^{op} \simeq \operatorname{mod}(A^{mop})`,
and includes the result into {lean}`Mod Aᵐᵒᵖ`. -/
@[simp]
theorem IsInjectiveEnvelope.matlisDualExtAddEquiv_mapExactFunctor (hf : IsInjectiveEnvelope f)
    {X Y : FGModuleCat.{v} A} {n : ℕ} (α : Ext X Y n) :
    hf.matlisDualExtAddEquiv X Y n (α.mapExactFunctor (forget₂ _ (ModuleCat.{v} A))) =
      ((Ext.opAddEquiv X Y n α).mapExactFunctor hf.fgModuleCatMatlisDuality.functor).mapExactFunctor
        (forget₂ _ (ModuleCat.{v} Aᵐᵒᵖ)) := by
  rw [matlisDualExtAddEquiv_apply_eq_aux]
  simp only [matlisDualExtAddEquivAux, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv,
    LinearEquiv.coe_addEquiv_apply, FGModuleCat.extLinearEquiv_symm_mapExactFunctor,
    Equivalence.extAddEquiv_apply, FGModuleCat.extLinearEquiv_apply]
  -- The two sides agree up to the instance arguments built inside `matlisDualExtAddEquivAux`.
  rfl

end Apply

end TauCeti
