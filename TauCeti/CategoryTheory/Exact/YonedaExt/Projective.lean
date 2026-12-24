/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import TauCeti.CategoryTheory.Exact.YonedaExt.LongExact
public import TauCeti.CategoryTheory.Exact.YonedaExt.TrivialIdeal
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{Ext}^1` and the projective stable category through a conflation with projective
middle term

Let $`E` be an exact structure and $`e : X \longrightarrow P \longrightarrow Z` a conflation whose
middle term $`P` is relatively projective. Since $`\operatorname{Ext}^1_E(P, W) = 0`, the long exact
sequence of $`e` makes the connecting map
$`\operatorname{Hom}(X, W) \to \operatorname{Ext}^1_E(Z, W)`, $`v \mapsto v_* [e]`, surjective, with
kernel the morphisms extending along the inflation $`X \longrightarrow P`. Dually, a morphism
$`Y \longrightarrow Z` factors through a relative projective exactly when it lifts along the
deflation $`P \longrightarrow Z`. In an $`R`-linear category this gives two $`R`-linear
identifications of cokernels of $`\operatorname{Hom}` maps:

* $`\operatorname{Ext}^1_E(Z, W) \cong \operatorname{coker}(\operatorname{Hom}(P, W) \to \operatorname{Hom}(X, W))`;
* $`(E/\mathcal{P})(Y, Z) \cong \operatorname{coker}(\operatorname{Hom}(Y, P) \to \operatorname{Hom}(Y, Z))`,
  in the projective stable category.

These are the categorical sides of the covariant and contravariant defects of $`e`, and are dual to
{module -checked}`TauCeti.CategoryTheory.Exact.YonedaExt.Injective`.

## Main definitions

* {forward}`TauCeti.ExactStructure.ProjectivePresentation.extension`: a projective presentation as
  an extension.
* {forward}`TauCeti.ExactStructure.Extension.homQuotientEquivExt1OfIsProjective`:
  $`\operatorname{Ext}^1_E(Z, W) \cong \operatorname{coker}(\operatorname{Hom}(P, W) \to \operatorname{Hom}(X, W))`.
* {forward}`TauCeti.ExactStructure.Extension.homQuotientEquivStableHom`:
  $`(E/\mathcal{P})(Y, Z) \cong \operatorname{coker}(\operatorname{Hom}(Y, P) \to \operatorname{Hom}(Y, Z))`.

## Main results

* {forward}`TauCeti.ExactStructure.Extension.exists_mk_pushout_eq_of_isProjective`: every class in
  $`\operatorname{Ext}^1_E(Z, W)` is a cobase change of $`[e]`.
* {forward}`TauCeti.ExactStructure.Extension.isFiniteLength_ext1_of_isProjective`: it suffices to
  bound the length of $`\operatorname{Hom}(X, W)` for a conflation
  $`X \longrightarrow P \longrightarrow Z` with projective middle term.
* {forward}`TauCeti.ExactStructure.EnoughProjectives.isFiniteLength_ext1`: if
  $`\operatorname{Hom}(-, W)` takes values of finite length, then so does
  $`\operatorname{Ext}^1_E(-, W)`.

## References

* H. Krause, _A short proof for Auslander's defect formula_, Linear Algebra Appl. *365* (2003),
  267–270.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ExactStructure

variable {E : ExactStructure C} {W X Y Z : C}

/-- A projective presentation $`K \longrightarrow P \longrightarrow X` as an extension of {lean}`X`
by $`K`. -/
def ProjectivePresentation.extension (P : E.ProjectivePresentation X) : E.Extension X P.K :=
  Extension.ofConflation (ShortComplex.mk P.i P.p P.zero) P.conflation

/-- The middle term of the extension of a projective presentation
$`K \longrightarrow P \longrightarrow X` is {lean}`P`. -/
@[simp]
theorem ProjectivePresentation.extension_obj (P : E.ProjectivePresentation X) :
    P.extension.obj = P.P :=
  Extension.ofConflation_obj _ _

/-- The short complex of the extension of a projective presentation is
$`K \longrightarrow P \longrightarrow X`. -/
@[simp]
theorem ProjectivePresentation.extension_shortComplex (P : E.ProjectivePresentation X) :
    P.extension.shortComplex = ShortComplex.mk P.i P.p P.zero :=
  Extension.ofConflation_shortComplex _ _

/-- The middle term of the extension of a projective presentation is relatively projective. -/
theorem ProjectivePresentation.isProjective_extension_obj (P : E.ProjectivePresentation X) :
    E.isProjective P.extension.obj := by
  rw [P.extension_obj]
  exact P.isProjective

namespace Extension

variable (e : E.Extension Z X) (he : E.isProjective e.obj)
include he

/-- *Every class is a cobase change of a conflation with projective middle term.* If the middle term
of $`e : X \longrightarrow P \longrightarrow Z` is relatively projective, every class
$`\xi \in \operatorname{Ext}^1_E(Z, W)` is $`v_* [e]` for some $`v : X \longrightarrow W`. -/
theorem exists_mk_pushout_eq_of_isProjective (ξ : E.Ext1 Z W) :
    ∃ v : X ⟶ W, (Ext1.mk e).pushout v = ξ :=
  (Ext1.pullback_g_eq_zero_iff e ξ).mp ((isProjective_iff_forall_ext1_eq_zero _).mp he W _)

omit he

section Linear

variable (R : Type*) [Ring R] [Linear R C]

/-- The connecting map $`v \mapsto v_* [e]`, as an {lean}`R`-linear map
$`\operatorname{Hom}(X, W) \to \operatorname{Ext}^1_E(Z, W)`. -/
private noncomputable def pushoutConnectingLinearMap (W : C) : (X ⟶ W) →ₗ[R] E.Ext1 Z W where
  toFun v := (Ext1.mk e).pushout v
  map_add' u v := Ext1.pushout_add _ u v
  map_smul' r v := Ext1.pushout_smul r _ v

include he

/-- *$`\operatorname{Ext}^1` as a cokernel.* If the middle term of
$`e : X \longrightarrow P \longrightarrow Z` is relatively projective, $`v \mapsto v_* [e]`
identifies the cokernel of $`\operatorname{Hom}(P, W) \to \operatorname{Hom}(X, W)` with
$`\operatorname{Ext}^1_E(Z, W)`. -/
noncomputable def homQuotientEquivExt1OfIsProjective (W : C) :
    ((X ⟶ W) ⧸ LinearMap.range (Linear.leftComp R W e.f)) ≃ₗ[R] E.Ext1 Z W :=
  Submodule.quotEquivOfEq _ _ (by
      ext v
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      exact (e.exact_f_comp_mk_pushout W v).symm) ≪≫ₗ
    (pushoutConnectingLinearMap e R W).quotKerEquivOfSurjective
      (e.exists_mk_pushout_eq_of_isProjective he)

/-- The class of $`v : X \longrightarrow W` corresponds to the cobase change $`v_* [e]`. -/
@[simp]
theorem homQuotientEquivExt1OfIsProjective_mk {W : C} (v : X ⟶ W) :
    e.homQuotientEquivExt1OfIsProjective he R W (Submodule.Quotient.mk v) =
      (Ext1.mk e).pushout v :=
  (rfl)

/-- For a conflation $`X \longrightarrow P \longrightarrow Z` with relatively projective middle
term, $`\operatorname{Ext}^1_E(Z, W)` has finite length if $`\operatorname{Hom}(X, W)` does. -/
theorem isFiniteLength_ext1_of_isProjective (W : C) (hW : IsFiniteLength R (X ⟶ W)) :
    IsFiniteLength R (E.Ext1 Z W) :=
  (e.homQuotientEquivExt1OfIsProjective he R W).isFiniteLength
    (hW.of_surjective (Submodule.mkQ_surjective _))

/-- *Stable $`\operatorname{Hom}` as a cokernel.* If the middle term of
$`e : X \longrightarrow P \longrightarrow Z` is relatively projective, the quotient functor
identifies the cokernel of $`\operatorname{Hom}(Y, P) \to \operatorname{Hom}(Y, Z)` with the
$`\operatorname{Hom}` space of the projective stable category. -/
noncomputable def homQuotientEquivStableHom (Y : C) :
    ((Y ⟶ Z) ⧸ LinearMap.range (Linear.rightComp R Y e.g)) ≃ₗ[R]
      (E.projectiveStableFunctor.obj Y ⟶ E.projectiveStableFunctor.obj Z) :=
  Submodule.quotEquivOfEq _ _ (by
      ext f
      rw [LinearMap.mem_range, MorphismIdeal.mem_homSubmodule,
        mem_projectiveStableIdeal_iff_of_isDeflation (E.isDeflation_g e.conflation) he]
      simp only [Linear.rightComp_apply]) ≪≫ₗ
    E.projectiveStableIdeal.homLinearEquiv R Y Z

/-- The class of $`f : Y \longrightarrow Z` corresponds to its image in the projective stable
category. -/
@[simp]
theorem homQuotientEquivStableHom_mk {Y : C} (f : Y ⟶ Z) :
    e.homQuotientEquivStableHom he R Y (Submodule.Quotient.mk f) =
      E.projectiveStableFunctor.map f := by
  simp [homQuotientEquivStableHom]

end Linear

end Extension

/-- In an exact category with enough projectives, $`\operatorname{Ext}^1_E(Z, W)` has finite length
if every $`\operatorname{Hom}(K, W)` has finite length. -/
theorem EnoughProjectives.isFiniteLength_ext1 (h : E.EnoughProjectives)
    (R : Type*) [Ring R] [Linear R C] (Z W : C)
    (hW : ∀ K : C, IsFiniteLength R (K ⟶ W)) : IsFiniteLength R (E.Ext1 Z W) := by
  let P := h.projectivePresentation Z
  exact P.extension.isFiniteLength_ext1_of_isProjective P.isProjective_extension_obj R W (hW P.K)

end ExactStructure

end TauCeti
