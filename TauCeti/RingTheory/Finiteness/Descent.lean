/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Localization.Pi
import TauCeti.Algebra.Module.PseudoCoherent.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithfully flat descent of module finiteness

A module is finitely presented if its scalar extension along a faithfully flat algebra is
finitely presented. This is degree-one pseudocoherence descent, and supplies the module input
to descent of finite locally free sheaves.

Both finite generation and finite presentation also descend along a finite family of algebras
$`A \to B_i` whose product $`A \to \prod_i B_i` is faithfully flat, the algebraic form of an fpqc
covering family. This reduces to the case of a single faithfully flat map because a module over a
finite product $`\prod_i B_i` is finite (finitely presented) once each of its base changes to the
factors is: the factor $`B_i` is the localization of $`\prod_j B_j` away from the idempotent
$`e_i`, the value of {name}`Pi.single` at $`i` and $`1`
({name}`Pi.isLocalization_away_single`), and these idempotents generate the unit ideal.

## Main declarations

* {forward}`Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat`:
  descent of finite presentation along one faithfully flat algebra.
* {forward}`Module.Finite.of_finite_tensorProduct_pi`,
  {forward}`Module.FinitePresentation.of_finitePresentation_tensorProduct_pi`: a module over a
  finite product of rings is finite (finitely presented) if its base changes to the factors are.
* {forward}`Module.Finite.of_finite_tensorProduct_of_faithfullyFlat_pi`,
  {forward}`Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat_pi`:
  descent along a finite family of algebras with faithfully flat product.
-/

public section

open TensorProduct

/-- Finite presentation of modules descends along faithfully flat maps. -/
lemma Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (B : Type*) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    [Module.FinitePresentation B (B ⊗[A] M)] : Module.FinitePresentation A M := by
  exact TauCeti.Huber.IsPseudoCoherentOver.one_iff.mp
    (TauCeti.Huber.IsPseudoCoherentOver.of_baseChange B
      (TauCeti.Huber.IsPseudoCoherentOver.one_iff.mpr inferInstance))

section Pi

variable {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)] {X : Type*}

/-- *Finite generation over a finite product of rings is checked on the factors.* A module over
$`\prod_i B_i` is finitely generated if each of its base changes $`B_i \otimes X` to the factors is.
-/
theorem Module.Finite.of_finite_tensorProduct_pi [AddCommMonoid X] [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.Finite (B i) (B i ⊗[∀ j, B j] X)) :
    Module.Finite (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have := Pi.isLocalization_away_singleIndex (B := B)
  exact Module.Finite.of_localizationSpan' _ (Ideal.span_single_eq_top B)
    (Rₚ := fun g ↦ B (Pi.singleIndex g)) (fun g ↦ TensorProduct.mk _ (B (Pi.singleIndex g)) X 1)
    fun g ↦ h (Pi.singleIndex g)

/-- *Finite presentation over a finite product of rings is checked on the factors.* A module over
$`\prod_i B_i` is finitely presented if each of its base changes $`B_i \otimes X` to the factors is.
-/
theorem Module.FinitePresentation.of_finitePresentation_tensorProduct_pi [AddCommGroup X]
    [Module (∀ i, B i) X]
    (h : letI (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
      ∀ i, Module.FinitePresentation (B i) (B i ⊗[∀ j, B j] X)) :
    Module.FinitePresentation (∀ i, B i) X := by
  classical
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have := Pi.isLocalization_away_singleIndex (B := B)
  exact Module.FinitePresentation.of_localizationSpan' _ (Ideal.span_single_eq_top B)
    (Rₚ := fun g ↦ B (Pi.singleIndex g)) (fun g ↦ TensorProduct.mk _ (B (Pi.singleIndex g)) X 1)
    fun g ↦ h (Pi.singleIndex g)

end Pi

section FaithfullyFlatPi

variable {A : Type*} [CommRing A] {ι : Type*} [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)] [Module.FaithfullyFlat A (∀ i, B i)]
  {M : Type*} [AddCommGroup M] [Module A M]

/-- *Finite generation descends along an fpqc covering family.* If $`A \to \prod_i B_i` is
faithfully flat for a finite family of {lean}`A`-algebras $`B_i`, and each base change
$`B_i \otimes M` is a finitely generated $`B_i`-module, then {lean}`M` is a finitely generated
{lean}`A`-module. -/
theorem Module.Finite.of_finite_tensorProduct_of_faithfullyFlat_pi
    (h : ∀ i, Module.Finite (B i) (B i ⊗[A] M)) : Module.Finite A M := by
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (i : ι) : IsScalarTower A (∀ j, B j) (B i) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (∀ i, B i) ((∀ i, B i) ⊗[A] M) := .of_finite_tensorProduct_pi fun i ↦
    have := h i
    .equiv (AlgebraTensorModule.cancelBaseChange A (∀ j, B j) (B i) (B i) M).symm
  exact .of_finite_tensorProduct_of_faithfullyFlat (∀ i, B i)

/-- *Finite presentation descends along an fpqc covering family.* If $`A \to \prod_i B_i` is
faithfully flat for a finite family of {lean}`A`-algebras $`B_i`, and each base change
$`B_i \otimes M` is a finitely presented $`B_i`-module, then {lean}`M` is a finitely presented
{lean}`A`-module. -/
theorem Module.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat_pi
    (h : ∀ i, Module.FinitePresentation (B i) (B i ⊗[A] M)) : Module.FinitePresentation A M := by
  let (i : ι) : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have (i : ι) : IsScalarTower A (∀ j, B j) (B i) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FinitePresentation (∀ i, B i) ((∀ i, B i) ⊗[A] M) :=
    .of_finitePresentation_tensorProduct_pi fun i ↦
      have := h i
      .of_equiv (AlgebraTensorModule.cancelBaseChange A (∀ j, B j) (B i) (B i) M).symm
  exact .of_finitePresentation_tensorProduct_of_faithfullyFlat (∀ i, B i)

end FaithfullyFlatPi
