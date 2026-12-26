/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Morita.Matrix
public import TauCeti.Algebra.Category.ModuleCat.Generator
public import TauCeti.RingTheory.DominantDimension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Morita invariance of the dominant dimension

A *progenerator* $`P` of a ring $`\Gamma`, a finitely generated projective generator, has the
dominant dimension of $`\Gamma` ({forward}`ModuleCat.dominantDimension_eq_of_isGenerator`). Indeed
each of $`P` and $`\Gamma` is a retract of a finite power of the other
({name}`ModuleCat.exists_retract_pi_of_isGenerator_of_projective`), a finite power has at least the
dominant dimension of its factor, with equality for a nonempty power
({name}`ModuleCat.dominantDimension_pi`), and a retract has at least the dominant dimension of the
ambient object ({name}`CategoryTheory.Retract.dominantDimension_le`).

An equivalence {lean}`∀ (A B : Type) [Ring A] [Ring B] (e : ModuleCat A ≌ ModuleCat B), True`
preserves the dominant dimension of objects ({name}`CategoryTheory.Functor.dominantDimension_obj`)
and carries the regular module $`A` to a progenerator of $`B`
({name}`CategoryTheory.Equivalence.isGenerator_functor_obj_self`). So the two rings have the same
dominant dimension ({forward}`CategoryTheory.Equivalence.dominantDimension_eq`). No finiteness of
the rings is needed, and the equivalence need not be linear.

## Main results

* {forward}`ModuleCat.dominantDimension_eq_of_isGenerator`: a progenerator of $`\Gamma` has the
  dominant dimension of $`\Gamma`.
* {forward}`CategoryTheory.Equivalence.dominantDimension_eq`: rings with equivalent module
  categories have the same dominant dimension.
* {forward}`IsMoritaEquivalent.dominantDimension_eq`: *Morita equivalent algebras have the same
  dominant dimension.*
* {forward}`TauCeti.dominantDimension_matrix`: a matrix ring has the dominant dimension of its
  coefficients.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  Studies in Advanced Mathematics 36, CUP (1995), §II.2 and §VI.5.
-/

public section

universe u u'

open CategoryTheory TauCeti

/-- *The dominant dimension of a progenerator.* A finitely generated projective generator {lean}`P`
of {lean}`Γ` has the dominant dimension of {lean}`Γ`: each of {lean}`P` and {lean}`Γ` is a retract
of a finite power of the other, and a finite power has at least the dominant dimension of its
factor. -/
theorem ModuleCat.dominantDimension_eq_of_isGenerator {Γ : Type u} [Ring Γ] (P : ModuleCat.{u} Γ)
    [Module.Finite Γ P] [Module.Projective Γ P] [Module.IsGenerator Γ P] :
    CategoryTheory.dominantDimension P = dominantDimension Γ := by
  have key (X : ModuleCat.{u} Γ) (n : ℕ) : CategoryTheory.dominantDimension X ≤
      CategoryTheory.dominantDimension (ModuleCat.of Γ (Fin n → X)) := by
    rw [ModuleCat.dominantDimension_pi]
    exact le_iInf fun _ ↦ le_rfl
  obtain ⟨m, ⟨r⟩⟩ := ModuleCat.exists_retract_pi_of_projective P
  obtain ⟨n, ⟨r'⟩⟩ :=
    ModuleCat.exists_retract_pi_of_isGenerator_of_projective P (ModuleCat.of Γ Γ)
  rw [dominantDimension_eq_dominantDimension_of]
  exact le_antisymm ((key P n).trans r'.dominantDimension_le)
    ((key (ModuleCat.of Γ Γ) m).trans r.dominantDimension_le)

namespace TauCeti

/-- *Rings with equivalent module categories have the same dominant dimension.* The equivalence
carries the regular module of {lean}`A` to a progenerator of {lean}`B`, which has the dominant
dimension of {lean}`B`. The two module categories may live in different universes. -/
theorem _root_.CategoryTheory.Equivalence.dominantDimension_eq {A : Type u} [Ring A] {B : Type u'}
    [Ring B] (e : ModuleCat.{u} A ≌ ModuleCat.{u'} B) :
    dominantDimension A = dominantDimension B :=
  ((dominantDimension_eq_dominantDimension_of A).trans
    (e.functor.dominantDimension_obj (ModuleCat.of A A)).symm).trans
    (ModuleCat.dominantDimension_eq_of_isGenerator _)

/-- *Morita equivalent algebras have the same dominant dimension.* -/
theorem _root_.IsMoritaEquivalent.dominantDimension_eq {R : Type*} [CommSemiring R] {A B : Type u}
    [Ring A] [Ring B] [Algebra R A] [Algebra R B] (h : IsMoritaEquivalent R A B) :
    dominantDimension A = dominantDimension B :=
  h.cond.some.eqv.dominantDimension_eq

/-- *A matrix ring has the dominant dimension of its coefficients.* -/
@[simp]
theorem dominantDimension_matrix {A : Type u} [Ring A] (ι : Type u) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : dominantDimension (Matrix ι ι A) = dominantDimension A :=
  (IsMoritaEquivalent.matrix A ℤ).dominantDimension_eq.symm

end TauCeti
