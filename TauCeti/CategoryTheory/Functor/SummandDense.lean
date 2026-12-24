/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import scripts.DocRoles

set_option doc.verso true

/-!
# Summand-dense functors

A functor $`T : C \to D` into a category with binary biproducts is _summand-dense_ (Weibel calls
such a functor _cofinal_) when every object $`X` of $`D` is a direct summand of an object in the
essential image of $`T`: there is an object $`Y` of $`D` with $`X \boxplus Y \cong T(P)` for some
$`P`.

This is the hypothesis under which the relative Grothendieck group $`K_0(T)` of $`T` fits into the
exact sequence $`K_0(T) \to K_0(C) \to K_0(D)`. The guiding example is extension of scalars along a
ring homomorphism $`R \to S` on finitely generated projective modules: every finitely generated
projective $`S`-module is a direct summand of a free module $`S^n`, which is the extension of
$`R^n`. An essentially surjective functor is summand-dense.

## Main definitions

* {forward}`CategoryTheory.Functor.IsSummandDense` $`T`: every object of $`D` has a complement whose
  biproduct with it lies in the essential image of $`T`.

## Main results

* {forward}`CategoryTheory.Functor.IsSummandDense.exists_biprod_iso`: every object $`X` of $`D` has
  a complement $`Y` with $`X \boxplus Y \cong T(P)` for some object $`P` of $`C`.
* {forward}`CategoryTheory.Functor.isSummandDense_of_essSurj`: essentially surjective functors are
  summand-dense.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II,
  Exercise 2.17 (cofinal functors and the relative group $`K_0(T)`).
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms D] [HasBinaryBiproducts D]

/-- A functor {lean}`T : C ⥤ D` is *summand-dense* (cofinal, in Weibel's terminology) when every
object of {lean}`D` is a direct summand of an object in the essential image of {lean}`T`: for each
$`X` there is $`Y` with $`X \boxplus Y` in the essential image. -/
class IsSummandDense (T : C ⥤ D) : Prop where
  /-- Every object {lean}`X` has a complement $`Y` such that $`X \boxplus Y` lies in the essential
  image. -/
  exists_biprod_mem_essImage (X : D) : ∃ Y : D, T.essImage (X ⊞ Y)

/-- For a summand-dense functor {lean}`T`, every object {lean}`X` has a complement $`Y` with
$`X \boxplus Y \cong T(P)`. -/
theorem IsSummandDense.exists_biprod_iso (T : C ⥤ D) [T.IsSummandDense] (X : D) :
    ∃ (Y : D) (P : C), Nonempty (X ⊞ Y ≅ T.obj P) := by
  obtain ⟨Y, P, ⟨e⟩⟩ := IsSummandDense.exists_biprod_mem_essImage (T := T) X
  exact ⟨Y, P, ⟨e.symm⟩⟩

/-- An essentially surjective functor is summand-dense: every object, in particular $`X \boxplus X`,
lies in its essential image. -/
instance isSummandDense_of_essSurj (T : C ⥤ D) [T.EssSurj] : T.IsSummandDense where
  exists_biprod_mem_essImage X := ⟨X, EssSurj.mem_essImage T _⟩

end CategoryTheory.Functor
