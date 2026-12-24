/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A converse to Schur's lemma when subobjects split

In a preadditive category with kernels, an object $`X` into which every monomorphism splits is
simple exactly when its endomorphism ring is nontrivial and every nonzero endomorphism is a
unit. This criterion retains division endomorphism rings larger than the coefficient field,
as occur for representations over nonsplitting fields. The splitting hypothesis concerns
subobjects of $`X` only; it holds, for instance, when every object is injective, or for
semisimple modules over an arbitrary ring.

The sufficiency ({forward}`CategoryTheory.simple_of_nontrivial_end_of_isUnit`) needs no kernels, nor
do its consequences below. The nontriviality condition excludes zero objects. Splitting is essential
for the converse: an arbitrary object with a division endomorphism ring need not be simple.
{forward}`CategoryTheory.simple_of_mulEquiv_end` transports this criterion along a multiplicative
isomorphism from a group with zero, such as a division ring. In a $`k`-linear category, a
one-dimensional endomorphism space suffices for simplicity of such an object over any division ring
$`k` ({forward}`CategoryTheory.simple_of_finrank_end_eq_one`); algebraic closure is not needed.

## Finite-dimensional representations

After importing {module -checked}`Mathlib.RepresentationTheory.FinGroupCharZero`, apply
{name}`CategoryTheory.simple_iff_nontrivial_end_and_isUnit` with argument $`V` to $`V` in
{name (scope := "Mathlib.RepresentationTheory.FinGroupCharZero")}`FDRep` over $`k` and $`G`, where
$`k` is a field, $`G` is a finite group, and {name}`NeZero` holds for {name}`Nat.card` of $`G` cast
into $`k`. Mathlib's Maschke instance supplies injectivity of every such representation, so every
monomorphism $`f` into $`V` splits, with retraction
{name (scope := "Mathlib.CategoryTheory.Preadditive.Injective.Basic")}`CategoryTheory.Injective.factorThru`
of the identity along $`f`. In particular,
taking $`V` to be the induced representation of $`A` gives the endomorphism-division criterion for
induction over arbitrary fields whose characteristic does not divide the group order; neither
characteristic zero nor algebraic closure is needed.

## References

* J.-P. Serre, _Linear Representations of Finite Groups_, §2.2, Schur's lemma.
* Mathlib's {name}`CategoryTheory.isIso_of_hom_simple` supplies the forward implication. The
  converse uses the retraction argument of
  {name (scope := "Mathlib.RepresentationTheory.FinGroupCharZero")}`FDRep.simple_iff_end_is_rank_one`,
  replacing its scalar-endomorphism hypothesis by invertibility of nonzero endomorphisms.
-/

public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Preadditive C]

/-- If every monomorphism into {lean}`X` splits, an object whose endomorphism ring is nontrivial and
in which every nonzero element is a unit is simple. -/
theorem simple_of_nontrivial_end_of_isUnit (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f)
    [Nontrivial (End X)] (hunit : ∀ f : End X, f ≠ 0 → IsUnit f) : Simple X := by
  refine ⟨fun {Y} f _ => ⟨fun hi hf => ?_, fun hf => ?_⟩⟩
  · have hzero : (1 : End X) = 0 := by
      apply End.ext
      simpa using congrArg (fun g : Y ⟶ X => inv f ≫ g) hf
    exact one_ne_zero hzero
  · have := hsplit f
    have hp : retraction f ≫ f ≠ 0 := by
      intro h
      apply hf
      calc
        f = (f ≫ retraction f) ≫ f := by rw [IsSplitMono.id, Category.id_comp]
        _ = 0 := by rw [Category.assoc, h, comp_zero]
    have hu : IsUnit (End.of (retraction f ≫ f)) :=
      hunit _ (fun h => hp (congrArg End.asHom h))
    have : IsIso (retraction f ≫ f) := (isUnit_iff_isIso _).mp hu
    have : Epi f := epi_of_epi (retraction f) f
    exact isIso_of_epi_of_isSplitMono f

/-- If every monomorphism into {lean}`X` splits, simplicity of {lean}`X` is equivalent to having a
nontrivial endomorphism ring in which every nonzero element is a unit. -/
theorem simple_iff_nontrivial_end_and_isUnit [HasKernels C] (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f) :
    Simple X ↔ Nontrivial (End X) ∧ ∀ f : End X, f ≠ 0 → IsUnit f := by
  constructor
  · intro h
    exact ⟨inferInstance, fun f hf => isUnit_iff_ne_zero.mpr hf⟩
  · rintro ⟨_, hunit⟩
    exact simple_of_nontrivial_end_of_isUnit X hsplit hunit

/-- If every monomorphism into {lean}`X` splits, an object whose endomorphism monoid is
multiplicatively isomorphic to a group with zero, for instance a division ring, is simple. -/
theorem simple_of_mulEquiv_end (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f) {D : Type*}
    [GroupWithZero D] (e : D ≃* End X) : Simple X := by
  have : Nontrivial (End X) := e.symm.toEquiv.nontrivial
  refine simple_of_nontrivial_end_of_isUnit X hsplit fun f hf => ?_
  have hne : e.symm f ≠ 0 := by simpa using hf
  simpa using (isUnit_iff_ne_zero.mpr hne).map e

/-- If every monomorphism into {lean}`X` splits, a one-dimensional endomorphism space forces
simplicity over any division ring. The converse requires a scalar-Schur hypothesis. -/
theorem simple_of_finrank_end_eq_one (k : Type*) [DivisionRing k] [Linear k C] (X : C)
    (hsplit : ∀ ⦃Y : C⦄ (f : Y ⟶ X) [Mono f], IsSplitMono f)
    (h : Module.finrank k (X ⟶ X) = 1) : Simple X := by
  have hEnd : Module.finrank k (End X) = 1 :=
    (End.linearEquiv (R := k) (X := X)).finrank_eq.trans h
  have : Nontrivial (End X) := Module.nontrivial_of_finrank_eq_succ hEnd
  have hspan := (finrank_eq_one_iff_of_ne_zero' (1 : End X) one_ne_zero).mp hEnd
  refine simple_of_nontrivial_end_of_isUnit X hsplit fun f hf => ?_
  obtain ⟨c, rfl⟩ := hspan f
  have hc : c ≠ 0 := by rintro rfl; exact hf (zero_smul k 1)
  refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [hc]

end CategoryTheory
