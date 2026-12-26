/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TensorProduct.Unit
public import TauCeti.RingTheory.Huber.Pair.Finite.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Finiteness of the coprojection and the plus ring of the other factor

Finiteness of the coprojection $`(C, C^+) \to (C, C^+) \widehat{\otimes}_A (B, B^+)` as a morphism
of Huber pairs constrains the plus ring $`B^+` of the other factor. The completed tensor plus ring
contains the image of $`B^+`, and a finite morphism makes it integral over the image of $`C^+`. When
the coprojection is injective, every element of $`A` landing in $`B^+` therefore lands in the
integrally closed $`C^+`
({forward (full := TauCeti.Huber.Pair.completedTensor.algebraMap_mem_plus_of_isFinite_inl)}`Pair.completedTensor.algebraMap_mem_plus_of_isFinite_inl`).

Over the base itself, with $`B = C = A` complete and Hausdorff, the coprojection
$`(A, A^+_1) \to (A, A^+_1) \widehat{\otimes}_A (A, A^+_2)` is finite only if $`A^+_2 \le A^+_1`
({forward (full := TauCeti.Huber.Pair.completedTensor.plus_le_of_isFinite_inl_self)}`Pair.completedTensor.plus_le_of_isFinite_inl_self`),
and when $`A^+_1 \le A^+_2` the right unit carries the completed tensor plus ring onto $`A^+_2`
({name (full := TauCeti.Huber.Pair.completedTensor.rightUnitor_plus_self)}`Pair.completedTensor.rightUnitor_plus_self`
in {module}`TauCeti.RingTheory.Huber.TensorProduct.Unit`). So for $`A^+_1 \subsetneq A^+_2` the
completed tensor product is $`(A, A^+_2)` and the coprojection is the identity ring map
$`(A, A^+_1) \to (A, A^+_2)`, which is not finite. This is why finite étale base change of Huber
pairs uses the integral-closure plus ring on the finite étale factor
({name (scope := "TauCeti.RingTheory.Huber.TensorProduct.Finite.Etale")}`TauCeti.Huber.Pair.completedTensor.isFiniteEtale_inl`).

## Main results

* {forward}`TauCeti.Huber.Pair.completedTensor.algebraMap_mem_plus_of_isFinite_inl`: if the
  coprojection from $`(C, C^+)` is finite and injective, then $`a \in A` with image in $`B^+` has
  image in $`C^+`.
* {forward}`TauCeti.Huber.Pair.completedTensor.plus_le_of_isFinite_inl_self`: over the base, a
  finite coprojection forces $`A^+_2 \le A^+_1`.
-/

public section

namespace TauCeti.Huber.Pair.completedTensor

section General

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsHuberRing B] [IsHuberRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)]
  {T : Pair C} {U : Pair B}

/-- *A finite injective coprojection pulls the other factor's plus ring back into its own.* If
$`(C, C^+) \to (C, C^+) \widehat{\otimes}_A (B, B^+)` is a finite morphism of Huber pairs with
injective ring map, then every $`a : A` whose image lies in $`B^+` has image in $`C^+`: its image in
the completed tensor plus ring is integral over the image of $`C^+`, and $`C^+` is integrally closed
in {lean}`C`. -/
theorem algebraMap_mem_plus_of_isFinite_inl (h : (inl A T U).IsFinite)
    (hinj : Function.Injective (CompletedTensor.inl A C B)) {a : A}
    (ha : algebraMap A B a ∈ U.plus) : algebraMap A C a ∈ T.plus := by
  refine h.mem_plus_of_injective (by rwa [toRingHom_inl]) ?_
  rw [toRingHom_inl, CompletedTensor.inl_algebraMap, ← CompletedTensor.inr_algebraMap]
  exact T.inr_mem_completedTensor_plus U ha

end General

section Self

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A] [CompleteSpace A] [T2Space A] {S T : Pair A}

/-- *Over the base, a finite coprojection does not enlarge the plus ring.* For two Huber pairs
$`(A, A^+_1)` and $`(A, A^+_2)` on the same complete Hausdorff ring, if the coprojection
$`(A, A^+_1) \to (A, A^+_1) \widehat{\otimes}_A (A, A^+_2)` is finite then $`A^+_2 \le A^+_1`. -/
theorem plus_le_of_isFinite_inl_self (h : (inl A S T).IsFinite) : T.plus ≤ S.plus := fun _ ha ↦
  algebraMap_mem_plus_of_isFinite_inl h
    (Function.LeftInverse.injective (CompletedTensor.rightUnitor_inl A A)) ha

end Self

end TauCeti.Huber.Pair.completedTensor
