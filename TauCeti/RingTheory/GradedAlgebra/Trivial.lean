/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial
public import TauCeti.LinearAlgebra.Graded.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The trivial grading of an algebra

The trivial grading {name}`TauCeti.trivialGrading` of
{module}`TauCeti.Algebra.Module.GradedModule.Trivial`, concentrated in degree zero, is an internal
{name}`GradedAlgebra` when the module is an algebra. This file records that instance, whose
decomposition and degree projection come from the module-level file, and shows that the unit map
{name}`Algebra.linearMap` applied to $`R` and $`A` from $`\operatorname{trivialGrading}(R, R)` into
any $`\mathbb{Z}`-indexed family $`\mathcal{A}` with $`1 \in \mathcal{A} 0` has degree $`0`. This
grading is the canonical target for augmentations of integer-graded algebras and the grading of
coefficients in degree-zero examples.

## Main results

* {forward}`TauCeti.instGradedAlgebraTrivialGrading`: the trivial grading of an algebra is a graded
  algebra.
* {forward}`TauCeti.isHomogeneous_algebraLinearMap`: {name}`Algebra.linearMap` applied to $`R` and
  $`A` is homogeneous of degree $`0` from $`\operatorname{trivialGrading}(R, R)` to $`\mathcal{A}`
  whenever {name}`SetLike.GradedOne` holds for 𝒜.
* {forward}`TauCeti.algebraMap_mem_of_mem_trivialGrading`: {name}`algebraMap` applied to $`R` and
  $`A` sends each piece of $`\operatorname{trivialGrading}(R, R)` into the piece of $`\mathcal{A}`
  of the same degree.
-/

public section

namespace TauCeti

section Algebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The trivial grading is an internal grading: an element is its own degree-zero component, and
all nonzero-degree components vanish. -/
instance instGradedAlgebraTrivialGrading : GradedAlgebra (trivialGrading R A) where
  one_mem := by simp
  mul_mem := by
    intro p q a b ha hb
    rcases (mem_trivialGrading_iff R A).mp ha with rfl | rfl
    · rcases (mem_trivialGrading_iff R A).mp hb with rfl | rfl <;> simp
    · simp
  __ := instDecompositionTrivialGrading R A

end Algebra

/-- The algebra unit map {lean}`Algebra.linearMap R A` is homogeneous of degree $`0` from the
trivially graded base ring {lean}`trivialGrading R R` into any $`\mathbb{Z}`-indexed family
{lean}`𝒜` with {lean}`1 ∈ 𝒜 0`. -/
theorem isHomogeneous_algebraLinearMap {R A σ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [SetLike σ A] [ZeroMemClass σ A] [SMulMemClass σ R A] (𝒜 : ℤ → σ) [SetLike.GradedOne 𝒜] :
    LinearMap.IsHomogeneous (Algebra.linearMap R A) (trivialGrading R R) 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ r hr => by
    rcases (mem_trivialGrading_iff R R).mp hr with rfl | rfl
    · rw [add_zero, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact SMulMemClass.smul_mem r (SetLike.one_mem_graded 𝒜)
    · simp

/-- The algebra map sends the degree-{lean}`i` piece of the trivially graded base ring
{lean}`trivialGrading R R` into {lean}`𝒜 i`. This is the compatibility hypothesis for extending
scalars from {lean}`trivialGrading R R` to {lean}`𝒜`. -/
theorem algebraMap_mem_of_mem_trivialGrading {R A σ : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [SetLike σ A] [ZeroMemClass σ A] [SMulMemClass σ R A] (𝒜 : ℤ → σ)
    [SetLike.GradedOne 𝒜] ⦃i : ℤ⦄ ⦃r : R⦄ (hr : r ∈ trivialGrading R R i) :
    algebraMap R A r ∈ 𝒜 i := by
  simpa using (isHomogeneous_algebraLinearMap 𝒜).map_mem hr

end TauCeti
