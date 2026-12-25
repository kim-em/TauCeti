/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective zeros of a binary quadratic form

A binary quadratic form $`Q = a x^2 + b x y + c y^2` over a field $`K` is homogeneous of degree two,
so whether it vanishes at a nonzero vector depends only on the line through that vector. Its zeros
therefore form a subset {forward_lean}`TauCeti.BinaryQuadraticForm.projectiveZeros Q` of the
projective line $`\mathbb{P}^1(K)`, realised as Mathlib's {name}`Projectivization` of $`K` and
$`\operatorname{Fin}(2) \to K`.

The zero form vanishes at every point. Over $`K = \mathbb{F}_p`, for an integral form $`Q`, a point
is a projective zero of $`Q` modulo $`p` exactly when $`M^{-1} \cdot Q` is integral for an integral
determinant-$`p` matrix $`M` whose $`\operatorname{adj}(M)^{\mathsf{T}}` modulo $`p` has that point
as its image
({name (scope := "TauCeti.NumberTheory.BinaryQuadraticForm.NormalizedAction.Integrality")}`TauCeti.BinaryQuadraticForm.exists_map_eq_normalizedAction_inv_iff`).

## Main definitions

* {forward}`TauCeti.BinaryQuadraticForm.projectiveZeros` of $`Q`: the points of $`\mathbb{P}^1(K)`
  on whose line $`Q` vanishes.

## Main results

* {forward}`TauCeti.BinaryQuadraticForm.mk_mem_projectiveZeros_iff`: the class of a nonzero vector
  $`v` is a zero exactly when $`Q` vanishes at $`v`.
* {forward}`TauCeti.BinaryQuadraticForm.projectiveZeros_zero`: every point is a zero of the zero
  form.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace TauCeti.BinaryQuadraticForm

variable {K : Type*} [Field K] (Q : BinaryQuadraticForm K)

/-- The *projective zeros* of the binary quadratic form {lean}`Q`: the points of the projective line
$`\mathbb{P}^1(K)` whose line in $`K^2` the form vanishes on. Since {lean}`Q` is homogeneous this is
tested on one nonzero vector of the line
({forward}`TauCeti.BinaryQuadraticForm.mk_mem_projectiveZeros_iff`). -/
def projectiveZeros : Set (ℙ K (Fin 2 → K)) :=
  {x | ∀ v ∈ x.submodule, Q.eval (v 0) (v 1) = 0}

variable {Q}

/-- A point is a projective zero of {lean}`Q` when {lean}`Q` vanishes on its line. -/
theorem mem_projectiveZeros {x : ℙ K (Fin 2 → K)} :
    x ∈ Q.projectiveZeros ↔ ∀ v ∈ x.submodule, Q.eval (v 0) (v 1) = 0 :=
  Iff.rfl

/-- The class of a nonzero vector {lean}`v` is a projective zero of {lean}`Q` exactly when {lean}`Q`
vanishes at {lean}`v`. -/
@[simp]
theorem mk_mem_projectiveZeros_iff (v : Fin 2 → K) (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ Q.projectiveZeros ↔ Q.eval (v 0) (v 1) = 0 := by
  simp only [mem_projectiveZeros, Projectivization.submodule_mk, Submodule.mem_span_singleton,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine ⟨fun h ↦ by simpa using h 1, fun h c ↦ ?_⟩
  rw [eval_def] at h
  simp only [Pi.smul_apply, smul_eq_mul, eval_def]
  linear_combination c ^ 2 * h

/-- Membership in the projective zeros can be tested on the chosen representative {lean}`x.rep`. -/
theorem mem_projectiveZeros_iff_eval_rep (x : ℙ K (Fin 2 → K)) :
    x ∈ Q.projectiveZeros ↔ Q.eval (x.rep 0) (x.rep 1) = 0 := by
  conv_lhs => rw [← x.mk_rep]
  exact mk_mem_projectiveZeros_iff _ _

/-- Every point of the projective line is a zero of the zero form. -/
@[simp]
theorem projectiveZeros_zero : (0 : BinaryQuadraticForm K).projectiveZeros = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ ↦ eval_zero _ _

end TauCeti.BinaryQuadraticForm
