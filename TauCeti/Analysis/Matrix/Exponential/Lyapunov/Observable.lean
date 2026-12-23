/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.ObservableLyapunov
import TauCeti.Analysis.Matrix.Exponential.ReachabilityGramian
import scripts.DocRoles

set_option doc.verso true

/-!
# Lyapunov stability with an observable output

For a real observable pair $`(A, C)`, the matrix $`A` is Hurwitz if and only if
$`A^T P + P A = -(C^T C)` admits a positive definite solution $`P`, even when $`C^T C` is singular
({forward}`Matrix.IsObservable.isHurwitz_iff_exists_posDef_lyapunov`).

To conclude stability it suffices to have a positive semidefinite $`P` with
$`A^T P + P A \le -C^T C` ({name}`Matrix.IsObservable.isHurwitz_of_lyapunov`).

## References

* E. D. Sontag, _Mathematical Control Theory_, 2nd ed., Exercise 5.7.9, p. 227.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- *Lyapunov criterion with an observable output.* For an observable pair $`(A, C)`, the
real matrix {lean}`A` is Hurwitz exactly when the equation $`A^T P + P A = -(C^T C)` has a positive
definite solution $`P`. The forcing weight $`C^T C` may be singular. -/
theorem IsObservable.isHurwitz_iff_exists_posDef_lyapunov {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hC : IsObservable A C) :
    A.IsHurwitz ↔ ∃ P : Matrix n n ℝ, P.PosDef ∧ Aᵀ * P + P * A = -(Cᵀ * C) := by
  constructor
  · intro hA
    refine ⟨_, ?_, (TauCeti.Matrix.lyapunov_eq_neg_iff_eq_integral hA _ _).mpr rfl⟩
    rw [← TauCeti.Matrix.posDef_map_ofReal_iff, ← lyapunovIntegral_map_ofReal_transpose,
      map_ofReal_mul]
    have ho := TauCeti.Matrix.isObservable_map_ofReal_iff.mpr hC
    have hc := (isObservable_iff_isControllable_transpose _ _).mp ho
    simp only [← transpose_map] at hc
    have h := (posDef_reachabilityGramian_iff hA.re_neg_transpose_map_ofReal
      (Cᵀ.map ((↑) : ℝ → ℂ))).mpr hc
    simpa only [reachabilityGramian_def, conjTranspose_map_ofReal_transpose] using h
  · rintro ⟨P, hP, he⟩
    apply hC.isHurwitz_of_lyapunov hP.posSemidef
    rw [he, neg_add_cancel, neg_zero]
    exact PosSemidef.zero

end Matrix
