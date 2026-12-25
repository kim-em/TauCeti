/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Signature
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Archimedean frames of graded Gram matrices

On {forward_lean}`X ⊕ Fin s`, the graded Gram matrix {name}`TauCeti.gradedGram` of $`X`, $`s` and
$`N` is the identity on $`X` and antidiagonal on a string of length $`s`, with $`-N` at the middle
vector of an odd string. Over the infinite adeles of a CM field, for $`N` a positive real, it is
carried to the diagonal matrix of any sign vector with exactly $`(s + 1) / 2` entries $`-1` by an
invertible matrix: the explicit frame {name}`TauCeti.gradedFrame`, with the self-adjoint real
scalings $`1/\sqrt{2}` and $`1/\sqrt{N}`, followed by a permutation of the coordinates
({name}`TauCeti.exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul`). This is the
archimedean frame of a hermitian space whose Gram matrix is graded, in the sense of
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame")}`TauCeti.FramedHermitianSpace`.

## Main results

* {forward}`TauCeti.exists_star_mul_gradedGram_mul_eq_diagonal_sign`: the archimedean frame.

## References

The adelic form of the source's lemma conjugating the graded Gram matrix to a sign matrix in
[src/New/UpperBound/Seesaw/AdmissibleCombinations.lean](https://github.com/lsernau/grh-lean/blob/main/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC), which is stated at one complex place; the complex form is
{name}`TauCeti.exists_conjTranspose_mul_gradedGram_mul_eq_diagonal_sign`.
-/

public section

open Matrix NumberField

namespace TauCeti

variable (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]

/-- *Archimedean frames of the graded Gram matrix.* Let {lean}`E` be a CM field, {lean}`N` a
positive real and {lean}`ε : X ⊕ Fin s → ℤˣ` a sign vector with exactly $`(s + 1) / 2` entries
$`-1`. Some invertible matrix $`y` over the infinite adeles of {lean}`E` satisfies
$`y^* \operatorname{gradedGram}(X, s, N)\, y = \operatorname{diag}(\varepsilon)`. -/
theorem exists_star_mul_gradedGram_mul_eq_diagonal_sign {X : Type*} [Fintype X] [DecidableEq X]
    {s : ℕ} {N : ℝ} (hN : 0 < N) {ε : X ⊕ Fin s → ℤˣ}
    (hε : (Finset.univ.filter fun i ↦ ε i = -1).card = (s + 1) / 2) :
    ∃ y : GL (X ⊕ Fin s) (InfiniteAdeleRing E),
      star (y : Matrix (X ⊕ Fin s) (X ⊕ Fin s) (InfiniteAdeleRing E)) *
          gradedGram X s (infiniteAdeleOfReal E N) * y =
        diagonal fun i ↦ ((ε i : ℤ) : InfiniteAdeleRing E) := by
  have ht : 2 * infiniteAdeleOfReal E (√2)⁻¹ ^ 2 = 1 := by
    have h := Real.map_inv_sqrt_sq_mul (infiniteAdeleOfReal E) (zero_lt_two' ℝ)
    rwa [map_ofNat, mul_comm] at h
  have hr := Real.map_inv_sqrt_sq_mul (infiniteAdeleOfReal E) hN
  obtain ⟨e, he_unit, he⟩ := exists_perm_conjTranspose_submatrix_gradedFrame_mul_gradedGram_mul
    (star_infiniteAdeleOfReal E _) (star_infiniteAdeleOfReal E _) ht hr hε
  refine ⟨he_unit.unit, ?_⟩
  rwa [IsUnit.unit_spec, star_eq_conjTranspose]

end TauCeti
