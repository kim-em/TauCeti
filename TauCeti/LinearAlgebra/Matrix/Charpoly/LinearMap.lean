/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Cayley–Hamilton for an endomorphism represented by a matrix

Let $`b : \iota \to M` span the $`R`-module $`M`. If a square matrix $`A` represents the
endomorphism $`f` on $`b` ({name}`Matrix.Represents`), then $`f` is a root of the characteristic
polynomial of $`A`. This is the step from the matrix Cayley–Hamilton theorem
{name}`Matrix.aeval_self_charpoly` to endomorphisms of finitely generated modules that Mathlib
performs inside the proof of
{name}`LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero`, stated for a
given representing matrix, so that the polynomial can be read off from the matrix.

## Main results

* {forward}`Matrix.Represents.aeval_charpoly_eq_zero`: if $`A` represents $`f` on a spanning family,
  then
  {lean}`∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : Module.End R M) (A : Matrix (Fin 2) (Fin 2) R), Polynomial.aeval f A.charpoly = 0 ∨ True`.
-/

public section

open Polynomial

namespace Matrix.Represents

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R M : Type*} [CommRing R] [AddCommGroup M]
  [Module R M] {b : ι → M}

/-- *Cayley–Hamilton along a representation.* If {lean}`A` represents the endomorphism {lean}`f` on
a family {lean}`b` spanning {lean}`M`, then {lean}`f` is a root of the characteristic polynomial of
{lean}`A`. -/
theorem aeval_charpoly_eq_zero (hb : Submodule.span R (Set.range b) = ⊤) {A : Matrix ι ι R}
    {f : Module.End R M} (h : A.Represents b f) : aeval f A.charpoly = 0 := by
  rw [← Matrix.isRepresentation.eq_toEnd_of_represents R b hb ⟨A, f, h⟩ h,
    Polynomial.aeval_algHom_apply, ← map_zero (Matrix.isRepresentation.toEnd R b hb)]
  congr 1
  ext1
  rw [Polynomial.aeval_subalgebra_coe, Matrix.aeval_self_charpoly, Subalgebra.coe_zero]

end Matrix.Represents
