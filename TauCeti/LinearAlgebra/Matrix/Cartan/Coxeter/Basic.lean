/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coxeter elements of Cartan matrices: the matrix layer

In the basis of simple roots, the simple reflection $`s_i` acts by
$`s_i \alpha_j = \alpha_j - A j i \cdot \alpha_i`, where $`A` is the Cartan matrix in Mathlib's
convention $`\operatorname{cartanMatrix}_b(i, j) = \langle \alpha_i, \alpha_j^\vee \rangle`. The
Coxeter element is $`c = s_1 s_2 \cdots s_r`.

Both definitions expose their bodies, because the order and the annihilating polynomial of a Coxeter
element of an exceptional type are computed by the kernel on explicit integer matrices.

## Main definitions

* {forward}`Matrix.reflMatrix`: the matrix of a simple reflection on the simple roots.
* {forward}`Matrix.coxeterElement`: the product of the simple reflections in the numbering order.
-/

public section

namespace Matrix

/-- The simple reflection $`s_i` in the simple-root basis:
$`s_i \alpha_j = \alpha_j - A j i \cdot \alpha_i`. -/
@[expose] def reflMatrix {κ : Type*} [DecidableEq κ] (A : Matrix κ κ ℤ) (i : κ) : Matrix κ κ ℤ :=
  Matrix.of fun k j => (if k = j then 1 else 0) - (if k = i then A j i else 0)

/-- The entries of the simple reflection $`s_i` in the simple-root basis. -/
@[simp]
theorem reflMatrix_apply {κ : Type*} [DecidableEq κ] (A : Matrix κ κ ℤ) (i k j : κ) :
    reflMatrix A i k j = (if k = j then 1 else 0) - (if k = i then A j i else 0) :=
  (rfl)

/-- Right-multiplying {lean}`M` by {lean}`reflMatrix A i` subtracts {lean}`A q i` times column
{lean}`i` of {lean}`M` from column {lean}`q`. -/
theorem mul_reflMatrix_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℤ) (A : Matrix κ κ ℤ) (i : κ) (p : ι) (q : κ) :
    (M * reflMatrix A i) p q = M p q - M p i * A q i := by
  simp [Matrix.mul_apply, reflMatrix_apply, mul_sub, mul_ite]

/-- Relabelling a Cartan matrix relabels its simple-reflection matrices. -/
theorem reflMatrix_submatrix {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
    (A : Matrix κ' κ' ℤ) (e : κ ≃ κ') (i : κ) :
    reflMatrix (A.submatrix e e) i = (reflMatrix A (e i)).submatrix e e := by
  ext k j
  simp [reflMatrix, e.injective.eq_iff]

/-- The Coxeter element $`s_1 s_2 \cdots s_n` of a Cartan matrix, in the simple-root basis. -/
@[expose] def coxeterElement {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  ((List.finRange n).map (reflMatrix A)).prod

end Matrix

end
