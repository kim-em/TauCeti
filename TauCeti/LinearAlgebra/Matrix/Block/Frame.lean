/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import TauCeti.LinearAlgebra.Matrix.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# A vector in each of the two blocks of $`n \oplus n`

For a vector $`w : n \to R`, {forward}`TauCeti.blockFrame` applied to $`w` is the
$`(n \oplus n) \times 2` matrix whose first column is $`w` in the first block and zero in the
second, and whose second column is zero in the first block and $`w` in the second. It sends
{forward_lean (ns := TauCeti)}`(v : Fin 2 → R)` to $`(v 0 \cdot w, v 1 \cdot w)`
({forward}`TauCeti.blockFrame_mulVec`), so its columns span the submodule $`R w \oplus R w` of
$`n \oplus n \to R`. When some entry of $`w` is a unit (as for an additive character $`\psi`, where
$`\psi 0 = 1`), the two columns are linearly independent and this submodule is a copy of $`R^2`.

If $`w` is an eigenvector of $`A` with eigenvalue $`\mu`, the block unipotents $`[[1, A], [0, 1]]`
and $`[[1, 0], [A, 1]]` preserve $`R w \oplus R w`, and are intertwined by
{forward}`TauCeti.blockFrame` applied to $`w` with the transvections $`[[1, \mu], [0, 1]]` and
$`[[1, 0], [\mu, 1]]`: for instance
$`\operatorname{blockFrame}(w) \cdot [[1, \mu], [0, 1]] = [[1, A], [0, 1]] \cdot \operatorname{blockFrame}(w)`
({forward}`TauCeti.blockFrame_mul_transvection_zero_one` and
{forward}`TauCeti.blockFrame_mul_transvection_one_zero`, with their powers
{forward}`TauCeti.blockFrame_mul_transvection_zero_one_pow` and
{forward}`TauCeti.blockFrame_mul_transvection_one_zero_pow`). When the columns are independent, this
says that the block unipotents act on $`R w \oplus R w`, in the basis of the two columns, by these
transvections. This computes such block unipotents on an eigenline of $`A`, for instance the local
monodromies of a cyclic cover on a character part of its homology.
-/

public section

open Matrix

namespace TauCeti

variable {n R : Type*}

section Zero

variable [Zero R]

/-- The $`(n \oplus n) \times 2` matrix whose first column is {lean}`w` in the first block and whose
second column is {lean}`w` in the second block, all other entries being zero. -/
def blockFrame (w : n → R) : Matrix (n ⊕ n) (Fin 2) R :=
  of fun i k ↦ Sum.elim (fun a ↦ if k = 0 then w a else 0) (fun b ↦ if k = 1 then w b else 0) i

@[simp]
theorem blockFrame_apply_inl (w : n → R) (a : n) (k : Fin 2) :
    blockFrame w (Sum.inl a) k = if k = 0 then w a else 0 :=
  (rfl)

@[simp]
theorem blockFrame_apply_inr (w : n → R) (b : n) (k : Fin 2) :
    blockFrame w (Sum.inr b) k = if k = 1 then w b else 0 :=
  (rfl)

end Zero

section CommSemiring

variable [CommSemiring R]

/-- {lean}`blockFrame w` sends {lean}`v` to {lean}`w` scaled by {lean}`v 0` in the first block and
by {lean}`v 1` in the second. -/
@[simp]
theorem blockFrame_mulVec (w : n → R) (v : Fin 2 → R) :
    blockFrame w *ᵥ v = Sum.elim (v 0 • w) (v 1 • w) := by
  ext (a | b) <;> simp [mulVec, dotProduct, mul_comm]

end CommSemiring

section CommRing

variable [Fintype n] [DecidableEq n] [CommRing R] {A : Matrix n n R} {w : n → R} {μ : R}

/-- If {lean}`w` is an eigenvector of {lean}`A` with eigenvalue {lean}`μ`, the block matrix
$`[[1, A], [0, 1]]` acts on the span of the columns of {lean}`blockFrame w` by the transvection
$`[[1, \mu], [0, 1]]`. -/
theorem blockFrame_mul_transvection_zero_one (h : A *ᵥ w = μ • w) :
    blockFrame w * transvection (0 : Fin 2) 1 μ = fromBlocks 1 A 0 1 * blockFrame w := by
  ext (a | b) k
  · have ha := congrFun h a
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ha
    fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type, ha, mul_comm]
  · fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type]

/-- If {lean}`w` is an eigenvector of {lean}`A` with eigenvalue {lean}`μ`, the block matrix
$`[[1, 0], [A, 1]]` acts on the span of the columns of {lean}`blockFrame w` by the transvection
$`[[1, 0], [\mu, 1]]`. -/
theorem blockFrame_mul_transvection_one_zero (h : A *ᵥ w = μ • w) :
    blockFrame w * transvection (1 : Fin 2) 0 μ = fromBlocks 1 0 A 1 * blockFrame w := by
  ext (a | b) k
  · fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type]
  · have hb := congrFun h b
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hb
    fin_cases k <;>
      simp [Matrix.mul_apply, transvection, Matrix.one_apply, Matrix.single_apply,
        Fintype.sum_sum_type, hb, mul_comm]

/-- The power form of {name}`TauCeti.blockFrame_mul_transvection_zero_one`: if {lean}`w` is an
eigenvector of {lean}`A` with eigenvalue {lean}`μ`, then {lean}`blockFrame w` intertwines
$`[[1, \mu], [0, 1]]^j` with $`[[1, A], [0, 1]]^j`. -/
theorem blockFrame_mul_transvection_zero_one_pow (h : A *ᵥ w = μ • w) (j : ℕ) :
    blockFrame w * transvection (0 : Fin 2) 1 μ ^ j = fromBlocks 1 A 0 1 ^ j * blockFrame w :=
  (pow_mul_eq_mul_pow_of_mul_eq_mul (blockFrame_mul_transvection_zero_one h).symm j).symm

/-- The power form of {name}`TauCeti.blockFrame_mul_transvection_one_zero`: if {lean}`w` is an
eigenvector of {lean}`A` with eigenvalue {lean}`μ`, then {lean}`blockFrame w` intertwines
$`[[1, 0], [\mu, 1]]^j` with $`[[1, 0], [A, 1]]^j`. -/
theorem blockFrame_mul_transvection_one_zero_pow (h : A *ᵥ w = μ • w) (j : ℕ) :
    blockFrame w * transvection (1 : Fin 2) 0 μ ^ j = fromBlocks 1 0 A 1 ^ j * blockFrame w :=
  (pow_mul_eq_mul_pow_of_mul_eq_mul (blockFrame_mul_transvection_one_zero h).symm j).symm

end CommRing

end TauCeti
