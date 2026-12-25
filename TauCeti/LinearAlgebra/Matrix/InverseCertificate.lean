/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Inverse certificates modulo a prime, computed by the kernel

To show that an integer matrix $`B` of size $`t \times w` has a square submatrix of size $`t`
invertible modulo a prime $`p`, it suffices to exhibit $`t` columns of $`B` and a matrix $`C` with
$`C \cdot B' = 1` modulo $`p`, where $`B'` is the submatrix of $`B` formed by these columns. This
file computes such a pair by row reduction modulo $`p` on lists of natural numbers, in a form that
the kernel evaluates.

The computation is a search and is not proved correct. A proof uses its output only through an
identity $`C \cdot B' = 1` between packed matrices
({name (scope := "TauCeti.LinearAlgebra.Matrix.PackedMatrix")}`TauCeti.PackedMatrix`), checked by
{tactic}`decide +kernel` and transported to matrices over $`\mathbb{Z}/p\mathbb{Z}` by
{name (scope := "TauCeti.LinearAlgebra.Matrix.PackedMatrix")}`TauCeti.PackedMatrix.isUnit_toMatrix_of_mul_eq_one`;
a wrong output makes that check fail.

## Main definitions

* {forward}`TauCeti.InverseCertificate.compute`: the pivot columns and the inverse modulo $`p` of
  the submatrix they form, by row reduction of a $`t \times w` matrix.
* {forward}`TauCeti.InverseCertificate.inverse`, {forward}`TauCeti.InverseCertificate.pivot`: the
  inverse and the pivot columns of a certificate, as functions of natural indices.
-/

public section

namespace TauCeti

namespace InverseCertificate

/-- One step of row reduction modulo the prime {lean}`p` at the column {lean}`c`. The state consists
of the rows without a pivot yet and of the pivot rows with their pivot columns. A row with a nonzero
entry in column {lean}`c` is scaled to have entry $`1` there, and column {lean}`c` is cleared in all
other rows. -/
@[expose]
def reduceStep (p c : ℕ) (st : List (List ℕ) × List (ℕ × List ℕ)) :
    List (List ℕ) × List (ℕ × List ℕ) :=
  match st.1.span (fun row ↦ row.getD c 0 % p == 0) with
  | (_, []) => st
  | (pre, piv :: post) =>
    let s := piv.getD c 0 ^ (p - 2) % p
    let piv := piv.map (fun x ↦ s * x % p)
    let clear := fun row : List ℕ ↦
      let b := row.getD c 0 % p
      List.zipWith (fun x y ↦ (x + (p - b) * y) % p) row piv
    ((pre ++ post).map clear, st.2.map (fun x ↦ (x.1, clear x.2)) ++ [(c, piv)])

/-- Row reduction modulo {lean}`p` of the $`t \times w` matrix {lean}`B`, extended by the identity
matrix of size {lean}`t`: the list of pivot columns, and the rows of the transformation matrix in
the same order. When {lean}`B` has {lean}`t` pivots, the transformation matrix is the inverse modulo
{lean}`p` of the submatrix of {lean}`B` formed by the pivot columns. -/
@[expose]
def compute (p t w : ℕ) (B : ℕ → ℕ → ℕ) : List ℕ × List (List ℕ) :=
  let rows := (List.range t).map fun i ↦
    (List.range w).map (fun c ↦ B i c % p) ++ (List.range t).map fun k ↦ if i = k then 1 else 0
  let st := (List.range w).foldl (fun st c ↦ reduceStep p c st) (rows, [])
  (st.2.map Prod.fst, st.2.map fun x ↦ x.2.drop w)

/-- The inverse matrix of a certificate, as a function of two natural indices. -/
@[expose]
def inverse (cert : List ℕ × List (List ℕ)) (i k : ℕ) : ℕ :=
  (cert.2.getD i []).getD k 0

/-- The pivot columns of a certificate, as a function of a natural index. -/
@[expose]
def pivot (cert : List ℕ × List (List ℕ)) (k : ℕ) : ℕ :=
  cert.1.getD k 0

end InverseCertificate

end TauCeti
