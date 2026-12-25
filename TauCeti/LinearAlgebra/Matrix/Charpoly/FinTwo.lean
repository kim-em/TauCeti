/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of a $`2 \times 2` matrix

Mathlib's {name}`Matrix.charpoly_fin_two` records the characteristic polynomial of a $`2 \times 2`
matrix as $`X^2 - C(\operatorname{trace}(M)) X + C(\det M)`. This file records the _homogeneous_
two-variable form of the same fact, evaluated directly as a determinant rather than through
{name}`Polynomial`:

$`\det(r M - s \cdot 1) = \det(M) r^2 - \operatorname{trace}(M)(r s) + s^2`.

The two are close. Applying {name (full := Matrix.charpoly_fin_two)}`charpoly_fin_two` to
$`r \cdot M`, evaluating at $`s` with {name}`Matrix.eval_charpoly`, and simplifying the resulting
{name}`Matrix.trace_smul` and {name}`Matrix.det_smul` does prove the identity below — in about twice
the lines, and only over a {forward_lean}`[Nontrivial R]`, which
{name (full := Matrix.charpoly_fin_two)}`charpoly_fin_two` requires and the statement here does not.
For this identity, what the file adds is therefore the _name_ and the {name}`Polynomial`-free form:
an equation between two ring elements over any {name}`CommRing`, which is the shape a caller with
matrix data in hand wants to rewrite with.

Read as a binary quadratic form in $`(r, s)`, the right-hand side has leading coefficient $`\det M`,
middle coefficient $`-\operatorname{trace}(M)` and constant coefficient $`1`, so its discriminant is
$`\operatorname{trace}(M)^2 - 4 \det M` — which is Mathlib's
{name (scope := "Mathlib.LinearAlgebra.Matrix.Charpoly.Disc")}`Matrix.discr` by
{name (scope := "Mathlib.LinearAlgebra.Matrix.Charpoly.Disc")}`Matrix.discr_fin_two`.

Conversely, the characteristic polynomial itself is determined by the trace and determinant, which
its coefficients recover over any commutative ring. This file states that as an equivalence between
equal characteristic polynomials and equal (trace, determinant), with no
{forward_lean}`[Nontrivial R]`.

The same coefficient reading descends the trace: if the characteristic polynomial of $`M` over an
$`A`-algebra comes from $`P` over $`A`, and $`P` maps to $`(X - u)(X - v)` along a ring hom $`f`
from $`A` to $`F`, then the trace of $`M` is the image of some $`t : A` with $`f(t) = u + v`. For
the residue map of a local ring $`A`, this is integrality of the trace with residue $`u + v`.

Over a field, trace and determinant also decide when the eigenvalues have a prescribed ratio $`q`:
for $`q \ne 0` and determinant $`q s`, the characteristic polynomial is $`(X - a)(X - q a)` for some
$`a` exactly when $`\operatorname{trace}^2 = (q + 1)^2 s` and $`s` is a square. This is the shape of
the level-raising condition for modular forms at an auxiliary prime $`q`, where the eigenvalues of
Frobenius at $`q` are required to have ratio $`q`.

## Main results

* {forward}`TauCeti.Matrix.det_smul_sub_smul_one_fin_two`: the identity displayed above.
* {forward}`TauCeti.Matrix.det_smul_sub_smul_one_of_card_eq_two`: the same for a square matrix on
  any index type of cardinality two, matching the relationship Mathlib's
  {name}`Matrix.charpoly_of_card_eq_two` bears to {name}`Matrix.charpoly_fin_two`.
* {forward}`Matrix.det_one_sub_fin_two`, {forward}`Matrix.det_one_add_fin_two`: the values
  $`\det(1 \mp M) = 1 \mp \operatorname{trace}(M) + \det M` of the pencil at $`r = s = \mp1`, which
  govern the eigenvalues $`\pm 1` of $`M`.
* {forward}`Matrix.trace_sq_eq_one_add_det_sq_iff_fin_two`: {tactic}`trace M ^ 2 = (1 + det M) ^ 2`
  exactly when $`1` or $`-1` is a root of the characteristic polynomial of $`M`, through the
  factorization {forward}`Matrix.det_one_sub_mul_det_one_add_fin_two`.
* {forward}`Matrix.charpoly_eq_charpoly_iff_fin_two`: two $`2 \times 2` matrices have the same
  characteristic polynomial exactly when they have the same trace and determinant, over any
  commutative ring.
* {forward}`Matrix.charpolyRev_fin_two`: the reversed characteristic polynomial
  $`\det(1 - X(M)) = 1 - \operatorname{trace}(M, X) + \det(M, X)^2`.
* {forward}`Matrix.mem_aroots_charpoly_iff_fin_two`: $`z` is a root of the characteristic polynomial
  of $`M` in a domain exactly when $`z^2 - \operatorname{trace}(M, z) + \det M = 0`.
* {forward}`TauCeti.exists_algebraMap_eq_trace_fin_two`: a $`2 \times 2` matrix whose characteristic
  polynomial comes from $`P` over $`A`, where $`P` maps to $`(X - u)(X - v)` along $`f` from $`A` to
  $`F`, has trace the image of some $`t : A` with $`f(t) = u + v`.
* {forward}`Matrix.exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two`: over a field and for
  $`q \ne 0`, a $`2 \times 2` matrix of determinant $`q s` has characteristic polynomial
  $`(X - a)(X - q a)` exactly when $`\operatorname{trace}^2 = (q + 1)^2 s` and $`s` is a square. It
  is read off from the quadratic criterion {name}`Polynomial.exists_X_sub_C_mul_X_sub_C_mul_eq_iff`.

## Provenance

Ported from the AINTLIB HasseWeil project (Apache-2.0), revision 513e83879e2f, file
HasseWeil/WeilPairing/MatrixDet.lean, declarations
{forward (full := TauCeti.Matrix.det_smul_sub_smul_one_fin_two)}`det_smul_sub_smul_one_fin_two` and
{forward (full := Matrix.det_one_sub_fin_two)}`det_one_sub_fin_two` (here
{forward}`Matrix.det_one_sub_fin_two`). Its $`+` companion {forward}`Matrix.det_one_add_fin_two` is
adapted from the same source.

The source's auxiliary rewriting lemma, which rewrites the identity under hypotheses $`\det M = q`
and $`\operatorname{trace}(M) = t`, is deliberately not ported: it is a one-line consequence better
written at its call sites than carried as API. {forward}`TauCeti.exists_algebraMap_eq_trace_fin_two`
is not from that source.
-/

public section

open Matrix

namespace TauCeti.Matrix

/-- The determinant of the pencil $`r \cdot M - s \cdot 1` of a $`2 \times 2` matrix, as a binary
quadratic form in $`(r, s)` whose coefficients are the determinant and the trace of {lean}`M`.

This is the homogeneous form of {name}`Matrix.charpoly_fin_two`, from which it can also be derived
by applying that lemma to the matrix $`r \cdot M` and evaluating the resulting polynomial at the
scalar {lean}`s`; stated directly it needs no {lean}`[Nontrivial R]` hypothesis and no
{name}`Polynomial`. -/
theorem det_smul_sub_smul_one_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (r s : R) :
    (r • M - s • (1 : Matrix (Fin 2) (Fin 2) R)).det
      = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2 := by
  have hlit : r • M - s • (1 : Matrix (Fin 2) (Fin 2) R)
      = !![r * M 0 0 - s, r * M 0 1; r * M 1 0, r * M 1 1 - s] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hlit, det_fin_two_of, det_fin_two M, trace_fin_two M]
  ring

/-- The pencil determinant of a square matrix on any index type of cardinality two, as a binary
quadratic form in $`(r, s)` with coefficients the determinant and trace of {lean}`M`.

This is {name}`det_smul_sub_smul_one_fin_two` transported along an equivalence {lean}`n ≃ Fin 2`, in
the same relationship that Mathlib's {name}`Matrix.charpoly_of_card_eq_two` bears to
{name}`Matrix.charpoly_fin_two`. -/
theorem det_smul_sub_smul_one_of_card_eq_two {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (M : Matrix n n R) (hn : Fintype.card n = 2) (r s : R) :
    (r • M - s • (1 : Matrix n n R)).det = M.det * r ^ 2 - M.trace * (r * s) + s ^ 2 := by
  let e : n ≃ Fin 2 := Fintype.equivFinOfCardEq hn
  have hsub : (r • M - s • (1 : Matrix n n R)).submatrix e.symm e.symm
      = r • M.submatrix e.symm e.symm - s • (1 : Matrix (Fin 2) (Fin 2) R) := by
    simp [Matrix.submatrix_sub, Matrix.submatrix_smul]
  -- `trace` is transported by hand: Mathlib has `det_submatrix_equiv_self` but no trace analogue.
  have htr : (M.submatrix e.symm e.symm).trace = M.trace :=
    Equiv.sum_comp e.symm fun j => M j j
  rw [← det_submatrix_equiv_self e.symm, hsub, det_smul_sub_smul_one_fin_two,
    det_submatrix_equiv_self e.symm, htr]

end TauCeti.Matrix

namespace Matrix

/-- The determinant of $`1 - M` for a $`2 \times 2` matrix {lean}`M`:
{lean}`det (1 - M) = 1 - trace M + det M`. It vanishes exactly when $`1` is a root of the
characteristic polynomial of {lean}`M`. -/
theorem det_one_sub_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (1 - M).det = 1 - M.trace + M.det := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M (-1) (-1)
  simp only [neg_smul, one_smul, sub_neg_eq_add, neg_add_eq_sub] at h
  rw [h]
  ring

/-- The determinant of $`1 + M` for a $`2 \times 2` matrix {lean}`M`:
{lean}`det (1 + M) = 1 + trace M + det M`. It vanishes exactly when $`-1` is a root of the
characteristic polynomial of {lean}`M`. -/
theorem det_one_add_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    (1 + M).det = 1 + M.trace + M.det := by
  have h := TauCeti.Matrix.det_smul_sub_smul_one_fin_two M 1 (-1)
  simp only [one_smul, neg_smul, sub_neg_eq_add, add_comm M] at h
  rw [h]
  ring

/-- The product of the values $`\det (1 \mp M)` of the pencil of a $`2 \times 2` matrix {lean}`M` is
{lean}`(1 + det M) ^ 2 - trace M ^ 2`. -/
theorem det_one_sub_mul_det_one_add_fin_two {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    (1 - M).det * (1 + M).det = (1 + M.det) ^ 2 - M.trace ^ 2 := by
  rw [det_one_sub_fin_two, det_one_add_fin_two]
  ring

/-- A $`2 \times 2` matrix {lean}`M` over a ring without zero divisors satisfies
{lean}`trace M ^ 2 = (1 + det M) ^ 2` exactly when $`1` or $`-1` is a root of its characteristic
polynomial, that is, when {lean}`det (1 - M) = 0` or {lean}`det (1 + M) = 0`. -/
theorem trace_sq_eq_one_add_det_sq_iff_fin_two {R : Type*} [CommRing R] [NoZeroDivisors R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace ^ 2 = (1 + M.det) ^ 2 ↔ (1 - M).det = 0 ∨ (1 + M).det = 0 := by
  rw [← mul_eq_zero, det_one_sub_mul_det_one_add_fin_two, sub_eq_zero, eq_comm]

/-- Two $`2 \times 2` matrices have the same characteristic polynomial exactly when they have the
same trace and the same determinant. -/
theorem charpoly_eq_charpoly_iff_fin_two {R : Type*} [CommRing R]
    (M N : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = N.charpoly ↔ M.trace = N.trace ∧ M.det = N.det := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨htr, hdet⟩ ↦ ?_⟩
  · rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, h]
  · rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, h]
  · nontriviality R
    rw [charpoly_fin_two, charpoly_fin_two, htr, hdet]

open Polynomial in
/-- The reversed characteristic polynomial of a $`2 \times 2` matrix:
$`\det(1 - X(M)) = 1 - \operatorname{trace}(M, X) + \det(M, X)^2`. -/
theorem charpolyRev_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpolyRev = 1 - C M.trace * X + C M.det * X ^ 2 := by
  simp only [charpolyRev, det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.map_apply, one_apply_eq, one_apply_ne zero_ne_one,
    one_apply_ne one_ne_zero, map_add, map_sub, map_mul]
  ring

open Polynomial in
/-- An element {lean}`z` of a domain {lean}`S` is a root of the characteristic polynomial of a
$`2 \times 2` matrix {lean}`A` over {lean}`R` exactly when
$`z^2 - \operatorname{trace}(A, z) + \det A = 0`. -/
theorem mem_aroots_charpoly_iff_fin_two {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (A : Matrix (Fin 2) (Fin 2) R) (z : S) :
    z ∈ A.charpoly.aroots S ↔
      z ^ 2 - algebraMap R S A.trace * z + algebraMap R S A.det = 0 := by
  have := (algebraMap R S).domain_nontrivial
  rw [mem_aroots', and_iff_right ((charpoly_monic A).map _).ne_zero, charpoly_fin_two]
  simp

end Matrix

namespace TauCeti

open Polynomial Matrix

variable {A K F : Type*} [CommRing A] [CommRing K] [Algebra A K] [Ring F]

/-- If the characteristic polynomial of a $`2 \times 2` matrix {lean}`M` over an {lean}`A`-algebra
comes from {lean}`P` over {lean}`A`, and {lean}`P` maps to {lean}`(X - C u) * (X - C v)` along a
ring hom {lean}`f : A →+* F`, then the trace of {lean}`M` is the image of some $`t : A` with
$`f(t) = u + v`.

For the residue map of a local ring {lean}`A`, this says that the trace is integral and its residue
is the sum of the residual roots of {lean}`P`. -/
theorem exists_algebraMap_eq_trace_fin_two {M : Matrix (Fin 2) (Fin 2) K} {P : A[X]}
    {f : A →+* F} {u v : F} (hP : P.map (algebraMap A K) = M.charpoly)
    (hPf : P.map f = (X - C u) * (X - C v)) :
    ∃ t : A, algebraMap A K t = M.trace ∧ f t = u + v := by
  refine ⟨-P.coeff 1, by simp [trace_eq_neg_charpoly_coeff, ← hP], ?_⟩
  have h : f (P.coeff 1) = -u - v := by
    simpa [mul_sub, sub_mul, coeff_X, coeff_C] using
      congrArg (fun p : F[X] => p.coeff 1) hPf
  rw [map_neg, h]
  abel

end TauCeti

namespace Matrix

open Polynomial

variable {K : Type*} [Field K]

/-- A $`2 \times 2` matrix {lean}`A` over a field with {lean}`A.det = q * s` and $`q \ne 0` has
characteristic polynomial $`(X - a)(X - q a)` for some $`a`, that is, eigenvalues of ratio
{lean}`q`, exactly when {tactic}`trace A ^ 2 = (q + 1) ^ 2 s` and {lean}`s` is a square. -/
theorem exists_charpoly_eq_X_sub_C_mul_X_sub_C_mul_iff_fin_two (A : Matrix (Fin 2) (Fin 2) K)
    {q s : K} (hq : q ≠ 0) (hA : A.det = q * s) :
    (∃ a, A.charpoly = (X - C a) * (X - C (q * a))) ↔
      A.trace ^ 2 = (q + 1) ^ 2 * s ∧ IsSquare s := by
  rw [← Polynomial.exists_X_sub_C_mul_X_sub_C_mul_eq_iff hq, charpoly_fin_two, hA]
  exact exists_congr fun _ => eq_comm

end Matrix
