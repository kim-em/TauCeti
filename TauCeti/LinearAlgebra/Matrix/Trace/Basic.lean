/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Ring.List
import scripts.DocRoles

set_option doc.verso true

/-!
# Trace identities for matrices

Fix a matrix $`S`. This file expands the quadratic map $`M \mapsto \operatorname{trace}(M S M S)` at
a sum, so that polarization recovers the symmetric bilinear map
$`(M, N) \mapsto \operatorname{trace}(M S N S)` from it. It also computes the trace of $`2 P - 1`,
which vanishes for a trace-one $`2 \times 2` matrix $`P` such as the orthogonal projector onto a
line of $`\mathbb{C}^2`, records that reindexing rows and columns along one equivalence preserves
the trace, writes the trace of a matrix indexed by a sum of two singletons as the sum of its two
diagonal entries, shows that scaling a matrix over a linearly ordered ring by the sign of its trace
turns the trace into its absolute value, and relates double sums of $`2 \times 2` minor terms to
products of traces and traces of products. Two square matrices intertwined by a matrix whose
determinant is a non-zero-divisor have the same trace; over a domain this applies to every
intertwiner of nonzero determinant, such as the inclusion matrix of a full-rank sublattice. The
trace of a product of two skew-Hermitian matrices is fixed by {name}`star` (in particular, it is
real over $`\mathbb{C}`). If $`Y` maps the columns of $`v` into the span of the columns of $`w` with
matrix $`N`, and $`Z` is a left inverse of $`w`, then {tactic}`trace (v.submatrix id t * Z * Y)` is
the sum of the entries $`N(a, t(a))`.

## Main results

* {forward}`Matrix.trace_mul_mul_of_mul_eq_one`: if $`A \cdot B = 1`, then $`B \cdot X \cdot A` has
  the same trace as $`X`.
* {forward}`Matrix.trace_mul_diagonal`: right multiplication by a diagonal matrix weights the trace.
* {forward}`Matrix.trace_add_mul_add_mul`: the expansion of
  {tactic}`trace ((M + N) * S * (M + N) * S)` into the two pure terms and twice the mixed term.
* {forward}`Matrix.trace_two_mul_sub_one`: {tactic}`trace (2 P - 1) = 2 trace P - n` for an
  $`n \times n` matrix $`P`.
* {forward}`Matrix.trace_reindex_self`: reindexing rows and columns along one equivalence preserves
  the trace.
* {forward}`Matrix.trace_sum_unique`: the trace of a matrix indexed by $`m \oplus n` with $`m`, $`n`
  singletons is the sum of its two diagonal entries.
* {forward}`Matrix.sum_symmMinor_eq_two_mul_trace_sub`: double-sum identity for symmetrized
  $`2 \times 2` minors.
* {forward}`Matrix.trace_sign_trace_smul`: scaling a square matrix by the sign of its trace makes
  the trace nonnegative.
* {forward}`Matrix.trace_eq_of_mul_eq_mul`: if $`A \cdot P = P \cdot B` and $`\det P` is a
  non-zero-divisor, then {tactic}`trace A = trace B`.
* {forward}`Matrix.trace_list_prod_map_mapMatrix`: mapping a list of square matrices along a ring
  homomorphism commutes with taking the trace of its product.
* {forward}`RingHom.map_trace_pow`: mapping a square matrix along a ring homomorphism commutes with
  taking the traces of its powers.
* {forward}`Matrix.trace_smul_map_algebraMap_pow`: the traces of the powers of $`a \cdot B` for a
  matrix $`B` over $`R` mapped into an $`R`-algebra are $`tr (B^k) \cdot a^k`.
* {forward}`Matrix.trace_map_mul_scalar`: {tactic}`trace (M.map f * scalar n e) = f (trace M) * e`
  for a ring homomorphism $`f`.
* {forward}`Matrix.sum_trace_prod_update_lie`: the trace of an ordered product is invariant under
  simultaneous infinitesimal conjugation.
* {forward}`Matrix.trace_mul_mul_one_sub_mul_eq_zero`: if $`P` is idempotent and commutes with $`D`,
  then {tactic}`trace (P * X * (1 - P) * D) = 0`.
* {forward}`Matrix.star_trace_mul_of_conjTranspose_eq_neg`: the trace of a product of two
  skew-Hermitian matrices is fixed by {name}`star`.
* {forward}`Matrix.sum_map_mul_comm`: the trace property for rectangular matrices over a possibly
  noncommutative ring, through an additive map $`f` with $`f(a \cdot b) = f(b \cdot a)`.
* {forward}`Matrix.map_trace_mul_comm`:
  $`f(\operatorname{trace}(u \cdot v)) = f(\operatorname{trace}(v \cdot u))` for such an $`f`.
* {forward}`Matrix.trace_submatrix_mul_mul_eq_sum`: if $`Z \cdot w = 1` and
  $`Y \cdot v = w \cdot N`, then {tactic}`trace (v.submatrix id t * Z * Y) = ∑ a, N a (t a)`.
-/

public section

namespace Matrix

/-- If {lean}`A` is a left inverse of {lean}`B`, then $`X \mapsto B \cdot X \cdot A` preserves the
trace. -/
theorem trace_mul_mul_of_mul_eq_one {R m n : Type*} [CommSemiring R] [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix n m R} {B : Matrix m n R} (h : A * B = 1) (X : Matrix n n R) :
    (B * X * A).trace = X.trace := by
  rw [trace_mul_cycle, h, Matrix.one_mul]

/-- The trace of a matrix weighted by a diagonal matrix on the right:
$`\operatorname{tr}(A \operatorname{diagonal}(d)) = \sum_i A_{i i} d_i`. -/
theorem trace_mul_diagonal {R n : Type*} [NonUnitalNonAssocSemiring R] [Fintype n]
    [DecidableEq n] (A : Matrix n n R) (d : n → R) :
    (A * diagonal d).trace = ∑ i, A i i * d i := by
  simp only [trace, diag, mul_diagonal]

variable {m n R : Type*} [Fintype m] [Fintype n] [CommSemiring R]

/-- The quadratic map $`M \mapsto \operatorname{trace}(M S M S)` expands at a sum into the two pure
terms plus twice the mixed term. The matrices may be rectangular. -/
theorem trace_add_mul_add_mul (M N : Matrix m n R) (S : Matrix n m R) :
    ((M + N) * S * (M + N) * S).trace =
      (M * S * M * S).trace + 2 * (M * S * N * S).trace + (N * S * N * S).trace := by
  have hcross : (N * S * M * S).trace = (M * S * N * S).trace := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm (N * S) (M * S)
  simp only [Matrix.add_mul, Matrix.mul_add, trace_add, hcross]
  ring

/-- The trace of $`2 P - 1` is $`2 \operatorname{trace}(P) - n` for an $`n \times n` matrix
{lean}`P`. -/
theorem trace_two_mul_sub_one {R : Type*} [Ring R] [DecidableEq n] (P : Matrix n n R) :
    (2 * P - 1).trace = 2 * P.trace - Fintype.card n := by
  rw [two_mul, two_mul, trace_sub, trace_add, trace_one]

/-- Reindexing the rows and columns of a square matrix along the same equivalence preserves its
trace. -/
theorem trace_reindex_self {R : Type*} [AddCommMonoid R] (e : m ≃ n) (A : Matrix m m R) :
    (reindex e e A).trace = A.trace := by
  simpa [trace] using e.symm.sum_comp (fun i ↦ A i i)

/-- The trace of a matrix indexed by $`m \oplus n`, for singleton types {lean}`m` and {lean}`n`, is
the sum of its two diagonal entries. -/
theorem trace_sum_unique {R : Type*} [AddCommMonoid R] [Unique m] [Unique n]
    (A : Matrix (m ⊕ n) (m ⊕ n) R) :
    A.trace = A (Sum.inl default) (Sum.inl default) + A (Sum.inr default) (Sum.inr default) := by
  simp [trace, Fintype.sum_sum_type]

/-- Scaling a square matrix {lean}`A` by the sign $`\sigma` of its trace makes the trace
nonnegative: $`\sigma A` has trace {lean}`|trace A|`. -/
theorem trace_sign_trace_smul {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix n n R) : ((SignType.sign A.trace : R) • A).trace = |A.trace| := by
  rw [trace_smul, smul_eq_mul, sign_mul_self]

/-- The double sum of symmetrized $`2 \times 2` minor terms equals
{lean}`2 * (A.trace * C.trace - (A * C).trace)`. -/
theorem sum_symmMinor_eq_two_mul_trace_sub {R : Type*} [CommRing R] (A C : Matrix m m R) :
    ∑ i, ∑ j, (A i i * C j j - A j i * C i j + C i i * A j j - C j i * A i j) =
      2 * (A.trace * C.trace - (A * C).trace) := by
  have hdiag (X Y : Matrix m m R) : ∑ i, ∑ j, X i i * Y j j = X.trace * Y.trace :=
    (Fintype.sum_mul_sum (fun i ↦ X i i) (fun j ↦ Y j j)).symm
  have hcross (X Y : Matrix m m R) : ∑ i, ∑ j, X j i * Y i j = (X * Y).trace := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] using
      Matrix.trace_transpose_mul X Y
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiag, hcross, trace_mul_comm C A]
  ring

/-- *Intertwined matrices have equal traces.* If $`A \cdot P = P \cdot B` and the determinant of
{lean}`P` is a non-zero-divisor, then {lean}`trace A = trace B`. The matrix {lean}`P` need not be
invertible; over $`\mathbb{Z}`, for instance, it may be the inclusion matrix of a sublattice of
finite index. -/
theorem trace_eq_of_mul_eq_mul {R : Type*} [CommRing R] [DecidableEq n] {A B P : Matrix n n R}
    (hP : P.det ∈ nonZeroDivisors R) (h : A * P = P * B) : A.trace = B.trace := by
  -- multiply both traces by `det P` and move `P` across with its adjugate
  refine (mul_cancel_left_mem_nonZeroDivisors hP).1 ?_
  calc P.det * A.trace = (A * (P * P.adjugate)).trace := by
        rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul]
    _ = (P.adjugate * (P * B)).trace := by
        rw [← Matrix.mul_assoc, h, trace_mul_comm]
    _ = P.det * B.trace := by
        rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul,
          smul_eq_mul]

/-- Mapping a list of square matrices along a ring homomorphism commutes with taking the trace of
its product. -/
theorem trace_list_prod_map_mapMatrix {R S : Type*} [DecidableEq n] [Semiring R] [Semiring S]
    (f : R →+* S) (l : List (Matrix n n R)) :
    trace (l.map f.mapMatrix).prod = f (trace l.prod) := by
  rw [← map_list_prod, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]

/-- Mapping a square matrix along a ring homomorphism commutes with taking the traces of its
powers. -/
theorem _root_.RingHom.map_trace_pow {R S : Type*} [DecidableEq n] [Semiring R] [Semiring S]
    (f : R →+* S) (M : Matrix n n R) (k : ℕ) : f (M ^ k).trace = (M.map f ^ k).trace := by
  rw [AddMonoidHom.map_trace, Matrix.map_pow]

/-- The traces of the powers of $`a \cdot B`, for a matrix {lean}`B` over {lean}`R` mapped into an
{lean}`R`-algebra {lean}`S` and $`a \in S`, are $`tr (B^k) \cdot a^k`. -/
theorem trace_smul_map_algebraMap_pow {R S : Type*} [DecidableEq n] [CommSemiring R]
    [CommSemiring S] [Algebra R S] (a : S) (B : Matrix n n R) (k : ℕ) :
    ((a • B.map (algebraMap R S)) ^ k).trace = (B ^ k).trace • a ^ k := by
  rw [_root_.smul_pow, trace_smul, ← RingHom.map_trace_pow, smul_eq_mul, Algebra.smul_def,
    mul_comm]

/-- Mapping a square matrix along a ring homomorphism {lean}`f` and multiplying on the right by the
scalar matrix of {lean}`e` multiplies the mapped trace by {lean}`e`:
{lean}`trace (M.map f * scalar n e) = f (trace M) * e`. -/
theorem trace_map_mul_scalar {R E : Type*} [DecidableEq n] [Semiring R] [Semiring E]
    (f : R →+* E) (M : Matrix n n R) (e : E) :
    trace (M.map f * scalar n e) = f (trace M) * e := by
  -- Multiplying on the right by a scalar matrix multiplies every entry by `e`.
  have h : M.map f * scalar n e = M.map ((AddMonoidHom.mulRight e).comp f.toAddMonoidHom) := by
    ext
    simp [scalar_apply, mul_diagonal]
  rw [h]
  exact (AddMonoidHom.map_trace ((AddMonoidHom.mulRight e).comp f.toAddMonoidHom) M).symm

/-- The trace of an ordered product is invariant under the simultaneous infinitesimal
conjugation action on all its arguments. -/
theorem sum_trace_prod_update_lie {A : Type*} [CommRing A] [DecidableEq n] {k : ℕ}
    (Y : Matrix n n A) (v : Fin k → Matrix n n A) :
    ∑ i, trace (List.ofFn (Function.update v i ⁅Y, v i⁆)).prod = 0 := by
  have h := TauCeti.map_prod_ofFn_of_leibniz (fun X : Matrix n n A ↦ ⁅Y, X⁆)
    (fun X Z ↦ by simp only [Ring.lie_def]; noncomm_ring) v
  calc
    (∑ i, trace (List.ofFn (Function.update v i ⁅Y, v i⁆)).prod) =
        (traceAddMonoidHom n A)
          (∑ i, (List.ofFn (Function.update v i ⁅Y, v i⁆)).prod) := by rw [map_sum]; rfl
    _ = trace ⁅Y, (List.ofFn v).prod⁆ := congrArg trace h.symm
    _ = 0 := by rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]

/-- The trace of a product of two skew-Hermitian matrices is fixed by {name}`star`. -/
theorem star_trace_mul_of_conjTranspose_eq_neg {R : Type*} [NonUnitalNonAssocCommRing R]
    [StarRing R] {X Y : Matrix n n R} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    star (X * Y).trace = (X * Y).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hX, hY, neg_mul_neg, trace_mul_comm]

/-- *Trace property for rectangular matrices.* If an additive map {lean}`f` satisfies
$`f(a \cdot b) = f(b \cdot a)`, then for {lean}`u : Matrix m n R` and {lean}`v : Matrix n m R` the
sums of {lean}`f` over the diagonals of $`u \cdot v` and $`v \cdot u` agree. For commutative
{lean}`R` and $`f = \operatorname{id}` this is {name}`Matrix.trace_mul_comm`. -/
theorem sum_map_mul_comm {R M F : Type*} [AddCommMonoid R] [Mul R] [AddCommMonoid M]
    [FunLike F R M] [AddMonoidHomClass F R M] (f : F) (hf : ∀ a b, f (a * b) = f (b * a))
    (u : Matrix m n R) (v : Matrix n m R) :
    ∑ i, f ((u * v) i i) = ∑ k, f ((v * u) k k) := by
  simp only [Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hf _ _

/-- *Trace property through a cyclic map.* If an additive map {lean}`f` satisfies
$`f(a \cdot b) = f(b \cdot a)`, then {lean}`f (trace (u * v)) = f (trace (v * u))` for
{lean}`u : Matrix m n R` and {lean}`v : Matrix n m R`. -/
theorem map_trace_mul_comm {R M F : Type*} [AddCommMonoid R] [Mul R] [AddCommMonoid M]
    [FunLike F R M] [AddMonoidHomClass F R M] (f : F) (hf : ∀ a b, f (a * b) = f (b * a))
    (u : Matrix m n R) (v : Matrix n m R) : f (trace (u * v)) = f (trace (v * u)) := by
  simpa only [trace, diag, map_sum] using sum_map_mul_comm f hf u v

/-- If {lean}`Z` is a left inverse of {lean}`w` and {lean}`Y` maps the columns of {lean}`v` into the
span of the columns of {lean}`w` with matrix {lean}`N`, then
$`\operatorname{tr}(v_t Z Y) = \sum_a N_{a, t(a)}` for the columns $`v_t = (v_{t a})_a` of
{lean}`v`.

Adapted from a step of the source's lemma for positions that writes the trace of a product as a
trace plus a sum, in the discrete-series appendix of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem trace_submatrix_mul_mul_eq_sum {k : Type*} [DecidableEq m] {v : Matrix n k R}
    {w : Matrix n m R} {Z : Matrix m n R} {Y : Matrix n n R} {N : Matrix m k R} {t : m → k}
    (hZ : Z * w = 1) (hN : Y * v = w * N) :
    (v.submatrix id t * Z * Y).trace = ∑ a, N a (t a) := by
  have h_cols : Y * v.submatrix id t = w * N.submatrix id t := by
    simpa only [submatrix_mul _ _ id id t Function.bijective_id, submatrix_id_id] using
      congrArg (·.submatrix id t) hN
  calc (v.submatrix id t * Z * Y).trace
        = (w * N.submatrix id t * Z).trace := by
        rw [trace_mul_comm, ← Matrix.mul_assoc, h_cols]
    _ = (N.submatrix id t).trace := by rw [trace_mul_cycle, hZ, Matrix.one_mul]
    _ = ∑ a, N a (t a) := by simp [Matrix.trace]

/-- If {lean}`P` is idempotent and commutes with {lean}`D`, the off-diagonal block
$`P \cdot X \cdot (1 - P)` has zero trace against {lean}`D`. -/
theorem trace_mul_mul_one_sub_mul_eq_zero {R : Type*} [CommRing R] [DecidableEq n]
    {P D : Matrix n n R} (X : Matrix n n R) (hP : IsIdempotentElem P) (hD : Commute P D) :
    (P * X * (1 - P) * D).trace = 0 := by
  have hzero : (1 - P) * D * P = 0 := by
    rw [Matrix.mul_assoc, ← hD.eq, ← Matrix.mul_assoc, hP.one_sub_mul_self, Matrix.zero_mul]
  rw [Matrix.mul_assoc (P * X), trace_mul_cycle]
  simp only [hzero, Matrix.zero_mul, trace_zero]

end Matrix
