/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import scripts.DocRoles

set_option doc.verso true

/-!
# The QR algorithm as an exact iteration of unitary similarities

The QR algorithm for the eigenvalues of a square matrix $`A` starts from $`B(0) = A` and, at step
$`k`, factors $`B(k) = Q(k) \cdot R(k)` with $`Q(k)` unitary and $`R(k)` upper triangular, then
multiplies the factors in the other order, $`B(k + 1) = R(k) \cdot Q(k)`. The shifted algorithm
factors $`B(k) - s(k) \cdot 1 = Q(k) \cdot R(k)` and sets
$`B(k + 1) = R(k) \cdot Q(k) + s(k) \cdot 1`. In exact arithmetic every step is a unitary
similarity, $`B(k + 1) = Q(k)^{H} \cdot B(k) \cdot Q(k)`, and the accumulated factors

* $`P(k) = Q(0) \cdot Q(1) \cdot \cdots \cdot Q(k - 1)` ({forward}`TauCeti.accumulatedQ`), and
* $`U(k) = R(k - 1) \cdot \cdots \cdot R(1) \cdot R(0)` ({forward}`TauCeti.accumulatedR`)

are a QR factorization of a polynomial in $`A`:
$`(A - s(k - 1) \cdot 1) \cdot \cdots \cdot (A - s(0) \cdot 1) = P(k) \cdot U(k)`, which for zero
shifts reads $`A^k = P(k) \cdot U(k)`. Moreover $`B(k) = P(k)^{H} \cdot A \cdot P(k)`. These
identities are what links the QR algorithm to simultaneous iteration and to subspace iteration on
the powers of $`A`, and they are the starting point of every convergence proof for it.

The factorizations are arbitrary: the predicates {forward}`TauCeti.IsQRIteration` and
{forward}`TauCeti.IsShiftedQRIteration` record any sequence of QR factorizations, not the output of
a particular algorithm, and no statement here needs $`A` or $`A - s k \cdot 1` to be nonsingular.
Unitary matrices are Mathlib's {name}`unitary` over a star semiring, which covers the complex
unitary and the real orthogonal case at once. The similarity identities are proved in any star
monoid, for a chain of conjugations $`B(k + 1) = \operatorname{star}(Q(k)) \cdot B(k) \cdot Q(k)`;
the shifted iteration needs commutative entries.

## Main definitions

* {forward}`TauCeti.accumulatedQ`, {forward}`TauCeti.accumulatedR`: the ordered products
  $`Q(0) \cdot \cdots \cdot Q(k - 1)` and $`R(k - 1) \cdot \cdots \cdot R(0)` of a sequence in a
  monoid.
* {forward}`TauCeti.IsQRIteration` $`A` $`B` $`Q` $`R`: $`B`, $`Q`, $`R` are the iterates and
  factors of a QR iteration started at $`A`.
* {forward}`TauCeti.IsShiftedQRIteration` $`A` $`s` $`B` $`Q` $`R`: the same with shifts $`s`.

## Main results

* {forward}`TauCeti.eq_star_mul_mul_of_succ_eq_star_mul_mul`: in a star monoid, a chain of
  conjugations $`B(k + 1) = \operatorname{star}(Q(k)) \cdot B(k) \cdot Q(k)` is the conjugation
  $`B(k) = \operatorname{star}(P(k)) \cdot B(0) \cdot P(k)` by the accumulated product.
* {forward}`TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul`: a shifted QR step
  $`R \cdot Q + s \cdot 1` from $`H - s \cdot 1 = Q \cdot R` with unitary $`Q` is the unitary
  similarity $`Q^{H} \cdot H \cdot Q`.
* {forward}`TauCeti.shiftedQRStep_eq_mul_mul_inv`: with nonsingular $`R`, the shifted step is
  $`R \cdot (H - s \cdot 1) \cdot R^{-1} + s \cdot 1`, without a unitarity assumption.
* {forward}`Matrix.IsHermitian.shiftedQRStep`: a shifted QR step with unitary $`Q` of a Hermitian
  matrix is Hermitian.
* {forward}`TauCeti.IsShiftedQRIteration.eq_conjTranspose_mul_mul`:
  $`B(k) = P(k)^{H} \cdot A \cdot P(k)`.
* {forward}`TauCeti.IsShiftedQRIteration.accumulatedR_sub_smul_one_eq_mul`:
  $`(A - s(k - 1) \cdot 1) \cdot \cdots \cdot (A - s(0) \cdot 1) = P(k) \cdot U(k)`.
* {forward}`TauCeti.IsQRIteration.pow_eq_accumulatedQ_mul_accumulatedR`: $`A^k = P(k) \cdot U(k)`.
* {forward}`TauCeti.isQRIteration_iff_isShiftedQRIteration_zero`: the unshifted iteration is the
  shifted iteration with all shifts $`0`.

## References

* J. Stoer, R. Bulirsch, _Introduction to Numerical Analysis_, 3rd ed., Springer, 2002,
  Theorem (6.6.4.4) and (6.6.5.2)–(6.6.5.3).
* L. N. Trefethen, D. Bau, _Numerical Linear Algebra_, SIAM, 1997, Theorem 28.3.
* J. W. Demmel, _Applied Numerical Linear Algebra_, SIAM, 1997, Lemma 4.3.

The identities of the unshifted iteration, with the same accumulated factors stated over a
monoid, were formalized earlier in lean-NASC (B. J. Braams), module NASC/EigenvalueMethods.lean.
-/

public section

namespace TauCeti

open Matrix

/-! ### Accumulated products -/

section Accumulated

variable {M : Type*} [Monoid M]

/-- The left-to-right accumulated product $`Q(0) \cdot Q(1) \cdots Q(k - 1)`
of a sequence {lean}`Q`, equal to $`1` for $`k = 0`. For the factors of a QR iteration this is
the accumulated unitary factor. -/
def accumulatedQ (Q : ℕ → M) (k : ℕ) : M :=
  ((List.range k).map Q).prod

/-- The right-to-left accumulated product $`R(k - 1) \cdots R(1) \cdot R(0)`
of a sequence {lean}`R`, equal to $`1` for $`k = 0`. For the factors of a QR iteration this is
the accumulated triangular factor. -/
def accumulatedR (R : ℕ → M) (k : ℕ) : M :=
  ((List.range k).map R).reverse.prod

@[simp]
theorem accumulatedQ_zero (Q : ℕ → M) : accumulatedQ Q 0 = 1 := by
  simp [accumulatedQ]

@[simp]
theorem accumulatedQ_succ (Q : ℕ → M) (k : ℕ) :
    accumulatedQ Q (k + 1) = accumulatedQ Q k * Q k :=
  List.prod_range_succ Q k

@[simp]
theorem accumulatedR_zero (R : ℕ → M) : accumulatedR R 0 = 1 := by
  simp [accumulatedR]

@[simp]
theorem accumulatedR_succ (R : ℕ → M) (k : ℕ) :
    accumulatedR R (k + 1) = R k * accumulatedR R k := by
  simp [accumulatedR, List.range_succ]

/-- The accumulated product of a constant sequence is a power. -/
@[simp]
theorem accumulatedQ_const (a : M) (k : ℕ) : accumulatedQ (fun _ ↦ a) k = a ^ k := by
  simp [accumulatedQ, List.map_const']

/-- The accumulated product of a constant sequence is a power. -/
@[simp]
theorem accumulatedR_const (a : M) (k : ℕ) : accumulatedR (fun _ ↦ a) k = a ^ k := by
  simp [accumulatedR, List.map_const']

/-- A submonoid containing $`Q 0, \ldots, Q (k - 1)` contains their accumulated product. -/
theorem accumulatedQ_mem {S : Type*} [SetLike S M] [SubmonoidClass S M] {s : S} {Q : ℕ → M}
    {k : ℕ} (hQ : ∀ j < k, Q j ∈ s) : accumulatedQ Q k ∈ s :=
  list_prod_mem <| by simpa using hQ

/-- A submonoid containing $`R 0, \ldots, R (k - 1)` contains their accumulated product. -/
theorem accumulatedR_mem {S : Type*} [SetLike S M] [SubmonoidClass S M] {s : S} {R : ℕ → M}
    {k : ℕ} (hR : ∀ j < k, R j ∈ s) : accumulatedR R k ∈ s :=
  list_prod_mem <| by simpa using hR

/-- If each {lean}`B (k + 1) = star (Q k) * B k * Q k` with {lean}`Q k` unitary, then the
accumulated product $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)` intertwines {lean}`B 0` with
{lean}`B k`: $`B(0) \cdot P(k) = P(k) \cdot B(k)`. -/
theorem mul_accumulatedQ_of_succ_eq_star_mul_mul [StarMul M] {B Q : ℕ → M}
    (hQ : ∀ k, Q k ∈ unitary M) (hB : ∀ k, B (k + 1) = star (Q k) * B k * Q k) (k : ℕ) :
    B 0 * accumulatedQ Q k = accumulatedQ Q k * B k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accumulatedQ_succ, ← mul_assoc, ih, hB]
    simp [mul_assoc, ← mul_assoc (Q k) (star (Q k)), Unitary.mul_star_self_of_mem (hQ k)]

/-- If each {lean}`B (k + 1) = star (Q k) * B k * Q k`, then {lean}`B k` is the conjugate
$`\operatorname{star}(P(k)) \cdot B(0) \cdot P(k)` by the accumulated product
$`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)`. -/
theorem eq_star_mul_mul_of_succ_eq_star_mul_mul [StarMul M] {B Q : ℕ → M}
    (hB : ∀ k, B (k + 1) = star (Q k) * B k * Q k) (k : ℕ) :
    B k = star (accumulatedQ Q k) * B 0 * accumulatedQ Q k := by
  induction k with
  | zero => simp
  | succ k ih => simp [hB k, ih, mul_assoc]

end Accumulated

/-! ### QR iterations -/

variable {n α : Type*} [Fintype n] [DecidableEq n]

section Step

variable [CommRing α]

/-- A shifted QR step with nonsingular {lean}`R` is a similarity by {lean}`R`: if
$`H - s \cdot 1 = Q \cdot R`, then
$`R \cdot Q + s \cdot 1 = R \cdot (H - s \cdot 1) \cdot R^{-1} + s \cdot 1`. No triangularity or
unitarity is needed. -/
theorem shiftedQRStep_eq_mul_mul_inv {H Q R : Matrix n n α} (s : α)
    (hQR : H - s • 1 = Q * R) (hdet : IsUnit R.det) :
    R * Q + s • 1 = R * (H - s • 1) * R⁻¹ + s • 1 := by
  rw [Matrix.mul_assoc, hQR, mul_nonsing_inv_cancel_right _ _ hdet]

variable [StarRing α]

/-- A shifted QR step is a unitary similarity: if $`H - s \cdot 1 = Q \cdot R` with {lean}`Q`
unitary, then {lean}`R * Q + s • 1 = Qᴴ * H * Q`. No triangularity of {lean}`R` is needed. -/
theorem shiftedQRStep_eq_conjTranspose_mul_mul {H Q R : Matrix n n α} (s : α)
    (hQ : Q ∈ unitary (Matrix n n α)) (hQR : H - s • 1 = Q * R) :
    R * Q + s • 1 = Qᴴ * H * Q := by
  have hs : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
  have hR : R = Qᴴ * (H - s • 1) := by
    rw [hQR, ← Matrix.mul_assoc, hs, Matrix.one_mul]
  simp [hR, Matrix.mul_sub, Matrix.sub_mul, hs]

/-- A shifted QR step $`R \cdot Q + k \cdot 1` from $`H - k \cdot 1 = Q \cdot R` with {lean}`Q`
unitary is Hermitian when {lean}`H` is. When the step is also upper Hessenberg (for instance by
{name (scope := "TauCeti.LinearAlgebra.Matrix.Eigenvalue.HessenbergQRStep")}`Matrix.IsUpperHessenberg.shiftedQRStep`
or
{name (scope := "TauCeti.LinearAlgebra.Matrix.Eigenvalue.HessenbergQRStep")}`Matrix.IsUnreducedHessenberg.isUpperHessenberg_shiftedQRStep`),
it is therefore Hermitian tridiagonal by
{name (scope := "TauCeti.LinearAlgebra.Matrix.Hessenberg.Basic")}`Matrix.IsHermitian.isTridiagonal_of_isUpperHessenberg`.
-/
theorem _root_.Matrix.IsHermitian.shiftedQRStep {H Q R : Matrix n n α} (hH : H.IsHermitian)
    (k : α) (hQ : Q ∈ unitary (Matrix n n α)) (hQR : H - k • 1 = Q * R) :
    (R * Q + k • 1).IsHermitian := by
  rw [shiftedQRStep_eq_conjTranspose_mul_mul k hQ hQR]
  exact isHermitian_conjTranspose_mul_mul Q hH

end Step

section Defs

variable [LT n] [Semiring α] [StarRing α]

/-- {lean}`IsQRIteration A B Q R`: the matrices $`B(k)` are the iterates and $`Q(k)`, $`R(k)` the
factors of an exact QR iteration started at {lean}`A`. That is, {lean}`B 0 = A`, and for every $`k`
the matrix $`B(k)` factors as $`Q(k) \cdot R(k)` with $`Q(k)` unitary and $`R(k)` upper triangular,
and $`B(k + 1) = R(k) \cdot Q(k)`. The factorizations are arbitrary QR factorizations. -/
structure IsQRIteration (A : Matrix n n α) (B Q R : ℕ → Matrix n n α) : Prop where
  /-- The iteration starts at {lean}`A`. -/
  zero : B 0 = A
  /-- The orthogonal factors are unitary. -/
  mem_unitary (k : ℕ) : Q k ∈ unitary (Matrix n n α)
  /-- The triangular factors are upper triangular. -/
  isUpperTriangular (k : ℕ) : (R k).IsUpperTriangular
  /-- Each iterate is the product of its factors. -/
  eq_mul (k : ℕ) : B k = Q k * R k
  /-- The next iterate multiplies the factors in the reverse order. -/
  succ (k : ℕ) : B (k + 1) = R k * Q k

end Defs

namespace IsQRIteration

variable [Semiring α] [StarRing α] {A : Matrix n n α} {B Q R : ℕ → Matrix n n α}

/-- One step of a QR iteration is a unitary similarity: {lean}`B (k + 1) = (Q k)ᴴ * B k * Q k`. -/
theorem succ_eq_conjTranspose_mul_mul [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    B (k + 1) = (Q k)ᴴ * B k * Q k := by
  have hs : (Q k)ᴴ * Q k = 1 := Unitary.star_mul_self_of_mem (h.mem_unitary k)
  rw [h.succ, h.eq_mul, ← Matrix.mul_assoc, hs, Matrix.one_mul]

/-- The accumulated unitary factor $`Q(0) \cdots Q(k - 1)` of a QR iteration is unitary. -/
theorem accumulatedQ_mem_unitary [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    accumulatedQ Q k ∈ unitary (Matrix n n α) :=
  accumulatedQ_mem fun j _ ↦ h.mem_unitary j

/-- The accumulated triangular factor $`R(k - 1) \cdots R(0)` of a QR iteration is upper
triangular. -/
theorem isUpperTriangular_accumulatedR [LinearOrder n]
    (h : IsQRIteration A B Q R) (k : ℕ) : (accumulatedR R k).IsUpperTriangular :=
  accumulatedR_mem (s := blockTriangularSubsemiring α id) fun j _ ↦ h.isUpperTriangular j

/-- The accumulated unitary factor intertwines {lean}`A` with the iterates of a QR iteration:
$`A \cdot P(k) = P(k) \cdot B(k)` for $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)`. -/
theorem mul_accumulatedQ [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    A * accumulatedQ Q k = accumulatedQ Q k * B k :=
  h.zero ▸ mul_accumulatedQ_of_succ_eq_star_mul_mul h.mem_unitary h.succ_eq_conjTranspose_mul_mul k

/-- The iterates of a QR iteration are unitarily similar to {lean}`A`:
$`B(k) = P(k)^{H} \cdot A \cdot P(k)` for $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)`. -/
theorem eq_conjTranspose_mul_mul [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    B k = (accumulatedQ Q k)ᴴ * A * accumulatedQ Q k :=
  h.zero ▸ eq_star_mul_mul_of_succ_eq_star_mul_mul h.succ_eq_conjTranspose_mul_mul k

/-- The accumulated factors of a QR iteration are a QR factorization of the powers of {lean}`A`:
$`A^k = P(k) \cdot U(k)` for $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)` and
$`U(k) = R(k - 1) \cdot \cdots \cdot R(0)`. -/
theorem pow_eq_accumulatedQ_mul_accumulatedR [LT n] (h : IsQRIteration A B Q R) (k : ℕ) :
    A ^ k = accumulatedQ Q k * accumulatedR R k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ', ih, ← mul_assoc, h.mul_accumulatedQ, h.eq_mul]

end IsQRIteration

section Shifted

variable [LT n] [CommRing α] [StarRing α]

/-- {lean}`IsShiftedQRIteration A s B Q R`: the matrices $`B(k)` are the iterates and $`Q(k)`,
$`R(k)` the factors of an exact QR iteration with shifts $`s(k)` started at {lean}`A`. That is,
{lean}`B 0 = A`, and for every $`k` the matrix $`B k - s k \cdot 1` factors as $`Q(k) \cdot R(k)`
with $`Q(k)` unitary and $`R(k)` upper triangular, and $`B(k + 1) = R(k) \cdot Q(k) + s(k) \cdot 1`.
-/
structure IsShiftedQRIteration (A : Matrix n n α) (s : ℕ → α) (B Q R : ℕ → Matrix n n α) :
    Prop where
  /-- The iteration starts at {lean}`A`. -/
  zero : B 0 = A
  /-- The orthogonal factors are unitary. -/
  mem_unitary (k : ℕ) : Q k ∈ unitary (Matrix n n α)
  /-- The triangular factors are upper triangular. -/
  isUpperTriangular (k : ℕ) : (R k).IsUpperTriangular
  /-- Each shifted iterate is the product of its factors. -/
  sub_smul_one_eq_mul (k : ℕ) : B k - s k • 1 = Q k * R k
  /-- The next iterate multiplies the factors in the reverse order and restores the shift. -/
  succ (k : ℕ) : B (k + 1) = R k * Q k + s k • 1

/-- The unshifted QR iteration is the shifted QR iteration with all shifts $`0`. -/
theorem isQRIteration_iff_isShiftedQRIteration_zero {A : Matrix n n α}
    {B Q R : ℕ → Matrix n n α} : IsQRIteration A B Q R ↔ IsShiftedQRIteration A 0 B Q R :=
  ⟨fun h ↦ ⟨h.zero, h.mem_unitary, h.isUpperTriangular, by simpa using h.eq_mul,
      by simpa using h.succ⟩,
    fun h ↦ ⟨h.zero, h.mem_unitary, h.isUpperTriangular, by simpa using h.sub_smul_one_eq_mul,
      by simpa using h.succ⟩⟩

/-- A QR iteration is a shifted QR iteration with all shifts $`0`. -/
theorem IsQRIteration.isShiftedQRIteration {A : Matrix n n α} {B Q R : ℕ → Matrix n n α}
    (h : IsQRIteration A B Q R) : IsShiftedQRIteration A 0 B Q R :=
  isQRIteration_iff_isShiftedQRIteration_zero.1 h

namespace IsShiftedQRIteration

variable {A : Matrix n n α} {s : ℕ → α} {B Q R : ℕ → Matrix n n α}

/-- One step of a shifted QR iteration is a unitary similarity:
{lean}`B (k + 1) = (Q k)ᴴ * B k * Q k`. -/
theorem succ_eq_conjTranspose_mul_mul (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    B (k + 1) = (Q k)ᴴ * B k * Q k := by
  rw [h.succ, shiftedQRStep_eq_conjTranspose_mul_mul (s k) (h.mem_unitary k)
    (h.sub_smul_one_eq_mul k)]

/-- The accumulated unitary factor $`Q(0) \cdots Q(k - 1)` is unitary. -/
theorem accumulatedQ_mem_unitary (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    accumulatedQ Q k ∈ unitary (Matrix n n α) :=
  accumulatedQ_mem fun j _ ↦ h.mem_unitary j

/-- The accumulated unitary factor intertwines {lean}`A` with the iterates:
$`A \cdot P(k) = P(k) \cdot B(k)` for $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)`. -/
theorem mul_accumulatedQ (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    A * accumulatedQ Q k = accumulatedQ Q k * B k :=
  h.zero ▸ mul_accumulatedQ_of_succ_eq_star_mul_mul h.mem_unitary h.succ_eq_conjTranspose_mul_mul k

/-- The iterates of a shifted QR iteration are unitarily similar to {lean}`A`:
$`B(k) = P(k)^{H} \cdot A \cdot P(k)` for $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)`. -/
theorem eq_conjTranspose_mul_mul (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    B k = (accumulatedQ Q k)ᴴ * A * accumulatedQ Q k :=
  h.zero ▸ eq_star_mul_mul_of_succ_eq_star_mul_mul h.succ_eq_conjTranspose_mul_mul k

/-- The accumulated factors of a shifted QR iteration are a QR factorization of the product of the
shifted matrices: $`(A - s(k - 1) \cdot 1) \cdot \cdots \cdot (A - s(0) \cdot 1) = P(k) \cdot U(k)`
for $`P(k) = Q(0) \cdot \cdots \cdot Q(k - 1)` and $`U(k) = R(k - 1) \cdot \cdots \cdot R(0)`. -/
theorem accumulatedR_sub_smul_one_eq_mul (h : IsShiftedQRIteration A s B Q R) (k : ℕ) :
    accumulatedR (fun j ↦ A - s j • 1) k = accumulatedQ Q k * accumulatedR R k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hP : (A - s k • 1) * accumulatedQ Q k = accumulatedQ Q k * (B k - s k • 1) := by
      simp [Matrix.sub_mul, Matrix.mul_sub, h.mul_accumulatedQ]
    rw [accumulatedR_succ, ih, ← mul_assoc, hP, h.sub_smul_one_eq_mul]
    simp [mul_assoc]

end IsShiftedQRIteration

end Shifted

/-- The accumulated triangular factor $`R(k - 1) \cdots R(0)` of a shifted QR iteration is upper
triangular. -/
theorem IsShiftedQRIteration.isUpperTriangular_accumulatedR [LinearOrder n] [CommRing α]
    [StarRing α] {A : Matrix n n α} {s : ℕ → α} {B Q R : ℕ → Matrix n n α}
    (h : IsShiftedQRIteration A s B Q R) (k : ℕ) : (accumulatedR R k).IsUpperTriangular :=
  accumulatedR_mem (s := blockTriangularSubsemiring α id) fun j _ ↦ h.isUpperTriangular j

end TauCeti
