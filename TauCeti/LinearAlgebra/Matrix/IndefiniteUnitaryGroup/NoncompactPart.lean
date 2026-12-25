/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Ring.Int.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# Compact and noncompact block parts of matrices for a sign assignment

Given a sign assignment $`\varepsilon : n \to \alpha`, every $`n \times n` matrix $`A` splits into
its *compact part* $`\operatorname{compactPart}(\varepsilon, A)` ({forward}`Matrix.compactPart`,
retaining entries $`(i, j)` with $`\varepsilon i = \varepsilon j`) and its *noncompact part*
$`\operatorname{noncompactPart}(\varepsilon, A)` ({forward}`Matrix.noncompactPart`, retaining
entries with $`\varepsilon i \ne \varepsilon j`). When $`\varepsilon : n \to \mathbb{Z}^x` and $`A`
preserves the diagonal sign form $`J = \operatorname{diagonal}(i \mapsto \varepsilon(i))`
($`A^{\mathsf{H}} J A = J`) over a star-ring $`R`, the compact and noncompact blocks satisfy
$`\operatorname{compactPart}(\varepsilon, A)^{\mathsf{H}} \operatorname{compactPart}(\varepsilon, A) = 1 + \operatorname{noncompactPart}(\varepsilon, A)^{\mathsf{H}} \operatorname{noncompactPart}(\varepsilon, A)`.

## Main definitions and results

* {forward}`Matrix.compactPart`, {forward}`Matrix.noncompactPart`,
  {forward}`Matrix.compactPart_apply`, {forward}`Matrix.noncompactPart_apply`: compact and
  noncompact block parts and their entry formulas.
* {forward}`Matrix.compactPart_add_noncompactPart`:
  $`\operatorname{compactPart}(\varepsilon, A) + \operatorname{noncompactPart}(\varepsilon, A) = A`.
* {forward}`Matrix.conjTranspose_compactPart`, {forward}`Matrix.conjTranspose_noncompactPart`:
  commutation with the conjugate transpose $`(\cdot)^{\mathsf{H}}`.
* {forward}`Matrix.compactPart_add`, {forward}`Matrix.compactPart_smul`,
  {forward}`Matrix.compactPart_compactPart`, {forward}`Matrix.compactPart_noncompactPart` and their
  {forward (full := Matrix.noncompactPart)}`noncompactPart` counterparts: additivity, idempotence
  and complementarity.
* {forward}`Matrix.compactPart_mul_of_compactPart_eq_left`,
  {forward}`Matrix.noncompactPart_mul_of_compactPart_eq_left`,
  {forward}`Matrix.compactPart_mul_of_compactPart_eq_right`,
  {forward}`Matrix.noncompactPart_mul_of_compactPart_eq_right`: left and right equivariance of
  {forward (full := Matrix.compactPart)}`compactPart` and
  {forward (full := Matrix.noncompactPart)}`noncompactPart` under multiplication by block-diagonal
  matrices ($`\operatorname{compactPart}(\varepsilon, K) = K`): multiplying on either side by such a
  $`K` (for instance an element of the maximal compact subgroup) commutes with
  {forward (full := Matrix.compactPart)}`compactPart` and
  {forward (full := Matrix.noncompactPart)}`noncompactPart`.
* {forward}`Matrix.compactPart_diagonal_mul_mul_diagonal`,
  {forward}`Matrix.noncompactPart_diagonal_mul_mul_diagonal`: conjugation by
  $`J = \operatorname{diagonal}(i \mapsto \varepsilon(i))` fixes the compact part and negates the
  noncompact part.
* {forward}`Matrix.sub_diagonal_mul_mul_diagonal_eq_two_nsmul_noncompactPart`:
  subtracting the conjugate by $`J` gives twice the noncompact part.
* {forward}`Matrix.conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq`:
  $`\operatorname{compactPart}(\varepsilon, A)^{\mathsf{H}} \operatorname{compactPart}(\varepsilon, A) = 1 + \operatorname{noncompactPart}(\varepsilon, A)^{\mathsf{H}} \operatorname{noncompactPart}(\varepsilon, A)`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): {forward}`Matrix.noncompactPart` is adapted from the
  source's noncompact-part definition in
  [src/New/Appendix/DiscreteSeries/Localization.lean][Localization], generalized to arbitrary sign
  types and star-rings. The four lemmas
  {forward}`Matrix.compactPart_mul_of_compactPart_eq_left`,
  {forward}`Matrix.noncompactPart_mul_of_compactPart_eq_left`,
  {forward}`Matrix.compactPart_mul_of_compactPart_eq_right` and
  {forward}`Matrix.noncompactPart_mul_of_compactPart_eq_right` are adapted from the source's left
  block-diagonal multiplication lemma and the source's lemma on the norm of the noncompact part of
  a product with a block-diagonal matrix in the same file, generalized to left and right
  multiplication over any {name}`NonUnitalNonAssocSemiring`.

[Localization]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/Localization.lean
-/

public section

open Matrix

namespace Matrix

variable {n α R : Type*} [DecidableEq α]

/-- The *compact part* of {lean}`A` for $`\varepsilon : n \to \alpha`: entries $`(i, j)` with
$`\varepsilon i = \varepsilon j`. -/
def compactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i = ε j then A i j else 0

/-- The *noncompact part* of {lean}`A` for $`\varepsilon : n \to \alpha`: entries $`(i, j)` with
$`\varepsilon i \ne \varepsilon j`. -/
def noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ if ε i ≠ ε j then A i j else 0

/-- Entry formula for {name}`compactPart`. -/
@[simp] theorem compactPart_apply [Zero R] (ε : n → α) (A : Matrix n n R) (i j : n) :
    compactPart ε A i j = if ε i = ε j then A i j else 0 := by rfl

/-- Entry formula for {name}`noncompactPart`. -/
@[simp] theorem noncompactPart_apply [Zero R] (ε : n → α) (A : Matrix n n R) (i j : n) :
    noncompactPart ε A i j = if ε i ≠ ε j then A i j else 0 := by rfl

/-- Every matrix is the sum of its compact and noncompact parts. -/
theorem compactPart_add_noncompactPart [AddZeroClass R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε A + noncompactPart ε A = A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- Conjugate transpose commutes with {name}`compactPart`. -/
@[simp] theorem conjTranspose_compactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (compactPart ε A)ᴴ = compactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [h, eq_comm]

/-- Conjugate transpose commutes with {name}`noncompactPart`. -/
@[simp] theorem conjTranspose_noncompactPart [AddMonoid R] [StarAddMonoid R] (ε : n → α)
    (A : Matrix n n R) : (noncompactPart ε A)ᴴ = noncompactPart ε Aᴴ := by
  ext i j; by_cases h : ε i = ε j <;> simp [h, eq_comm]

/-- The compact part of $`0` is $`0`. -/
@[simp] theorem compactPart_zero [Zero R] (ε : n → α) : compactPart ε (0 : Matrix n n R) = 0 := by
  ext i j; simp

/-- The noncompact part of $`0` is $`0`. -/
@[simp] theorem noncompactPart_zero [Zero R] (ε : n → α) :
    noncompactPart ε (0 : Matrix n n R) = 0 := by
  ext i j; simp

/-- The identity matrix is its own compact part. -/
@[simp] theorem compactPart_one [DecidableEq n] [Zero R] [One R] (ε : n → α) :
    compactPart ε (1 : Matrix n n R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- The noncompact part of the identity matrix is $`0`. -/
@[simp] theorem noncompactPart_one [DecidableEq n] [Zero R] [One R] (ε : n → α) :
    noncompactPart ε (1 : Matrix n n R) = 0 := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- {name}`compactPart` is additive. -/
theorem compactPart_add [AddZeroClass R] (ε : n → α) (A B : Matrix n n R) :
    compactPart ε (A + B) = compactPart ε A + compactPart ε B := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- {name}`noncompactPart` is additive. -/
theorem noncompactPart_add [AddZeroClass R] (ε : n → α) (A B : Matrix n n R) :
    noncompactPart ε (A + B) = noncompactPart ε A + noncompactPart ε B := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- {name}`compactPart` commutes with scalar multiplication. -/
theorem compactPart_smul {S : Type*} [Zero R] [SMulZeroClass S R] (ε : n → α) (c : S)
    (A : Matrix n n R) : compactPart ε (c • A) = c • compactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- {name}`noncompactPart` commutes with scalar multiplication. -/
theorem noncompactPart_smul {S : Type*} [Zero R] [SMulZeroClass S R] (ε : n → α) (c : S)
    (A : Matrix n n R) : noncompactPart ε (c • A) = c • noncompactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- {name}`compactPart` is idempotent. -/
@[simp] theorem compactPart_compactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε (compactPart ε A) = compactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- {name}`noncompactPart` is idempotent. -/
@[simp] theorem noncompactPart_noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    noncompactPart ε (noncompactPart ε A) = noncompactPart ε A := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- The compact part of a noncompact part vanishes. -/
@[simp] theorem compactPart_noncompactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    compactPart ε (noncompactPart ε A) = 0 := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- The noncompact part of a compact part vanishes. -/
@[simp] theorem noncompactPart_compactPart [Zero R] (ε : n → α) (A : Matrix n n R) :
    noncompactPart ε (compactPart ε A) = 0 := by
  ext i j; by_cases h : ε i = ε j <;> simp [h]

/-- Left multiplication by a block-diagonal matrix ({lean}`compactPart ε K = K`) commutes with
{lean}`compactPart (R := R) ε`. -/
theorem compactPart_mul_of_compactPart_eq_left [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    compactPart ε (K * A) = K * compactPart ε A := by
  ext i j
  rw [compactPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]

/-- Left multiplication by a block-diagonal matrix ({lean}`compactPart ε K = K`) commutes with
{lean}`noncompactPart (R := R) ε`. -/
theorem noncompactPart_mul_of_compactPart_eq_left [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    noncompactPart ε (K * A) = K * noncompactPart ε A := by
  ext i j
  rw [noncompactPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : ε i = ε k
    · simp [← hik, hij]
    · simp [hik]

/-- Right multiplication by a block-diagonal matrix ({lean}`compactPart ε K = K`) commutes with
{lean}`compactPart (R := R) ε`. -/
theorem compactPart_mul_of_compactPart_eq_right [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    compactPart ε (A * K) = compactPart ε A * K := by
  ext i j
  rw [compactPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]
  · simp only [hij, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]

/-- Right multiplication by a block-diagonal matrix ({lean}`compactPart ε K = K`) commutes with
{lean}`noncompactPart (R := R) ε`. -/
theorem noncompactPart_mul_of_compactPart_eq_right [Fintype n] [NonUnitalNonAssocSemiring R]
    {ε : n → α} {K : Matrix n n R} (hK : compactPart ε K = K) (A : Matrix n n R) :
    noncompactPart ε (A * K) = noncompactPart ε A * K := by
  ext i j
  rw [noncompactPart_apply, ← hK, Matrix.mul_apply, Matrix.mul_apply]
  by_cases hij : ε i = ε j
  · simp only [hij, ne_eq, not_true_eq_false, ↓reduceIte]
    refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkj : ε k = ε j <;> simp [hkj, hij]

/-- Conjugation by $`J = \operatorname{diagonal}(i \mapsto \varepsilon(i))` fixes the compact part.
-/
@[simp] theorem compactPart_diagonal_mul_mul_diagonal [Fintype n] [DecidableEq n] [NonAssocRing R]
    (ε : n → ℤˣ) (A : Matrix n n R) :
    compactPart ε (diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R))) =
      compactPart ε A := by
  ext i j
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj]

/-- Conjugation by $`J = \operatorname{diagonal}(i \mapsto \varepsilon(i))` negates the noncompact
part. -/
@[simp] theorem noncompactPart_diagonal_mul_mul_diagonal [Fintype n] [DecidableEq n]
    [NonAssocRing R] (ε : n → ℤˣ) (A : Matrix n n R) :
    noncompactPart ε (diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R))) =
      -noncompactPart ε A := by
  ext i j
  rcases Int.units_eq_one_or (ε i) with hi | hi <;>
    rcases Int.units_eq_one_or (ε j) with hj | hj <;> simp [hi, hj]

/-- Subtracting the conjugate by the diagonal sign matrix leaves twice the noncompact part. -/
theorem sub_diagonal_mul_mul_diagonal_eq_two_nsmul_noncompactPart [Fintype n] [DecidableEq n]
    [NonAssocRing R] (A : Matrix n n R) (ε : n → ℤˣ) :
    A - diagonal (fun i ↦ (ε i : R)) * A * diagonal (fun i ↦ (ε i : R)) =
      (2 : ℕ) • noncompactPart ε A := by
  let J := diagonal (fun i ↦ (ε i : R))
  have hconj : J * A * J = compactPart ε A - noncompactPart ε A := by
    calc
      _ = compactPart ε (J * A * J) + noncompactPart ε (J * A * J) :=
        (compactPart_add_noncompactPart _ _).symm
      _ = _ := by
        dsimp only [J]
        rw [compactPart_diagonal_mul_mul_diagonal, noncompactPart_diagonal_mul_mul_diagonal,
          sub_eq_add_neg]
  rw [hconj, two_nsmul]
  nth_rw 1 [← compactPart_add_noncompactPart ε A]
  rw [sub_sub_eq_add_sub, add_assoc, add_comm (compactPart ε A), add_sub_cancel_right]

/-- For {lean}`A` preserving $`J = \operatorname{diagonal}(i \mapsto \varepsilon(i))`
($`A^{\mathsf{H}} J A = J`),
{lean}`(compactPart ε A)ᴴ * compactPart ε A = 1 + (noncompactPart ε A)ᴴ * noncompactPart ε A`. -/
theorem conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq
    [Fintype n] [DecidableEq n] [Ring R] [StarRing R] (ε : n → ℤˣ) {A : Matrix n n R}
    (hA : Aᴴ * diagonal (fun i ↦ (ε i : R)) * A = diagonal (fun i ↦ (ε i : R))) :
    (compactPart ε A)ᴴ * compactPart ε A =
      1 + (noncompactPart ε A)ᴴ * noncompactPart ε A := by
  -- Each sign squares to one, so it cancels when it appears twice in a product.
  have hsq (u : ℤˣ) : ((u : ℤ) : R) * (u : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.isUnit_mul_self u.isUnit, Int.cast_one]
  have hcancel (u : ℤˣ) (a b : R) : a * (u : ℤ) * b * (u : ℤ) = a * b := by
    rw [mul_assoc a, (Int.cast_commute (u : ℤ) b).eq, mul_assoc, mul_assoc, hsq, mul_one]
  ext i j
  by_cases hij : ε i = ε j
  · -- Multiply the `(i, j)` entry of `hA` by `ε j`: the summand for `k` becomes the compact term
    -- when `ε k = ε j` and minus the noncompact term when `ε k = -ε j`.
    have hmul := congrArg (· * (ε j : R)) (congrFun (congrFun hA i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Finset.sum_mul,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hij, hsq] at hmul
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib, ← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ε k = ε j
    · simp [hij, hk, hcancel]
    · simp [hij, Int.units_ne_iff_eq_neg.1 hk, hcancel]
  · have hne : i ≠ j := fun h ↦ hij (congrArg ε h)
    have hL : ((compactPart ε A)ᴴ * compactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, compactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : ε k = ε i <;> simp [hk, hij]
    -- No sign differs from both of the two distinct signs `ε i` and `ε j`.
    have hR : ((noncompactPart ε A)ᴴ * noncompactPart ε A) i j = 0 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, noncompactPart_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : ε k = ε i
      · simp [hki]
      by_cases hkj : ε k = ε j
      · simp [hkj]
      exact absurd (neg_injective ((Int.units_ne_iff_eq_neg.1 hki).symm.trans
        (Int.units_ne_iff_eq_neg.1 hkj))) hij
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, zero_add, hL, hR]

end Matrix
