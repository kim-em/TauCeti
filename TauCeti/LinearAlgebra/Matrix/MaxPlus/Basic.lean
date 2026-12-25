/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.WithTop
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Algebra.Order.Group.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Max-plus matrices: product, identity, powers and action on vectors

In the max-plus semiring the sum of two elements is their maximum and the product is their sum, with
$`\bot = -\infty` as zero and $`0` as unit. For a linearly ordered additive commutative monoid $`R`
(typically $`\mathbb{R}`) we work with matrices and vectors with entries in
{forward_lean}`WithBot R`. Mathlib's max-tropical wrapper of {forward_lean}`WithBot R` carries no
semiring structure, so the max-plus matrix operations are defined directly on
{forward_lean}`WithBot R`:

* {forward}`Matrix.mpMul` applied to $`A` and $`B`, the max-plus product
  $`(A \otimes B)(i, j) = \max_k(A(i, k) + B(k, j))`;
* {forward}`Matrix.mpOne`, the max-plus identity, $`0` on the diagonal and $`\bot` elsewhere;
* {forward}`Matrix.mpPow` applied to $`A` and $`k`, the $`k`-th max-plus power,
  $`\operatorname{mpPow}(A, 0) = \operatorname{mpOne}` and
  $`\operatorname{mpPow}(A, k + 1) = \operatorname{mpMul}(\operatorname{mpPow}(A, k), A)`;
* {forward}`Matrix.mpMulVec` applied to $`A` and $`x`, the max-plus action
  $`(A \otimes x)(i) = \max_j(A(i, j) + x(j))`.

The maxima are {name}`Finset.sup`, the maximum of the empty family being $`\bot`. They feed the
max-plus spectral theory of square matrices: the entries of $`\operatorname{mpPow}(A, k)` are
heaviest walks of length $`k`
({name (scope := "TauCeti.LinearAlgebra.Matrix.MaxPlus.Walk")}`Matrix.mpPow_apply` in
{module -checked}`TauCeti.LinearAlgebra.Matrix.MaxPlus.Walk`), and eigenvectors are solutions of
$`\operatorname{mpMulVec}(A, x) = \mu + x`.

## Main results

* {forward}`Matrix.mpMul_assoc`, {forward}`Matrix.mpOne_mpMul`, {forward}`Matrix.mpMul_mpOne`: the
  max-plus product is associative with two-sided identity {forward (full := Matrix.mpOne)}`mpOne`.
* {forward}`Matrix.mpPow_add`, {forward}`Matrix.mpPow_mul`, {forward}`Matrix.mpPow_right_comm`: the
  exponent laws for max-plus powers.
* {forward}`Matrix.mpMulVec_mpMul`, {forward}`Matrix.mpOne_mpMulVec`:
  {forward (full := Matrix.mpMulVec)}`mpMulVec` is an action of the max-plus product, and
  {forward}`Matrix.mpMulVec_mono` shows it is monotone in both arguments.
* {forward}`Matrix.mpPow_map_add`: adding $`a` to every entry of $`A` adds $`k \cdot a` to every
  entry of $`\operatorname{mpPow}(A, k)`; for $`a = c` finite this adds $`c` to every finite entry
  of $`A` and $`k \cdot c` to every finite entry of $`\operatorname{mpPow}(A, k)`.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, §3.2.
-/

public section

open Finset

namespace Matrix

variable {l m n o R : Type*}

section Defs

section Mul

variable [Add R] [LinearOrder R] [Fintype m]

/-- The max-plus product of matrices:
$`(\operatorname{mpMul}(A, B))(i, j) = \max_k(A(i, k) + B(k, j))`, the maximum of the empty family
being $`\bot`. -/
def mpMul (A : Matrix l m (WithBot R)) (B : Matrix m o (WithBot R)) : Matrix l o (WithBot R) :=
  of fun i j ↦ univ.sup fun k ↦ A i k + B k j

theorem mpMul_apply (A : Matrix l m (WithBot R)) (B : Matrix m o (WithBot R)) (i : l) (j : o) :
    mpMul A B i j = univ.sup fun k ↦ A i k + B k j :=
  (rfl)

/-- The max-plus action of a matrix on a vector:
$`(\operatorname{mpMulVec}(A, x))(i) = \max_j(A(i, j) + x(j))`, the maximum of the empty family
being $`\bot`. -/
def mpMulVec (A : Matrix l m (WithBot R)) (x : m → WithBot R) : l → WithBot R :=
  fun i ↦ univ.sup fun j ↦ A i j + x j

theorem mpMulVec_apply (A : Matrix l m (WithBot R)) (x : m → WithBot R) (i : l) :
    mpMulVec A x i = univ.sup fun j ↦ A i j + x j :=
  (rfl)

end Mul

section One

variable [Zero R] [DecidableEq n]

/-- The max-plus identity matrix: $`0` on the diagonal and $`\bot`, the max-plus zero, elsewhere. -/
def mpOne : Matrix n n (WithBot R) :=
  of fun i j ↦ if i = j then 0 else ⊥

theorem mpOne_apply (i j : n) : (mpOne : Matrix n n (WithBot R)) i j = if i = j then 0 else ⊥ :=
  (rfl)

@[simp]
theorem mpOne_apply_self (i : n) : (mpOne : Matrix n n (WithBot R)) i i = 0 := by
  simp [mpOne_apply]

@[simp]
theorem mpOne_apply_of_ne {i j : n} (h : i ≠ j) : (mpOne : Matrix n n (WithBot R)) i j = ⊥ := by
  simp [mpOne_apply, h]

end One

section Pow

variable [Add R] [Zero R] [LinearOrder R] [Fintype n] [DecidableEq n]

/-- The max-plus powers of a square matrix: {lean}`mpPow A 0 = mpOne` and
$`\operatorname{mpPow}(A, k + 1) = \operatorname{mpMul}(\operatorname{mpPow}(A, k), A)`. -/
def mpPow (A : Matrix n n (WithBot R)) : ℕ → Matrix n n (WithBot R)
  | 0 => mpOne
  | k + 1 => mpMul (mpPow A k) A

@[simp]
theorem mpPow_zero (A : Matrix n n (WithBot R)) : mpPow A 0 = mpOne :=
  (rfl)

theorem mpPow_succ (A : Matrix n n (WithBot R)) (k : ℕ) :
    mpPow A (k + 1) = mpMul (mpPow A k) A :=
  (rfl)

end Pow

end Defs

variable [AddCommMonoid R] [LinearOrder R]

section One

variable [Fintype n] [DecidableEq n]

@[simp]
theorem mpOne_mpMul (A : Matrix n m (WithBot R)) : mpMul mpOne A = A := by
  ext i j
  simp [mpMul_apply, mpOne_apply, ite_add, sup_ite, filter_eq]

@[simp]
theorem mpMul_mpOne (A : Matrix m n (WithBot R)) : mpMul A mpOne = A := by
  ext i j
  simp [mpMul_apply, mpOne_apply, add_ite, sup_ite, filter_eq']

@[simp]
theorem mpOne_mpMulVec (x : n → WithBot R) : mpMulVec mpOne x = x := by
  ext i
  simp [mpMulVec_apply, mpOne_apply, ite_add, sup_ite, filter_eq]

@[simp]
theorem mpPow_one (A : Matrix n n (WithBot R)) : mpPow A 1 = A := by
  rw [mpPow_succ, mpPow_zero, mpOne_mpMul]

end One

variable [IsOrderedAddMonoid R]

section Mul

variable [Fintype m]

/-- The max-plus product is monotone in both factors, entrywise. -/
theorem mpMul_mono {A A' : Matrix l m (WithBot R)} {B B' : Matrix m o (WithBot R)}
    (hA : ∀ i k, A i k ≤ A' i k) (hB : ∀ k j, B k j ≤ B' k j) (i : l) (j : o) :
    mpMul A B i j ≤ mpMul A' B' i j :=
  sup_mono_fun fun k _ ↦ add_le_add (hA i k) (hB k j)

/-- The max-plus action is monotone in the matrix and in the vector. -/
theorem mpMulVec_mono {A A' : Matrix l m (WithBot R)} {x x' : m → WithBot R}
    (hA : ∀ i j, A i j ≤ A' i j) (hx : x ≤ x') : mpMulVec A x ≤ mpMulVec A' x' :=
  fun i ↦ sup_mono_fun fun j _ ↦ add_le_add (hA i j) (hx j)

/-- Adding {lean}`a` to every entry of {lean}`A` and {lean}`b` to every entry of {lean}`B` adds
$`a + b` to every entry of the max-plus product. -/
theorem mpMul_map_add (A : Matrix l m (WithBot R)) (B : Matrix m o (WithBot R))
    (a b : WithBot R) :
    mpMul (A.map (· + a)) (B.map (· + b)) = (mpMul A B).map (· + (a + b)) := by
  ext i j
  simp only [mpMul_apply, map_apply, WithBot.finset_sup_add, add_add_add_comm]

/-- Adding {lean}`a` to every entry of {lean}`A` adds {lean}`a` to every coordinate of the max-plus
action. -/
theorem mpMulVec_map_add (A : Matrix l m (WithBot R)) (x : m → WithBot R) (a : WithBot R) :
    mpMulVec (A.map (· + a)) x = fun i ↦ mpMulVec A x i + a := by
  ext i
  simp only [mpMulVec_apply, map_apply, WithBot.finset_sup_add, add_right_comm]

/-- Adding {lean}`a` to every coordinate of {lean}`x` adds {lean}`a` to every coordinate of the
max-plus action. -/
theorem mpMulVec_const_add (A : Matrix l m (WithBot R)) (x : m → WithBot R) (a : WithBot R) :
    mpMulVec A (fun j ↦ a + x j) = fun i ↦ a + mpMulVec A x i := by
  ext i
  simp only [mpMulVec_apply, WithBot.add_finset_sup, add_left_comm]

variable [Fintype o]

/-- The max-plus product is associative. -/
theorem mpMul_assoc (A : Matrix l m (WithBot R)) (B : Matrix m o (WithBot R))
    (C : Matrix o n (WithBot R)) : mpMul (mpMul A B) C = mpMul A (mpMul B C) := by
  ext i j
  simp only [mpMul_apply, WithBot.finset_sup_add, WithBot.add_finset_sup, add_assoc]
  exact Finset.sup_comm _ _ _

/-- The max-plus action of a max-plus product is the composite of the actions. -/
theorem mpMulVec_mpMul (A : Matrix l m (WithBot R)) (B : Matrix m o (WithBot R))
    (x : o → WithBot R) : mpMulVec (mpMul A B) x = mpMulVec A (mpMulVec B x) := by
  ext i
  simp only [mpMulVec_apply, mpMul_apply, WithBot.finset_sup_add, WithBot.add_finset_sup,
    add_assoc]
  exact Finset.sup_comm _ _ _

end Mul

section Pow

variable [Fintype n] [DecidableEq n]

/-- The exponent law $`A^{k + l} = A^k \otimes A^l` for max-plus powers. -/
theorem mpPow_add (A : Matrix n n (WithBot R)) (k l : ℕ) :
    mpPow A (k + l) = mpMul (mpPow A k) (mpPow A l) := by
  induction l with
  | zero => rw [Nat.add_zero, mpPow_zero, mpMul_mpOne]
  | succ l ih => rw [← Nat.add_assoc, mpPow_succ, ih, mpMul_assoc, ← mpPow_succ]

/-- Concatenating two walks through {lean}`u` gives a lower bound for the maximum weight at
the sum of their lengths. -/
theorem mpPow_apply_add_mpPow_apply_le (A : Matrix n n (WithBot R)) (a b : ℕ) (i u j : n) :
    A.mpPow a i u + A.mpPow b u j ≤ A.mpPow (a + b) i j := by
  rw [mpPow_add, mpMul_apply]
  exact le_sup_of_le (mem_univ u) le_rfl

/-- The recursion $`A^{k + 1} = A \otimes A^k` for max-plus powers. -/
theorem mpPow_succ' (A : Matrix n n (WithBot R)) (k : ℕ) :
    mpPow A (k + 1) = mpMul A (mpPow A k) := by
  rw [Nat.add_comm, mpPow_add, mpPow_one]

/-- The exponent law $`A^{k \cdot l} = (A^k)^l` for max-plus powers. -/
theorem mpPow_mul (A : Matrix n n (WithBot R)) (k l : ℕ) :
    mpPow A (k * l) = mpPow (mpPow A k) l := by
  induction l with
  | zero => rw [Nat.mul_zero, mpPow_zero, mpPow_zero]
  | succ l ih => rw [Nat.mul_succ, mpPow_add, ih, mpPow_succ]

/-- Max-plus powers of max-plus powers commute: $`(A^k)^l = (A^l)^k`. -/
theorem mpPow_right_comm (A : Matrix n n (WithBot R)) (k l : ℕ) :
    mpPow (mpPow A k) l = mpPow (mpPow A l) k := by
  rw [← mpPow_mul, Nat.mul_comm, mpPow_mul]

/-- The diagonal entry $`(i, i)` of the {lean}`k`-th max-plus power is at least {lean}`k` times the
diagonal entry {lean}`A i i`, the weight of the loop at {lean}`i` taken {lean}`k` times. -/
theorem nsmul_apply_self_le_mpPow_apply_self (A : Matrix n n (WithBot R)) (k : ℕ) (i : n) :
    k • A i i ≤ mpPow A k i i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, mpPow_succ, mpMul_apply]
    exact le_sup_of_le (mem_univ i) (add_le_add ih le_rfl)

/-- Adding {lean}`a` to every entry of {lean}`A` adds $`k \cdot a` to every entry of
{lean}`mpPow A k`. For $`a = c` with $`c : R`, this adds $`c` to every finite entry of {lean}`A`,
leaving the entries $`\bot` unchanged, and adds $`k \cdot c` to every finite entry of
{lean}`mpPow A k`.
-/
theorem mpPow_map_add (A : Matrix n n (WithBot R)) (a : WithBot R) (k : ℕ) :
    mpPow (A.map (· + a)) k = (mpPow A k).map (· + k • a) := by
  induction k with
  | zero =>
    ext i j
    simp
  | succ k ih => rw [mpPow_succ, ih, mpMul_map_add, ← succ_nsmul, ← mpPow_succ]

end Pow

end Matrix
