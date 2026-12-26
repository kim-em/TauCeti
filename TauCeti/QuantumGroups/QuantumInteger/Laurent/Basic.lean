/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Detection
public import TauCeti.Algebra.Polynomial.Laurent.Symmetric
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

import Mathlib.Tactic
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantum integers as Laurent polynomials

The symmetric quantum integer $`[r]_q = (q^r - q^{-r}) / (q - q^{-1})` of
{module}`TauCeti.QuantumGroups.QuantumInteger.Basic` is the value at $`v = q` of a Laurent
polynomial with integer coefficients,

$`[n]_v = v^{n-1} + v^{n-3} + \cdots + v^{1-n}` for $`n \ge 0`, and $`[-n]_v = -[n]_v`.

This file defines that Laurent polynomial {forward_lean}`TauCeti.laurentQuantumInteger r` in
$`\mathbb{Z}[v, v^{-1}]` as $`S_{r-1}(v + v^{-1})`, where $`S` is Mathlib's rescaled Chebyshev
polynomial of the second kind {name}`Polynomial.Chebyshev.S`. It is characterized, without a
denominator, by $`(v - v^{-1}) [r]_v = v^r - v^{-r}`. Evaluating it at a unit $`q` of a field with
$`q - q^{-1} \ne 0` gives the field quantum integer $`[r]_q`, while evaluating it at $`v = 1`, where
the quotient formula degenerates, gives the ordinary integer $`r`. Writing matrix coefficients with
these Laurent polynomials therefore describes a family of representations at a generic parameter and
its classical specialization at $`v = 1` at the same time.

## Main definitions

* {forward_lean}`TauCeti.laurentQuantumInteger r`: the quantum integer $`[r]_v` in
  $`\mathbb{Z}[v, v^{-1}]`.
* {forward}`TauCeti.laurentParameter` of $`K`: the image of $`v` in a
  $`\mathbb{Z}[v, v^{-1}]`-algebra field $`K`, generic when $`\mathbb{Z}[v, v^{-1}] \to K` is
  injective ({forward}`TauCeti.isGenericQuantumParameter_laurentParameter`).

## Main results

* {forward}`TauCeti.laurentQuantumInteger_neg`: $`[-r]_v = -[r]_v`.
* {forward}`TauCeti.T_sub_T_neg_mul_laurentQuantumInteger`: $`(v - v^{-1}) [r]_v = v^r - v^{-r}`.
* {forward}`TauCeti.laurentEval_laurentQuantumInteger`: the value at a unit $`q` of a field with
  $`q - q^{-1} \ne 0` is the quantum integer $`[r]_q`.
* {forward}`TauCeti.laurentEval_one_laurentQuantumInteger`: the value at $`v = 1` is $`r`.
* {forward}`TauCeti.laurentQuantumInteger_add`: the addition formula
  $`[a + b]_v = v^a [b]_v + v^{-b} [a]_v`.
* {forward}`TauCeti.qInt_add_inv_eq_laurentEval`: the value of $`[n]_v` at a unit $`u` of a
  commutative ring is the quantum integer {name}`TauCeti.qInt` at the loop parameter $`u + u^{-1}`.
* {forward}`TauCeti.laurentQuantumInteger_natCast_eq_sum`: the expansion of $`[n]_v` in monomials
  with exponents $`2j + 1 - n` for $`0 \le j < n`.
* {forward}`TauCeti.qInt_add_inv_eq_sum`: evaluating this sum at a unit $`q` gives the quantum
  integer at loop parameter $`q + q^{-1}`, including at $`q = \pm1`.
* {forward}`TauCeti.sub_inv_mul_qInt_add_inv`: $`(u - u^{-1}) [n] = u^n - u^{-n}` at
  $`\delta = u + u^{-1}`.
* {forward}`TauCeti.qInt_add_inv_eq_quantumInteger`: at $`q` in a field with $`q - q^{-1} \ne 0`,
  the quantum integer at $`\delta = q + q^{-1}` is the field quantum integer
  {name}`TauCeti.quantumInteger` of $`q` and $`n`.

## References

* J. C. Jantzen, _Lectures on Quantum Groups_, Graduate Studies in Mathematics 6, Chapter 0, for
  the symmetric quantum integers as Laurent polynomials.
-/

public section

open LaurentPolynomial Polynomial.Chebyshev

namespace TauCeti

/-- The symmetric quantum integer $`[r]_v` as a Laurent polynomial with integer coefficients,
$`[r]_v = S_{r-1}(v + v^{-1})` for the rescaled Chebyshev polynomial {name}`S` of the second kind.
Thus $`[n]_v = v^{n-1} + v^{n-3} + \cdots + v^{1-n}` for $`n \ge 0`, and $`[-n]_v = -[n]_v`. -/
noncomputable def laurentQuantumInteger (r : ℤ) : ℤ[T;T⁻¹] :=
  Polynomial.eval₂ C (T 1 + T (-1)) (S ℤ (r - 1))

/-- The symmetric quantum integer is invariant under inversion of the Laurent variable. -/
@[simp]
theorem invert_laurentQuantumInteger (r : ℤ) :
    invert (laurentQuantumInteger r) = laurentQuantumInteger r := by
  rw [laurentQuantumInteger, ← AlgEquiv.coe_toAlgHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · ext z
    simp
  · simp [add_comm]

/-- $`[0]_v = 0`. -/
@[simp]
theorem laurentQuantumInteger_zero : laurentQuantumInteger 0 = 0 := by
  simp [laurentQuantumInteger]

/-- $`[1]_v = 1`. -/
@[simp]
theorem laurentQuantumInteger_one : laurentQuantumInteger 1 = 1 := by
  simp [laurentQuantumInteger]

/-- Negating the index negates the quantum integer: $`[-r]_v = -[r]_v`. -/
@[simp]
theorem laurentQuantumInteger_neg (r : ℤ) :
    laurentQuantumInteger (-r) = -laurentQuantumInteger r := by
  rw [laurentQuantumInteger, laurentQuantumInteger, S_neg_sub_one, Polynomial.eval₂_neg]

/-- The quantum integer $`[r]_v` is characterized by $`(v - v^{-1}) [r]_v = v^r - v^{-r}`. -/
theorem T_sub_T_neg_mul_laurentQuantumInteger (r : ℤ) :
    (T 1 - T (-1)) * laurentQuantumInteger r = T r - T (-r) := by
  -- For a positive index this is the Chebyshev identity; negating the index negates both sides.
  have key : ∀ n : ℕ, (T 1 - T (-1)) * laurentQuantumInteger n = T n - T (-n) := by
    rintro (_ | n)
    · simp
    · simp [laurentQuantumInteger]
  rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
  · exact key n
  · rw [laurentQuantumInteger_neg, mul_neg, key, neg_neg, neg_sub]

/-- At $`v = 1` the quantum integer $`[r]_v` is the integer {lean}`r`. -/
@[simp]
theorem laurentEval_one_laurentQuantumInteger {A : Type*} [Ring A] (r : ℤ) :
    laurentEval (1 : Aˣ) (laurentQuantumInteger r) = r := by
  -- Evaluation at `v = 1` sends `v + v⁻¹` to `2`, and `S_n(2) = n + 1`.
  rw [← AlgHom.coe_toRingHom, laurentQuantumInteger, Polynomial.hom_eval₂]
  simp [one_add_one_eq_two, S_eval_two]

/-- The value of $`[r]_v` at a unit $`q` of a ring satisfies
$`(q - q^{-1}) [r]_q = q^r - q^{-r}`. -/
theorem sub_inv_mul_laurentEval_laurentQuantumInteger {S : Type*} [Ring S] [Algebra ℤ S]
    (u : Sˣ) (r : ℤ) :
    ((u : S) - (u⁻¹ : Sˣ)) * laurentEval u (laurentQuantumInteger r) =
      ((u ^ r : Sˣ) : S) - ((u ^ (-r) : Sˣ) : S) := by
  have h := congrArg (laurentEval (R := ℤ) u) (T_sub_T_neg_mul_laurentQuantumInteger r)
  simpa only [map_mul, map_sub, laurentEval_T, zpow_one, zpow_neg_one] using h

/-- At a unit $`q` of a field with $`q - q^{-1} \ne 0`, the Laurent quantum integer $`[r]_v` takes
the value $`[r]_q`. -/
theorem laurentEval_laurentQuantumInteger {K : Type*} [Field K] {u : Kˣ}
    (hu : (u : K) - (u : K)⁻¹ ≠ 0) (r : ℤ) :
    laurentEval u (laurentQuantumInteger r) = quantumInteger (u : K) r := by
  have h := sub_inv_mul_laurentEval_laurentQuantumInteger u r
  rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h
  rw [quantumInteger_def, eq_div_iff hu, mul_comm, h]

/-- At $`\delta = u + u^{-1}` for a unit {lean}`u`, the quantum integer $`[n]` is the value at
{lean}`u` of the Laurent quantum integer $`[n]_v`. -/
theorem qInt_add_inv_eq_laurentEval {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ) :
    qInt R (u + ↑u⁻¹) n = laurentEval u (laurentQuantumInteger n) := by
  rw [qInt_def, laurentQuantumInteger, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    ← Polynomial.eval_map, map_S]
  simp

/-- The integral Laurent polynomial $`[n]` is a sum of {lean}`n` monomials with coefficient one. -/
theorem laurentQuantumInteger_natCast_eq_sum (n : ℕ) :
    laurentQuantumInteger n = ∑ j ∈ Finset.range n, T (2 * (j : ℤ) + 1 - n) := by
  refine eq_of_forall_laurentEval_eq fun K _ u hu => ?_
  simpa only [laurentEval_laurentQuantumInteger hu, map_sum, laurentEval_T,
    Units.val_zpow_eq_zpow_val] using quantumInteger_natCast_eq_sum hu n

/-- At a unit of a commutative ring, the quantum integer at loop parameter $`q + q^{-1}`
is the sum of the corresponding integer powers of {lean}`q`. -/
theorem qInt_add_inv_eq_sum {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    qInt R (q + ↑q⁻¹) n = ∑ j ∈ Finset.range n, ↑(q ^ (2 * (j : ℤ) + 1 - n)) := by
  rw [qInt_add_inv_eq_laurentEval, laurentQuantumInteger_natCast_eq_sum, map_sum]
  simp only [laurentEval_T]

/-- *The $`q`-side characterization of the quantum integers*: at $`\delta = u + u^{-1}` for a unit
{lean}`u`, $`(u - u^{-1}) [n] = u^n - u^{-n}`. -/
theorem sub_inv_mul_qInt_add_inv {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ) :
    ((u : R) - ↑u⁻¹) * qInt R (u + ↑u⁻¹) n = (u : R) ^ n - (↑u⁻¹ : R) ^ n := by
  simpa [qInt_add_inv_eq_laurentEval] using sub_inv_mul_laurentEval_laurentQuantumInteger u n

/-- At a parameter {lean}`q` of a field with $`q - q^{-1} \ne 0`, the quantum integer at
$`\delta = q + q^{-1}` is the field quantum integer $`[n]_q = (q^n - q^{-n}) / (q - q^{-1})`. -/
theorem qInt_add_inv_eq_quantumInteger {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0)
    (n : ℕ) : qInt K (q + q⁻¹) n = quantumInteger q n := by
  have h := qInt_add_inv_eq_laurentEval (Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) n
  rw [laurentEval_laurentQuantumInteger (by simpa using hq)] at h
  simpa using h

/-- The addition formula $`[a + b]_v = v^a [b]_v + v^{-b} [a]_v`. -/
theorem laurentQuantumInteger_add (a b : ℤ) :
    laurentQuantumInteger (a + b) =
      T a * laurentQuantumInteger b + T (-b) * laurentQuantumInteger a := by
  refine eq_of_forall_laurentEval_eq fun K _ u hu => ?_
  simp only [map_add, map_mul, laurentEval_T, laurentEval_laurentQuantumInteger hu,
    Units.val_zpow_eq_zpow_val, quantumInteger_add]

/-! ### The image of $`v` in a field -/

section Parameter

variable (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The image $`v \in K` of the variable $`T` of $`\mathbb{Z}[v, v^{-1}] =` {lean}`ℤ[T;T⁻¹]` in a
{lean}`ℤ[T;T⁻¹]`-algebra field, for instance the field of fractions $`\mathbb{Q}(v)`. -/
noncomputable def laurentParameter : K := algebraMap ℤ[T;T⁻¹] K (T 1)

theorem laurentParameter_def : laurentParameter K = algebraMap ℤ[T;T⁻¹] K (T 1) := (rfl)

/-- The Laurent monomial {lean}`(T n : ℤ[T;T⁻¹])` maps to $`v^n`. -/
@[simp] theorem algebraMap_T_eq_laurentParameter_zpow (n : ℤ) :
    algebraMap ℤ[T;T⁻¹] K (T n) = laurentParameter K ^ n :=
  LaurentPolynomial.algebraMap_T_zpow n

theorem laurentParameter_ne_zero : laurentParameter K ≠ 0 :=
  ((LaurentPolynomial.isUnit_T 1).map (algebraMap ℤ[T;T⁻¹] K)).ne_zero

/-- When $`\mathbb{Z}[v, v^{-1}] \to K` is injective, $`v` is not a root of unity. -/
theorem isGenericQuantumParameter_laurentParameter [FaithfulSMul ℤ[T;T⁻¹] K] :
    IsGenericQuantumParameter (laurentParameter K) := by
  refine isGenericQuantumParameter_iff.mpr ⟨laurentParameter_ne_zero K, fun n hn h => ?_⟩
  rw [← zpow_natCast, ← algebraMap_T_eq_laurentParameter_zpow,
    ← map_one (algebraMap ℤ[T;T⁻¹] K), ← LaurentPolynomial.T_zero (R := ℤ)] at h
  exact T_sub_T_ne_zero (R := ℤ) (by omega)
    (sub_eq_zero.mpr (FaithfulSMul.algebraMap_injective _ _ h))

variable {K}

/-- The map $`\mathbb{Z}[v, v^{-1}] \to K` is evaluation at the unit
$`v = \operatorname{laurentParameter}(K)`. -/
theorem algebraMap_eq_laurentEval_laurentParameter (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K p =
      laurentEval (Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K)) p :=
  DFunLike.congr_fun (laurentEval_unique (Units.mk0 (laurentParameter K)
    (laurentParameter_ne_zero K)) (algebraMap ℤ[T;T⁻¹] K).toIntAlgHom
    (laurentParameter_def K).symm) p

/-- Every $`\mathbb{Z}[v, v^{-1}]`-subalgebra of a {lean}`K`-algebra is stable under multiplication
by $`v^n`. -/
theorem laurentParameter_zpow_smul_mem {B : Type*} [Semiring B] [Algebra K B]
    [Algebra ℤ[T;T⁻¹] B] [IsScalarTower ℤ[T;T⁻¹] K B] {S : Subalgebra ℤ[T;T⁻¹] B} (n : ℤ)
    {x : B} (hx : x ∈ S) : laurentParameter K ^ n • x ∈ S := by
  rw [← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]
  exact S.smul_mem hx _

/-- Every $`\mathbb{Z}[v, v^{-1}]`-subalgebra of a {lean}`K`-algebra is stable under multiplication
by $`(v^d)^n`. -/
theorem laurentParameter_pow_zpow_smul_mem {B : Type*} [Semiring B] [Algebra K B]
    [Algebra ℤ[T;T⁻¹] B] [IsScalarTower ℤ[T;T⁻¹] K B] {S : Subalgebra ℤ[T;T⁻¹] B} (d : ℕ)
    (n : ℤ) {x : B} (hx : x ∈ S) : (laurentParameter K ^ d) ^ n • x ∈ S := by
  rw [← zpow_natCast, ← zpow_mul]
  exact laurentParameter_zpow_smul_mem _ hx

end Parameter

end TauCeti
