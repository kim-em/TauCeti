/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Every
import TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Classical
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# Coxeter elements, characteristic polynomials, and eigenvalues of classical bases

This file transports the matrix calculations of
{module}`TauCeti.LinearAlgebra.Matrix.Cartan.Coxeter.Classical` to arbitrary Coxeter elements
$`\operatorname{wordProd}(P, b, l)` of bases of classical Cartan type ($`A_n`, $`B_n`, $`C_n`,
$`D_n`) and computes their complex eigenvalue multisets — retaining multiplicity:

```table
| type | rank condition | $`h` | exponents $`e` |
|---|---|---|---|
| $`A_n` | $`0 < n` ({name}`Matrix.charpoly`/eigenvalues all $`n`) | $`n + 1` | $`1, 2, \ldots, n` |
| $`B_n` | $`0 < n` | $`2 \cdot n` | $`1, 3, \ldots, 2n - 1` |
| $`C_n` | $`0 < n` | $`2 \cdot n` | $`1, 3, \ldots, 2n - 1` |
| $`D_n` | $`2 \le n` | $`2 \cdot (n - 1)` | $`1, 3, \ldots, 2n - 3, n - 1` |
```

Stating the eigenvalue theorems as equalities of {lean}`Multiset ℂ` rather than set membership is
essential in even type $`D_{2m}`, where the middle exponent $`n - 1 = 2m - 1` occurs twice and $`-1`
is an eigenvalue of multiplicity $`2`. The corresponding eigenvalue multisets for the exceptional
types live in {module -checked}`TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Eigen`.

## Main definitions

* {forward}`TauCeti.Coxeter.aExponents`, {forward (full := TauCeti.Coxeter.bExponents)}`bExponents`,
  {forward (full := TauCeti.Coxeter.cExponents)}`cExponents`,
  {forward (full := TauCeti.Coxeter.dExponents)}`dExponents`: the exponent lists of the four
  classical families.

## Main results

* {forward}`TauCeti.Coxeter.mem_aExponents`,
  {forward (full := TauCeti.Coxeter.mem_bExponents)}`mem_bExponents`,
  {forward (full := TauCeti.Coxeter.mem_cExponents)}`mem_cExponents`,
  {forward (full := TauCeti.Coxeter.mem_dExponents)}`mem_dExponents`: {attr}`@[simp]` membership
  characterizations of the classical exponent lists across all ranks.
* {forward}`TauCeti.Coxeter.orderOf_wordProd_of_hasCartanType_A`,
  {forward}`TauCeti.Coxeter.orderOf_wordProd_of_hasCartanType_B`,
  {forward}`TauCeti.Coxeter.orderOf_wordProd_of_hasCartanType_C`
  and {forward}`TauCeti.Coxeter.orderOf_wordProd_of_hasCartanType_D`, and
  {forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_A_of_actsBy`,
  {forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_B_of_actsBy`,
  {forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_C_of_actsBy`
  and {forward}`TauCeti.Coxeter.charpoly_of_hasCartanType_D_of_actsBy`: order and
  characteristic polynomial of every Coxeter element of a classical base.
* {forward}`TauCeti.Coxeter.roots_charpoly_of_hasCartanType_A_of_actsBy`,
  {forward}`TauCeti.Coxeter.roots_charpoly_of_hasCartanType_B_of_actsBy`,
  {forward}`TauCeti.Coxeter.roots_charpoly_of_hasCartanType_C_of_actsBy`
  and {forward}`TauCeti.Coxeter.roots_charpoly_of_hasCartanType_D_of_actsBy`
  together with the weight-space versions for
  {name (scope := "Mathlib.LinearAlgebra.RootSystem.WeylGroup")}`RootPairing.weylGroupRootRep` of
  $`P`: complex eigenvalue multisets $`\exp(2\pi i e / h)` with multiplicity.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. V, §6, and Plates I--IX.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, Cambridge University Press (1990),
  §§ 3.16–3.20.
-/

public section

open Matrix Polynomial RootPairing TauCeti

namespace TauCeti.Coxeter

/-! ### Exponent lists of the classical families -/

/-- The exponents $`1, 2, \ldots, n` of type $`A_n`. -/
def aExponents (n : ℕ) : List ℕ := (List.range n).map (· + 1)

/-- {lean}`aExponents n` unfolds to {lean}`(List.range n).map (· + 1)`. -/
theorem aExponents_def (n : ℕ) : aExponents n = (List.range n).map (· + 1) := (rfl)

/-- The exponents $`1, 3, \ldots, 2n - 1` of type $`B_n`. -/
def bExponents (n : ℕ) : List ℕ := (List.range n).map fun k => 2 * k + 1

/-- {lean}`bExponents n` unfolds to {lean}`(List.range n).map fun k => 2 * k + 1`. -/
theorem bExponents_def (n : ℕ) : bExponents n = (List.range n).map fun k => 2 * k + 1 := (rfl)

/-- The exponents $`1, 3, \ldots, 2n - 1` of type $`C_n`. -/
def cExponents (n : ℕ) : List ℕ := bExponents n

/-- {lean}`cExponents n` unfolds to {lean}`bExponents n`. -/
theorem cExponents_def (n : ℕ) : cExponents n = bExponents n := (rfl)

/-- The exponents $`1, 3, \ldots, 2n - 3, n - 1` of type $`D_n` (empty for $`n = 0`). -/
def dExponents (n : ℕ) : List ℕ :=
  if n = 0 then [] else (List.range (n - 1)).map (fun k => 2 * k + 1) ++ [n - 1]

/-- {lean}`dExponents n` unfolds to its list definition. -/
theorem dExponents_def (n : ℕ) :
    dExponents n =
      if n = 0 then [] else (List.range (n - 1)).map (fun k => 2 * k + 1) ++ [n - 1] := (rfl)

/-- Type $`A_0` has no exponents. -/
@[simp] theorem aExponents_zero : aExponents 0 = [] := (rfl)

/-- Type $`B_0` has no exponents. -/
@[simp] theorem bExponents_zero : bExponents 0 = [] := (rfl)

/-- Type $`C_0` has no exponents. -/
@[simp] theorem cExponents_zero : cExponents 0 = [] := (rfl)

/-- Type $`D_0` has no exponents. -/
@[simp] theorem dExponents_zero : dExponents 0 = [] := (rfl)

/-- For positive rank $`m + 1`, {lean}`dExponents (m + 1)` consists of {lean}`bExponents m` followed
by {lean}`m`. -/
theorem dExponents_succ (m : ℕ) : dExponents (m + 1) = bExponents m ++ [m] := by
  simp [dExponents, bExponents]

/-- Type $`A_n` has {lean}`n` exponents. -/
@[simp] theorem length_aExponents (n : ℕ) : (aExponents n).length = n := by simp [aExponents]

/-- Type $`B_n` has {lean}`n` exponents. -/
@[simp] theorem length_bExponents (n : ℕ) : (bExponents n).length = n := by simp [bExponents]

/-- Type $`C_n` has {lean}`n` exponents. -/
@[simp] theorem length_cExponents (n : ℕ) : (cExponents n).length = n := by simp [cExponents]

/-- Type $`D_n` has {lean}`n` exponents (counted with multiplicity). -/
@[simp] theorem length_dExponents (n : ℕ) : (dExponents n).length = n := by
  rcases n with _ | m <;> simp [dExponents]

/-- A natural number belongs to {lean}`aExponents n` if and only if $`1 \le e` and $`e \le n`. -/
@[simp]
theorem mem_aExponents {e n : ℕ} : e ∈ aExponents n ↔ 1 ≤ e ∧ e ≤ n := by
  simp only [aExponents, List.mem_map, List.mem_range]
  exact ⟨fun ⟨k, _, hke⟩ => by omega, fun ⟨_, _⟩ => ⟨e - 1, by omega, by omega⟩⟩

/-- A natural number belongs to {lean}`bExponents n` if and only if it is odd and strictly less than
$`2 \cdot n`. -/
@[simp]
theorem mem_bExponents {e n : ℕ} : e ∈ bExponents n ↔ Odd e ∧ e < 2 * n := by
  simp only [bExponents, List.mem_map, List.mem_range]
  refine ⟨fun ⟨k, _, hke⟩ => ⟨⟨k, hke.symm⟩, by omega⟩, ?_⟩
  rintro ⟨⟨k, rfl⟩, hlt⟩
  exact ⟨k, by omega, rfl⟩

/-- A natural number belongs to {lean}`cExponents n` if and only if it is odd and strictly less than
$`2 \cdot n`. -/
@[simp]
theorem mem_cExponents {e n : ℕ} : e ∈ cExponents n ↔ Odd e ∧ e < 2 * n := by
  rw [cExponents, mem_bExponents]

/-- A natural number belongs to {lean}`dExponents n` if and only if it is an odd number strictly
less than $`2 \cdot (n - 1)` or $`n \ne 0` and $`e = n - 1`. -/
@[simp]
theorem mem_dExponents {e n : ℕ} :
    e ∈ dExponents n ↔ (Odd e ∧ e < 2 * (n - 1)) ∨ (n ≠ 0 ∧ e = n - 1) := by
  rcases n with _ | m
  · simp [dExponents]
  · simp [dExponents_succ, mem_bExponents]

/-! ### Orders and characteristic polynomials of classical Coxeter elements -/

section ClassicalOrdersAndCharpoly

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [IsDomain R] [CharZero R]
  {b : P.Base} {l : List b.support}

/-- *Every Coxeter element of a base of type $`A_n` ($`0 < n`) has order $`n + 1`.* -/
theorem orderOf_wordProd_of_hasCartanType_A [Finite ι] {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.A n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = n + 1 := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_A]
  exact (congrArg orderOf (coxA_def n).symm).trans (orderOf_coxA hn)

/-- *Every Coxeter element of a base of type $`B_n` ($`0 < n`) has order $`2 \cdot n`.* -/
theorem orderOf_wordProd_of_hasCartanType_B [Finite ι] {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.B n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = 2 * n := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_B]
  exact (congrArg orderOf (coxB_def n).symm).trans (orderOf_coxB hn)

/-- *Every Coxeter element of a base of type $`C_n` ($`0 < n`) has order $`2 \cdot n`.* -/
theorem orderOf_wordProd_of_hasCartanType_C [Finite ι] {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.C n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = 2 * n := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_C]
  exact (congrArg orderOf (coxC_def n).symm).trans (orderOf_coxC hn)

/-- *Every Coxeter element of a base of type $`D_n` ($`2 \le n`) has order $`2 \cdot (n - 1)`.* -/
theorem orderOf_wordProd_of_hasCartanType_D [Finite ι] {n : ℕ} (hn : 2 ≤ n)
    (h : HasCartanType P b (.D n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = 2 * (n - 1) := by
  rw [orderOf_wordProd_of_hasCartanType h hnd hall, DynkinType.cartanMatrix_D]
  exact (congrArg orderOf (coxD_def n).symm).trans (orderOf_coxD hn)

/-- *Every Coxeter element of a base of type $`A_n`* has characteristic polynomial
{lean}`(∑ k ∈ Finset.range (n + 1), X ^ k : Polynomial ℤ)` on the simple roots. -/
theorem charpoly_of_hasCartanType_A_of_actsBy [DecidableEq ι] {n : ℕ}
    (h : HasCartanType P b (.A n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = ∑ k ∈ Finset.range (n + 1), X ^ k := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_A]
  exact (congrArg Matrix.charpoly (coxA_def n).symm).trans (charpoly_coxA n)

/-- *Every Coxeter element of a base of type $`B_n` ($`0 < n`)* has characteristic polynomial
$`X^n + 1` on the simple roots. -/
theorem charpoly_of_hasCartanType_B_of_actsBy [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.B n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = X ^ n + 1 := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_B]
  exact (congrArg Matrix.charpoly (coxB_def n).symm).trans (charpoly_coxB hn)

/-- *Every Coxeter element of a base of type $`C_n` ($`0 < n`)* has characteristic polynomial
$`X^n + 1` on the simple roots. -/
theorem charpoly_of_hasCartanType_C_of_actsBy [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.C n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = X ^ n + 1 := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_C]
  exact (congrArg Matrix.charpoly (coxC_def n).symm).trans (charpoly_coxC hn)

/-- *Every Coxeter element of a base of type $`D_n` ($`2 \le n`)* has characteristic polynomial
$`(X^{n - 1} + 1) \cdot (X + 1)` on the simple roots. -/
theorem charpoly_of_hasCartanType_D_of_actsBy [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (h : HasCartanType P b (.D n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    W.charpoly = (X ^ (n - 1) + 1) * (X + 1) := by
  rw [charpoly_of_hasCartanType_of_actsBy h hnd hall hW, DynkinType.cartanMatrix_D]
  exact (congrArg Matrix.charpoly (coxD_def n).symm).trans (charpoly_coxD hn)

end ClassicalOrdersAndCharpoly

/-! ### Complex eigenvalue multisets on simple roots and on the weight space -/

section EigenvalueMultisets

variable {ι R M N : Type*} [DecidableEq ι] [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [IsDomain R]
  [CharZero R] {b : P.Base} {l : List b.support}

/-- *Complex eigenvalue multiset of a Coxeter element of type $`A_n` on the simple roots*:
$`\exp(2\pi i e / (n + 1))` for $`e \in \operatorname{aExponents}(n) = [1, 2, \ldots, n]`. -/
theorem roots_charpoly_of_hasCartanType_A_of_actsBy {n : ℕ} (h : HasCartanType P b (.A n))
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (aExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (n + 1 : ℂ)))) := by
  have hmap :
      (W.map (Int.castRingHom ℂ)).charpoly = ∑ k ∈ Finset.range (n + 1), (X : ℂ[X]) ^ k := by
    rw [Matrix.charpoly_map, charpoly_of_hasCartanType_A_of_actsBy h hnd hall hW,
      Polynomial.map_sum]; simp
  rw [hmap, roots_sum_range_X_pow (Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n))]
  simp [aExponents, List.map_map, Function.comp_def, exp_two_pi_I_div_pow]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`B_n` ($`0 < n`) on the simple
roots*: $`\exp(2\pi i e / (2n))` for $`e \in \operatorname{bExponents}(n) = [1, 3, \ldots, 2n - 1]`.
-/
theorem roots_charpoly_of_hasCartanType_B_of_actsBy {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.B n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (bExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (2 * n : ℂ)))) := by
  have hmap : (W.map (Int.castRingHom ℂ)).charpoly = (X : ℂ[X]) ^ n + 1 := by
    rw [Matrix.charpoly_map, charpoly_of_hasCartanType_B_of_actsBy hn h hnd hall hW]; simp
  rw [hmap, roots_X_pow_add_one (Complex.isPrimitiveRoot_exp (2 * n) (by omega))]
  simp [bExponents, List.map_map, Function.comp_def, exp_two_pi_I_div_pow]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`C_n` ($`0 < n`) on the simple
roots*: $`\exp(2\pi i e / (2n))` for $`e \in \operatorname{cExponents}(n) = [1, 3, \ldots, 2n - 1]`.
-/
theorem roots_charpoly_of_hasCartanType_C_of_actsBy {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.C n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (cExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (2 * n : ℂ)))) := by
  have hmap : (W.map (Int.castRingHom ℂ)).charpoly = (X : ℂ[X]) ^ n + 1 := by
    rw [Matrix.charpoly_map, charpoly_of_hasCartanType_C_of_actsBy hn h hnd hall hW]; simp
  rw [hmap, roots_X_pow_add_one (Complex.isPrimitiveRoot_exp (2 * n) (by omega))]
  simp [cExponents, bExponents, List.map_map, Function.comp_def, exp_two_pi_I_div_pow]

/-- *Complex eigenvalue multiset of a Coxeter element of type $`D_n` ($`2 \le n`) on the simple
roots*: $`\exp(2\pi i e / (2(n - 1)))` for
$`e \in \operatorname{dExponents}(n) = [1, 3, \ldots, 2n - 3, n - 1]`, retaining the double
eigenvalue $`-1` when {lean}`n` is even. -/
theorem roots_charpoly_of_hasCartanType_D_of_actsBy {n : ℕ} (hn : 2 ≤ n)
    (h : HasCartanType P b (.D n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l)
    {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (dExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (2 * (n - 1 : ℂ))))) := by
  have hn0 : n ≠ 0 := by omega
  have hmap : (W.map (Int.castRingHom ℂ)).charpoly = ((X : ℂ[X]) ^ (n - 1) + 1) * (X + 1) := by
    rw [Matrix.charpoly_map, charpoly_of_hasCartanType_D_of_actsBy hn h hnd hall hW]; simp
  rw [hmap, roots_X_pow_add_one_mul_X_add_one hn
    (Complex.isPrimitiveRoot_exp (2 * (n - 1)) (by omega))]
  simp [dExponents, hn0, List.map_map, Function.comp_def, exp_two_pi_I_div_pow,
    Nat.cast_sub (by omega : 1 ≤ n)]

end EigenvalueMultisets

section WeightSpaceEigenvalues

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} [P.IsRootSystem] [P.IsCrystallographic] [Module.Finite ℂ M]
  {b : P.Base} {l : List b.support}

/-- *Weight-space eigenvalue multiset of a Coxeter element of type $`A_n`
({lean}`P.weylGroupRootRep`).* -/
theorem roots_charpoly_weylGroupRootRep_wordProd_of_hasCartanType_A {n : ℕ}
    (h : HasCartanType P b (.A n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    (P.weylGroupRootRep (wordProd P b l)).charpoly.roots =
      Multiset.ofList (aExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (n + 1 : ℂ)))) := by
  classical
  rw [(b.actsBy_wordProd l).charpoly_weylGroupRootRep, ← Matrix.charpoly_map]
  exact roots_charpoly_of_hasCartanType_A_of_actsBy h hnd hall (b.actsBy_wordProd l)

/-- *Weight-space eigenvalue multiset of a Coxeter element of type $`B_n` ($`0 < n`).* -/
theorem roots_charpoly_weylGroupRootRep_wordProd_of_hasCartanType_B {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.B n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    (P.weylGroupRootRep (wordProd P b l)).charpoly.roots =
      Multiset.ofList (bExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (2 * n : ℂ)))) := by
  classical
  rw [(b.actsBy_wordProd l).charpoly_weylGroupRootRep, ← Matrix.charpoly_map]
  exact roots_charpoly_of_hasCartanType_B_of_actsBy hn h hnd hall (b.actsBy_wordProd l)

/-- *Weight-space eigenvalue multiset of a Coxeter element of type $`C_n` ($`0 < n`).* -/
theorem roots_charpoly_weylGroupRootRep_wordProd_of_hasCartanType_C {n : ℕ} (hn : 0 < n)
    (h : HasCartanType P b (.C n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    (P.weylGroupRootRep (wordProd P b l)).charpoly.roots =
      Multiset.ofList (cExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (2 * n : ℂ)))) := by
  classical
  rw [(b.actsBy_wordProd l).charpoly_weylGroupRootRep, ← Matrix.charpoly_map]
  exact roots_charpoly_of_hasCartanType_C_of_actsBy hn h hnd hall (b.actsBy_wordProd l)

/-- *Weight-space eigenvalue multiset of a Coxeter element of type $`D_n` ($`2 \le n`), including
reducible $`D_2 = A_1 \times A_1`.* -/
theorem roots_charpoly_weylGroupRootRep_wordProd_of_hasCartanType_D {n : ℕ} (hn : 2 ≤ n)
    (h : HasCartanType P b (.D n)) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    (P.weylGroupRootRep (wordProd P b l)).charpoly.roots =
      Multiset.ofList (dExponents n |>.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * (e / (2 * (n - 1 : ℂ))))) := by
  classical
  rw [(b.actsBy_wordProd l).charpoly_weylGroupRootRep, ← Matrix.charpoly_map]
  exact roots_charpoly_of_hasCartanType_D_of_actsBy hn h hnd hall (b.actsBy_wordProd l)

end WeightSpaceEigenvalues

end TauCeti.Coxeter

end
