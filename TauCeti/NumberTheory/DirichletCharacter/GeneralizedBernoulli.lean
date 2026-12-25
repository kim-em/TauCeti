/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.Data.ZMod.FinEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Generalized Bernoulli numbers

This file defines the generalized Bernoulli numbers attached to a Dirichlet character. For a
character $`\chi` modulo $`N`, the definition is

$`B_{n,\chi} = N^{n-1} \sum_{a \in \operatorname{ZMod}(N)} \chi(a) B_n(\tilde{a} / N)`,

where $`B_n(X)` is the $`n`-th Bernoulli polynomial and {forward_lean}`ã` is the representative of
$`a` in $`\{1, \ldots, N\}` (so the zero residue is represented by $`N`). The power of $`N` is taken
in $`\mathbb{Q}` before mapping to the coefficient ring. In particular, the definition has the
intended factor $`N^{-1}` also when $`n = 0`.

The first two degrees are reduced to ordinary character sums. These forms supply the constant
terms used in Eisenstein series with character.

The scalar $`-B_k,\chi / k` is the algebraic Dirichlet value
{forward}`DirichletCharacter.algebraicDirichletValue`. For complex values and $`k \ge 1` it is the
L-value $`L(\chi, 1 - k)`, as proved in
{module -checked}`TauCeti.NumberTheory.DirichletCharacter.LFunction.NonpositiveIntegers`. It is
defined here, without any analysis, so that complex and $`p`-adic L-values can be compared through
it.

## Main definitions

* {forward}`DirichletCharacter.generalizedBernoulli` is the generalized Bernoulli number
  $`B_n,\chi`.
* {forward_lean}`DirichletCharacter.algebraicDirichletValue χ k` is the scalar $`-B_k,\chi / k`.

## Main results

* {forward}`DirichletCharacter.generalizedBernoulli_def` is the defining finite-sum formula, which
  the unexposed definition body does not otherwise make available to downstream files.
* {forward}`DirichletCharacter.map_generalizedBernoulli` shows compatibility with extension of
  scalars.
* {forward}`DirichletCharacter.generalizedBernoulli_modOne` recovers the positive-first-convention
  Bernoulli numbers at modulus one.
* {forward}`DirichletCharacter.generalizedBernoulli_zero` and
  {forward}`DirichletCharacter.generalizedBernoulli_one` reduce the first two degrees to character
  sums.
* {forward}`DirichletCharacter.generalizedBernoulli_zero_of_ne_one` gives $`B_0,\chi = 0` for a
  nontrivial character, while {forward}`DirichletCharacter.generalizedBernoulli_zero_one` evaluates
  the trivial one.
* {forward}`DirichletCharacter.generalizedBernoulli_one_kroneckerChar_neg_three` evaluates
  $`B_1,\chi_{-3}` as the image of $`-1 / 3` in any rational coefficient algebra.
* {forward}`DirichletCharacter.generalizedBernoulli_one_of_ne_one` and
  {forward}`DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one` give the two useful
  forms of $`B_1,\chi` for a nontrivial character, and
  {forward}`DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_dvd` computes it from the
  representatives modulo any multiple of the modulus.
* {forward}`DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval` recomputes
  $`B_k,\chi` for $`k \ge 2` from the representatives in $`\{0, \ldots, N - 1\}`, since
  $`B_k(0) = B_k(1)`.
* {forward}`DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg` gives
  $`B_k,\chi = 0` when the parities of $`\chi` and $`k` differ, except for $`k = 1` at modulus one.
* {forward}`DirichletCharacter.map_algebraicDirichletValue`,
  {forward}`DirichletCharacter.algebraicDirichletValue_modOne` and
  {forward}`DirichletCharacter.algebraicDirichletValue_eq_zero_of_apply_neg_one_eq_neg` give
  naturality under $`\mathbb{Q}`-algebra maps, the modulus-one value and parity vanishing for
  $`-B_k,\chi / k`.

## References

* L. C. Washington, _Introduction to Cyclotomic Fields_, equation (4.1).

## Provenance

The definition and the degree-zero and degree-one calculations are adapted from the AINTLIB
FltRegularBernoulli project (Chris Birkbeck, [github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0),
commit [112d12d95e9c19f0d477b7a687bd49563ab8d07d][AINTLIB-112d12d], file
[projects/FltRegularBernoulli/BernoulliRegular/BernoulliGeneralized.lean][BernoulliGeneralized],
declarations BernoulliGen, the source's degree-zero vanishing lemma for nontrivial characters, the
source's degree-one formula for nontrivial characters, and the source's degree-one formula with the
denominator cleared. This version uses an integer power in $`\mathbb{Q}`, so the defining formula
remains literal in degree zero, and adds scalar compatibility and the modulus-one calculation.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-112d12d]: https://github.com/CBirkbeck/AINTLIB/tree/112d12d95e9c19f0d477b7a687bd49563ab8d07d
[BernoulliGeneralized]: https://github.com/CBirkbeck/AINTLIB/blob/112d12d95e9c19f0d477b7a687bd49563ab8d07d/projects/FltRegularBernoulli/BernoulliRegular/BernoulliGeneralized.lean
-/

public section

noncomputable section

open Polynomial

namespace DirichletCharacter

variable {N : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generalized Bernoulli number $`B_n,\chi` attached to a Dirichlet character {lean}`χ` modulo
{lean}`N`:

$`B_{n,\chi} = N^{n-1} \sum_{a \in \operatorname{ZMod}(N)} \chi(a) B_n(\tilde{a} / N)`, where
{forward_lean}`ã` is the representative of $`a` in $`\{1, \ldots, N\}`.

The scalar $`N^{n-1}` is formed in $`\mathbb{Q}`; this avoids imposing a field structure on the
coefficient ring while retaining the inverse factor in degree zero. -/
def generalizedBernoulli [NeZero N] (χ : DirichletCharacter R N) (n : ℕ) : R :=
  algebraMap ℚ R ((N : ℚ) ^ ((n : ℤ) - 1)) *
    ∑ a : ZMod N, χ a *
      algebraMap ℚ R
        ((Polynomial.bernoulli n).eval (((if a = 0 then N else a.val : ℕ) : ℚ) / N))

/-- The defining finite-sum formula for $`B_n,\chi`.

The body of {name}`DirichletCharacter.generalizedBernoulli` is not exposed, so this is the public
characterization of generalized Bernoulli numbers in arbitrary degree. -/
theorem generalizedBernoulli_def [NeZero N] (χ : DirichletCharacter R N) (n : ℕ) :
    χ.generalizedBernoulli n =
      algebraMap ℚ R ((N : ℚ) ^ ((n : ℤ) - 1)) *
        ∑ a : ZMod N, χ a *
          algebraMap ℚ R
            ((Polynomial.bernoulli n).eval (((if a = 0 then N else a.val : ℕ) : ℚ) / N)) := by
  rw [generalizedBernoulli]

/-- Generalized Bernoulli numbers commute with extension of the coefficient ring. -/
@[simp]
theorem map_generalizedBernoulli [NeZero N] {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R N) (f : R →ₐ[ℚ] S) (n : ℕ) :
    f (χ.generalizedBernoulli n) =
      generalizedBernoulli (χ.ringHomComp (f : R →+* S) : DirichletCharacter S N) n := by
  simp only [generalizedBernoulli, map_mul, AlgHom.commutes, map_sum, MulChar.ringHomComp_apply,
    RingHom.coe_coe]

/-- At modulus one, generalized Bernoulli numbers are the images of the positive-first-convention
Bernoulli numbers. Thus degree one is $`1 / 2`; in every other degree this agrees with Mathlib's
{name (full := Polynomial.bernoulli)}`bernoulli`. -/
@[simp]
theorem generalizedBernoulli_modOne (χ : DirichletCharacter R 1) (n : ℕ) :
    χ.generalizedBernoulli n = algebraMap ℚ R (_root_.bernoulli' n) := by
  rw [χ.level_one, generalizedBernoulli_def, Fintype.sum_subsingleton _ 1, map_one, one_mul]
  simp [Subsingleton.elim (1 : ZMod 1) 0, Polynomial.bernoulli_eval_one]

/-- The zeroth generalized Bernoulli number is $`N^{-1}` times the sum of the character values. -/
theorem generalizedBernoulli_zero [NeZero N] (χ : DirichletCharacter R N) :
    χ.generalizedBernoulli 0 =
      algebraMap ℚ R (N : ℚ)⁻¹ * ∑ a : ZMod N, χ a := by
  simp [generalizedBernoulli_def]

/-- The zeroth generalized Bernoulli number of a nontrivial character is zero. -/
@[simp]
theorem generalizedBernoulli_zero_of_ne_one [IsDomain R] [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ ≠ 1) : χ.generalizedBernoulli 0 = 0 := by
  rw [generalizedBernoulli_zero, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero]

/-- The zeroth generalized Bernoulli number of the trivial character is $`N^{-1}` times the number
of units modulo {lean}`N`. -/
@[simp]
theorem generalizedBernoulli_zero_one [NeZero N] :
    (1 : DirichletCharacter R N).generalizedBernoulli 0 =
      algebraMap ℚ R (N : ℚ)⁻¹ * (Nat.totient N : R) := by
  rw [generalizedBernoulli_zero, MulChar.sum_one_eq_card_units,
    ZMod.card_units_eq_totient]

/-- The first generalized Bernoulli number is a difference of two character sums, obtained from
$`B_1(X) = X - 1 / 2`. -/
theorem generalizedBernoulli_one [NeZero N] (χ : DirichletCharacter R N) :
    χ.generalizedBernoulli 1 =
      (∑ a : ZMod N, χ a *
        algebraMap ℚ R (((if a = 0 then N else a.val : ℕ) : ℚ) / N)) -
        algebraMap ℚ R (2⁻¹ : ℚ) * ∑ a : ZMod N, χ a := by
  simp only [generalizedBernoulli_def, Nat.cast_one, sub_self, zpow_zero, map_one, one_mul,
    Polynomial.bernoulli_one, eval_sub, eval_X, eval_C, map_sub, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_mul, mul_comm (algebraMap ℚ R 2⁻¹)]

section KroneckerNegThree

local instance : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩

/-- The first generalized Bernoulli number for the quadratic character $`(-3 / \cdot)` is the
image of $`-1 / 3` in the coefficient ring. -/
@[simp]
theorem generalizedBernoulli_one_kroneckerChar_neg_three :
    (TauCeti.kroneckerChar R (-3) (by decide) (by decide)).generalizedBernoulli 1 =
      algebraMap ℚ R (-1 / 3) := by
  have hU : (Finset.univ : Finset (ZMod (-3 : ℤ).natAbs)) = {0, 1, 2} := by decide
  rw [generalizedBernoulli_one, hU]
  have h1 : (1 : ZMod (-3 : ℤ).natAbs) ≠ 2 := by decide
  have h01 : (0 : ZMod (-3 : ℤ).natAbs) ≠ 1 := by decide
  have h02 : (0 : ZMod (-3 : ℤ).natAbs) ≠ 2 := by decide
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    h1, h01, h02, or_self, not_false_eq_true]
  have hv1 : (1 : ZMod (-3 : ℤ).natAbs).val = 1 := by decide
  have hv2 : (2 : ZMod (-3 : ℤ).natAbs).val = 2 := by decide
  have h8 : ZMod.χ₈ (-3 : ZMod 8) = -1 := by decide
  norm_num [TauCeti.kroneckerChar_apply, h01.symm, h02.symm, hv1, hv2,
    TauCeti.kroneckerSym_two_right, h8]
  rw [← sub_eq_add_neg, ← map_sub]
  norm_num

end KroneckerNegThree

/-- For a nontrivial character, $`B_1,\chi` is the character-weighted sum of the rational residues
$`a / N`; the constant term of the first Bernoulli polynomial cancels. -/
theorem generalizedBernoulli_one_of_ne_one [IsDomain R] [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ ≠ 1) :
    χ.generalizedBernoulli 1 =
      ∑ a : ZMod N, χ a * algebraMap ℚ R ((a.val : ℚ) / N) := by
  have hN : N ≠ 1 := fun hN ↦ hχ (χ.level_one' hN)
  rw [generalizedBernoulli_one, MulChar.sum_eq_zero_of_ne_one hχ, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a = 0
  · simp [ha, χ.map_zero' hN]
  · simp [ha]

/-- Clearing the denominator in the degree-one formula gives
$`N B_{1,\chi} = \sum_a \chi(a) a`. -/
theorem natCast_mul_generalizedBernoulli_one_of_ne_one [IsDomain R] [NeZero N]
    {χ : DirichletCharacter R N} (hχ : χ ≠ 1) :
    (N : R) * χ.generalizedBernoulli 1 = ∑ a : ZMod N, χ a * (a.val : R) := by
  rw [generalizedBernoulli_one_of_ne_one hχ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← map_natCast (algebraMap ℚ R) N, mul_left_comm, ← map_mul,
    mul_div_cancel₀ _ (NeZero.ne _), map_natCast]

/-- *$`B_1,\chi` from the representatives modulo a multiple of the modulus.* For a nontrivial
character $`\chi \ne 1` modulo $`N \mid M`, the sum of $`\chi(a \bmod N)\, a` over the
representatives $`0 \le a < M` is $`M B_1,\chi`: each block of {lean}`N` consecutive representatives
contributes $`N B_1,\chi`, since the shift by a multiple of {lean}`N` contributes
$`\sum_a \chi(a) = 0`, which uses $`\chi \ne 1`. At $`M = N` this is
{name}`natCast_mul_generalizedBernoulli_one_of_ne_one`. -/
theorem natCast_mul_generalizedBernoulli_one_of_dvd [IsDomain R] [NeZero N] {M : ℕ} [NeZero M]
    (hNM : N ∣ M) {χ : DirichletCharacter R N} (hχ : χ ≠ 1) :
    (M : R) * χ.generalizedBernoulli 1 = ∑ a : ZMod M, χ (a.val : ZMod N) * (a.val : R) := by
  have hB : (N : R) * χ.generalizedBernoulli 1 = ∑ i ∈ Finset.range N, χ i * (i : R) := by
    rw [natCast_mul_generalizedBernoulli_one_of_ne_one hχ,
      ← ZMod.sum_val_eq_sum_range (fun i ↦ χ i * (i : R))]
    simp
  have hsum : ∑ i ∈ Finset.range N, χ i = 0 := by
    rw [← ZMod.sum_val_eq_sum_range (fun i ↦ χ i)]
    simpa using MulChar.sum_eq_zero_of_ne_one hχ
  rw [ZMod.sum_val_eq_sum_range (fun i ↦ χ i * (i : R))]
  obtain ⟨L, rfl⟩ := hNM
  have key (k : ℕ) : ∑ i ∈ Finset.range (N * k), χ i * (i : R) =
      (N * k : ℕ) * χ.generalizedBernoulli 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, mul_add,
        Finset.sum_add_distrib, ← hB]
      rw [← Finset.sum_mul, hsum]
      ring
  exact (key L).symm

/-- The generalized Bernoulli number $`B_k,\chi` vanishes when {lean}`χ (-1) = -(-1) ^ k`, unless
$`k = 1` and $`N = 1`. That exception is genuine: by {name}`generalizedBernoulli_modOne`,
$`B_1,\chi = 1 / 2` for the character modulo one. -/
@[simp]
theorem generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg [NeZero N]
    {χ : DirichletCharacter R N} {k : ℕ} (hk : k ≠ 1 ∨ N ≠ 1) (hχ : χ (-1) = -(-1) ^ k) :
    χ.generalizedBernoulli k = 0 := by
  have hN : (N : ℚ) ≠ 0 := NeZero.ne _
  -- `β a` is the Bernoulli factor `Bₖ(ã / N)` of the residue `a`
  set β : ZMod N → ℚ := fun a ↦
    (Polynomial.bernoulli k).eval (((if a = 0 then N else a.val : ℕ) : ℚ) / N) with hβ
  -- Reflection `a ↦ -a` multiplies `β a` by `(-1) ^ k`: for `a ≠ 0` by
  -- `Bₖ(1 - x) = (-1) ^ k * Bₖ(x)`, and at `a = 0` because `Bₖ(0) = Bₖ(1)` when `k ≠ 1`.
  have hβneg (a : ZMod N) (ha : a ≠ 0 ∨ k ≠ 1) : β (-a) = (-1) ^ k * β a := by
    rcases eq_or_ne a 0 with rfl | ha'
    · simp only [hβ, neg_zero, ↓reduceIte]
      rw [div_self hN, ← bernoulli_eval_one_sub, sub_self, bernoulli_eval_zero,
        bernoulli_eval_one, bernoulli_eq_bernoulli'_of_ne_one (ha.resolve_left (by simp))]
    · have : NeZero a := ⟨ha'⟩
      simp only [hβ, neg_eq_zero, ha', ↓reduceIte]
      rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub a.val_le, sub_div, div_self hN,
        bernoulli_eval_one_sub]
  -- Hence each summand `χ a * β a` is odd in `a`, since `χ (-1) * (-1) ^ k = -1`. In the
  -- remaining case `a = 0`, `k = 1`, the summand vanishes because `N ≠ 1` gives `χ 0 = 0`.
  have hodd : Function.Odd fun a ↦ χ a * algebraMap ℚ R (β a) := by
    intro a
    by_cases ha : a ≠ 0 ∨ k ≠ 1
    · dsimp only
      rw [hβneg a ha, neg_eq_neg_one_mul a, map_mul, hχ]
      rcases neg_one_pow_eq_or R k with h | h <;> simp [h]
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ k = 1 := by tauto
      simp [χ.map_zero' (hk.resolve_left (by simp))]
  -- `R` is a `ℚ`-module, so the sum of the odd function vanishes
  have : HasUniqueDiv R := .of_module_rat R
  rw [generalizedBernoulli_def]
  exact mul_eq_zero_of_right _ hodd.sum_eq_zero

/-- For $`k \ge 2`, $`B_{k,\chi}` equals $`N^{k-1} \sum_a \chi(a) B_k(\operatorname{val}(a) / N)`,
computed with representatives in $`\{0, \ldots, N-1\}`. This is allowed because $`B_k(0) = B_k(1)`.
-/
theorem generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval [NeZero N]
    (χ : DirichletCharacter R N) {k : ℕ} (hk : 2 ≤ k) :
    χ.generalizedBernoulli k =
      (N : R) ^ (k - 1) *
        ∑ a : ZMod N, χ a * algebraMap ℚ R ((Polynomial.bernoulli k).eval ((a.val : ℚ) / N)) := by
  classical
  rw [generalizedBernoulli_def]
  have hexp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast, map_pow, map_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  by_cases ha : a = 0
  · subst a
    simp only [ite_true, div_self (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℚ) ≠ 0),
      ZMod.val_zero, Nat.cast_zero, zero_div]
    have h1 := Polynomial.bernoulli_eval_one_add k 0
    rw [add_zero, zero_pow (by omega : k - 1 ≠ 0), mul_zero, add_zero] at h1
    simp [h1]
  · simp [ha]

section AlgebraicDirichletValue

variable [NeZero N]

/-- The *algebraic Dirichlet value* $`-B_k,\chi / k` of a character {lean}`χ` with values in a
$`\mathbb{Q}`-algebra. For $`k \ge 1` and complex values it is $`L(\chi, 1 - k)`
({name (scope := "TauCeti.NumberTheory.DirichletCharacter.LFunction.NonpositiveIntegers")}`DirichletCharacter.LFunction_one_sub_natCast`
in {module -checked}`TauCeti.NumberTheory.DirichletCharacter.LFunction.NonpositiveIntegers`). At
$`k = 0` it is $`0`.
-/
def algebraicDirichletValue (χ : DirichletCharacter R N) (k : ℕ) : R :=
  -((k : ℚ)⁻¹ • χ.generalizedBernoulli k)

/-- The defining formula of {name}`DirichletCharacter.algebraicDirichletValue`. -/
theorem algebraicDirichletValue_def (χ : DirichletCharacter R N) (k : ℕ) :
    χ.algebraicDirichletValue k = -((k : ℚ)⁻¹ • χ.generalizedBernoulli k) := by
  rw [algebraicDirichletValue]

/-- The algebraic Dirichlet value vanishes in degree zero. -/
@[simp]
theorem algebraicDirichletValue_zero (χ : DirichletCharacter R N) :
    χ.algebraicDirichletValue 0 = 0 := by
  simp [algebraicDirichletValue_def]

/-- Over a field, the algebraic Dirichlet value is $`-B_k,\chi / k`. -/
theorem algebraicDirichletValue_eq_neg_div {F : Type*} [Field F] [Algebra ℚ F]
    (χ : DirichletCharacter F N) (k : ℕ) :
    χ.algebraicDirichletValue k = -χ.generalizedBernoulli k / k := by
  rw [algebraicDirichletValue_def, Algebra.smul_def, map_inv₀, map_natCast, neg_div,
    div_eq_inv_mul]

/-- Algebraic Dirichlet values commute with every $`\mathbb{Q}`-algebra map of the coefficients. -/
@[simp]
theorem map_algebraicDirichletValue {S : Type*} [CommRing S] [Algebra ℚ S]
    (χ : DirichletCharacter R N) (f : R →ₐ[ℚ] S) (k : ℕ) :
    f (χ.algebraicDirichletValue k) =
      algebraicDirichletValue (χ.ringHomComp (f : R →+* S) : DirichletCharacter S N) k := by
  rw [algebraicDirichletValue_def, algebraicDirichletValue_def, map_neg, map_smul,
    map_generalizedBernoulli]

/-- At modulus one the algebraic Dirichlet value is the image of $`-B'_k / k`, with the
positive-first-convention Bernoulli number {name}`bernoulli'`. In degree one it is $`-1 / 2`, the
value $`\zeta(0)`. -/
@[simp]
theorem algebraicDirichletValue_modOne (χ : DirichletCharacter R 1) (k : ℕ) :
    χ.algebraicDirichletValue k = algebraMap ℚ R (-_root_.bernoulli' k / k) := by
  rw [algebraicDirichletValue_def, generalizedBernoulli_modOne, Algebra.smul_def, ← map_mul,
    ← map_neg, neg_div, div_eq_inv_mul]

/-- *Parity vanishing.* The algebraic Dirichlet value vanishes when {lean}`χ (-1) = -(-1) ^ k`,
except for $`k = 1` at modulus one, where it is $`-1 / 2`. -/
@[simp]
theorem algebraicDirichletValue_eq_zero_of_apply_neg_one_eq_neg {χ : DirichletCharacter R N}
    {k : ℕ} (hk : k ≠ 1 ∨ N ≠ 1) (hχ : χ (-1) = -(-1) ^ k) :
    χ.algebraicDirichletValue k = 0 := by
  rw [algebraicDirichletValue_def, generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg hk hχ,
    smul_zero, neg_zero]

end AlgebraicDirichletValue

end DirichletCharacter
