/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Data.Nat.Factorial.SuperFactorial
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import TauCeti.LinearAlgebra.Vandermonde
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl dimension formula for $`\operatorname{GL} n`

The irreducible rational representation of $`\operatorname{GL} n` with dominant weight
$`\lambda_1 \ge \cdots \ge \lambda_n` has dimension

$`\prod_{i < j} (\lambda_i - \lambda_j + j - i) / (j - i)`,

the Weyl dimension formula specialized to $`\operatorname{GL} n`. This file builds the right-hand
side as a natural number, before any representation is attached to a weight. That is a step in its
own right: the product is a quotient of integers term by term, and neither the integrality nor the
positivity of the value is visible from the formula as written.

The route through the file is the Vandermonde determinant. Writing $`\lambda + \rho` for the
strictly decreasing sequence {name}`TauCeti.DominantWeight.rhoShift` of $`\lambda`,
$`i \mapsto \lambda_i - i`, the numerator {forward}`TauCeti.weylDimensionNumerator` is the
product of its differences, hence — after reversing the index, so that the sequence increases —
the determinant of a Vandermonde matrix
({forward}`TauCeti.weylDimensionNumerator_eq_det_vandermonde`). Mathlib's
{name}`Matrix.superFactorial_dvd_vandermonde_det` then supplies exactly the divisibility the formula
needs, and the denominator $`\prod_{i < j} (j - i)` is the same determinant for the sequence
$`0, 1, \ldots, n - 1`, so it is the superfactorial $`\operatorname{sf}(n - 1)`
({name}`TauCeti.prod_Ioi_sub_eq_superFactorial`). Dividing gives {forward}`TauCeti.weylDimension`,
and the division-free identity {forward}`TauCeti.weylDimension_mul_superFactorial` is the form all
later results are proved from; the quotient form of the definition is recovered over $`\mathbb{Q}`
in {forward}`TauCeti.weylDimension_eq_prod_prod_div`.

The classical shift is $`\lambda_i + n - i` rather than $`\lambda_i - i`; the two differ by the
constant $`n`, so they have the same differences and hence the same Weyl dimension. Subtracting $`i`
avoids truncated subtraction on $`\mathbb{N}` and is what makes the reversed sequence literally a
Vandermonde node list.

## Main definitions

* {forward}`TauCeti.weylDimensionNumerator`: the product
  $`\prod_{i < j} (\lambda_i - \lambda_j + j - i)` of its differences.
* {forward}`TauCeti.weylDimension`: the dimension predicted by the Weyl dimension formula.

## Main results

* {forward}`TauCeti.weylDimension_mul_superFactorial`: the defining identity, division-free.
* {forward}`TauCeti.weylDimension_eq_prod_prod_div`: the quotient form of the formula, over
  $`\mathbb{Q}`.
* {forward}`TauCeti.weylDimension_pos`: the dimension is positive.
* {forward}`TauCeti.weylDimension_congr`: it depends on the weight only through the differences
  $`\lambda_i - \lambda_j`, whence {forward}`TauCeti.weylDimension_shift`: it is unchanged by a
  determinant twist.
* {forward}`TauCeti.weylDimension_eq_one_of_forall_eq`: a constant weight — a power of the
  determinant — has dimension one.
* {forward}`TauCeti.weylDimension_fin_two`: for $`\operatorname{GL} 2` the formula reads
  $`\lambda_1 - \lambda_2 + 1`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Theorem 6.3 and
  Exercise 15.4.
-/

public section

namespace TauCeti

open Finset

variable {n : ℕ}

/-- Reversing the index of a doubly indexed family turns a product over the pairs $`i < j` into the
product over the same pairs of the transposed family.  The pair $`(i, j)` with $`i < j` is matched
with $`(\operatorname{rev}(j), \operatorname{rev}(i))`, again in increasing order. -/
private theorem prod_Ioi_rev {M : Type*} [CommMonoid M] (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f (Fin.rev j) (Fin.rev i)) = ∏ i : Fin n, ∏ j ∈ Ioi i, f i j := by
  rw [Finset.prod_sigma' univ (fun i : Fin n => Ioi i) fun i j => f (Fin.rev j) (Fin.rev i),
    Finset.prod_sigma' univ (fun i : Fin n => Ioi i) fun i j => f i j]
  refine Finset.prod_nbij' (fun x => ⟨x.2.rev, x.1.rev⟩) (fun x => ⟨x.2.rev, x.1.rev⟩)
    ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [Finset.mem_sigma, mem_Ioi, Fin.rev_lt_rev, Fin.rev_rev]

/-- The *numerator of the Weyl dimension formula*: the product
$`\prod_{i < j} (\lambda_i - \lambda_j + j - i)` of the differences of
{name}`TauCeti.DominantWeight.rhoShift`. -/
def weylDimensionNumerator (l : DominantWeight n) : ℤ :=
  ∏ i, ∏ j ∈ Ioi i, (l.rhoShift i - l.rhoShift j)

/-- *The numerator in weight coordinates*: expanding the differences of
{name}`TauCeti.DominantWeight.rhoShift` rewrites {name}`TauCeti.weylDimensionNumerator` as the
product $`\prod_{i < j} (\lambda_i - \lambda_j + j - i)` of the factors of the Weyl dimension
formula. This is the form every computation with the numerator starts from. -/
theorem weylDimensionNumerator_eq_prod_prod (l : DominantWeight n) :
    weylDimensionNumerator l = ∏ i, ∏ j ∈ Ioi i, (l.val i - l.val j + ((j : ℤ) - i)) := by
  simp only [weylDimensionNumerator, DominantWeight.rhoShift_sub_rhoShift]

/-- Every factor of the numerator is positive, because {name}`TauCeti.DominantWeight.rhoShift` is
strictly decreasing. -/
theorem weylDimensionNumerator_pos (l : DominantWeight n) : 0 < weylDimensionNumerator l :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ hj =>
    sub_pos.2 (l.rhoShift_strictAnti (mem_Ioi.1 hj))

/-- *The numerator is a Vandermonde determinant*: reversing the index makes
{name}`TauCeti.DominantWeight.rhoShift` increasing, and the product of the differences of an
increasing sequence is the determinant of the Vandermonde matrix on those nodes. -/
theorem weylDimensionNumerator_eq_det_vandermonde (l : DominantWeight n) :
    weylDimensionNumerator l = (Matrix.vandermonde fun i => l.rhoShift i.rev).det := by
  rw [Matrix.det_vandermonde]
  exact (prod_Ioi_rev fun a b => l.rhoShift a - l.rhoShift b).symm

/-- *Integrality of the Weyl dimension formula*: the denominator $`\operatorname{sf}(n - 1)` divides
the numerator. This is Mathlib's divisibility for Vandermonde determinants at integer nodes. -/
theorem superFactorial_dvd_weylDimensionNumerator (l : DominantWeight n) :
    ((n - 1).superFactorial : ℤ) ∣ weylDimensionNumerator l := by
  cases n with
  | zero => simp [weylDimensionNumerator]
  | succ m =>
    rw [weylDimensionNumerator_eq_det_vandermonde]
    simpa using Matrix.superFactorial_dvd_vandermonde_det (v := fun i => l.rhoShift i.rev)

/-- *The Weyl dimension* of a dominant weight $`\lambda` of $`\operatorname{GL} n`, the value

$`\prod_{i < j} (\lambda_i - \lambda_j + j - i) / (j - i)`

of the Weyl dimension formula. It is the dimension of the irreducible rational representation with
highest weight $`\lambda`; the identification with that dimension is downstream of the
highest-weight classification, and what is proved here is that the formula is a well-defined
positive natural number. The quotient is taken once, of the numerator by the denominator
$`\operatorname{sf}(n - 1)`, rather than factor by factor;
{forward}`TauCeti.weylDimension_eq_prod_prod_div` recovers the term-by-term form over $`\mathbb{Q}`.
-/
def weylDimension (l : DominantWeight n) : ℕ :=
  (weylDimensionNumerator l / ((n - 1).superFactorial : ℤ)).toNat

/-- *The defining identity of {name}`TauCeti.weylDimension`*, in division-free form: the dimension
times the denominator $`\operatorname{sf}(n - 1)` is the numerator
$`\prod_{i < j} (\lambda_i - \lambda_j + j - i)`. -/
theorem weylDimension_mul_superFactorial (l : DominantWeight n) :
    (weylDimension l : ℤ) * ((n - 1).superFactorial : ℤ) = weylDimensionNumerator l := by
  have hsf : (0 : ℤ) < ((n - 1).superFactorial : ℤ) := by
    exact_mod_cast Nat.superFactorial_pos (n - 1)
  have hnonneg : 0 ≤ weylDimensionNumerator l / ((n - 1).superFactorial : ℤ) :=
    Int.ediv_nonneg (weylDimensionNumerator_pos l).le hsf.le
  rw [weylDimension, Int.toNat_of_nonneg hnonneg,
    Int.ediv_mul_cancel (superFactorial_dvd_weylDimensionNumerator l)]

/-- *The Weyl dimension is positive*: the numerator is a product of positive factors, so the
quotient by $`\operatorname{sf}(n - 1)` cannot vanish. -/
theorem weylDimension_pos (l : DominantWeight n) : 0 < weylDimension l := by
  rcases Nat.eq_zero_or_pos (weylDimension l) with h0 | h
  · have h1 := weylDimension_mul_superFactorial l
    rw [h0] at h1
    simp only [Nat.cast_zero, zero_mul] at h1
    exact absurd h1 (weylDimensionNumerator_pos l).ne
  · exact h

/-- *The Weyl dimension formula in its quotient form*: over $`\mathbb{Q}`, the dimension is the
product of the term-by-term quotients $`(\lambda_i - \lambda_j + j - i) / (j - i)`. -/
theorem weylDimension_eq_prod_prod_div (l : DominantWeight n) :
    (weylDimension l : ℚ) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((l.val i : ℚ) - l.val j + ((j : ℚ) - i)) / ((j : ℚ) - i) := by
  have hden := prod_Ioi_sub_eq_superFactorial ℚ n
  have hnum : (∏ i : Fin n, ∏ j ∈ Ioi i, ((l.val i : ℚ) - l.val j + ((j : ℚ) - i))) =
      ((weylDimensionNumerator l : ℤ) : ℚ) := by
    rw [weylDimensionNumerator_eq_prod_prod]
    push_cast
    rfl
  have hsf : ((n - 1).superFactorial : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.superFactorial_pos (n - 1)).ne'
  simp only [Finset.prod_div_distrib]
  rw [hden, hnum, eq_div_iff hsf]
  exact_mod_cast weylDimension_mul_superFactorial l

/-- *The formula reads only the differences of a weight*: two weights with the same differences
$`\lambda_i - \lambda_j` for $`i < j` — the only ones the product ranges over — have the same
numerator. -/
theorem weylDimensionNumerator_congr {l l' : DominantWeight n}
    (h : ∀ i j, i < j → l.val i - l.val j = l'.val i - l'.val j) :
    weylDimensionNumerator l = weylDimensionNumerator l' := by
  rw [weylDimensionNumerator_eq_prod_prod, weylDimensionNumerator_eq_prod_prod]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => by
    rw [h i j (mem_Ioi.1 hj)]

/-- *The Weyl dimension reads only the differences of a weight*: two weights with the same
differences $`\lambda_i - \lambda_j` for $`i < j` have the same dimension. Cancelling
$`\operatorname{sf}(n - 1)` in {name}`TauCeti.weylDimension_mul_superFactorial` reduces this to the
numerator. -/
theorem weylDimension_congr {l l' : DominantWeight n}
    (h : ∀ i j, i < j → l.val i - l.val j = l'.val i - l'.val j) :
    weylDimension l = weylDimension l' := by
  have hsf : (0 : ℤ) < ((n - 1).superFactorial : ℤ) := by
    exact_mod_cast Nat.superFactorial_pos (n - 1)
  have h1 : (weylDimension l : ℤ) * ((n - 1).superFactorial : ℤ) =
      (weylDimension l' : ℤ) * ((n - 1).superFactorial : ℤ) :=
    (weylDimension_mul_superFactorial l).trans
      ((weylDimensionNumerator_congr h).trans (weylDimension_mul_superFactorial l').symm)
  exact_mod_cast mul_right_cancel₀ hsf.ne' h1

/-- The numerator is unchanged by the *determinant twist*
$`\lambda \mapsto \lambda + m \cdot (1, \ldots, 1)`, since the twist adds {lean}`m` to every entry
and so leaves all differences alone. -/
@[simp]
theorem weylDimensionNumerator_shift (l : DominantWeight n) (m : ℤ) :
    weylDimensionNumerator (l.shift m) = weylDimensionNumerator l :=
  weylDimensionNumerator_congr fun i j _ => by simp only [DominantWeight.shift_apply]; ring

/-- Since only the differences of a weight matter, the Weyl dimension is unchanged by the
*determinant twist* $`\lambda \mapsto \lambda + m \cdot (1, \ldots, 1)`, which on representations is
tensoring with $`\det^m`. -/
@[simp]
theorem weylDimension_shift (l : DominantWeight n) (m : ℤ) :
    weylDimension (l.shift m) = weylDimension l :=
  weylDimension_congr fun i j _ => by simp only [DominantWeight.shift_apply]; ring

/-- A *constant weight* $`(c, \ldots, c)` — the weight of the {lean}`c`-th power of the determinant
— has numerator exactly the denominator $`\operatorname{sf}(n - 1)`. -/
theorem weylDimensionNumerator_eq_superFactorial_of_forall_eq
    {l : DominantWeight n} {c : ℤ} (h : ∀ i, l.val i = c) :
    weylDimensionNumerator l = ((n - 1).superFactorial : ℤ) := by
  rw [weylDimensionNumerator_eq_prod_prod, ← prod_Ioi_sub_eq_superFactorial ℤ n]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
    rw [h i, h j]; ring

/-- *A power of the determinant is one-dimensional*: a constant dominant weight has Weyl
dimension $`1`. -/
theorem weylDimension_eq_one_of_forall_eq {l : DominantWeight n} {c : ℤ} (h : ∀ i, l.val i = c) :
    weylDimension l = 1 := by
  have hsf : (0 : ℤ) < ((n - 1).superFactorial : ℤ) := by
    exact_mod_cast Nat.superFactorial_pos (n - 1)
  have h1 := weylDimension_mul_superFactorial l
  rw [weylDimensionNumerator_eq_superFactorial_of_forall_eq h] at h1
  have h2 : (weylDimension l : ℤ) = 1 := mul_right_cancel₀ hsf.ne' (h1.trans (one_mul _).symm)
  exact_mod_cast h2

/-- $`\operatorname{GL} 0` has a single weight, of dimension $`1`. -/
@[simp]
theorem weylDimension_fin_zero (l : DominantWeight 0) : weylDimension l = 1 :=
  weylDimension_eq_one_of_forall_eq (c := 0) fun i => i.elim0

/-- Every weight of $`\operatorname{GL} 1` is a power of the determinant, hence one-dimensional. -/
@[simp]
theorem weylDimension_fin_one (l : DominantWeight 1) : weylDimension l = 1 :=
  weylDimension_eq_one_of_forall_eq (c := l.val 0) fun i => by
    rw [Subsingleton.elim i 0]

/-- *The $`\operatorname{GL} 2` case*: the irreducible with highest weight $`(\lambda_1, \lambda_2)`
has dimension $`\lambda_1 - \lambda_2 + 1`. For $`\lambda = (d, 0)` this is the $`(d+1)`-dimensional
symmetric power $`\operatorname{Sym}^d`. -/
theorem weylDimension_fin_two (l : DominantWeight 2) :
    (weylDimension l : ℤ) = l.val 0 - l.val 1 + 1 := by
  have hnum : weylDimensionNumerator l = l.val 0 - l.val 1 + 1 := by
    rw [weylDimensionNumerator_eq_prod_prod, Fin.prod_univ_two]
    have h0 : (Ioi (0 : Fin 2)) = {1} := by decide
    have h1 : (Ioi (1 : Fin 2)) = ∅ := by decide
    rw [h0, h1]
    norm_num
  have h := weylDimension_mul_superFactorial l
  rw [hnum] at h
  simpa using h

end TauCeti
