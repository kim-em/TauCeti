/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.RingTheory.PowerSeries.MahlerFunction.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Mahler functions with algebraic coefficients

In Mahler's method, a _$`q`-Mahler function_ is a power series $`f \in \mathbb{C}[[X]]` with
algebraic coefficients that satisfies a nonzero linear Mahler equation

  $`p_0 f(X) + p_1 f(X^q) + \cdots + p_n f(X^{q^n}) = 0`

whose coefficients $`p_i` are polynomials with algebraic coefficients. This file records this notion
as {forward}`TauCeti.IsMahlerFunction` $`q` $`f`: the algebraic numbers are
{lean}`algebraicClosure ℚ ℂ`, and the equation is {name}`PowerSeries.IsMahler` applied to
{lean}`algebraicClosure ℚ ℂ`, $`q` and $`f`. The algebraicity of the coefficients of $`f` is part of
the definition: a constant series with transcendental value satisfies $`f(X^q) = f` but is not a
Mahler function ({forward}`TauCeti.isMahlerFunction_C_iff`).

Mahler functions are closed under sums, products and $`f \mapsto f(X^q)`; $`X`, polynomials with
algebraic coefficients and the Fredholm series $`\sum_{j} X^{q^j}` are Mahler functions. The
definition is meant for $`q \ge 2`, the setting of Mahler's method, which studies the values of
Mahler functions at algebraic points.

## Main definitions

* {forward}`TauCeti.IsMahlerFunction` $`q` $`f`: $`f` has algebraic coefficients and satisfies a
  nonzero linear $`q`-Mahler equation whose coefficients are polynomials over
  {lean}`algebraicClosure ℚ ℂ`.

## Main results

* {forward}`TauCeti.IsMahlerFunction.add`, {forward}`TauCeti.IsMahlerFunction.mul`,
  {forward}`TauCeti.IsMahlerFunction.neg`, {forward}`TauCeti.IsMahlerFunction.sub`: closure under
  ring operations.
* {forward}`TauCeti.IsMahlerFunction.expand`: if $`f` is a $`q`-Mahler function, so is $`f(X^q)`.
* {forward}`TauCeti.isMahlerFunction_polynomial`: a polynomial with algebraic coefficients is a
  Mahler function.
* {forward}`TauCeti.isMahlerFunction_C_iff`: a constant series is a Mahler function exactly when its
  value is algebraic.
* {forward}`TauCeti.isMahlerFunction_zero`, {forward}`TauCeti.isMahlerFunction_one`,
  {forward}`TauCeti.isMahlerFunction_X`: the series $`0`, $`1` and $`X` are Mahler functions.
* {forward}`TauCeti.isMahlerFunction_mk_indicator_range_pow`: the Fredholm series
  $`\sum_{j} X^{q^j}` is a $`q`-Mahler function.

## References

* B. Adamczewski and C. Faverjon, *Méthode de Mahler : relations linéaires, transcendance et
  applications aux nombres automatiques*, Proc. Lond. Math. Soc. *115* (2017), §1.
* K. Nishioka, _Mahler Functions and Transcendence_, Lecture Notes in Mathematics *1631*,
  Springer, 1996.
-/

public section

open PowerSeries

namespace TauCeti

variable {q : ℕ} [NeZero q]

variable (q) in
/-- A power series $`f \in \mathbb{C}[[X]]` is a _{lean}`q`-Mahler function_ if its coefficients are
algebraic over $`\mathbb{Q}` and it satisfies a linear {lean}`q`-Mahler equation
$`\sum_{i \le n} p_i \cdot f(X^{q^i}) = 0` with coefficients $`p_i` polynomials over the algebraic
numbers {lean}`algebraicClosure ℚ ℂ` and $`p_n \ne 0`. -/
structure IsMahlerFunction (f : ℂ⟦X⟧) : Prop where
  /-- Every coefficient is algebraic over $`\mathbb{Q}`. -/
  isAlgebraic : ∀ n, IsAlgebraic ℚ (coeff n f)
  /-- The series satisfies a nonzero linear {lean}`q`-Mahler equation whose coefficients are
  polynomials over {lean}`algebraicClosure ℚ ℂ`. -/
  isMahler : f.IsMahler (algebraicClosure ℚ ℂ) q

/-- Coefficientwise, being algebraic over $`\mathbb{Q}` is membership in
{lean}`algebraicClosure ℚ ℂ`. -/
private theorem isAlgebraic_coeff_iff {f : ℂ⟦X⟧} :
    (∀ n, IsAlgebraic ℚ (coeff n f)) ↔ ∀ n, coeff n f ∈ algebraicClosure ℚ ℂ := by
  simp only [mem_algebraicClosure_iff]

namespace IsMahlerFunction

variable {f g : ℂ⟦X⟧}

/-- The sum of two {lean}`q`-Mahler functions is a {lean}`q`-Mahler function. -/
protected theorem add (hf : IsMahlerFunction q f) (hg : IsMahlerFunction q g) :
    IsMahlerFunction q (f + g) := by
  refine ⟨isAlgebraic_coeff_iff.mpr fun n ↦ ?_, hf.isMahler.add hg.isMahler⟩
  rw [map_add]
  exact add_mem (isAlgebraic_coeff_iff.mp hf.isAlgebraic n)
    (isAlgebraic_coeff_iff.mp hg.isAlgebraic n)

/-- The product of two {lean}`q`-Mahler functions is a {lean}`q`-Mahler function. -/
protected theorem mul (hf : IsMahlerFunction q f) (hg : IsMahlerFunction q g) :
    IsMahlerFunction q (f * g) := by
  refine ⟨isAlgebraic_coeff_iff.mpr fun n ↦ ?_, hf.isMahler.mul hg.isMahler⟩
  rw [coeff_mul]
  exact sum_mem fun ij _ ↦ mul_mem (isAlgebraic_coeff_iff.mp hf.isAlgebraic ij.1)
    (isAlgebraic_coeff_iff.mp hg.isAlgebraic ij.2)

/-- The negation of a {lean}`q`-Mahler function is a {lean}`q`-Mahler function. -/
protected theorem neg (hf : IsMahlerFunction q f) : IsMahlerFunction q (-f) := by
  refine ⟨isAlgebraic_coeff_iff.mpr fun n ↦ ?_, hf.isMahler.neg⟩
  rw [map_neg]
  exact neg_mem (isAlgebraic_coeff_iff.mp hf.isAlgebraic n)

/-- The difference of two {lean}`q`-Mahler functions is a {lean}`q`-Mahler function. -/
protected theorem sub (hf : IsMahlerFunction q f) (hg : IsMahlerFunction q g) :
    IsMahlerFunction q (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- If {lean}`f` is a {lean}`q`-Mahler function, so is $`f(X^q)`. -/
protected theorem expand (hf : IsMahlerFunction q f) :
    IsMahlerFunction q (expand q (NeZero.ne q) f) := by
  refine ⟨fun n ↦ ?_, hf.isMahler.expand⟩
  rw [coeff_expand]
  split_ifs
  · exact hf.isAlgebraic _
  · exact isAlgebraic_zero

end IsMahlerFunction

variable (q) in
/-- A polynomial with algebraic coefficients is a {lean}`q`-Mahler function. -/
theorem isMahlerFunction_polynomial {p : Polynomial ℂ} (hp : ∀ n, IsAlgebraic ℚ (p.coeff n)) :
    IsMahlerFunction q (p : ℂ⟦X⟧) :=
  ⟨fun n ↦ by simpa using hp n, isMahler_polynomial _ q p⟩

/-- A constant series is a {lean}`q`-Mahler function exactly when its value is algebraic: it always
satisfies $`f(X^q) = f`, but a Mahler function has algebraic coefficients. -/
@[simp]
theorem isMahlerFunction_C_iff {c : ℂ} : IsMahlerFunction q (C c) ↔ IsAlgebraic ℚ c :=
  ⟨fun h ↦ by simpa using h.isAlgebraic 0,
    fun hc ↦ ⟨fun n ↦ by
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact isAlgebraic_zero, isMahler_C _ q c⟩⟩

/-- The zero series is a {lean}`q`-Mahler function. -/
@[simp]
theorem isMahlerFunction_zero : IsMahlerFunction q 0 := by
  simpa using isMahlerFunction_C_iff (q := q) |>.mpr isAlgebraic_zero

/-- The constant series $`1` is a {lean}`q`-Mahler function. -/
@[simp]
theorem isMahlerFunction_one : IsMahlerFunction q 1 := by
  simpa using isMahlerFunction_C_iff (q := q) |>.mpr isAlgebraic_one

variable (q) in
/-- The series {name}`X` is a {lean}`q`-Mahler function. -/
@[simp]
theorem isMahlerFunction_X : IsMahlerFunction q X := by
  simpa using isMahlerFunction_polynomial q (p := Polynomial.X) fun n ↦ by
    rw [Polynomial.coeff_X]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero

variable (q) in
/-- The *Fredholm series* $`\sum_{j} X^{q^j}`, whose coefficients are the indicator function of the
powers of {lean}`q`, is a {lean}`q`-Mahler function. -/
theorem isMahlerFunction_mk_indicator_range_pow :
    IsMahlerFunction q (mk (Set.indicator (Set.range (q ^ ·)) 1)) := by
  classical
  refine ⟨fun n ↦ ?_, isMahler_mk_indicator_range_pow _ q⟩
  rw [coeff_mk, Set.indicator_apply]
  split_ifs
  · exact isAlgebraic_one
  · exact isAlgebraic_zero

end TauCeti
