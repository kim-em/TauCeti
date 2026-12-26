/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lowest terms of multivariate power series for a weight

For a weight $`w : \sigma \to \mathbb{N}` on the variables, the predicate
{forward}`MvPowerSeries.IsLowestTerm` applied to $`w`, $`f`, $`m` and $`c` says that the monomial
$`c \cdot X^m` is a _lowest-term witness_ for the power series $`f`: in every exponent $`d` of
weight at most that of $`m`, the coefficient of $`f` is that of $`c \cdot X^m`. So $`f` agrees
with $`c \cdot X^m` up to weight
{forward_lean (ns := MvPowerSeries)}`Finsupp.weight (w : σ → ℕ) (m : σ →₀ ℕ)`. The pair $`(m, c)` is
supplied, not a canonical lowest term of $`f`:

* a witness with $`c \ne 0` is unique: if $`(m, c)` and $`(m', c')` are witnesses with
  $`c, c' \ne 0` and
  {forward_lean (ns := MvPowerSeries)}`Finsupp.weight (w : σ → ℕ) (m : σ →₀ ℕ) ≤ Finsupp.weight w (m' : σ →₀ ℕ)`,
  the second gives {forward_lean (ns := MvPowerSeries.IsLowestTerm)}`coeff m f = 0` unless
  $`m = m'`, while the first gives $`\operatorname{coeff}(m, f) = c`;
* a witness with $`c = 0` only says that $`f` vanishes up to weight
  {forward_lean (ns := MvPowerSeries)}`Finsupp.weight (w : σ → ℕ) (m : σ →₀ ℕ)`, and such witnesses
  are not unique. In one variable $`X` with weight $`1`, the series $`X` has the witnesses with
  exponent $`0` and coefficient $`0` and with exponent $`1` and coefficient $`1`, and the series
  $`0` has the witness $`(m, 0)` for every $`m`.

Witnesses multiply: the product of witnesses for $`f` and $`g` is a witness for $`f \cdot g`.

This is bookkeeping for bounding least valuations of coefficients of products of copies of a
series: a product of factors with known witnesses has a known coefficient at the exponent of the
product of the witnesses. The rules identify that one coefficient of the product. Its valuation is
an upper bound for the least valuation over any set of coefficients containing it; nothing here
says that it attains the least valuation.

## Main definitions and results

* {forward}`MvPowerSeries.IsLowestTerm` applied to $`w`, $`f`, $`m` and $`c`: $`c \cdot X^m` is a
  lowest-term witness for $`f` for the weight $`w`.
* {forward}`MvPowerSeries.isLowestTerm_iff`: the coefficientwise criterion.
* {forward}`MvPowerSeries.IsLowestTerm.coeff_eq`,
  {forward}`MvPowerSeries.IsLowestTerm.coeff_eq_zero`: the coefficient of $`f` at $`m` is $`c`, and
  at every other exponent of weight at most
  {forward_lean (ns := MvPowerSeries)}`Finsupp.weight (w : σ → ℕ) (m : σ →₀ ℕ)` it is $`0`.
* {forward}`MvPowerSeries.IsLowestTerm.monomial`, {forward}`MvPowerSeries.IsLowestTerm.one`:
  monomials and $`1`.
* {forward}`MvPowerSeries.IsLowestTerm.mul`, {forward}`MvPowerSeries.IsLowestTerm.prod`,
  {forward}`MvPowerSeries.IsLowestTerm.pow`: witnesses for products and powers.

## References

* The definition and the rules for products are adapted from New.IsLowestTerm,
  New.IsLowestTerm.mul, New.IsLowestTerm.prod and New.IsLowestTerm.pow in
  [src/New/Derivatives/Sharpness/LeastValuation.lean][LeastValuation] of
  {url}`https://github.com/leanprover-community/riemann-hypothesis/tree/3ad0b4b58709`. There the
  coefficients form a commutative ring; here a commutative semiring suffices.

[LeastValuation]: https://github.com/leanprover-community/riemann-hypothesis/blob/3ad0b4b58709ee1275b7020c90ba97eb1eabd6e5/src/New/Derivatives/Sharpness/LeastValuation.lean
-/

public section

namespace MvPowerSeries

open Finset

variable {σ R : Type*} [CommSemiring R]

/-- $`c \cdot X^m` is a lowest-term witness for {lean}`f` for the weight {lean}`w`: in every
exponent of weight at most that of {lean}`m`, the coefficient of {lean}`f` is that of the monomial
$`c \cdot X^m`. The pair $`(m, c)` is supplied, not canonical: $`c = 0` is allowed, and then it only
says that {lean}`f` vanishes up to weight {lean}`m.weight w`; for example the series {name}`X` in
one variable, with weight $`1`, has witnesses with exponent $`0` and coefficient $`0` and with
exponent $`1` and coefficient $`1`. A witness with $`c \ne 0` is unique. -/
def IsLowestTerm (w : σ → ℕ) (f : MvPowerSeries σ R) (m : σ →₀ ℕ) (c : R) : Prop :=
  ∀ d : σ →₀ ℕ, d.weight w ≤ m.weight w → coeff d f = coeff d (monomial m c)

/-- The coefficientwise criterion, for proving or unpacking a lowest-term claim: $`c \cdot X^m` is a
lowest-term witness for {lean}`f` if and only if, at every exponent $`d` with
{lean}`∀ d : σ →₀ ℕ, d.weight w ≤ m.weight w`, the coefficient of {lean}`f` equals that of the
monomial $`c \cdot X^m`.
-/
theorem isLowestTerm_iff {w : σ → ℕ} {f : MvPowerSeries σ R} {m : σ →₀ ℕ} {c : R} :
    IsLowestTerm w f m c ↔
      ∀ d : σ →₀ ℕ, d.weight w ≤ m.weight w → coeff d f = coeff d (monomial m c) :=
  Iff.rfl

namespace IsLowestTerm

variable {w : σ → ℕ} {f g : MvPowerSeries σ R} {m m' : σ →₀ ℕ} {c c' : R}

/-- The coefficient of {lean}`f` at the exponent {lean}`m` of a lowest-term witness $`c \cdot X^m`
is {lean}`c`. -/
theorem coeff_eq (hf : IsLowestTerm w f m c) : coeff m f = c := by
  simpa using hf m le_rfl

/-- If $`c \cdot X^m` is a lowest-term witness for {lean}`f`, then the coefficient of {lean}`f`
vanishes at every exponent $`d \ne m` with {lean}`d.weight w ≤ m.weight w`, including the exponents
of the same weight as {lean}`m`. -/
theorem coeff_eq_zero (hf : IsLowestTerm w f m c) {d : σ →₀ ℕ} (hd : d.weight w ≤ m.weight w)
    (hdm : d ≠ m) : coeff d f = 0 := by
  rw [hf d hd, coeff_monomial_ne hdm]

/-- The monomial $`c \cdot X^m` is a lowest-term witness for itself, for every weight. -/
theorem monomial (w : σ → ℕ) (m : σ →₀ ℕ) (c : R) :
    IsLowestTerm w (MvPowerSeries.monomial m c) m c :=
  fun _ _ ↦ rfl

/-- $`1 \cdot X^0` is a lowest-term witness for $`1`, for every weight. -/
theorem one (w : σ → ℕ) : IsLowestTerm w (1 : MvPowerSeries σ R) 0 1 := by
  simpa using monomial (R := R) w 0 1

/-- *Lowest-term witnesses multiply.* If $`c \cdot X^m` is a witness for {lean}`f` and
$`c' \cdot X^{m'}` is a witness for {lean}`g`, then $`(c \cdot c') \cdot X^{m + m'}` is a witness
for $`f \cdot g`. -/
theorem mul (hf : IsLowestTerm w f m c) (hg : IsLowestTerm w g m' c') :
    IsLowestTerm w (f * g) (m + m') (c * c') := by
  classical
  intro e he
  -- Compare the two products at `e` term by term, over the splittings `x + y = e`.
  rw [← monomial_mul_monomial, coeff_mul, coeff_mul]
  refine sum_congr rfl fun ⟨x, y⟩ hxy ↦ ?_
  obtain rfl : x + y = e := mem_antidiagonal.1 hxy
  rw [map_add, map_add] at he
  by_cases hx : x.weight w ≤ m.weight w
  · by_cases hy : y.weight w ≤ m'.weight w
    · rw [hf x hx, hg y hy]
    · -- `y` is heavier than `m'`, so `x` is lighter than `m`, and both first factors vanish.
      rw [hf x hx, coeff_monomial_ne (fun h ↦ by subst h; omega), zero_mul, zero_mul]
  · -- `x` is heavier than `m`, so `y` is lighter than `m'`, and both second factors vanish.
    rw [hg y (by omega), coeff_monomial_ne (fun h ↦ by subst h; omega), mul_zero, mul_zero]

/-- If $`c_i \cdot X^{m_i}` is a lowest-term witness for each factor $`f_i`, then
$`\left(\prod_i c_i\right) \cdot X^{\sum_i m_i}` is a witness for their product. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → MvPowerSeries σ R} {m : ι → σ →₀ ℕ}
    {c : ι → R} (hf : ∀ i ∈ s, IsLowestTerm w (f i) (m i) (c i)) :
    IsLowestTerm w (∏ i ∈ s, f i) (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  induction s using cons_induction with
  | empty => simpa using one w
  | cons i s hi ih =>
    simp only [prod_cons, sum_cons]
    exact (hf i (mem_cons_self i s)).mul (ih fun j hj ↦ hf j (mem_cons_of_mem hj))

/-- If $`c \cdot X^m` is a lowest-term witness for {lean}`f`, then $`c^k \cdot X^{k \cdot m}` is a
witness for $`f^k`. -/
theorem pow (hf : IsLowestTerm w f m c) (k : ℕ) : IsLowestTerm w (f ^ k) (k • m) (c ^ k) := by
  simpa using prod (s := range k) fun _ _ ↦ hf

end IsLowestTerm

end MvPowerSeries
