/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import scripts.DocRoles

set_option doc.verso true

/-!
# Products in a second-order linear recurrence

Fix a ring $`R`, not necessarily commutative, two elements $`D, S \in R`, and a sequence
$`d : \mathbb{N} \to R` obeying the
second-order recurrence

$`d(r + 2) = D \cdot d(r + 1) - S \cdot d(r)`.

Two identities hold for such a sequence: the first for every one of them, the second once $`d` is
normalised by $`d(0) = 1` and $`d(1) = D` and $`D` commutes with $`S`. Neither asks $`d` to be a
polynomial, neither asks $`R` to be commutative, and neither asks it for an order, a
characteristic, or an invertible $`2`.

## Main results

* {forward}`TauCeti.linearRec₂_mul_eq_succ_add_mul_pred`: for $`0 < m`, multiplying a term by $`D`
  moves it one step up and leaves $`S` times the term one step down,
  $`D \cdot d(m) = d(m + 1) + S \cdot d(m - 1)`. It needs no hypothesis on $`D` and $`S`, and of
  $`R` only an additive group structure and a multiplication, with no ring axioms. This is the
  recurrence itself, re-indexed so that the multiplication rather than the top term is the subject;
  in that form it is what an induction on a product can apply term by term.
* {forward}`TauCeti.linearRec₂_mul_eq_sum_pow_mul`: once $`d` is normalised by $`d(0) = 1` and
  $`d(1) = D`, and $`D` commutes with $`S`, a product of two terms is a _sum_ of single terms,
  $`d(r) \cdot d(s) = \sum_{i \in \operatorname{range}(r + 1)} S^i \cdot d(r + s - 2 i)` for
  $`r \le s`.
* {forward}`TauCeti.linearRec₂_sub_succ`: when $`S = 1`, consecutive differences satisfy
  $`f(m + 2) - f(m + 1) = (k - 2) \cdot f(m + 1) + (f(m + 1) - f(m))` in any ring.

The second identity is the point. It is the Clebsch–Gordan shape: the product of two terms
collapses to a linear combination of single terms, with no product of $`d`-values surviving on
the right. A recursion that multiplies two terms together can therefore be pushed through it and
re-read as a statement about single terms, which is what makes an induction over the two indices
terminate.

## Relation to Mathlib

Mathlib has three developments in this neighbourhood. None of them carries these identities, and
each fails to for a different reason.

* {module -checked}`Mathlib.Algebra.LinearRecurrence` is about the _solution space_ of a linear
  recurrence — {name (scope := "Mathlib.Algebra.LinearRecurrence")}`LinearRecurrence.IsSolution`,
  {name (scope := "Mathlib.Algebra.LinearRecurrence")}`LinearRecurrence.mkSol`,
  {name (scope := "Mathlib.Algebra.LinearRecurrence")}`LinearRecurrence.solSpace`, its
  {name (scope := "Mathlib.LinearAlgebra.Basis.Defs")}`Module.Basis`, and the characteristic
  polynomial. It describes which sequences solve a recurrence; it proves no identity between the
  terms of one. The hypothesis used here is exactly
  {name (scope := "Mathlib.Algebra.LinearRecurrence")}`LinearRecurrence.IsSolution` of $`E` and $`d`
  for $`E` the {name (scope := "Mathlib.Algebra.LinearRecurrence")}`LinearRecurrence` over $`R` of
  order $`2` with coefficients $`(-S, D)`, but stating it that way would oblige every caller to
  build $`E` and unfold a {lean}`Fin 2` sum to recover the recurrence it already has, so it is taken
  here in the unbundled form the callers actually hold.
* {module -checked}`Mathlib.RingTheory.Polynomial.Chebyshev` fixes the coefficients.
  {name (scope := "Mathlib.RingTheory.Polynomial.Chebyshev")}`Polynomial.Chebyshev.T` obeys
  $`T(n + 2) = 2 \cdot X \cdot T(n + 1) - T(n)`, i.e. $`D = 2 \cdot X` and $`S = 1`; its product
  identities
  ({name (scope := "Mathlib.RingTheory.Polynomial.Chebyshev")}`Polynomial.Chebyshev.T_mul_T`,
  {name (scope := "Mathlib.RingTheory.Polynomial.Chebyshev")}`Polynomial.Chebyshev.C_mul_C`) are
  two-term, and are identities of those specific families. An arbitrary $`(D, S)` is not a
  specialisation of them.
* {module -checked}`Mathlib.RingTheory.Polynomial.Dickson` comes closest, since
  $`\operatorname{dickson}(k, a)` obeys
  $`\operatorname{dickson}(k, a, n + 2) = X \cdot \operatorname{dickson}(k, a, n + 1) - C(a) \cdot \operatorname{dickson}(k, a, n)`,
  a genuine two-parameter recurrence. But $`D` there is pinned to the indeterminate $`X`, so
  reaching an arbitrary $`D : R` means passing to $`R[X]` and specialising; and Mathlib proves no
  product formula for it in any case —
  {name (scope := "Mathlib.RingTheory.Polynomial.Dickson")}`Polynomial.dickson_one_one_mul` composes
  at a product of _indices_, which is a different identity.

So the results below are proved directly for an arbitrary sequence, which is also the form in
which they are consumed.

## Applications

The prime-power Hecke recurrence
$`T_{p^{r+2}} = T_p \cdot T_{p^{r+1}} - p^{k-1} \cdot \langle p\rangle \cdot T_{p^r}` is an
instance: taking $`d r = T_{p^r}`, $`D = T_p` and $`S = p^{k-1} \cdot \langle p\rangle` turns
{forward (full := TauCeti.linearRec₂_mul_eq_sum_pow_mul)}`linearRec₂_mul_eq_sum_pow_mul` into the
product formula for $`T_{p^r} \cdot T_{p^s}`. That instantiation lives with the Hecke operators, and
nothing in this file mentions one.

## Provenance

Ported from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f],
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean][Gamma0RingDn],
section FormalChebyshev (lines 63-109), where the two results are the private lemmas
formal\_D\_mul\_d and formal\_ppow\_mul. The hypotheses are AINTLIB's, except that the first result
drops the ring axioms it does not use.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[Gamma0RingDn]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Unified/Gamma0RingDn.lean
-/

public section

namespace TauCeti

open Finset

section AddGroup

variable {R : Type*} [AddGroup R] [Mul R] {D S : R} {d : ℕ → R}

/-- *Multiplying by {lean}`D` shifts a term up.* For a sequence obeying
$`d(r + 2) = D \cdot d(r + 1) - S \cdot d(r)`, multiplication by {lean}`D` sends {lean}`d m`, for
$`0 < m`, to the next term plus {lean}`S` times the previous one. This is the recurrence re-indexed,
with the product as the subject. No hypothesis relating {lean}`D` and {lean}`S` is needed. -/
theorem linearRec₂_mul_eq_succ_add_mul_pred
    (hd : ∀ r, d (r + 2) = D * d (r + 1) - S * d r) {m : ℕ} (hm : 0 < m) :
    D * d m = d (m + 1) + S * d (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  simp [hd]

end AddGroup

variable {R : Type*} [Ring R] {D S : R} {d : ℕ → R}

/-- *A product of two terms is a sum of single terms.* For a sequence obeying
{lean}`d (r + 2) = D * d (r + 1) - S * d r`, normalised by {lean}`d 0 = 1` and {lean}`d 1 = D`, and
with {lean}`D` commuting with {lean}`S`, the product {lean}`d r * d s` with $`r \le s` equals
{lean}`∑ i ∈ range (r + 1), S ^ i * d (r + s - 2 * i)`: no product of {lean}`d`-values survives on
the right. -/
theorem linearRec₂_mul_eq_sum_pow_mul (h0 : d 0 = 1) (h1 : d 1 = D) (hDS : Commute D S)
    (hd : ∀ r, d (r + 2) = D * d (r + 1) - S * d r) {r s : ℕ} (hrs : r ≤ s) :
    d r * d s = ∑ i ∈ range (r + 1), S ^ i * d (r + s - 2 * i) := by
  induction r using Nat.twoStepInduction generalizing s with
  | zero => simp [h0]
  | one =>
    simp [h1, linearRec₂_mul_eq_succ_add_mul_pred hd (by omega : 0 < s), sum_range_succ,
      add_comm 1 s]
  | more r ih1 ih2 =>
    -- Multiplying the `i`-th term of the expansion of `d (r + 1) * d s` by `D` shifts it up.
    have key (i : ℕ) (hi : i < r + 2) : D * (S ^ i * d (r + 1 + s - 2 * i)) =
        S ^ i * d (r + 2 + s - 2 * i) + S ^ (i + 1) * d (r + s - 2 * i) := by
      have hup : r + 1 + s - 2 * i + 1 = r + 2 + s - 2 * i := by omega
      have hdown : r + 1 + s - 2 * i - 1 = r + s - 2 * i := by omega
      have h := linearRec₂_mul_eq_succ_add_mul_pred hd (m := r + 1 + s - 2 * i) (by omega)
      rw [hup, hdown] at h
      rw [← mul_assoc, (hDS.pow_right i).eq, mul_assoc, h]
      simp only [mul_add, pow_succ, mul_assoc]
    -- Expand `d (r + 2) * d s` by the recurrence, then both products by the induction hypotheses.
    have hL : d (r + 2) * d s = D * (d (r + 1) * d s) - S * (d r * d s) := by
      simp only [hd r, sub_mul, mul_assoc]
    rw [hL, ih2 (by omega), ih1 (by omega), mul_sum, mul_sum]
    -- Shift each term with `key`; what remains is a telescoping comparison of two sums.
    rw [sum_congr rfl fun i hi ↦ key i (mem_range.1 hi), sum_add_distrib]
    -- Split off the top terms: the `S`-shifted sum cancels below them, and they agree.
    have htop : r + 2 + s - 2 * (r + 2) = r + s - 2 * (r + 1) := by omega
    rw [sum_range_succ (fun i ↦ S ^ (i + 1) * d (r + s - 2 * i)) (r + 1),
      sum_range_succ (fun i ↦ S ^ i * d (r + 2 + s - 2 * i)) (r + 2), htop]
    simp only [← mul_assoc, ← pow_succ']
    abel

/-- *Consecutive differences.* For a sequence obeying {lean}`f (m + 2) = k * f (m + 1) - f m`, the
difference of two consecutive terms is $`k - 2` times the middle term plus the previous
difference. -/
theorem linearRec₂_sub_succ {f : ℕ → R} {k : R} (hrec : ∀ m, f (m + 2) = k * f (m + 1) - f m)
    (m : ℕ) : f (m + 2) - f (m + 1) = (k - 2) * f (m + 1) + (f (m + 1) - f m) := by
  rw [hrec m, sub_mul, two_mul]
  abel

end TauCeti
