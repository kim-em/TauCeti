/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Extending a valuation from a subring reached by the powers of an element

Let $`R` be a subring of a ring $`A`, and let $`s \in R` be central in $`A`, with some power of $`s`
carrying each element of $`A` into $`R`: for every $`a` there is an $`n` with $`s^n \cdot a \in R`.
A valuation $`w` of $`R` that does not vanish at $`s` then has only one possible extension to $`A`,

$`v(a) = w(s^n \cdot a) \cdot w(s)^{-n}`,

and this file shows that the formula is well defined, is a valuation, and is the only valuation
of $`A` restricting to $`w`.

No topology is involved. The hypothesis is met by a ring of definition of a Huber ring — it is
open, so a topologically nilpotent $`s` satisfies it — and
{module -checked}`TauCeti.RingTheory.Huber.ExtendValuation` is that specialisation.

## Why this is not
{name (scope := "Mathlib.RingTheory.Valuation.ExtendToLocalization")}`Valuation.extendToLocalization`

Mathlib extends a valuation along a localisation that inverts a set on which the valuation is
nonzero. That does not apply here: the hypothesis does not make $`s` invertible in $`A`, so there
need be no ring map $`R[1/s] \to A` at all. Take $`R = A = \mathbb{Z}_p` and $`s = p`, where
$`R[1/s] = \mathbb{Q}_p`. What is true, and is all the formula needs, is the one-sided statement
that every element of $`A` is carried into $`R` by a power of $`s`.

## Well-definedness

Independence of $`n` holds because two exponents $`m` and $`n` that both work give
$`s^n \cdot (s^m \cdot a) = s^m \cdot (s^n \cdot a)`, so
$`w(s)^n \cdot w(s^m \cdot a) = w(s)^m \cdot w(s^n \cdot a)`, and dividing by $`(w s)^{m + n}` gives
the two quotients.

The two valuation axioms reach a shared exponent differently. For a product, each argument keeps its
_own_ workable exponent — $`x` at $`m` and $`y` at $`n` — and only the product is evaluated at
$`m + n`, because $`s^{m + n} \cdot (x \cdot y) = (s^m \cdot x) \cdot (s^n \cdot y)` already splits
that way. A sum has no such splitting, so there both terms are raised to the common exponent
$`m + n`. In each case the axiom is then inherited from $`w` once the shared factor
$`(w s)^{-(m+n)}` is divided out.

## Main definitions

* {forward}`Valuation.extendOfPowMulMem` : the extension of $`w` to $`A`.

## Main results

* {forward}`Valuation.extendOfPowMulMem_apply` : the defining formula, at *every* exponent that
  works, not just the chosen one. This is the interface; the definition goes through
  {name}`Classical.choose` and is not meant to be unfolded.
* {forward}`Valuation.extendOfPowMulMem_coe` : the extension restricts to $`w`.
* {forward}`Valuation.eq_extendOfPowMulMem` : *uniqueness* — any valuation of $`A` restricting to
  $`w` _is_ this one, so the extension is canonical.
* {forward}`Valuation.extendOfPowMulMem_congr` : consequently the extension does not depend on which
  $`s` is used to build it.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Lemma 7.44(3), which uses
  this extension for a ring of definition of a Huber ring.

## Provenance

Adapted from [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
[37bbdaeb9][AINTLIB-37bbdae], [projects/AdicSpaces/Adic
spaces/Lemma745.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9/projects/AdicSpaces/Adic%20spaces/Lemma745.lean),
declarations the source's step lemma, the source's well-definedness lemma, the source's
multiplicativity lemma, the source's ultrametric inequality lemma and the source's existence
theorem. *Adapted, not copied*: that development states the result existentially, as
$`\exists v_{\mathrm{ext}}, \ldots`, for a pair of definition of a Huber ring, and threads the value
$`w(s)` through five separate lemmas as an explicit parameter with its own defining equation. Here
the extension is a definition, so it can be named and rewritten at a call site, the arithmetic is
one private lemma rather than four public ones, and the whole construction is carried out for a
subring reached by the powers of $`s`. The uniqueness theorem and the resulting independence of $`s`
have no counterpart there.

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

public section

namespace Valuation

variable {A : Type*} [Ring A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {R : Subring A}

/-- Raising the exponent keeps the product in the subring. -/
private theorem pow_add_mul_mem {s : A} (hs : s ∈ R) {a : A} {k : ℕ} (hk : s ^ k * a ∈ R)
    (j : ℕ) : s ^ (k + j) * a ∈ R := by
  rw [add_comm, pow_add, mul_assoc]
  exact R.mul_mem (R.pow_mem hs j) hk

/-- The quotient $`w(s^n \cdot a) \cdot w(s)^{-n}` does not depend on {lean}`n`. -/
private theorem extend_aux (w : Valuation R Γ₀) {s : A} (hs : s ∈ R) (hw : w ⟨s, hs⟩ ≠ 0)
    {a : A} {m n : ℕ} (hm : s ^ m * a ∈ R) (hn : s ^ n * a ∈ R) :
    w ⟨s ^ m * a, hm⟩ * (w ⟨s, hs⟩)⁻¹ ^ m = w ⟨s ^ n * a, hn⟩ * (w ⟨s, hs⟩)⁻¹ ^ n := by
  -- `sⁿ * (sᵐ * a)` and `sᵐ * (sⁿ * a)` are both `s ^ (m + n) * a`
  have key : w ⟨s, hs⟩ ^ n * w ⟨s ^ m * a, hm⟩ = w ⟨s, hs⟩ ^ m * w ⟨s ^ n * a, hn⟩ := by
    simp only [← map_pow, ← map_mul]
    exact congrArg w (Subtype.ext (by simp [← mul_assoc, ← pow_add, add_comm]))
  simp only [inv_pow, ← div_eq_mul_inv]
  rw [div_eq_div_iff (pow_ne_zero _ hw) (pow_ne_zero _ hw), mul_comm, key, mul_comm]

/-- *The extension of {lean}`w` from {lean}`R` to {lean}`A`*, when every element of {lean}`A` is
carried into {lean}`R` by some power of a central element {lean}`s`. For any $`n` with
$`s^n \cdot a \in R` the value is $`w(s^n \cdot a) \cdot w(s)^{-n}`, and
{forward}`extendOfPowMulMem_apply` says so at every such $`n`. -/
noncomputable def extendOfPowMulMem (w : Valuation R Γ₀) {s : A} (hs : s ∈ R)
    (hcomm : ∀ a : A, Commute s a)
    (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R) (hw : w ⟨s, hs⟩ ≠ 0) : Valuation A Γ₀ where
  toFun a := w ⟨s ^ (hpow a).choose * a, (hpow a).choose_spec⟩ * (w ⟨s, hs⟩)⁻¹ ^ (hpow a).choose
  map_zero' := by
    rw [extend_aux w hs hw _ (n := 0) (by simp), pow_zero (w ⟨s, hs⟩)⁻¹, mul_one,
      ← w.map_zero]
    exact congrArg w (Subtype.ext (by simp))
  map_one' := by
    rw [extend_aux w hs hw _ (n := 0) (by simp), pow_zero (w ⟨s, hs⟩)⁻¹, mul_one,
      ← w.map_one]
    exact congrArg w (Subtype.ext (by simp))
  map_mul' x y := by
    obtain ⟨m, hm⟩ := hpow x
    obtain ⟨n, hn⟩ := hpow y
    have hmul : s ^ (m + n) * (x * y) = (s ^ m * x) * (s ^ n * y) := by
      simp only [pow_add, mul_assoc, ((hcomm x).pow_left n).left_comm]
    have hxy : s ^ (m + n) * (x * y) ∈ R := hmul.symm ▸ R.mul_mem hm hn
    have hsplit : (⟨s ^ (m + n) * (x * y), hxy⟩ : R) = ⟨s ^ m * x, hm⟩ * ⟨s ^ n * y, hn⟩ :=
      Subtype.ext hmul
    rw [extend_aux w hs hw _ hxy, extend_aux w hs hw _ hm, extend_aux w hs hw _ hn, hsplit,
      map_mul, pow_add, mul_mul_mul_comm]
  map_add_le_max' x y := by
    -- a sum needs one exponent that works for both terms, so take the sum of the two
    obtain ⟨m, hm⟩ := hpow x
    obtain ⟨n, hn⟩ := hpow y
    have hx : s ^ (m + n) * x ∈ R := pow_add_mul_mem hs hm n
    have hy : s ^ (m + n) * y ∈ R := add_comm n m ▸ pow_add_mul_mem hs hn m
    have hxy : s ^ (m + n) * (x + y) ∈ R := mul_add (s ^ (m + n)) x y ▸ R.add_mem hx hy
    have hsplit : (⟨s ^ (m + n) * (x + y), hxy⟩ : R) =
        ⟨s ^ (m + n) * x, hx⟩ + ⟨s ^ (m + n) * y, hy⟩ :=
      Subtype.ext (mul_add _ _ _)
    rw [extend_aux w hs hw _ hxy, extend_aux w hs hw _ hx, extend_aux w hs hw _ hy, hsplit,
      max_mul_mul_right]
    exact mul_le_mul_left (w.map_add _ _) _

/-- The value of {name}`extendOfPowMulMem` at the chosen exponent. -/
private theorem extendOfPowMulMem_apply_choose (w : Valuation R Γ₀) {s : A} (hs : s ∈ R)
    (hcomm : ∀ a : A, Commute s a)
    (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R) (hw : w ⟨s, hs⟩ ≠ 0) (a : A) :
    w.extendOfPowMulMem hs hcomm hpow hw a =
      w ⟨s ^ (hpow a).choose * a, (hpow a).choose_spec⟩ * (w ⟨s, hs⟩)⁻¹ ^ (hpow a).choose :=
  rfl

/-- *The defining formula*, at every exponent that carries {lean}`a` into the subring. -/
theorem extendOfPowMulMem_apply (w : Valuation R Γ₀) {s : A} (hs : s ∈ R)
    (hcomm : ∀ a : A, Commute s a)
    (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R) (hw : w ⟨s, hs⟩ ≠ 0) (a : A) {n : ℕ}
    (hn : s ^ n * a ∈ R) :
    w.extendOfPowMulMem hs hcomm hpow hw a = w ⟨s ^ n * a, hn⟩ * (w ⟨s, hs⟩)⁻¹ ^ n := by
  rw [extendOfPowMulMem_apply_choose, extend_aux w hs hw _ hn]

/-- *The extension restricts to {lean}`w`.* -/
@[simp]
theorem extendOfPowMulMem_coe (w : Valuation R Γ₀) {s : A} (hs : s ∈ R)
    (hcomm : ∀ a : A, Commute s a)
    (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R) (hw : w ⟨s, hs⟩ ≠ 0) (a : R) :
    w.extendOfPowMulMem hs hcomm hpow hw (a : A) = w a := by
  rw [extendOfPowMulMem_apply w hs hcomm hpow hw (a : A) (n := 0) (by simp)]
  simp

/-- *The extension is the only one*: a valuation of {lean}`A` restricting to {lean}`w` on {lean}`R`
is {name}`extendOfPowMulMem`. In particular the extension is canonical. -/
theorem eq_extendOfPowMulMem (w : Valuation R Γ₀) {s : A} (hs : s ∈ R)
    (hcomm : ∀ a : A, Commute s a)
    (hpow : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R) (hw : w ⟨s, hs⟩ ≠ 0) (v : Valuation A Γ₀)
    (hv : ∀ a : R, v (a : A) = w a) : v = w.extendOfPowMulMem hs hcomm hpow hw := by
  ext a
  obtain ⟨n, hn⟩ := hpow a
  have hval : w ⟨s ^ n * a, hn⟩ = w ⟨s, hs⟩ ^ n * v a := by
    rw [← hv ⟨s ^ n * a, hn⟩, ← hv ⟨s, hs⟩, ← map_pow, ← map_mul]
  rw [extendOfPowMulMem_apply w hs hcomm hpow hw a hn, hval, mul_comm, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero n hw)]

/-- *The extension does not depend on {lean}`s`*: two central elements of {lean}`R` whose powers
carry {lean}`A` into {lean}`R` and at which {lean}`w` is nonzero give the same extension. -/
theorem extendOfPowMulMem_congr (w : Valuation R Γ₀) {s t : A} (hs : s ∈ R)
    (hcomms : ∀ a : A, Commute s a)
    (hpows : ∀ a : A, ∃ n : ℕ, s ^ n * a ∈ R) (hws : w ⟨s, hs⟩ ≠ 0) (ht : t ∈ R)
    (hcommt : ∀ a : A, Commute t a) (hpowt : ∀ a : A, ∃ n : ℕ, t ^ n * a ∈ R)
    (hwt : w ⟨t, ht⟩ ≠ 0) :
    w.extendOfPowMulMem hs hcomms hpows hws = w.extendOfPowMulMem ht hcommt hpowt hwt :=
  eq_extendOfPowMulMem w ht hcommt hpowt hwt _ (extendOfPowMulMem_coe w hs hcomms hpows hws)

end Valuation
