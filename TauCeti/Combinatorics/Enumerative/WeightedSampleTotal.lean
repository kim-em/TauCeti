/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Double counting of weighted sample totals

In trace-identity and base-change arguments, one often compares a total $`a` on a space $`P` with a
total $`b` on a space $`Q` without constructing a direct bijection between $`P` and $`Q`. Instead,
one introduces a finitely supported *weight function* $`w` from $`P` to $`R` whose $`K`-marginals
are equal to a constant $`c` (the *marginal constant*) on all admissible targets $`y`, and records
the $`F`-total $`a = \operatorname{linearCombination}_R(F)(w)`. Such a pair $`(c, a)` satisfies
{forward}`TauCeti.IsWeightedSampleTotal` for $`K`, $`F`, $`c`, $`a`.

Over a commutative semiring $`R`, if $`(K, F, c, a)` on $`P` and $`(K', F', d, b)` on $`Q` are
linked by a map $`m : P \to Q` such that $`F'(y) = F(x)` whenever $`F x \ne 0` and
$`K'(y, m(x)) \ne 0`, and every $`y` with $`F' y \ne 0` has some $`z : P` with
$`K(x, z) = K'(y, m(x))` for $`F x \ne 0` and $`K(x, z) = 0` for $`F(x) = 0`, then double counting
({forward}`TauCeti.IsWeightedSampleTotal.mul_eq_mul`) yields $`b \cdot c = d \cdot a`, allowing
downstream proofs to deduce equality of totals (or of normalized totals) across $`m`.

## Main definitions and results

* {forward}`TauCeti.IsWeightedSampleTotal`, {forward}`TauCeti.isWeightedSampleTotal_iff`,
  {forward}`TauCeti.IsWeightedSampleTotal.intro`: weighted sample total of $`F` with kernel $`K` and
  marginal constant $`c`, its unfolding equivalence, and constructor.
* {forward}`TauCeti.IsWeightedSampleTotal.zero`,
  {forward (full := TauCeti.IsWeightedSampleTotal.add)}`add`,
  {forward (full := TauCeti.IsWeightedSampleTotal.mul_left)}`mul_left`: closure properties.
* {forward}`TauCeti.IsWeightedSampleTotal.mul_eq_mul`: double counting identity
  $`b \cdot c = d \cdot a`.
* {forward}`TauCeti.IsWeightedSampleTotal.mul_eq_mul_of_bijOn`: {name}`Set.ncard` /
  {name}`Set.BijOn` specialization.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean][TwistedTraceIdentity] (the
source's sample-total predicate, the source's bijection-based double counting lemma), generalized
from $`\mathbb{C}` and move-set cardinalities to arbitrary kernels over a (commutative) semiring
$`R`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[TwistedTraceIdentity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean
-/

public section

namespace TauCeti

section Semiring

variable {P R : Type*} [Semiring R]

/-- A value $`a : R` is a weighted sample total for $`F : P \to R` and a kernel $`K : P \to P \to R`
with marginal constant $`c : R` if some weight function $`w` from $`P` to $`R` satisfies
$`a = \operatorname{linearCombination}_R(F)(w)` and
$`\operatorname{linearCombination}_R(K(\cdot, y))(w) = c` for every $`y : P` with
$`\forall x, K(x, y) \ne 0 \to F(x) \ne 0`. -/
def IsWeightedSampleTotal (K : P → P → R) (F : P → R) (c a : R) : Prop :=
  ∃ w : P →₀ R,
    a = Finsupp.linearCombination R F w ∧
    ∀ y : P, (∀ x : P, K x y ≠ 0 → F x ≠ 0) → Finsupp.linearCombination R (K · y) w = c

/-- Unfolding characterization of {name}`IsWeightedSampleTotal`. -/
theorem isWeightedSampleTotal_iff {K : P → P → R} {F : P → R} {c a : R} :
    IsWeightedSampleTotal K F c a ↔
      ∃ w : P →₀ R,
        a = Finsupp.linearCombination R F w ∧
        ∀ y : P, (∀ x : P, K x y ≠ 0 → F x ≠ 0) → Finsupp.linearCombination R (K · y) w = c :=
  Iff.rfl

/-- Constructor for {name}`IsWeightedSampleTotal` from a witnessing weight function
{lean}`w : P →₀ R`. -/
theorem IsWeightedSampleTotal.intro {K : P → P → R} {F : P → R} {c a : R} (w : P →₀ R)
    (ha : a = Finsupp.linearCombination R F w)
    (hc : ∀ y : P, (∀ x : P, K x y ≠ 0 → F x ≠ 0) → Finsupp.linearCombination R (K · y) w = c) :
    IsWeightedSampleTotal K F c a :=
  ⟨w, ha, hc⟩

/-- Zero is a weighted sample total with marginal constant $`0`, witnessed by the zero weight
function. -/
@[simp]
theorem IsWeightedSampleTotal.zero (K : P → P → R) (F : P → R) :
    IsWeightedSampleTotal K F 0 0 :=
  ⟨0, by simp, fun _ _ ↦ by simp⟩

/-- Weighted sample totals are closed under addition of marginal constants and totals. -/
theorem IsWeightedSampleTotal.add {K : P → P → R} {F : P → R} {c₁ c₂ a₁ a₂ : R}
    (h₁ : IsWeightedSampleTotal K F c₁ a₁) (h₂ : IsWeightedSampleTotal K F c₂ a₂) :
    IsWeightedSampleTotal K F (c₁ + c₂) (a₁ + a₂) := by
  obtain ⟨w₁, rfl, hw₁⟩ := h₁
  obtain ⟨w₂, rfl, hw₂⟩ := h₂
  exact ⟨w₁ + w₂, by simp [map_add], fun y hy ↦ by simp [map_add, hw₁ y hy, hw₂ y hy]⟩

/-- Left multiplication by $`r : R` scales both the marginal constant and the total. -/
theorem IsWeightedSampleTotal.mul_left {K : P → P → R} {F : P → R} {c a : R}
    (h : IsWeightedSampleTotal K F c a) (r : R) :
    IsWeightedSampleTotal K F (r * c) (r * a) := by
  obtain ⟨w, rfl, hw⟩ := h
  exact ⟨r • w, by simp [map_smul], fun y hy ↦ by simp [map_smul, hw y hy]⟩

end Semiring

section CommSemiring

variable {P Q R : Type*} [CommSemiring R]

/-- *Weighted double counting of matched sample totals.* Let {lean}`a` and {lean}`b` be weighted
sample totals for $`(K, F)` on {lean}`P` and $`(K', F')` on {lean}`Q` over a commutative semiring
{lean}`R`, with marginal constants {lean}`c` and {lean}`d`. Given $`m : P \to Q`, suppose
$`F'(y) = F(x)` whenever $`F x \ne 0` and $`K'(y, m(x)) \ne 0`, and for each $`y` with $`F' y \ne 0`
there is $`z : P` such that $`K(x, z) = K'(y, m(x))` when $`F x \ne 0` and $`K(x, z) = 0` when
$`F(x) = 0`. Then $`b \cdot c = d \cdot a`. -/
theorem IsWeightedSampleTotal.mul_eq_mul
    {K : P → P → R} {K' : Q → Q → R} {F : P → R} {F' : Q → R} {c d a b : R}
    (h_tot : IsWeightedSampleTotal K F c a) (h_tot' : IsWeightedSampleTotal K' F' d b)
    (m : P → Q)
    (hF'_eq : ∀ x : P, F x ≠ 0 → ∀ y : Q, K' y (m x) ≠ 0 → F' y = F x)
    (h_match : ∀ y : Q, F' y ≠ 0 →
      ∃ z : P, (∀ x : P, F x ≠ 0 → K x z = K' y (m x)) ∧
        (∀ x : P, F x = 0 → K x z = 0)) :
    b * c = d * a := by
  classical
  obtain ⟨w, rfl, hw⟩ := h_tot
  obtain ⟨u, rfl, hu⟩ := h_tot'
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] at hw hu ⊢
  have sum_from (y : Q) :
      F' y * c = F' y * ∑ x ∈ w.support, w x * if F x = 0 then 0 else K' y (m x) := by
    by_cases hy : F' y = 0
    · simp [hy]
    obtain ⟨z, hz_ne, hz_eq⟩ := h_match y hy
    rw [← hw z (fun x hK hFx ↦ hK (hz_eq x hFx))]
    refine congrArg (F' y * ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    by_cases hFx : F x = 0 <;> [simp [hFx, hz_eq x hFx]; simp [hFx, hz_ne x hFx]]
  have sum_to (x : P) : d * F x = F x * ∑ y ∈ u.support, u y * K' y (m x) := by
    by_cases hx : F x = 0
    · simp [hx]
    rw [← hu (m x) fun y hK' ↦ by rwa [hF'_eq x hx y hK'], mul_comm]
  have term_eq (x : P) (y : Q) :
      F' y * (if F x = 0 then 0 else K' y (m x)) = F x * K' y (m x) := by
    by_cases hFx : F x = 0
    · simp [hFx]
    by_cases hK' : K' y (m x) = 0 <;> [simp [hFx, hK']; simp [hFx, hF'_eq x hFx y hK']]
  calc
    _ = ∑ y ∈ u.support, u y * (F' y * c) := by simp only [Finset.sum_mul, mul_assoc]
    _ = ∑ y ∈ u.support, ∑ x ∈ w.support,
          w x * u y * (F' y * if F x = 0 then 0 else K' y (m x)) := by
      simp only [sum_from, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = ∑ x ∈ w.support, ∑ y ∈ u.support, w x * u y * (F x * K' y (m x)) := by
      simp only [term_eq]; exact Finset.sum_comm
    _ = ∑ x ∈ w.support, w x * (d * F x) := by
      simp only [sum_to, Finset.mul_sum, mul_assoc, mul_left_comm]
    _ = _ := by simp only [Finset.mul_sum, mul_left_comm]

/-- Specialization of {name}`IsWeightedSampleTotal.mul_eq_mul` to kernels given by {name}`Set.ncard`
of move sets {lean}`M : P → P → Set A` and {lean}`N : Q → Q → Set B`, with matching witnessed by
{name}`Set.BijOn` bijections when $`F x \ne 0` and $`\operatorname{ncard}(M(x, z)) = 0` when
$`F(x) = 0`. -/
theorem IsWeightedSampleTotal.mul_eq_mul_of_bijOn
    {A B : Type*} {M : P → P → Set A} {N : Q → Q → Set B}
    {F : P → R} {F' : Q → R} {c d a b : R}
    (h_tot : IsWeightedSampleTotal (fun x y ↦ ((M x y).ncard : R)) F c a)
    (h_tot' : IsWeightedSampleTotal (fun x y ↦ ((N x y).ncard : R)) F' d b)
    (m : P → Q)
    (hF'_eq : ∀ x : P, F x ≠ 0 → ∀ y : Q, (N y (m x)).Nonempty → F' y = F x)
    (h_bij : ∀ y : Q, F' y ≠ 0 →
      ∃ z : P, (∀ x : P, F x ≠ 0 → ∃ J : A → B, Set.BijOn J (M x z) (N y (m x))) ∧
        (∀ x : P, F x = 0 → (M x z).ncard = 0)) :
    b * c = d * a :=
  h_tot.mul_eq_mul h_tot' m
    (fun x hx y hK' ↦ hF'_eq x hx y (Set.nonempty_of_ncard_ne_zero fun h0 ↦ hK' (by simp [h0])))
    fun y hy ↦ by
      obtain ⟨z, hJ, h0⟩ := h_bij y hy
      exact ⟨z, fun x hx ↦ let ⟨_, hJx⟩ := hJ x hx; congrArg Nat.cast hJx.ncard_eq,
        fun x hx ↦ by simp [h0 x hx]⟩

end CommSemiring

end TauCeti
