/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import scripts.DocRoles

set_option doc.verso true

/-!
# Square roots in a group

The *square roots* of an element $`x` of a magma $`M` are the $`g` with $`g \cdot g = x`. A
multiplicative equivalence $`e : M \simeq_{*} N` carries them bijectively onto the square roots of
$`e(x)` ({forward}`MulEquiv.squareRootMap`). Applied to conjugation in a group, this shows that the
number of square roots depends only on the conjugacy class of $`x`
({forward}`TauCeti.card_squareRoot_conj`). That is what makes the square-root count a class
function, and hence expandable in the basis of irreducible characters. In a group of odd order
squaring is a bijection ({name}`Nat.Coprime.pow_left_bijective`), so every element has exactly one
square root ({forward}`TauCeti.card_squareRoot_of_odd_card`).

## Main statements

* {forward}`MulEquiv.squareRootMap`: a multiplicative equivalence $`e` is a bijection between the
  square roots of $`x` and those of $`e(x)`.
* {forward}`TauCeti.card_squareRoot_conj`: conjugate elements of a group have equally many square
  roots.
* {forward}`TauCeti.mul_self_eq_one_iff_of_odd_card` and
  {forward}`TauCeti.card_squareRoot_of_odd_card`: in a group of odd order, $`g \cdot g = 1` only for
  $`g = 1`, and every element has exactly one square root.
* {forward}`TauCeti.odd_card_iff_bijective_sq`: a finite group has odd order exactly when squaring
  is bijective.
* {forward}`MonoidHom.exists_rightInverse_prod_eq_one`: a surjection from a commutative group onto a
  finite group on which squaring is bijective has a right inverse $`c` with $`\prod_g c(g) = 1`,
  namely $`c g = b (g^2) / b g` for any right inverse $`b`. (Adapted from the source's lemma
  choosing a right inverse with product one in [grh/src/Lib/CM/ChowlaSelberg.lean][ChowlaSelberg] of
  https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC.)

## Implementation notes

{name}`Nat.card` is used for the count, so no finiteness or decidability assumption is needed to
state the result. It follows the usual junk-value convention: on a group in which some element has
infinitely many square roots, {name}`Nat.card` returns $`0` at that element rather than a cardinal,
so the count below is a genuine number of square roots only when that subtype is finite — as it is
for a finite group. The statements are unaffected either way, since conjugation is a bijection
whether or not the two sides are finite.

[ChowlaSelberg]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/ChowlaSelberg.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace MulEquiv

variable {M N : Type*} [Mul M] [Mul N]

/-- *A multiplicative equivalence permutes square roots*: {lean}`e` restricts to a bijection from
the square roots of {lean}`x` onto the square roots of {lean}`e x`. -/
def squareRootMap (e : M ≃* N) (x : M) :
    {g : M // g * g = x} ≃ {g : N // g * g = e x} :=
  e.toEquiv.subtypeEquiv fun g => by simp [← map_mul]

/-- {name}`MulEquiv.squareRootMap` applies {lean}`e` to the underlying element.

The definition is not {attr}`@[expose]`d, so this is how it applies outside this file: the generic
{name}`Equiv.subtypeEquiv_apply` cannot fire on the opaque {name}`MulEquiv.squareRootMap`. -/
@[simp]
theorem squareRootMap_apply_coe (e : M ≃* N) (x : M) (g : {g : M // g * g = x}) :
    (e.squareRootMap x g : N) = e g :=
  (rfl)

/-- The inverse of {name}`MulEquiv.squareRootMap` applies {lean}`e.symm`; as with
{name}`MulEquiv.squareRootMap_apply_coe`, this is what the opaque definition needs in place of
{name}`Equiv.subtypeEquiv_symm`. -/
@[simp]
theorem squareRootMap_symm_apply_coe (e : M ≃* N) (x : M) (g : {g : N // g * g = e x}) :
    ((e.squareRootMap x).symm g : M) = e.symm g :=
  (rfl)

end MulEquiv

namespace TauCeti

variable {G : Type*} [Group G]

/-- *The number of square roots is a class function of the group element*: {lean}`x` and its
conjugate $`h \cdot x \cdot h^{-1}` have equally many square roots, since conjugation by {lean}`h`
is a multiplicative equivalence ({name}`MulEquiv.squareRootMap`). The counts are {name}`Nat.card`s,
hence both $`0` in the degenerate case of infinitely many square roots. -/
theorem card_squareRoot_conj (x h : G) :
    Nat.card {g : G // g * g = h * x * h⁻¹} = Nat.card {g : G // g * g = x} := by
  rw [← MulAut.conj_apply]
  exact (Nat.card_congr ((MulAut.conj h).squareRootMap x)).symm

/-- In a group of odd order, $`g \cdot g = 1` only for $`g = 1`: squaring is a bijection, since $`2`
is coprime to the order. -/
theorem mul_self_eq_one_iff_of_odd_card (hG : Odd (Nat.card G)) {g : G} :
    g * g = 1 ↔ g = 1 := by
  refine ⟨fun h => hG.coprime_two_right.pow_left_bijective.1 ?_, fun h => by simp [h]⟩
  simp only [pow_two, h, mul_one]

/-- *In a group of odd order every element has exactly one square root*: squaring is a
bijection, since $`2` is coprime to the order. -/
theorem card_squareRoot_of_odd_card (hG : Odd (Nat.card G)) (x : G) :
    Nat.card {g : G // g * g = x} = 1 := by
  have hbij := hG.coprime_two_right.pow_left_bijective (G := G)
  obtain ⟨g, hg⟩ := hbij.2 x
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext <| hbij.1 <| by simp only [pow_two, a.property, b.property]⟩,
    ⟨⟨g, by rw [← pow_two]; exact hg⟩⟩⟩

/-- A finite group has odd order exactly when squaring is a bijection. -/
theorem odd_card_iff_bijective_sq [Finite G] :
    Odd (Nat.card G) ↔ Function.Bijective (· ^ 2 : G → G) := by
  refine ⟨fun h ↦ (Nat.coprime_two_right.mpr h).pow_left_bijective, fun h ↦ ?_⟩
  refine Nat.not_even_iff_odd.mp fun he ↦ ?_
  -- An element of order two would be a square root of `1` other than `1`.
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 (even_iff_two_dvd.mp he)
  have h1 : g = 1 := h.injective (by simp only [one_pow, ← hg, pow_orderOf_eq_one])
  simp [h1] at hg

/-- If {lean}`π : M →* G` is a surjection from a commutative group onto a finite group on which
squaring is bijective, then {lean}`π` has a right inverse $`c` with $`\prod_g c(g) = 1`. -/
theorem _root_.MonoidHom.exists_rightInverse_prod_eq_one {M : Type*} [CommGroup M] [Fintype G]
    (π : M →* G) (hπ : Function.Surjective π) (hsq : Function.Bijective (· ^ 2 : G → G)) :
    ∃ c : G → M, Function.RightInverse c π ∧ ∏ g, c g = 1 := by
  -- Choose `b g` over `g` and put `c g = b (g²) / b g`; as squaring permutes `G`, the `b (g²)`
  -- have the same product as the `b g`.
  choose b hb using hπ
  refine ⟨fun g ↦ b (g ^ 2) / b g, fun g ↦ by simp [hb, sq], ?_⟩
  rw [Finset.prod_div_distrib, hsq.prod_comp b, div_self']

end TauCeti
