/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain property of the Bruhat order on a parabolic quotient

Let $`cs` (a {name}`CoxeterSystem` for $`M` and $`W`) be a Coxeter system and $`J` a set of simple
indices. The Bruhat order of the parabolic quotient $`W / W_J` is modelled on the minimal coset
representatives, with covering relation {name}`CoxeterSystem.MinimalCosetRepCovBy` and saturated
chains {name}`CoxeterSystem.MinimalCosetRepChain`. This file proves that this order is *graded by
the Coxeter length*:

* if $`y < x` are minimal coset representatives, there is a minimal coset representative $`z` with
  $`y \le z`, a Bruhat edge from $`z` to $`x`, and $`\mathcal{l} z + 1 = \mathcal{l} x` (the *chain
  property*);
* consequently $`y` is covered by $`x` in $`W / W_J` exactly when $`y \le x` and
  $`\mathcal{l} y + 1 = \mathcal{l} x`;
* every saturated chain from $`x` down to $`y` has length $`\mathcal{l} x - \mathcal{l} y`, and such
  a chain exists whenever $`y \le x`.

For $`J = \emptyset` every element is a minimal coset representative, and the first statement is the
chain property of the Bruhat order of $`W` itself.

Saturated chains of $`W / W_\lambda`, for the stabilizer $`W_\lambda` of a dominant weight, carry
the bonds and bond gcds of {module -checked}`TauCeti.LinearAlgebra.RootSystem.Weyl.ChainBond`. The
existence statement says that two comparable cosets are always joined by such a chain, and
gradedness is the starting point for comparing different saturated chains between the same two
cosets.

The proof is by induction on the length of $`x`, removing a left descent $`s(i)` of $`x`. Left
multiplication by $`s(i)` preserves minimal coset representatives when it shortens them
({name}`CoxeterSystem.IsMinimalCosetRep.simple_mul_of_isLeftDescent`), and when it lengthens one it
either preserves minimality or stays in the same coset (Deodhar's lemma,
{name}`CoxeterSystem.IsMinimalCosetRep.simple_mul_or_exists_eq_mul_simple`). The comparisons are
moved along by the left-multiplication forms of the lifting property.

## Main results

* {forward}`CoxeterSystem.IsMinimalCosetRep.exists_bruhatStep_of_bruhatLE`: *the chain property of
  $`W / W_J`*.
* {forward}`CoxeterSystem.BruhatLE.exists_bruhatStep_of_ne`: the chain property of the Bruhat order
  of $`W`.
* {forward}`CoxeterSystem.MinimalCosetRepCovBy.length_add_one_eq` and
  {forward}`CoxeterSystem.minimalCosetRepCovBy_iff`: *a cover of $`W / W_J` raises the length by
  exactly one*, and this characterizes the covers.
* {forward}`CoxeterSystem.minimalCosetRepCovBy_empty_iff`: the covers of the Bruhat order of $`W`
  itself; {forward}`CoxeterSystem.minimalCosetRepCovBy_empty_simple_mul_of_isLeftDescent` gives the
  covers $`s(i) \cdot x \lessdot x` among them.
* {forward}`CoxeterSystem.MinimalCosetRepChain.length_last_add_length`: every saturated chain from
  $`x` down to $`y` has length $`\mathcal{l} x - \mathcal{l} y`.
* {forward}`CoxeterSystem.exists_minimalCosetRepChain`: two comparable minimal coset representatives
  are joined by a saturated chain.
* {forward}`CoxeterSystem.minimalCosetRepCovBy_simple_mul_of_isLeftDescent`,
  {forward}`CoxeterSystem.MinimalCosetRepCovBy.isLeftDescent_of_ne` and
  {forward}`CoxeterSystem.MinimalCosetRepCovBy.simple_mul_of_isLeftDescent`: for a left descent
  $`s(i)` of $`x`, $`s(i) \cdot x \lessdot x`, and every other cover $`z \lessdot x` has the left
  descent $`s(i)` too, with $`s(i) \cdot z \lessdot s(i) \cdot x`.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Sections 2.2 (the chain property) and 2.5 (gradedness of the parabolic quotients).
* V. V. Deodhar, *On some geometric aspects of Bruhat orderings II. The parabolic analogue of
  Kazhdan–Lusztig polynomials*, J. Algebra 111 (1987), 483–506.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {J : Set B}

local prefix:100 "ℓ " => cs.length
local prefix:100 "s " => cs.simple

/-- *The chain property of the parabolic quotient $`W / W_J`.* If $`y < x` are minimal coset
representatives for {lean}`cs.parabolic J`, then some minimal coset representative $`z` with
$`y \le z` is joined to {lean}`x` by a Bruhat edge and is exactly one shorter than {lean}`x`. -/
theorem IsMinimalCosetRep.exists_bruhatStep_of_bruhatLE {y x : W}
    (hy : cs.IsMinimalCosetRep J y) (hx : cs.IsMinimalCosetRep J x) (h : cs.BruhatLE y x)
    (hne : y ≠ x) :
    ∃ z, cs.IsMinimalCosetRep J z ∧ cs.BruhatLE y z ∧ cs.BruhatStep z x ∧ ℓ z + 1 = ℓ x := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ x = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing y x with
  | _ n ih =>
  -- Remove a left descent `s i` of `x ≠ 1`; `s i * x` is the candidate for `z`.
  have hx1 : x ≠ 1 := by
    rintro rfl
    exact hne (cs.bruhatLE_one_iff.mp h)
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hx1
  have hxi := cs.isLeftDescent_iff.mp hi
  have hix := hx.simple_mul_of_isLeftDescent cs hi
  have hstep : cs.BruhatStep (s i * x) x := by
    simpa only [cs.simple_mul_simple_cancel_left] using
      cs.bruhatStep_simple_mul i (w := s i * x) (by rw [cs.simple_mul_simple_cancel_left]; omega)
  by_cases hyi : cs.IsLeftDescent y i
  swap
  · exact ⟨s i * x, hix, h.bruhatLE_simple_mul hyi, hstep, hxi⟩
  -- Otherwise `s i * y < s i * x`, and induction gives `z'` with `s i * y ≤ z'` one below
  -- `s i * x`.
  have hiy := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hyi
  obtain ⟨z, hz, hyz, hzx, hzlen⟩ := ih _ (by omega) (hy.simple_mul_of_isLeftDescent cs hyi) hix
    ((h.simple_mul_of_isLeftDescent i hi).bruhatLE_simple_mul hiy)
    (fun heq ↦ hne (mul_left_cancel heq)) rfl
  by_cases hzi : cs.IsLeftDescent z i
  · -- Then `y ≤ z ≤ s i * x`.
    have hyz' := hyz.simple_mul_of_isLeftDescent i hzi
    rw [cs.simple_mul_simple_cancel_left] at hyz'
    exact ⟨s i * x, hix, hyz'.trans hzx.bruhatLE, hstep, hxi⟩
  -- Otherwise `y ≤ s i * z`, which is one below `x`; apply Deodhar's lemma to `z`.
  have hyz' := hyz.simple_mul_of_not_isLeftDescent i hzi
  rw [cs.simple_mul_simple_cancel_left] at hyz'
  have hizlen := cs.not_isLeftDescent_iff.mp hzi
  rcases hz.simple_mul_or_exists_eq_mul_simple cs i with hiz | ⟨j, hj, hzj⟩
  · -- `s i * z` is a minimal coset representative, joined to `x` by the conjugate reflection.
    obtain ⟨t, ht, hxt, -⟩ := cs.bruhatStep_iff.mp hzx
    refine ⟨s i * z, hiz, hyz',
      cs.bruhatStep_iff.mpr ⟨s i * t * (s i)⁻¹, ht.conj _, ?_, by omega⟩, by omega⟩
    rw [← cs.simple_mul_simple_cancel_left (w := x) i, hxt, cs.inv_simple]
    simp only [mul_assoc, cs.simple_mul_simple_cancel_left]
  · -- `s i * z` lies in the coset of `z`, so already `y ≤ z ≤ s i * x`.
    rw [hzj] at hyz'
    exact ⟨s i * x, hix,
      (hy.bruhatLE_of_bruhatLE_mul cs (cs.simple_mem_parabolic hj) hyz').trans hzx.bruhatLE,
      hstep, hxi⟩

/-- *The chain property of the Bruhat order.* If $`u < w`, then some $`z` with $`u \le z` is joined
to {lean}`w` by a Bruhat edge and is exactly one shorter than {lean}`w`. -/
theorem BruhatLE.exists_bruhatStep_of_ne {u w : W} (h : cs.BruhatLE u w) (hne : u ≠ w) :
    ∃ z, cs.BruhatLE u z ∧ cs.BruhatStep z w ∧ ℓ z + 1 = ℓ w := by
  -- Every element is a minimal coset representative for the trivial parabolic subgroup.
  have hmin (v : W) : cs.IsMinimalCosetRep ∅ v := cs.isMinimalCosetRep_iff.mpr (by simp)
  obtain ⟨z, -, hz⟩ := (hmin u).exists_bruhatStep_of_bruhatLE (hmin w) h hne
  exact ⟨z, hz⟩

/-- *A cover of the parabolic quotient $`W / W_J` raises the length by exactly one.* -/
theorem MinimalCosetRepCovBy.length_add_one_eq {y x : W} (h : cs.MinimalCosetRepCovBy J y x) :
    ℓ y + 1 = ℓ x := by
  obtain ⟨z, hz, hyz, hzx, hzlen⟩ := h.isMinimalCosetRep_left.exists_bruhatStep_of_bruhatLE
    h.isMinimalCosetRep_right h.bruhatLE h.ne
  rcases h.eq_or_eq z hz hyz hzx.bruhatLE with rfl | rfl
  · exact hzlen
  · omega

/-- *The covers of the parabolic quotient $`W / W_J`* are the comparable pairs of minimal coset
representatives whose lengths differ by one. -/
theorem minimalCosetRepCovBy_iff {y x : W} :
    cs.MinimalCosetRepCovBy J y x ↔
      cs.IsMinimalCosetRep J y ∧ cs.IsMinimalCosetRep J x ∧ cs.BruhatLE y x ∧ ℓ y + 1 = ℓ x := by
  refine ⟨fun h ↦ ⟨h.isMinimalCosetRep_left, h.isMinimalCosetRep_right, h.bruhatLE,
    h.length_add_one_eq⟩, fun ⟨hy, hx, h, hlen⟩ ↦ ⟨hy, hx, h, ?_, fun z _ hyz hzx ↦ ?_⟩⟩
  · rintro rfl
    omega
  -- Lengths strictly increase along the order, so nothing lies strictly between `y` and `x`.
  rcases eq_or_ne z y with rfl | hzy
  · exact Or.inl rfl
  rcases eq_or_ne z x with rfl | hzx'
  · exact Or.inr rfl
  have := hyz.length_lt_of_ne hzy.symm
  have := hzx.length_lt_of_ne hzx'
  omega

/-- *The covers of the Bruhat order of {lean}`W`*, the case $`J = \emptyset` of the parabolic
quotient, are the comparable pairs whose lengths differ by one. -/
@[simp]
theorem minimalCosetRepCovBy_empty_iff {y x : W} :
    cs.MinimalCosetRepCovBy ∅ y x ↔ cs.BruhatLE y x ∧ ℓ y + 1 = ℓ x := by
  simp [minimalCosetRepCovBy_iff]

/-- *The parabolic quotient $`W / W_J` is graded by the length.* A saturated chain
$`x_0 \gtrdot x_1 \gtrdot \cdots \gtrdot x_l` of $`W / W_J` has
$`\mathcal{l} x_l + l = \mathcal{l} x_0`; so all saturated chains between the same two elements have
the same length. -/
theorem MinimalCosetRepChain.length_last_add_length (C : cs.MinimalCosetRepChain J) :
    ℓ C.last.val + C.length = ℓ C.head.val := by
  induction C using RelSeries.inductionOn with
  | singleton x => simp
  | cons C x hx ih =>
    have := MinimalCosetRepCovBy.length_add_one_eq (y := C.head.val) (x := x.val) hx
    simp only [RelSeries.last_cons, RelSeries.cons_length, RelSeries.head_cons]
    omega

/-- *Comparable elements of the parabolic quotient $`W / W_J` are joined by a saturated chain.* If
$`y \le x` are minimal coset representatives for {lean}`cs.parabolic J`, there is a saturated chain
of $`W / W_J` from {lean}`x` down to {lean}`y`; its length is $`\mathcal{l} x - \mathcal{l} y`, by
{name}`CoxeterSystem.MinimalCosetRepChain.length_last_add_length`. -/
theorem exists_minimalCosetRepChain {y x : W} (hy : cs.IsMinimalCosetRep J y)
    (hx : cs.IsMinimalCosetRep J x) (h : cs.BruhatLE y x) :
    ∃ C : cs.MinimalCosetRepChain J, C.head = ⟨x, hx⟩ ∧ C.last = ⟨y, hy⟩ := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ x = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  rcases eq_or_ne y x with rfl | hne
  · exact ⟨RelSeries.singleton _ ⟨y, hy⟩, rfl, rfl⟩
  -- Extend a chain from the element `z` one below `x` by the cover `z ⋖ x`.
  obtain ⟨z, hz, hyz, hzx, hzlen⟩ := hy.exists_bruhatStep_of_bruhatLE hx h hne
  obtain ⟨C, hhead, hlast⟩ := ih _ (by omega) hz hyz rfl
  have hcov : cs.MinimalCosetRepCovBy J z x :=
    minimalCosetRepCovBy_iff.mpr ⟨hz, hx, hzx.bruhatLE, hzlen⟩
  exact ⟨C.cons ⟨x, hx⟩ (hhead ▸ hcov), rfl, by rw [RelSeries.last_cons, hlast]⟩

/-! ### Covers and left descents -/

/-- *Removing a left descent gives a cover.* If $`s(i)` is a left descent of a minimal coset
representative {lean}`x`, then $`s(i) \cdot x` is covered by {lean}`x` in $`W / W_J`. -/
theorem minimalCosetRepCovBy_simple_mul_of_isLeftDescent {x : W} (hx : cs.IsMinimalCosetRep J x)
    {i : B} (hi : cs.IsLeftDescent x i) : cs.MinimalCosetRepCovBy J (s i * x) x := by
  have hlen := cs.isLeftDescent_iff.mp hi
  refine minimalCosetRepCovBy_iff.mpr ⟨hx.simple_mul_of_isLeftDescent cs hi, hx, ?_, hlen⟩
  simpa only [cs.simple_mul_simple_cancel_left] using
    (cs.bruhatStep_simple_mul i (w := s i * x)
      (by rw [cs.simple_mul_simple_cancel_left]; omega)).bruhatLE

/-- *Removing a left descent gives a cover of the Bruhat order of {lean}`W`*: if $`s(i)` is a left
descent of {lean}`x`, then $`s(i) \cdot x` is covered by {lean}`x`. This is the case
$`J = \emptyset` of {name}`CoxeterSystem.minimalCosetRepCovBy_simple_mul_of_isLeftDescent`. -/
theorem minimalCosetRepCovBy_empty_simple_mul_of_isLeftDescent {x : W} {i : B}
    (hi : cs.IsLeftDescent x i) : cs.MinimalCosetRepCovBy ∅ (s i * x) x :=
  minimalCosetRepCovBy_simple_mul_of_isLeftDescent (cs.isMinimalCosetRep_empty x) hi

/-- *A left descent of the top of a cover is a left descent of the bottom*, unless the cover is
$`s(i) \cdot x \lessdot x`. If $`z \lessdot x` in $`W / W_J` and $`s(i)` is a left descent of
{lean}`x`, then either $`z = s(i) \cdot x` or $`s(i)` is a left descent of {lean}`z`: otherwise the
lifting property gives $`z \le s(i) \cdot x`, and the two have the same length. -/
theorem MinimalCosetRepCovBy.isLeftDescent_of_ne {z x : W} (h : cs.MinimalCosetRepCovBy J z x)
    {i : B} (hi : cs.IsLeftDescent x i) (hne : z ≠ s i * x) : cs.IsLeftDescent z i := by
  by_contra hz
  have hlt := (h.bruhatLE.bruhatLE_simple_mul hz).length_lt_of_ne hne
  have := cs.isLeftDescent_iff.mp hi
  have := h.length_add_one_eq
  omega

/-- *A common left descent moves a cover down.* If $`z \lessdot x` in $`W / W_J` and $`s(i)` is a
left descent of both, then $`s(i) \cdot z \lessdot s(i) \cdot x`. -/
theorem MinimalCosetRepCovBy.simple_mul_of_isLeftDescent {z x : W}
    (h : cs.MinimalCosetRepCovBy J z x) {i : B} (hz : cs.IsLeftDescent z i)
    (hx : cs.IsLeftDescent x i) : cs.MinimalCosetRepCovBy J (s i * z) (s i * x) := by
  have := cs.isLeftDescent_iff.mp hz
  have := cs.isLeftDescent_iff.mp hx
  have := h.length_add_one_eq
  exact minimalCosetRepCovBy_iff.mpr ⟨h.isMinimalCosetRep_left.simple_mul_of_isLeftDescent cs hz,
    h.isMinimalCosetRep_right.simple_mul_of_isLeftDescent cs hx,
    h.bruhatLE.simple_mul_simple_mul_of_isLeftDescent hz, by omega⟩

end CoxeterSystem
