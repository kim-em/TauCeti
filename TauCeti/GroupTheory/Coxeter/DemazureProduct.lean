/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.GroupTheory.Coxeter.Matsumoto
import scripts.DocRoles

set_option doc.verso true

/-!
# The Demazure product of a word

Let $`cs`, of type {name}`CoxeterSystem` over $`M` and $`W`, be a Coxeter system. The *Demazure
product* $`\delta(\omega)` of a word $`\omega = i_1 \cdots i_r` in the simple reflections is the
product of its letters in the _0-Hecke monoid_, where a simple reflection that would shorten the
element is absorbed instead of multiplied:

$`\delta([]) = 1`, and $`\delta(i :: \omega) = \delta(\omega)` if $`s_i` is a left descent of
$`\delta(\omega)`, $`s_i \delta(\omega)` otherwise.

For a reduced word it is the ordinary product $`s_{i_1} \cdots s_{i_r}`. For an arbitrary word,
reduced or not, Demazure showed that the Bott–Samelson variety of the word maps onto the Schubert
variety of $`\delta(\omega)`, and that the composite of the Demazure operators of the letters is the
Demazure operator of $`\delta(\omega)`. This file proves the combinatorial side of both statements;
no variety is constructed here.

The combinatorial content of the first statement is the *subword characterization*:
$`\delta(\omega)` is the greatest element, in the Bruhat order, among the products $`\pi \sigma` of
the subwords $`\sigma` of $`\omega`, and the Bruhat interval below $`\delta(\omega)` consists
exactly of those products
({forward}`CoxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq`). For a reduced word
this is the subword property {name}`CoxeterSystem.bruhatLE_iff_exists_sublist_wordProd_eq`. The
second statement is the universal property of the 0-Hecke monoid: generators of any monoid
satisfying the braid relations and $`f(i) \cdot f(i) = f(i)` have the same product along $`\omega`
as along any reduced word for $`\delta(\omega)`
({forward}`CoxeterSystem.prod_map_eq_of_wordProd_eq_demazureProd`). It extends Matsumoto's theorem
{name}`TauCeti.matsumoto` from reduced words to all words.

## Main definitions

* {forward}`CoxeterSystem.demazureProd`: the Demazure product $`\delta(\omega)` of a word $`\omega`.

## Main results

* {forward}`CoxeterSystem.demazureProd_cons_of_isLeftDescent`,
  {forward}`CoxeterSystem.demazureProd_cons_of_not_isLeftDescent` and their right-hand counterparts
  {forward}`CoxeterSystem.demazureProd_append_singleton_of_isRightDescent`,
  {forward}`CoxeterSystem.demazureProd_append_singleton_of_not_isRightDescent`: the recursion on
  either end.
* {forward}`CoxeterSystem.demazureProd_eq_wordProd_of_isReduced`: on a reduced word,
  $`\delta(\omega) = \pi \omega`.
* {forward}`CoxeterSystem.exists_sublist_isReduced_wordProd_eq_demazureProd`: $`\delta(\omega)` is
  spelled by a reduced subword of $`\omega`; hence {forward}`CoxeterSystem.length_demazureProd_le`,
  and {forward}`CoxeterSystem.length_demazureProd_eq_length_iff`:
  $`\mathcal{l}(\delta(\omega)) = |\omega|` exactly when $`\omega` is reduced.
* {forward}`CoxeterSystem.bruhatLE_demazureProd_of_sublist`: $`\delta` is monotone for the sublist
  order.
* {forward}`CoxeterSystem.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq`: *the subword
  characterization*, $`u \le \delta(\omega)` exactly when some subword of $`\omega` spells $`u`.
* {forward}`CoxeterSystem.demazureProd_reverse`:
  $`\delta(\operatorname{reverse}(\omega)) = \delta(\omega)^{-1}`.
* {forward}`CoxeterSystem.mul_prod_map_eq_of_isLeftDescent`: a 0-Hecke generator $`f(i)` is absorbed
  into the product along a reduced word whose element has $`s_i` as a left descent.
* {forward}`CoxeterSystem.prod_map_eq_of_wordProd_eq_demazureProd`: *the universal property of the
  0-Hecke monoid*.

## References

* M. Demazure, _Désingularisation des variétés de Schubert généralisées_, Ann. Sci. École
  Norm. Sup. (4) 7 (1974).
* A. Knutson, E. Miller, _Subword complexes in Coxeter groups_, Adv. Math. 184 (2004), 161–176,
  Section 3.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "ℓ " => cs.length
local prefix:100 "π " => cs.wordProd

open scoped Classical in
/-- The *Demazure product* of a word {lean}`ω` in the simple reflections: the product of its letters
in the 0-Hecke monoid. Reading the word from the right, a letter $`i` multiplies the product $`w` of
the letters after it on the left by $`s_i`, unless $`s_i` is a left descent of $`w`, in which case
$`w` is kept. -/
noncomputable def demazureProd (ω : List B) : W :=
  ω.foldr (fun i w ↦ if cs.IsLeftDescent w i then w else cs.simple i * w) 1

@[simp]
theorem demazureProd_nil : cs.demazureProd [] = 1 :=
  (rfl)

/-- A letter {lean}`i` is absorbed when $`s_i` is a left descent of the Demazure product of the
rest. -/
@[simp]
theorem demazureProd_cons_of_isLeftDescent {i : B} {ω : List B}
    (h : cs.IsLeftDescent (cs.demazureProd ω) i) :
    cs.demazureProd (i :: ω) = cs.demazureProd ω := by
  classical
  simp only [demazureProd, List.foldr_cons] at h ⊢
  simp [h]

/-- A letter {lean}`i` multiplies on the left when $`s_i` is not a left descent of the Demazure
product of the rest. -/
@[simp]
theorem demazureProd_cons_of_not_isLeftDescent {i : B} {ω : List B}
    (h : ¬cs.IsLeftDescent (cs.demazureProd ω) i) :
    cs.demazureProd (i :: ω) = cs.simple i * cs.demazureProd ω := by
  classical
  simp only [demazureProd, List.foldr_cons] at h ⊢
  simp [h]

@[simp]
theorem demazureProd_singleton (i : B) : cs.demazureProd [i] = cs.simple i := by
  rw [cs.demazureProd_cons_of_not_isLeftDescent (by simpa using cs.not_isLeftDescent_one i),
    demazureProd_nil, mul_one]

/-- The first letter of a word is always a left descent of its Demazure product. -/
theorem isLeftDescent_demazureProd_cons (i : B) (ω : List B) :
    cs.IsLeftDescent (cs.demazureProd (i :: ω)) i := by
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rwa [cs.demazureProd_cons_of_isLeftDescent h]
  · rwa [cs.demazureProd_cons_of_not_isLeftDescent h, cs.isLeftDescent_iff_not_isLeftDescent_mul,
      cs.simple_mul_simple_cancel_left]

/-- A repeated letter is absorbed: $`\delta(i i \omega) = \delta(i \omega)`. -/
@[simp]
theorem demazureProd_cons_cons_self (i : B) (ω : List B) :
    cs.demazureProd (i :: i :: ω) = cs.demazureProd (i :: ω) :=
  cs.demazureProd_cons_of_isLeftDescent (cs.isLeftDescent_demazureProd_cons i ω)

/-- *The Demazure product of a reduced word is its product.* -/
theorem demazureProd_eq_wordProd_of_isReduced {ω : List B} (hω : cs.IsReduced ω) :
    cs.demazureProd ω = π ω := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := by simpa using hω.drop 1
    have h : ¬cs.IsLeftDescent (cs.demazureProd ω) i := by
      rw [ih hω', cs.not_isLeftDescent_iff, ← cs.wordProd_cons, hω.eq, hω'.eq, List.length_cons]
    rw [cs.demazureProd_cons_of_not_isLeftDescent h, ih hω', cs.wordProd_cons]

/-- *The Demazure product is spelled by a reduced subword.* -/
theorem exists_sublist_isReduced_wordProd_eq_demazureProd (ω : List B) :
    ∃ σ : List B, σ.Sublist ω ∧ cs.IsReduced σ ∧ π σ = cs.demazureProd ω := by
  induction ω with
  | nil => exact ⟨[], List.Sublist.slnil, by simp [IsReduced], by simp⟩
  | cons i ω ih =>
    obtain ⟨σ, hσω, hσ, hσprod⟩ := ih
    by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
    · exact ⟨σ, hσω.cons i, hσ, by rw [cs.demazureProd_cons_of_isLeftDescent h, hσprod]⟩
    · refine ⟨i :: σ, hσω.cons_cons i, ?_, by
        rw [cs.demazureProd_cons_of_not_isLeftDescent h, cs.wordProd_cons, hσprod]⟩
      exact cs.isReduced_cons_of_not_isLeftDescent h hσ hσprod

/-- The Demazure product of a word is no longer than the word. -/
theorem length_demazureProd_le (ω : List B) : ℓ (cs.demazureProd ω) ≤ ω.length := by
  obtain ⟨σ, hσω, hσ, hσprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
  rw [← hσprod, hσ.eq]
  exact hσω.length_le

/-- The Demazure product of a word has the length of the word exactly when the word is
reduced. -/
theorem length_demazureProd_eq_length_iff {ω : List B} :
    ℓ (cs.demazureProd ω) = ω.length ↔ cs.IsReduced ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [cs.demazureProd_eq_wordProd_of_isReduced h, h.eq]⟩
  obtain ⟨σ, hσω, hσ, hσprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
  rw [← hσprod, hσ.eq] at h
  rwa [← hσω.eq_of_length h]

/-! ### The Bruhat order -/

/-- Prepending a letter moves the Demazure product up in the Bruhat order. -/
theorem bruhatLE_demazureProd_cons (i : B) (ω : List B) :
    cs.BruhatLE (cs.demazureProd ω) (cs.demazureProd (i :: ω)) := by
  by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
  · rw [cs.demazureProd_cons_of_isLeftDescent h]
  · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
    exact (cs.bruhatStep_simple_mul i (by simp [cs.not_isLeftDescent_iff.mp h])).bruhatLE

/-- *The Demazure product is monotone for the sublist order.* -/
theorem bruhatLE_demazureProd_of_sublist {σ ω : List B} (h : σ.Sublist ω) :
    cs.BruhatLE (cs.demazureProd σ) (cs.demazureProd ω) := by
  induction h with
  | slnil => exact cs.bruhatLE_refl _
  | cons i _ ih => exact ih.trans (cs.bruhatLE_demazureProd_cons i _)
  | @cons_cons σ ω i _ ih =>
    -- `sᵢ` is a left descent of `δ(i ω) ≥ δ(ω) ≥ δ(σ)`, and `δ(i σ)` is `δ(σ)` or `sᵢ δ(σ)`.
    have hle := ih.trans (cs.bruhatLE_demazureProd_cons i ω)
    by_cases h : cs.IsLeftDescent (cs.demazureProd σ) i
    · rwa [cs.demazureProd_cons_of_isLeftDescent h]
    · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
      exact hle.simple_mul_of_isLeftDescent i (cs.isLeftDescent_demazureProd_cons i ω)

/-- The product of a word lies below its Demazure product. -/
theorem bruhatLE_wordProd_demazureProd (ω : List B) :
    cs.BruhatLE (π ω) (cs.demazureProd ω) := by
  induction ω with
  | nil => exact cs.bruhatLE_refl _
  | cons i ω ih =>
    rw [cs.wordProd_cons]
    by_cases h : cs.IsLeftDescent (cs.demazureProd ω) i
    · rw [cs.demazureProd_cons_of_isLeftDescent h]
      exact ih.simple_mul_of_isLeftDescent i h
    · rw [cs.demazureProd_cons_of_not_isLeftDescent h]
      exact ih.simple_mul_of_not_isLeftDescent i h

/-- *The subword characterization of the Demazure product.* An element lies below $`\delta(\omega)`
in the Bruhat order exactly when some subword of {lean}`ω`, reduced or not, spells it. Together with
{name}`CoxeterSystem.exists_sublist_isReduced_wordProd_eq_demazureProd` this says that
$`\delta(\omega)` is the greatest of the products of the subwords of {lean}`ω`. -/
theorem bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq {u : W} {ω : List B} :
    cs.BruhatLE u (cs.demazureProd ω) ↔ ∃ σ : List B, σ.Sublist ω ∧ π σ = u := by
  constructor
  · intro h
    obtain ⟨τ, hτω, hτ, hτprod⟩ := cs.exists_sublist_isReduced_wordProd_eq_demazureProd ω
    obtain ⟨σ, hστ, hσprod⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hτ).mp (hτprod ▸ h)
    exact ⟨σ, hστ.trans hτω, hσprod⟩
  · rintro ⟨σ, hσω, rfl⟩
    exact (cs.bruhatLE_wordProd_demazureProd σ).trans (cs.bruhatLE_demazureProd_of_sublist hσω)

/-- *The Demazure product of the reversed word is the inverse.* -/
@[simp]
theorem demazureProd_reverse (ω : List B) :
    cs.demazureProd ω.reverse = (cs.demazureProd ω)⁻¹ := by
  -- Both sides have the same Bruhat lower set, the inverses of the subword products of `ω`.
  have key (u : W) : cs.BruhatLE u (cs.demazureProd ω.reverse) ↔
      cs.BruhatLE u (cs.demazureProd ω)⁻¹ := by
    rw [cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq, ← cs.bruhatLE_inv_iff, inv_inv,
      cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨σ.reverse, by simpa using hσ.reverse, by simp⟩
    · rintro ⟨σ, hσ, hσprod⟩
      exact ⟨σ.reverse, hσ.reverse, by simp [hσprod]⟩
  exact ((key _).mp (cs.bruhatLE_refl _)).antisymm ((key _).mpr (cs.bruhatLE_refl _))

/-- Appending a letter is prepending it to the reversed word, up to inversion. -/
private theorem demazureProd_append_singleton_eq_inv (ω : List B) (i : B) :
    cs.demazureProd (ω ++ [i]) = (cs.demazureProd (i :: ω.reverse))⁻¹ := by
  rw [← demazureProd_reverse]
  simp

/-- A last letter {lean}`i` is absorbed when $`s_i` is a right descent of the Demazure product of
the rest. -/
@[simp]
theorem demazureProd_append_singleton_of_isRightDescent {i : B} {ω : List B}
    (h : cs.IsRightDescent (cs.demazureProd ω) i) :
    cs.demazureProd (ω ++ [i]) = cs.demazureProd ω := by
  rw [← cs.isLeftDescent_inv_iff, ← demazureProd_reverse] at h
  rw [demazureProd_append_singleton_eq_inv, cs.demazureProd_cons_of_isLeftDescent h]
  simp

/-- A last letter {lean}`i` multiplies on the right when $`s_i` is not a right descent of the
Demazure product of the rest. -/
@[simp]
theorem demazureProd_append_singleton_of_not_isRightDescent {i : B} {ω : List B}
    (h : ¬cs.IsRightDescent (cs.demazureProd ω) i) :
    cs.demazureProd (ω ++ [i]) = cs.demazureProd ω * cs.simple i := by
  rw [← cs.isLeftDescent_inv_iff, ← demazureProd_reverse] at h
  rw [demazureProd_append_singleton_eq_inv, cs.demazureProd_cons_of_not_isLeftDescent h]
  simp

/-! ### The universal property of the 0-Hecke monoid -/

/-- *A 0-Hecke generator absorbs into a product along a word it can start.* Let {lean}`f` assign to
each simple reflection an element of a monoid, satisfying the braid relations, and let
{lean}`f i * f i = f i`. If {lean}`ω` is a reduced word and $`s_i` is a left descent of
$`\pi \omega`, then $`f(i) \cdot f(\omega) = f(\omega)`: some reduced word for $`\pi \omega` starts
with {lean}`i`. -/
theorem mul_prod_map_eq_of_isLeftDescent {G : Type*} [Monoid G] (f : B → G)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    {i : B} (hidem : f i * f i = f i) {ω : List B} (hω : cs.IsReduced ω)
    (hi : cs.IsLeftDescent (π ω) i) : f i * (ω.map f).prod = (ω.map f).prod := by
  obtain ⟨σ, _, h⟩ := cs.exists_isReduced_prod_map_eq_mul_of_isLeftDescent f hbraid hω hi
  rw [h, ← mul_assoc, hidem]

/-- *The universal property of the 0-Hecke monoid.* Let {lean}`f` assign to each simple reflection
an element of a monoid, satisfying the braid relations and $`f(i) \cdot f(i) = f(i)`. Then the
product of {lean}`f` along an arbitrary word {lean}`ω` equals its product along any reduced word
{lean}`σ` for the Demazure product $`\delta(\omega)`. For reduced {lean}`ω` this is Matsumoto's
theorem {name}`TauCeti.matsumoto`. -/
theorem prod_map_eq_of_wordProd_eq_demazureProd {G : Type*} [Monoid G] (f : B → G)
    (hbraid : ∀ i j, ((braidWord M i j).map f).prod = ((braidWord M j i).map f).prod)
    (hidem : ∀ i, f i * f i = f i) {ω σ : List B} (hσ : cs.IsReduced σ)
    (h : π σ = cs.demazureProd ω) : (ω.map f).prod = (σ.map f).prod := by
  induction ω generalizing σ with
  | nil =>
    have hσnil : σ = [] := List.eq_nil_of_length_eq_zero (by
      rw [← hσ.eq, h, demazureProd_nil, length_one])
    simp [hσnil]
  | cons i ω ih =>
    obtain ⟨τ, hτ, hτprod⟩ := cs.exists_isReduced (cs.demazureProd ω)
    rw [List.map_cons, List.prod_cons, ih hτ hτprod.symm]
    by_cases hd : cs.IsLeftDescent (cs.demazureProd ω) i
    · -- `f i` is absorbed into the product along the reduced word `τ` for `δ(ω) = δ(i ω)`.
      rw [cs.demazureProd_cons_of_isLeftDescent hd] at h
      rw [cs.mul_prod_map_eq_of_isLeftDescent f hbraid (hidem i) hτ (hτprod ▸ hd),
        TauCeti.matsumoto cs f hbraid hτ hσ (by rw [h, hτprod])]
    · -- `i :: τ` is a reduced word for `sᵢ δ(ω) = δ(i ω)`.
      rw [cs.demazureProd_cons_of_not_isLeftDescent hd] at h
      have hiτ := cs.isReduced_cons_of_not_isLeftDescent hd hτ hτprod.symm
      rw [← List.prod_cons, ← List.map_cons,
        TauCeti.matsumoto cs f hbraid hiτ hσ (by rw [h, cs.wordProd_cons, hτprod])]

end CoxeterSystem
