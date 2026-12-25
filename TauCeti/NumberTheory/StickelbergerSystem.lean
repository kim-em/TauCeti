/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Field.SymmetricEulerFactor
public import TauCeti.Algebra.MonoidAlgebra.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# Abstract Stickelberger systems

A Stickelberger system attaches to each finite set $`Q` of places an element $`\Theta_Q` in a monoid
algebra $`\operatorname{MonoidAlgebra}(O, C(Q))` whose evaluations at characters of modulus $`Q`
change by symmetric Euler factors ({name}`TauCeti.symmetricEulerFactor`) whenever an auxiliary place
$`P` is inserted into $`Q`.

This file provides the purely algebraic core of this formalism, independent of class-group and
$`\mathcal{l}`-adic realizations, using the evaluation map {name}`TauCeti.evalMonoidAlgebra`:

* {forward}`TauCeti.IsStickelbergerSystem`: the predicate that a twisting character $`\vartheta`, a
  list of exponents, and a family $`\Theta_Q` form a Stickelberger system for a base element $`g_0`
  at which $`\vartheta` is nontrivial, with
  {forward}`TauCeti.IsStickelbergerSystem.twistChar_ne_one`, the multi-place norm relation
  {forward}`TauCeti.IsStickelbergerSystem.evalMonoidAlgebra_element_union` and the norm relation at
  one place for the trivial character,
  {forward}`TauCeti.IsStickelbergerSystem.evalMonoidAlgebra_element_singleton`.

The trivial-character evaluations of $`\Theta_Q` lie in the image of {name}`algebraMap` from $`O` to
$`K` by {name}`TauCeti.evalMonoidAlgebra_const_one_mem_range`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/Congruences/Selmer/StickelbergerSystems.lean][StickelbergerSystems]: the source's
Stickelberger system structure and the source's union lemma for group-ring evaluations of
Stickelberger elements.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[StickelbergerSystems]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerSystems.lean
-/

public section

namespace TauCeti

/-- {lean}`IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element`
states that the twisting character {lean}`twistChar : G →* Kˣ`, the integer exponents
{lean}`exponents`, and the family
$`\operatorname{element}(Q) \in \operatorname{MonoidAlgebra}(O, C(Q))` indexed by finite sets $`Q`
of places in {lean}`ι` form an abstract Stickelberger system. Here
$`\operatorname{lift}(Q) : C(Q) \to G` are lifts, {lean}`IsAux` is an auxiliary-set predicate,
{lean}`HasModulus` a character-modulus predicate, $`q : \iota \to K` place parameters,
{lean}`IsFrob` a Frobenius predicate, and $`g_0 : G` a base element at which the twisting character
is nontrivial. -/
structure IsStickelbergerSystem (O : Type*) {ι G K : Type*} [DecidableEq ι] [CommSemiring O]
    [Field K] [Algebra O K] [Monoid G] (C : Finset ι → Type*) (lift : ∀ Q : Finset ι, C Q → G)
    (IsAux : Finset ι → Prop) (HasModulus : Finset ι → (G →* K) → Prop)
    (q : ι → K) (IsFrob : ι → G → Prop) (g₀ : G) (twistChar : G →* Kˣ) (exponents : List ℤ)
    (element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)) : Prop where
  /-- The twisting character is nontrivial at the base element {lean}`g₀`. -/
  twistChar_apply_ne_one : twistChar g₀ ≠ 1
  /-- The trivial character does not vanish at {lean}`element ∅`. -/
  one_element_empty_ne_zero :
    evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅) ≠ 0
  /-- Single-place norm relation: inserting an auxiliary place $`P \notin Q` multiplies evaluations
  at characters of modulus {lean}`Q` by the symmetric Euler factor at a Frobenius element {lean}`φ`
  for {lean}`P`. -/
  evalMonoidAlgebra_element_insert (Q : Finset ι) (P : ι) (hP : P ∉ Q)
    (hQ : IsAux (insert P Q)) (ψ : G →* K) (hψ : HasModulus Q ψ) (φ : G) (hφ : IsFrob P φ) :
    evalMonoidAlgebra (lift (insert P Q)) ψ (element (insert P Q)) =
      evalMonoidAlgebra (lift Q) ψ (element Q) *
        symmetricEulerFactor exponents ((twistChar φ : K) * ψ φ) (q P)

namespace IsStickelbergerSystem

variable {O ι G K : Type*} [DecidableEq ι] [CommSemiring O] [Field K] [Algebra O K] [Monoid G]
  {C : Finset ι → Type*} {lift : ∀ Q : Finset ι, C Q → G}
  {IsAux : Finset ι → Prop} {HasModulus : Finset ι → (G →* K) → Prop}
  {q : ι → K} {IsFrob : ι → G → Prop} {g₀ : G} {twistChar : G →* Kˣ} {exponents : List ℤ}
  {element : ∀ Q : Finset ι, MonoidAlgebra O (C Q)}

/-- The twisting character of a Stickelberger system is nontrivial. -/
theorem twistChar_ne_one
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element) :
    twistChar ≠ 1 := fun h₁ ↦ h.twistChar_apply_ne_one (by simp [h₁])

/-- *Multi-place norm relation.* When {lean}`IsAux` is downward-closed and {lean}`(HasModulus · ψ)`
is upward-closed, inserting a finite set {lean}`I` disjoint from {lean}`Q` with
{lean}`IsAux (Q ∪ I)` multiplies the evaluation at {lean}`ψ` by the product of the symmetric Euler
factors over {lean}`I`.
-/
theorem evalMonoidAlgebra_element_union
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {Q I : Finset ι} {ψ : G →* K}
    (hAux_anti : ∀ {A B : Finset ι}, A ⊆ B → IsAux B → IsAux A)
    (hMod_mono : ∀ {A B : Finset ι}, A ⊆ B → HasModulus A ψ → HasModulus B ψ)
    (hdisj : Disjoint Q I) (haux : IsAux (Q ∪ I)) (hψ : HasModulus Q ψ)
    {φ : ι → G} (hφ : ∀ v ∈ I, IsFrob v (φ v)) :
    evalMonoidAlgebra (lift (Q ∪ I)) ψ (element (Q ∪ I)) =
      evalMonoidAlgebra (lift Q) ψ (element Q) *
        ∏ v ∈ I, symmetricEulerFactor exponents ((twistChar (φ v) : K) * ψ (φ v)) (q v) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.prod_empty, mul_one]
  | insert v I hv ih =>
    obtain ⟨hvQ, hdisj'⟩ := Finset.disjoint_insert_right.1 hdisj
    obtain ⟨hφv, hφ'⟩ := (Finset.forall_mem_insert ..).1 hφ
    rw [Finset.union_insert] at haux ⊢
    have hinsert := h.evalMonoidAlgebra_element_insert (Q ∪ I) v (Finset.notMem_union.2 ⟨hvQ, hv⟩)
      haux ψ (hMod_mono Finset.subset_union_left hψ) (φ v) hφv
    rw [hinsert, Finset.prod_insert hv,
      ih hdisj' (hAux_anti (Finset.subset_insert _ _) haux) hφ', mul_assoc, mul_comm (∏ _ ∈ _, _)]

/-- *Norm relation at one place.* For a place {lean}`P₀` with {lean}`IsAux {P₀}` and Frobenius
element {lean}`φ`, at which the trivial character has modulus {lean}`(∅ : Finset ι)`,
$`1(\Theta_{P_0}) = 1(\Theta_\emptyset) \cdot \operatorname{Eul}(\vartheta(\varphi), q(P_0))`. -/
theorem evalMonoidAlgebra_element_singleton
    (h : IsStickelbergerSystem O C lift IsAux HasModulus q IsFrob g₀ twistChar exponents element)
    {P₀ : ι} {φ : G} (hAux : IsAux {P₀}) (hMod : HasModulus ∅ 1) (hφ : IsFrob P₀ φ) :
    evalMonoidAlgebra (lift {P₀}) (1 : G →* K) (element {P₀}) =
      evalMonoidAlgebra (lift ∅) (1 : G →* K) (element ∅) *
        symmetricEulerFactor exponents (twistChar φ : K) (q P₀) := by
  have h_rel := h.evalMonoidAlgebra_element_insert ∅ P₀ (Finset.notMem_empty P₀)
    (by simpa using hAux) 1 hMod φ hφ
  rwa [MonoidHom.one_apply, mul_one, insert_empty_eq] at h_rel

end IsStickelbergerSystem

end TauCeti
