/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Torsor
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibres of regular connected covers as deck torsors

For a preconnected covering map with regular deck action, evaluation at any point of a fibre
identifies the deck group with that fibre. This file packages the same fact in the standard
Mathlib language of torsors: the fibre is a principal homogeneous space for the deck group.

Pointed covers and unpointed covers differ by changing a chosen lift of the basepoint, and
regular covers are characterized by transitivity of the deck action on fibres; the torsor
structure keeps track of both.

## Main declarations

* {forward}`TauCeti.Deck.fiberTorsor`: the regular-cover specialization.
* {forward}`TauCeti.Deck.fiber_sdiv_eq_deckEquivFiber_symm`: fibre division is the unique deck
  transformation carrying the second point to the first.
* {forward}`TauCeti.Deck.addActionOfMulEquiv`, {forward}`TauCeti.Deck.fiberAddTorsorOfMulEquiv`: an
  isomorphism $`\operatorname{Multiplicative}(A) \simeq_{*} \operatorname{deck}(p)` makes the
  additive group $`A` act on the total space, and each fibre of a regular preconnected covering an
  $`A`-torsor.
* {forward}`TauCeti.Deck.addActionOfMulEquiv_vadd_eq_self_iff`: on a preconnected covering that
  action is free.
* {forward}`TauCeti.Deck.natCard_fiber_of_mulEquiv`: each fibre of a regular preconnected covering
  then has the cardinality of $`A`.

## References

It specializes the local torsor API in
{module}`TauCeti.AlgebraicTopology.UniversalCover.Deck.Connected.Torsor` using the regular
deck-action API in {module}`TauCeti.AlgebraicTopology.UniversalCover.Deck.Regular.Basic`.
-/

public section

namespace TauCeti

namespace Deck

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B} {b : B}

/-- The fibre of a regular preconnected covering is a torsor for its deck group. -/
@[reducible]
noncomputable def fiberTorsor [PreconnectedSpace E]
    (hp : IsCoveringMap p) (hreg : IsRegular p) (b : B) :
    Torsor (deck p) (p ⁻¹' {b}) := by
  letI := hreg.nonempty_fiber b
  letI := hreg.fiber_isPretransitive b
  exact fiberTorsorOfPretransitive hp b

/-- In the regular-cover fibre torsor, {lean}`(letI := fiberTorsor hp hreg b; e₁ /ₛ e₂)` is the
inverse equivalence from {lean}`e₂` applied to {lean}`e₁`. -/
lemma fiber_sdiv_eq_deckEquivFiber_symm [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hreg : IsRegular p) (e₁ e₂ : p ⁻¹' {b}) :
    letI := fiberTorsor hp hreg b
    e₁ /ₛ e₂ = (deckEquivFiber hp hreg e₂).symm e₁ :=
by
  let := hreg.nonempty_fiber b
  let := hreg.fiber_isPretransitive b
  exact fiber_sdiv_eq_deckEquivFiberOfSurjective_symm hp e₁ e₂

/-- In the regular-cover fibre torsor, the inverse of {name}`deckEquivFiber` computes the quotient
of a point by the chosen base point. -/
@[simp]
lemma deckEquivFiber_symm_eq_sdiv [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hreg : IsRegular p) (e e' : p ⁻¹' {b}) :
    letI := fiberTorsor hp hreg b
    (deckEquivFiber hp hreg e).symm e' = e' /ₛ e := by
  rw [fiber_sdiv_eq_deckEquivFiber_symm hp hreg]

section OfMulEquiv

variable {A : Type*} [AddGroup A]

/-- An isomorphism {lean}`Multiplicative A ≃* deck p` makes the additive group {lean}`A` act on the
total space: $`a` acts by the deck transformation labelled by $`a`. -/
@[reducible]
noncomputable def addActionOfMulEquiv (φ : Multiplicative A ≃* deck p) : AddAction A E :=
  AddAction.compHom E (MonoidHom.toAdditiveRight φ.toMonoidHom)

omit [TopologicalSpace B] in
/-- In {lean}`addActionOfMulEquiv φ`, the element {lean}`a` acts by the deck transformation
{lean}`φ a`. -/
lemma addActionOfMulEquiv_vadd (φ : Multiplicative A ≃* deck p) (a : A) (e : E) :
    letI := addActionOfMulEquiv φ
    a +ᵥ e = (φ (Multiplicative.ofAdd a)).val e :=
  deck.smul_eq_apply (φ (Multiplicative.ofAdd a)) e

omit [TopologicalSpace B] in
/-- The action {lean}`addActionOfMulEquiv φ` preserves the projection. -/
lemma proj_addActionOfMulEquiv_vadd (φ : Multiplicative A ≃* deck p) (a : A) (e : E) :
    letI := addActionOfMulEquiv φ
    p (a +ᵥ e) = p e :=
  deck.proj_smul (φ (Multiplicative.ofAdd a)) e

/-- On a covering map with preconnected total space, the action {lean}`addActionOfMulEquiv φ` is
free: {lean}`a` fixes a point only when $`a = 0`. -/
lemma addActionOfMulEquiv_vadd_eq_self_iff [PreconnectedSpace E] (hp : IsCoveringMap p)
    (φ : Multiplicative A ≃* deck p) (a : A) (e : E) :
    letI := addActionOfMulEquiv φ
    a +ᵥ e = e ↔ a = 0 := by
  let := addActionOfMulEquiv φ
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ zero_vadd A e⟩
  rw [addActionOfMulEquiv_vadd, ← deck.smul_eq_apply] at h
  rw [← ofAdd_eq_one, ← φ.map_eq_one_iff]
  exact eq_of_smul_eq_smul hp _ 1 (h.trans (one_smul _ e).symm)

/-- An isomorphism {lean}`Multiplicative A ≃* deck p` makes each fibre of a regular preconnected
covering a torsor for the additive group {lean}`A`: $`a` acts by the deck transformation labelled by
$`a`, and $`e_1 -_v e_2` is the label of the unique deck transformation carrying $`e_2` to $`e_1`.
-/
@[reducible]
noncomputable def fiberAddTorsorOfMulEquiv [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hreg : IsRegular p) (φ : Multiplicative A ≃* deck p) (b : B) : AddTorsor A (p ⁻¹' {b}) :=
  { AddAction.compHom (p ⁻¹' {b}) (MonoidHom.toAdditiveRight φ.toMonoidHom) with
    vsub e₁ e₂ := Multiplicative.toAdd (φ.symm ((deckEquivFiber hp hreg e₂).symm e₁))
    nonempty := hreg.nonempty_fiber b
    vsub_vadd' e₁ e₂ := by
      simp [AddAction.compHom_vadd_def, -deckEquivFiber_symm_eq_sdiv, deckEquivFiber_symm_smul]
    vadd_vsub' a e := by
      simp [AddAction.compHom_vadd_def, -deckEquivFiber_symm_eq_sdiv,
        deckEquivFiber_symm_apply_smul,
        (Equiv.symm_apply_eq _).2 (deckEquivFiber_one hp hreg e).symm] }

/-- In {name}`fiberAddTorsorOfMulEquiv`, the action on a fibre is the action
{lean}`addActionOfMulEquiv φ` on the total space. -/
lemma coe_fiberAddTorsorOfMulEquiv_vadd [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hreg : IsRegular p) (φ : Multiplicative A ≃* deck p) (a : A) (e : p ⁻¹' {b}) :
    letI := fiberAddTorsorOfMulEquiv hp hreg φ b
    letI := addActionOfMulEquiv φ
    ((a +ᵥ e : p ⁻¹' {b}) : E) = a +ᵥ (e : E) :=
  (deck.fiber_smul_coe (φ (Multiplicative.ofAdd a)) e).trans
    (addActionOfMulEquiv_vadd φ a e.val).symm

/-- In {name}`fiberAddTorsorOfMulEquiv`,
{lean}`(letI := fiberAddTorsorOfMulEquiv hp hreg φ b; e₁ -ᵥ e₂)` labels the deck transformation
carrying {lean}`e₂` to {lean}`e₁`. -/
lemma fiberAddTorsorOfMulEquiv_vsub [PreconnectedSpace E] (hp : IsCoveringMap p)
    (hreg : IsRegular p) (φ : Multiplicative A ≃* deck p) (e₁ e₂ : p ⁻¹' {b}) :
    letI := fiberAddTorsorOfMulEquiv hp hreg φ b
    e₁ -ᵥ e₂ = Multiplicative.toAdd (φ.symm ((deckEquivFiber hp hreg e₂).symm e₁)) :=
  (rfl)

/-- Each fibre of a regular preconnected covering whose deck group is labelled by
{lean}`Multiplicative A ≃* deck p` has the cardinality of {lean}`A`: it is an {lean}`A`-torsor. -/
lemma natCard_fiber_of_mulEquiv [PreconnectedSpace E] (hp : IsCoveringMap p) (hreg : IsRegular p)
    (φ : Multiplicative A ≃* deck p) (b : B) : Nat.card (p ⁻¹' {b}) = Nat.card A := by
  let := fiberAddTorsorOfMulEquiv hp hreg φ b
  obtain ⟨e⟩ := hreg.nonempty_fiber b
  exact Nat.card_congr (Equiv.vaddConst e).symm

end OfMulEquiv

end Deck

end TauCeti
