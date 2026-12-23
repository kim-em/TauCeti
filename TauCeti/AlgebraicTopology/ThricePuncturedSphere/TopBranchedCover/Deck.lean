/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.Deck
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.TopBranchedCover.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Deck groups of topological branched covers of the sphere

Identifies
{forward_lean (ns := TauCeti.TopBranchedCover)}`fun (X : TauCeti.TopBranchedCover n) => deck X.π`
with
{forward_lean (ns := TauCeti.TopBranchedCover)}`fun (X : TauCeti.TopBranchedCover n) => deck X.restrict`
({forward}`TauCeti.TopBranchedCover.deckMulEquivDeckRestrict`) and with the automorphism group of
the monodromy triple of
{forward_lean (ns := TauCeti.TopBranchedCover)}`fun (X : TauCeti.TopBranchedCover n) => X.restrict`
({forward}`TauCeti.TopBranchedCover.deckMulEquivAutomorphismGroup`), defines
{forward (full := TauCeti.TopBranchedCover.IsoClass.natCardDeck)}`IsoClass.natCardDeck` and
{forward (full := TauCeti.TopBranchedCover.IsoClass.IsRegular)}`IsoClass.IsRegular`, and proves
{forward}`TauCeti.TopBranchedCover.isRegular_iff_monodromyTriple`.
-/

public noncomputable section

open Equiv Equiv.Perm Set
open scoped OnePoint

namespace TauCeti.TopBranchedCover

open ThricePuncturedSphere

universe u

variable {n : ℕ} (X : TopBranchedCover.{u} n)

/-- *The deck group of a branched cover is that of its unbranched part*: deck transformations of
{name}`π` restrict to {lean}`X.restrict` and extend uniquely via {name}`Iso.ofRestrict`. -/
def deckMulEquivDeckRestrict : deck X.π ≃* deck X.restrict where
  toFun φ := ⟨(⟨φ.val, congrFun φ.property⟩ : Iso X X).restrict,
    deck.mem_iff.2 (funext (Iso.restrict_restrict _))⟩
  invFun ψ := ⟨(Iso.ofRestrict ψ.val fun z ↦ by
      simpa using congrArg toOnePoint (deck.proj_smul ψ z)).toHomeomorph,
    deck.mem_iff.2 (funext (Iso.π_apply _))⟩
  left_inv _ :=
    Subtype.ext <| congrArg Iso.toHomeomorph <| Iso.restrict_injective (Iso.restrict_ofRestrict _ _)
  right_inv _ := Subtype.ext (Iso.restrict_ofRestrict _ _)
  map_mul' _ _ := Subtype.ext (Homeomorph.ext fun _ ↦ Subtype.ext (by simp))

/-- On the unbranched part, the restriction of a deck transformation is itself. -/
@[simp] theorem coe_deckMulEquivDeckRestrict_apply (φ : deck X.π) (z : X.π ⁻¹' range toOnePoint) :
    ((X.deckMulEquivDeckRestrict φ : X.π ⁻¹' range toOnePoint ≃ₜ X.π ⁻¹' range toOnePoint) z :
      X.Z) = (φ : X.Z ≃ₜ X.Z) z := Iso.coe_restrict_apply _ z

/-- On the unbranched part, the extension of a deck transformation of {lean}`X.restrict` is itself.
-/
@[simp] theorem coe_deckMulEquivDeckRestrict_symm_apply (ψ : deck X.restrict)
    (z : X.π ⁻¹' range toOnePoint) : (X.deckMulEquivDeckRestrict.symm ψ : X.Z ≃ₜ X.Z) z =
      ((ψ : X.π ⁻¹' range toOnePoint ≃ₜ X.π ⁻¹' range toOnePoint) z : X.Z) :=
  Iso.ofRestrict_toHomeomorph_apply_val _ _ z

/-- Deck transformations of {lean}`X.π` act on {lean}`X.restrict ⁻¹' {b}` via
{name}`deckMulEquivDeckRestrict`. -/
instance instMulActionDeckRestrictFiber (b : ThricePuncturedSphere) :
    MulAction (deck X.π) (X.restrict ⁻¹' {b}) :=
  MulAction.compHom _ X.deckMulEquivDeckRestrict.toMonoidHom

/-- On points of {lean}`X.Z`, {lean}`deck X.π` acts on a fibre of {lean}`X.restrict` by evaluation.
-/
@[simp] theorem coe_deck_smul_restrictFiber (b : ThricePuncturedSphere) (φ : deck X.π)
    (z : X.restrict ⁻¹' {b}) : ((φ • z : X.restrict ⁻¹' {b}) : X.Z) = (φ : X.Z ≃ₜ X.Z) z :=
  (congrArg Subtype.val (deck.fiber_smul_coe (X.deckMulEquivDeckRestrict φ) z)).trans
    (X.coe_deckMulEquivDeckRestrict_apply φ z)

/-- Conjugation by an isomorphism of topological branched covers identifies their deck groups. -/
def Iso.deckMulEquiv {X Y : TopBranchedCover.{u} n} (ι : X.Iso Y) : deck X.π ≃* deck Y.π :=
  Deck.conjMulEquiv ι.toHomeomorph ι.π_apply

/-- {lean}`ι.deckMulEquiv` acts by conjugating the underlying homeomorphism by
{lean}`ι.toHomeomorph`. -/
@[simp] theorem Iso.coe_deckMulEquiv_apply {X Y : TopBranchedCover.{u} n} (ι : X.Iso Y)
    (φ : deck X.π) (y : Y.Z) :
    (ι.deckMulEquiv φ : Y.Z ≃ₜ Y.Z) y = ι.toHomeomorph ((φ : X.Z ≃ₜ X.Z) (ι.toHomeomorph.symm y)) :=
  Deck.conjMulEquiv_apply_coe _ _ φ y

/-- The inverse of {name}`Iso.deckMulEquiv` conjugates by {lean}`ι.toHomeomorph.symm`. -/
@[simp] theorem Iso.coe_deckMulEquiv_symm_apply {X Y : TopBranchedCover.{u} n} (ι : X.Iso Y)
    (ψ : deck Y.π) (x : X.Z) : (ι.deckMulEquiv.symm ψ : X.Z ≃ₜ X.Z) x =
      ι.toHomeomorph.symm ((ψ : Y.Z ≃ₜ Y.Z) (ι.toHomeomorph x)) :=
  Deck.conjMulEquiv_symm_apply_coe _ _ ψ x

/-- Isomorphic topological branched covers have deck groups of the same cardinality. -/
theorem Iso.natCard_deck_eq {X Y : TopBranchedCover.{u} n} (ι : X.Iso Y) :
    Nat.card (deck X.π) = Nat.card (deck Y.π) := Nat.card_congr ι.deckMulEquiv.toEquiv

/-- A degree-{lean}`n` topological branched cover is _regular_ when its deck group has order
{lean}`n`. -/
def IsRegular : Prop := Nat.card (deck X.π) = n

/-- Unfold {name}`TopBranchedCover.IsRegular` to {lean}`Nat.card (deck X.π) = n`. -/
theorem isRegular_iff : X.IsRegular ↔ Nat.card (deck X.π) = n := Iff.rfl

/-- Regularity of topological branched covers is invariant under isomorphism. -/
theorem Iso.isRegular_iff {X Y : TopBranchedCover.{u} n} (ι : X.Iso Y) :
    X.IsRegular ↔ Y.IsRegular := by simp only [TopBranchedCover.isRegular_iff, ι.natCard_deck_eq]

/-- The order of the deck group of an isomorphism class of topological branched covers. -/
def IsoClass.natCardDeck : IsoClass.{u} n → ℕ :=
  IsoClass.lift (fun X ↦ Nat.card (deck X.π)) fun _ _ ⟨ι⟩ ↦ ι.natCard_deck_eq

/-- Evaluating {name}`IsoClass.natCardDeck` on {name}`TauCeti.TopBranchedCover.IsoClass` gives
{lean}`Nat.card (deck X.π)`. -/
@[simp] theorem IsoClass.natCardDeck_mk (X : TopBranchedCover.{u} n) :
    (IsoClass.mk X).natCardDeck = Nat.card (deck X.π) := IsoClass.lift_mk _ _ X

/-- Regularity on isomorphism classes of topological branched covers. -/
def IsoClass.IsRegular : IsoClass.{u} n → Prop :=
  IsoClass.lift TopBranchedCover.IsRegular fun _ _ ⟨ι⟩ ↦ propext ι.isRegular_iff

/-- Evaluating {name}`IsoClass.IsRegular` on {name}`TauCeti.TopBranchedCover.IsoClass` recovers
{lean}`X.IsRegular`. -/
@[simp] theorem IsoClass.isRegular_mk (X : TopBranchedCover.{u} n) :
    (IsoClass.mk X).IsRegular ↔ X.IsRegular := of_eq (IsoClass.lift_mk _ _ X)

/-- *The deck group of {lean}`X` is the automorphism group of its monodromy triple.* -/
def deckMulEquivAutomorphismGroup (ν : X.restrict ⁻¹' {basePt} ≃ Fin n) :
    deck X.π ≃* (X.isCoveringMap_restrict.monodromyTriple ν).automorphismGroup :=
  X.deckMulEquivDeckRestrict.trans (X.isCoveringMap_restrict.deckMulEquivAutomorphismGroup ν)

/-- {name}`deckMulEquivAutomorphismGroup` sends {lean}`φ` to the permutation on the numbered fibre
$`1/2`. -/
@[simp] theorem coe_deckMulEquivAutomorphismGroup_apply (ν : X.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : deck X.π) (i : Fin n) :
    (X.deckMulEquivAutomorphismGroup ν φ : Perm (Fin n)) i = ν (φ • ν.symm i) := by
  simp [deckMulEquivAutomorphismGroup]; rfl

/-- The deck transformation attached to {lean}`τ` sends the sheet labelled {lean}`i` to that
labelled $`\tau i`. -/
@[simp] theorem deckMulEquivAutomorphismGroup_symm_smul (ν : X.restrict ⁻¹' {basePt} ≃ Fin n)
    (τ : (X.isCoveringMap_restrict.monodromyTriple ν).automorphismGroup) (i : Fin n) :
    (X.deckMulEquivAutomorphismGroup ν).symm τ • ν.symm i = ν.symm ((τ : Perm (Fin n)) i) := by
  rw [← ν.symm_apply_apply ((X.deckMulEquivAutomorphismGroup ν).symm τ • ν.symm i),
    ← coe_deckMulEquivAutomorphismGroup_apply, MulEquiv.apply_symm_apply]

/-- {lean}`X` is regular if and only if its monodromy triple is regular. -/
theorem isRegular_iff_monodromyTriple (ν : X.restrict ⁻¹' {basePt} ≃ Fin n) :
    X.IsRegular ↔ (X.isCoveringMap_restrict.monodromyTriple ν).IsRegular := by
  rw [isRegular_iff, PermutationTriple.isRegular_iff_card_automorphismGroup,
    and_iff_right (X.isCoveringMap_restrict.isConnected_monodromyTriple ν),
    Nat.card_congr (X.deckMulEquivAutomorphismGroup ν).toEquiv]

end TauCeti.TopBranchedCover
