/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Dynamics.Ergodic.Action.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Measure theory on the multiplicative type tag

{forward_lean}`Multiplicative α` is the type $`\alpha` with its addition renamed to multiplication.
Mathlib transports the algebraic and topological structure of $`\alpha` along that renaming, but not
the measurable structure, so an additive group carrying a Haar measure is not usable as a
_multiplicative_ group with a Haar measure. This file supplies the missing transport: the measurable
space, the Borel property, measurability of multiplication, measure-theoretic size conditions, and
left invariance. These transports give the
{name (full := MeasureTheory.Measure.IsHaarMeasure)}`IsHaarMeasure` instance.

Everything here is definitional — {forward_lean}`Multiplicative α` and $`\alpha` are the same type,
with the same topology and the same σ-algebra — so each instance is the corresponding instance on
$`\alpha`, and {name (full := MeasureTheory.Measure.IsMulLeftInvariant)}`Measure.IsMulLeftInvariant`
is {name (full := MeasureTheory.Measure.IsAddLeftInvariant)}`Measure.IsAddLeftInvariant` read
through {name}`Multiplicative.toAdd`. What the instances add is that typeclass search can find them:
a class whose argument is the _type_ {forward_lean}`Multiplicative α` ({name}`MeasurableSpace`,
{name}`BorelSpace`, {name (full := MeasureTheory.Measure.IsMulLeftInvariant)}`IsMulLeftInvariant`)
is keyed on that head symbol and no instance for $`\alpha` will match, and even a class whose only
argument is the measure ({name (full := MeasureTheory.IsProbabilityMeasure)}`IsProbabilityMeasure`,
{name (full := MeasureTheory.IsFiniteMeasureOnCompacts)}`IsFiniteMeasureOnCompacts`,
{name (full := MeasureTheory.Measure.IsOpenPosMeasure)}`IsOpenPosMeasure`) is stated with the
ambient type fixed by the measure's spelling, so it must be restated once the measure is read as a
measure on {forward_lean}`Multiplicative α`.

Only the {name}`Multiplicative` direction is built, because that is the direction a consumer needs:
the representation theory of a group is stated for a multiplicative group, while Mathlib's circle,
the additive circle $`\mathbb{R} / T\mathbb{Z}`, is additive. The {name}`Additive` analogues are
the same one-line transports and are omitted until something asks for them.

## Main definitions

* {forward}`TauCeti.instMeasurableSpaceMultiplicative`: the σ-algebra of
  {forward_lean}`Multiplicative α` is that of $`\alpha`.
* {forward}`TauCeti.instIsMulLeftInvariantMultiplicative`: a left-invariant measure for the addition
  of $`\alpha` is left invariant for the multiplication of {forward_lean}`Multiplicative α`.
* {forward}`TauCeti.instIsHaarMeasureMultiplicative`: an additive Haar measure on $`\alpha` is a
  Haar measure on {forward_lean}`Multiplicative α`.
* {forward}`TauCeti.instMeasurableSMul₂Multiplicative`: a jointly measurable additive action of
  $`\alpha` is a jointly measurable action of {forward_lean}`Multiplicative α`.
* {forward}`TauCeti.instMeasurableConstSMulMultiplicative`: an additive action of $`\alpha` by
  measurable maps is an action of {forward_lean}`Multiplicative α` by measurable maps.
* {forward}`TauCeti.measurePreserving_multiplicative_smul`: {forward_lean}`Multiplicative α`, acting
  on $`\beta` through the additive action of $`\alpha`, preserves every measure invariant under that
  additive action; for instance translations of $`\mathbb{R}`, as the action of
  {lean}`Multiplicative ℝ`, preserve Lebesgue measure.
* {forward}`TauCeti.vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative`,
  {forward}`TauCeti.ergodicVAdd_iff_ergodicSMul_multiplicative`: a measure is invariant,
  respectively ergodic, under the additive action of $`\alpha` exactly when it is under the action
  of {forward_lean}`Multiplicative α`.

## Tags

multiplicative, type tag, Haar measure, measurable space, ergodic
-/

public section

open MeasureTheory

namespace TauCeti

variable {α : Type*}

/-- {lean}`Multiplicative α` carries the σ-algebra of {lean}`α`. -/
instance instMeasurableSpaceMultiplicative [m : MeasurableSpace α] :
    MeasurableSpace (Multiplicative α) := m

/-- {lean}`Multiplicative α` inherits the Borel property, since it has both the topology and the
σ-algebra of {lean}`α`. -/
instance instBorelSpaceMultiplicative [TopologicalSpace α] [MeasurableSpace α] [h : BorelSpace α] :
    BorelSpace (Multiplicative α) := h

/-- Measurable additive translations on {lean}`α` give measurable multiplicative translations on
{lean}`Multiplicative α`. -/
instance [Add α] [MeasurableSpace α] [MeasurableAdd α] : MeasurableMul (Multiplicative α) :=
  ⟨measurable_const_add (M := α), measurable_add_const (M := α)⟩

/-- Jointly measurable addition on {lean}`α` gives jointly measurable multiplication on
{lean}`Multiplicative α`. -/
instance [Add α] [MeasurableSpace α] [MeasurableAdd₂ α] : MeasurableMul₂ (Multiplicative α) :=
  ⟨measurable_add (M := α)⟩

/-- An s-finite measure on {lean}`α` remains s-finite on {lean}`Multiplicative α`. -/
instance [MeasurableSpace α] (μ : Measure α) [h : SFinite μ] :
    SFinite (α := Multiplicative α) μ := h

/-- A probability measure on {lean}`α` is a probability measure on {lean}`Multiplicative α`. -/
instance instIsProbabilityMeasureMultiplicative [MeasurableSpace α] (μ : Measure α)
    [h : IsProbabilityMeasure μ] : IsProbabilityMeasure (α := Multiplicative α) μ := h

/-- A measure finite on the compact sets of {lean}`α` is finite on the compact sets of
{lean}`Multiplicative α`. -/
instance instIsFiniteMeasureOnCompactsMultiplicative [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [h : IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (α := Multiplicative α) μ := h

/-- A measure positive on the nonempty open sets of {lean}`α` is positive on the nonempty open sets
of {lean}`Multiplicative α`. -/
instance instIsOpenPosMeasureMultiplicative [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) [h : μ.IsOpenPosMeasure] :
    Measure.IsOpenPosMeasure (X := Multiplicative α) μ := h

/-- Left invariance for the addition of {lean}`α` *is* left invariance for the multiplication of
{lean}`Multiplicative α`: the two translations are the same map. -/
instance instIsMulLeftInvariantMultiplicative [Add α] [MeasurableSpace α] (μ : Measure α)
    [h : μ.IsAddLeftInvariant] : Measure.IsMulLeftInvariant (G := Multiplicative α) μ :=
  ⟨h.map_add_left_eq_self⟩

/-- *An additive Haar measure is a Haar measure on the multiplicative type tag.* The three
constituents — finiteness on compacts, left invariance, positivity on nonempty opens — are the
instances above; only the assembly into
{name (full := MeasureTheory.Measure.IsHaarMeasure)}`IsHaarMeasure` is new, because a structure
class is not found from its fields by typeclass search. -/
instance instIsHaarMeasureMultiplicative [TopologicalSpace α] [AddGroup α] [MeasurableSpace α]
    (μ : Measure α) [μ.IsAddHaarMeasure] : Measure.IsHaarMeasure (G := Multiplicative α) μ where

/-- A jointly measurable additive action of {lean}`α` on {lean}`β` is a jointly measurable action of
{lean}`Multiplicative α`: {lean}`∀ (a : α) (x : β), Multiplicative.ofAdd a • x = a +ᵥ x`. -/
instance instMeasurableSMul₂Multiplicative {β : Type*} [VAdd α β] [MeasurableSpace α]
    [MeasurableSpace β] [h : MeasurableVAdd₂ α β] : MeasurableSMul₂ (Multiplicative α) β :=
  ⟨h.measurable_vadd⟩

/-- An additive action of {lean}`α` on {lean}`β` by measurable maps is an action of
{lean}`Multiplicative α` by measurable maps:
{lean}`∀ (a : α) (x : β), Multiplicative.ofAdd a • x = a +ᵥ x`. -/
instance instMeasurableConstSMulMultiplicative {β : Type*} [VAdd α β] [MeasurableSpace β]
    [h : MeasurableConstVAdd α β] : MeasurableConstSMul (Multiplicative α) β :=
  ⟨fun g => h.measurable_const_vadd g.toAdd⟩

/-- The action of {lean}`Multiplicative α` on {lean}`β`,
{lean}`∀ (a : α) (x : β), Multiplicative.ofAdd a • x = a +ᵥ x`, preserves every measure invariant
under the additive action of {lean}`α`. With $`\beta = \alpha` this says that translations of an
additive group, read as the action of {lean}`Multiplicative α`, preserve a left-invariant measure.
-/
theorem measurePreserving_multiplicative_smul {β : Type*} [VAdd α β] [MeasurableSpace β]
    [MeasurableConstVAdd α β] (μ : Measure β) [VAddInvariantMeasure α β μ]
    (g : Multiplicative α) : MeasurePreserving (g • · : β → β) μ μ :=
  measurePreserving_vadd g.toAdd μ

/-- A measure is invariant under the additive action of {lean}`α` exactly when it is invariant under
the action of {lean}`Multiplicative α`,
{lean}`∀ (a : α) (x : β), Multiplicative.ofAdd a • x = a +ᵥ x`. -/
theorem vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative {β : Type*} [VAdd α β]
    [MeasurableSpace β] {μ : Measure β} :
    VAddInvariantMeasure α β μ ↔ SMulInvariantMeasure (Multiplicative α) β μ :=
  ⟨fun h => ⟨fun c _ hs => h.measure_preimage_vadd c.toAdd hs⟩,
    fun h => ⟨fun c _ hs => h.measure_preimage_smul (.ofAdd c) hs⟩⟩

/-- A measure is ergodic under the additive action of {lean}`α` exactly when it is ergodic under the
action of {lean}`Multiplicative α`, {lean}`∀ (a : α) (x : β), Multiplicative.ofAdd a • x = a +ᵥ x`.
-/
theorem ergodicVAdd_iff_ergodicSMul_multiplicative {β : Type*} [VAdd α β] [MeasurableSpace β]
    {μ : Measure β} : ErgodicVAdd α β μ ↔ ErgodicSMul (Multiplicative α) β μ := by
  rw [ergodicVAdd_iff, ergodicSMul_iff,
    vaddInvariantMeasure_iff_smulInvariantMeasure_multiplicative]
  exact and_congr_right fun _ => ⟨fun h _ hs hinv => h hs fun c => hinv (.ofAdd c),
    fun h _ hs hinv => h hs fun c => hinv c.toAdd⟩

end TauCeti
