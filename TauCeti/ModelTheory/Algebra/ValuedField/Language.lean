/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# The language of valued fields

{forward (full := TauCeti.valLang)}`valLang` extends the ring language by a binary divisibility
symbol {forward (full := TauCeti.valDvd)}`valDvd`, as in van den Dries, *Lectures on the model
theory of valued fields*, Definition 3.26. A {name}`ValuationSubring` of a field gives a
{forward}`ValuationSubring.valStructure` on the field, with the usual ring operations and
divisibility by a multiplier in the subring.
-/

public section

namespace TauCeti

open FirstOrder FirstOrder.Language

/-- The extra relation symbols for {forward}`valLang`: a single binary divisibility symbol
{forward (full := TauCeti.ValDvdRel.dvd)}`dvd`. -/
inductive ValDvdRel : ℕ → Type
  | dvd : ValDvdRel 2

/-- The language $`L_{\mathrm{val}}` ({name}`valLang`) of valued fields: {name}`Language.ring` with
a binary divisibility symbol.
-/
abbrev valLang : Language := Language.ring.sum ⟨fun _ => Empty, ValDvdRel⟩

/-- The valuation divisibility symbol of {name}`valLang`, with the divisor in the first argument. -/
abbrev valDvd : valLang.Relations 2 := .inr .dvd

end TauCeti

namespace ValuationSubring

open TauCeti FirstOrder FirstOrder.Language

/-- The {name}`valLang`-structure of a field with valuation subring {lean}`V` interprets
{name}`valDvd` on $`x, y` as the existence of an element $`a \in V` with $`a \cdot x = y`. -/
@[instance_reducible]
def valStructure {K : Type*} [Field K] (V : ValuationSubring K) : valLang.Structure K :=
  @sumStructure Language.ring ⟨fun _ => Empty, ValDvdRel⟩ K
    (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    { RelMap := fun {n} r x => match n, r with | _, .dvd => ∃ a ∈ V, a * x 0 = x 1 }

/-- Along {name}`LHom.sumInl`, {lean}`V.valStructure` expands the usual ring structure on {lean}`K`.
-/
theorem valStructure_isExpansionOn {K : Type*} [Field K] (V : ValuationSubring K) :
    @LHom.IsExpansionOn Language.ring valLang LHom.sumInl K
      (FirstOrder.Ring.compatibleRingOfRing K).toStructure V.valStructure := by
  infer_instance

/-- The ring operations in {lean}`V.valStructure` are those of {name}`Ring.compatibleRingOfRing`. -/
@[simp]
theorem valStructure_funMap {K : Type*} [Field K] (V : ValuationSubring K) {n : ℕ}
    (f : Language.ring.Functions n) :
    @Structure.funMap valLang K V.valStructure n (.inl f) =
      @Structure.funMap Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure n f := by
  exact Eq.refl _

/-- In {lean}`V.valStructure`, the relation {name}`valDvd` holds exactly when a multiplier in
{lean}`V` sends the first argument to the second. -/
theorem valStructure_relMap_valDvd_iff_exists {K : Type*} [Field K] (V : ValuationSubring K)
    (x : Fin 2 → K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd x ↔ ∃ a ∈ V, a * x 0 = x 1 := Iff.rfl

/-- In {lean}`V.valStructure`, one divides {lean}`x` exactly when {lean}`x` belongs to {lean}`V`. -/
@[simp high] -- Apply before `valStructure_relMap_valDvd_iff`.
theorem valStructure_relMap_valDvd_one_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (x : K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd ![1, x] ↔ x ∈ V := by
  rw [valStructure_relMap_valDvd_iff_exists]
  simp

/-- In {lean}`V.valStructure`, valuation divisibility is membership of the quotient in {lean}`V`,
with the extra condition that zero divides only zero. -/
@[simp]
theorem valStructure_relMap_valDvd_iff {K : Type*} [Field K] (V : ValuationSubring K)
    (x : Fin 2 → K) :
    @Structure.RelMap valLang K V.valStructure 2 valDvd x ↔
      (x 0 = 0 → x 1 = 0) ∧ x 1 / x 0 ∈ V := by
  rw [valStructure_relMap_valDvd_iff_exists]
  constructor
  · rintro ⟨a, ha, he⟩
    have hzero : x 0 = 0 → x 1 = 0 := by
      intro hx
      simpa only [hx, mul_zero] using he.symm
    have hmem : x 1 / x 0 ∈ V := by
      by_cases hx : x 0 = 0
      · simpa only [hx, div_zero] using V.zero_mem
      · have hdiv : x 1 / x 0 = a := (div_eq_iff hx).2 he.symm
        exact hdiv ▸ ha
    exact ⟨hzero, hmem⟩
  · rintro ⟨hzero, hmem⟩
    exact ⟨x 1 / x 0, hmem, div_mul_cancel_of_imp hzero⟩

end ValuationSubring
