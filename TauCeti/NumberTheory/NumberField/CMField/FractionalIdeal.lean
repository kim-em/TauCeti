/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.FractionalIdeal.Operations
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.FractionalIdeal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation of fractional ideals of a CM field

For a CM field $`K`, complex conjugation of the ring of integers
({name}`NumberField.IsCMField.ringOfIntegersComplexConj`) transports the fractional ideals of
$`\mathcal{O} K` in $`K` to themselves, through Mathlib's
{name}`FractionalIdeal.ringEquivOfRingEquiv`. The resulting map
$`B \mapsto \operatorname{conj}(B) = \{\operatorname{conj}(x) \mid x \in B\}` is semilinear over
conjugation, not $`\mathcal{O} K`-linear. It is a ring automorphism of the fractional ideals, so
{name}`map_mul`, {name}`map_one`, {name}`map_zero` and {name}`map_inv₀` say that it preserves
products, the unit ideal, the zero ideal and inverses.

## Main definitions

* {forward}`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal` of $`K`: complex conjugation of
  the fractional ideals of a CM field $`K`, as a ring automorphism.

## Main results

* {forward}`TauCeti.NumberField.IsCMField.ringEquivOfRingEquiv_ringOfIntegersComplexConj`: complex
  conjugation of $`\mathcal{O} K` extends to complex conjugation of $`K`.
* {forward}`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_spanSingleton`: the principal
  fractional ideal $`(a)` is sent to $`(\operatorname{conj}(a))`.
* {forward}`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_conjugateFractionalIdeal`:
  conjugation is an involution.
* {forward}`TauCeti.NumberField.IsCMField.mem_conjugateFractionalIdeal_iff`:
  $`x \in \operatorname{conj}(B)` if and only if $`\operatorname{conj}(x) \in B`.
* {forward}`TauCeti.NumberField.IsCMField.conjugateFractionalIdeal_coeIdeal`: on integral ideals,
  conjugation is the image under {name}`NumberField.IsCMField.ringOfIntegersComplexConj`.

## References

* T. Feng, S. Galatius, A. Venkatesh, _The Galois action on symplectic K-theory_,
  Invent. Math. 230 (2022), §4.2.
-/

public section

open NumberField FractionalIdeal
open scoped nonZeroDivisors

namespace TauCeti.NumberField.IsCMField

open _root_.NumberField.IsCMField

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- Complex conjugation of {lean}`𝓞 K`, extended to its fraction field {lean}`K`, is complex
conjugation of {lean}`K`. -/
theorem ringEquivOfRingEquiv_ringOfIntegersComplexConj :
    IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
      (ringOfIntegersComplexConj K).toRingEquiv = (complexConj K).toRingEquiv := by
  have h : (ringOfIntegersComplexConj K).toRingEquiv =
      RingOfIntegers.mapRingEquiv (complexConj K).toRingEquiv :=
    RingEquiv.ext fun _ ↦ RingOfIntegers.ext (by simp)
  rw [h, RingOfIntegers.ringEquivOfRingEquiv_mapRingEquiv]

/-- Complex conjugation of the fractional ideals of a CM field {lean}`K`: the transport of
fractional ideals of {lean}`𝓞 K` in {lean}`K` along complex conjugation of {lean}`𝓞 K`. It sends
$`B` to $`\{\operatorname{conj}(x) \mid x \in B\}`
({forward}`TauCeti.NumberField.IsCMField.mem_conjugateFractionalIdeal_iff`). -/
noncomputable def conjugateFractionalIdeal :
    FractionalIdeal (𝓞 K)⁰ K ≃+* FractionalIdeal (𝓞 K)⁰ K :=
  FractionalIdeal.ringEquivOfRingEquiv K K (ringOfIntegersComplexConj K).toRingEquiv

variable {K}

/-- Conjugation sends the principal fractional ideal $`(a)` to $`(\operatorname{conj}(a))`. -/
@[simp]
theorem conjugateFractionalIdeal_spanSingleton (a : K) :
    conjugateFractionalIdeal K (spanSingleton (𝓞 K)⁰ a) =
      spanSingleton (𝓞 K)⁰ (complexConj K a) := by
  rw [conjugateFractionalIdeal, ringEquivOfRingEquiv_spanSingleton,
    ringEquivOfRingEquiv_ringOfIntegersComplexConj, AlgEquiv.coe_toRingEquiv]

/-- Conjugation of fractional ideals is an involution. -/
@[simp]
theorem conjugateFractionalIdeal_conjugateFractionalIdeal (B : FractionalIdeal (𝓞 K)⁰ K) :
    conjugateFractionalIdeal K (conjugateFractionalIdeal K B) = B := by
  have h : (ringOfIntegersComplexConj K).toRingEquiv.trans
      (ringOfIntegersComplexConj K).toRingEquiv = RingEquiv.refl (𝓞 K) :=
    RingEquiv.ext fun _ ↦ by simp
  rw [conjugateFractionalIdeal, ← ringEquivOfRingEquiv_trans_apply, h, ringEquivOfRingEquiv_refl,
    RingEquiv.refl_apply]

/-- Conjugation of fractional ideals is its own inverse. -/
@[simp]
theorem conjugateFractionalIdeal_symm :
    (conjugateFractionalIdeal K).symm = conjugateFractionalIdeal K :=
  RingEquiv.ext fun B ↦ (conjugateFractionalIdeal K).symm_apply_eq.2
    (conjugateFractionalIdeal_conjugateFractionalIdeal B).symm

/-- Conjugation of fractional ideals preserves and reflects inclusions. -/
@[simp]
theorem conjugateFractionalIdeal_le_conjugateFractionalIdeal_iff
    {I J : FractionalIdeal (𝓞 K)⁰ K} :
    conjugateFractionalIdeal K I ≤ conjugateFractionalIdeal K J ↔ I ≤ J :=
  ringEquivOfRingEquiv_le_ringEquivOfRingEquiv_iff

/-- An element lies in the conjugate of a fractional ideal {lean}`B` if and only if its conjugate
lies in {lean}`B`. -/
@[simp]
theorem mem_conjugateFractionalIdeal_iff {B : FractionalIdeal (𝓞 K)⁰ K} {x : K} :
    x ∈ conjugateFractionalIdeal K B ↔ complexConj K x ∈ B := by
  -- Conjugation is an involution, so the inverse of its extension to `K` is conjugation.
  have hx : (IsFractionRing.ringEquivOfRingEquiv (K := K) (L := K)
      (ringOfIntegersComplexConj K).toRingEquiv).symm x = complexConj K x := by
    rw [RingEquiv.symm_apply_eq, ringEquivOfRingEquiv_ringOfIntegersComplexConj,
      AlgEquiv.coe_toRingEquiv, complexConj_apply_apply]
  rw [conjugateFractionalIdeal, mem_ringEquivOfRingEquiv_iff, hx]

/-- On integral ideals, conjugation of fractional ideals is the image under complex conjugation
of the ring of integers. -/
theorem conjugateFractionalIdeal_coeIdeal (I : Ideal (𝓞 K)) :
    conjugateFractionalIdeal K I = (I.map (ringOfIntegersComplexConj K) : Ideal (𝓞 K)) := by
  rw [conjugateFractionalIdeal, ringEquivOfRingEquiv_coeIdeal, AlgEquiv.toRingEquiv_toRingHom]

end TauCeti.NumberField.IsCMField
