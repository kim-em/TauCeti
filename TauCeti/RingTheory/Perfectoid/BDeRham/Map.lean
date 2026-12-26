/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of {name}`BDeRhamPlus`

For $`p`-adically complete commutative rings $`R` and $`S` in which $`p` is not a unit, we define
the functorial ring homomorphism {forward}`TauCeti.bDeRhamPlusMap` $`p` $`f` from
{name}`BDeRhamPlus` $`R` $`p` to {name}`BDeRhamPlus` $`S` $`p` induced by a ring homomorphism
$`f` from $`R` to $`S` and establish its compatibility with the infinitesimal Fontaine
thickenings, {forward_lean (ns := TauCeti)}`toBDeRhamPlus`, and
{forward_lean (ns := TauCeti)}`fontaineThetaBDeRhamPlus`.

## Main definitions and results

* {forward}`TauCeti.fontaineThickeningProj_evalₐ`: projecting from {name}`BDeRhamPlus` $`R` $`p` to
  the $`n`-th Fontaine thickening ($`n \ne 0`) and then to $`R[1/p]` recovers
  $`\operatorname{fontaineThetaBDeRhamPlus}(R, p)`.
* {forward}`TauCeti.bDeRhamPlusMap`, {forward}`TauCeti.evalₐ_bDeRhamPlusMap`,
  {forward}`TauCeti.bDeRhamPlusMap_toBDeRhamPlus`, {forward}`TauCeti.bDeRhamPlusMap_id`,
  {forward}`TauCeti.bDeRhamPlusMap_comp`,
  {forward}`TauCeti.fontaineThetaBDeRhamPlus_bDeRhamPlusMap`: functoriality of {name}`BDeRhamPlus`
  and naturality of {forward_lean (ns := TauCeti)}`fontaineThetaBDeRhamPlus`.

## Provenance

Adapted from the source's declaration New.Period.actBdRPlus in
[src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean][DeRhamPeriods] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), generalized to Mathlib's native {name}`BDeRhamPlus`.

[DeRhamPeriods]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal WittVector

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- Projecting an element of {lean}`BDeRhamPlus R p` to the {lean}`n`-th Fontaine thickening
($`n \ne 0`) and then to $`R[1/p]` recovers {lean}`fontaineThetaBDeRhamPlus R p`. -/
@[simp]
theorem fontaineThickeningProj_evalₐ (n : ℕ) (hn : n ≠ 0) (x : BDeRhamPlus R p) :
    fontaineThickeningProj R p n hn
      (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) =
      fontaineThetaBDeRhamPlus R p x := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x)
  have h1 := AdicCompletion.evalₐ_eq_mk_of_le (Nat.one_le_iff_ne_zero.mpr hn) hy.symm
  -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`.
  let x' : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) := x
  let oy : AdicCompletion (RingHom.ker (fontaineThetaInvertP R p))
      (Localization.Away (p : WittVector p (PreTilt R p))) :=
    AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ y
  let oyB : BDeRhamPlus R p := oy
  have hsub : AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 (x' - oy) = 0 := by
    rw [map_sub, h1, AdicCompletion.evalₐ_of, sub_self]
  have hker : x - oyB ∈ RingHom.ker (fontaineThetaBDeRhamPlus R p) := by
    rw [ker_fontaineThetaBDeRhamPlus]
    exact (AdicCompletion.factorₐ_evalₐ_one _ (x' - oy)).symm.trans (by rw [hsub, map_zero])
  rw [RingHom.mem_ker, map_sub, fontaineThetaBDeRhamPlus_of, sub_eq_zero] at hker
  rw [← hy, fontaineThickeningProj_mk, hker]

/-- The functorial ring homomorphism {lean}`BDeRhamPlus R p →+* BDeRhamPlus S p` induced by
{lean}`f : R →+* S`. -/
noncomputable def bDeRhamPlusMap (f : R →+* S) : BDeRhamPlus R p →+* BDeRhamPlus S p :=
  (AdicCompletion.mapₐ
    ({ Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) with
        commutes' := fun z ↦ by simp } :
      Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[ℤ]
        Localization.Away (p : WittVector p (PreTilt S p)))
    (ker_fontaineThetaInvertP_le_comap p f)).toRingHom

@[simp]
theorem evalₐ_bDeRhamPlusMap (f : R →+* S) (n : ℕ) (x : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP S p)) n (bDeRhamPlusMap p f x) =
      fontaineThickeningMap p n f
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x) := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n x)
  exact (AdicCompletion.evalₐ_mapₐ _ _ n x).trans (by
    rw [← hy, Ideal.quotientMap_mk, fontaineThickeningMap_mk])

@[simp]
theorem bDeRhamPlusMap_toBDeRhamPlus (f : R →+* S) (w : WittVector p (PreTilt R p)) :
    bDeRhamPlusMap p f (toBDeRhamPlus R p w) =
      toBDeRhamPlus S p (WittVector.map (PreTilt.map p f) w) := by
  rw [toBDeRhamPlus_eq_of, toBDeRhamPlus_eq_of]
  exact (AdicCompletion.mapₐ_of _ _ _).trans (by simp)

@[simp]
theorem bDeRhamPlusMap_id :
    bDeRhamPlusMap p (RingHom.id R) = RingHom.id (BDeRhamPlus R p) :=
  RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    simp [evalₐ_bDeRhamPlusMap]

/-- {name}`bDeRhamPlusMap` respects composition of ring homomorphisms. -/
theorem bDeRhamPlusMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (g : S →+* T) (f : R →+* S) :
    bDeRhamPlusMap p (g.comp f) = (bDeRhamPlusMap p g).comp (bDeRhamPlusMap p f) :=
  RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
    simp [evalₐ_bDeRhamPlusMap, fontaineThickeningMap_comp]

/-- {name}`fontaineThetaBDeRhamPlus` is natural with respect to {name}`bDeRhamPlusMap`. -/
@[simp]
theorem fontaineThetaBDeRhamPlus_bDeRhamPlusMap (f : R →+* S) (x : BDeRhamPlus R p) :
    fontaineThetaBDeRhamPlus S p (bDeRhamPlusMap p f x) =
      Localization.awayNatCastMap p f (fontaineThetaBDeRhamPlus R p x) := by
  rw [← fontaineThickeningProj_evalₐ p 1 one_ne_zero, evalₐ_bDeRhamPlusMap, ← RingHom.comp_apply,
    fontaineThickeningProj_comp_fontaineThickeningMap, RingHom.comp_apply,
    fontaineThickeningProj_evalₐ]

end TauCeti
