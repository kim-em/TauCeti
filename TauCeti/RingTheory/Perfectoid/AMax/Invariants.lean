/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.Subring.EqLocus
public import TauCeti.RingTheory.Perfectoid.AMax.ACris
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius-fixed subrings of $`A_{\max}`, $`B^{+}_{\max}`, and their localizations

For a perfect ring $`S` of characteristic $`p` and $`\varepsilon : S`,
{module}`TauCeti.RingTheory.Perfectoid.AMax.ACris` constructs the comparison maps
{name}`TauCeti.Perfectoid.toAMax`, a $`W(S)`-algebra homomorphism
$`A_{\mathrm{cris}} \to A_{\max}`, and {name}`TauCeti.Perfectoid.toBMaxPlus`, a ring homomorphism
$`B_{\mathrm{cris}}^{+} \to B^{+}_{\max}`, together with the Frobenius factorizations
{name}`TauCeti.Perfectoid.frobeniusToACris`, a ring homomorphism
$`A_{\max} \to A_{\mathrm{cris}}`, and {name}`TauCeti.Perfectoid.frobeniusToBCrisPlus`, a ring
homomorphism $`B^{+}_{\max} \to B_{\mathrm{cris}}^{+}`.

Because $`\iota \circ \psi = \varphi_{\max}` and $`\psi \circ \iota = \varphi_{\mathrm{cris}}`,
{name}`RingHom.eqLocusIdEquivOfFactor` identifies the Frobenius-fixed subrings
$`A_{\mathrm{cris}}^{\varphi=1} \simeq_{+*} A_{\max}^{\varphi=1}` and
$`(B_{\mathrm{cris}}^{+})^{\varphi=1} \simeq_{+*} (B^{+}_{\max})^{\varphi=1}` with no injectivity
assumption on {forward_lean (ns := TauCeti.Perfectoid)}`toAMax` or
{forward_lean (ns := TauCeti.Perfectoid)}`toBMaxPlus`.

More generally, for any element $`t \in B_{\mathrm{cris}}^{+}` whose Frobenius image becomes a
unit in {name}`Localization.Away` $`t`, the Frobenius factorization and Frobenius endomorphisms
extend uniquely to {name}`Localization.Away` $`t` and {name}`Localization.Away`
$`\operatorname{toBMaxPlus}(t)` compatibly with the map {name}`Localization.awayMap` along
{name}`TauCeti.Perfectoid.toBMaxPlus`, yielding a ring isomorphism between their Frobenius-fixed
subrings.

## Main definitions and results

* {forward}`TauCeti.Perfectoid.aMaxFrobeniusEqLocusEquiv`,
  {forward}`TauCeti.Perfectoid.coe_aMaxFrobeniusEqLocusEquiv_apply`,
  {forward}`TauCeti.Perfectoid.coe_aMaxFrobeniusEqLocusEquiv_symm_apply`,
  {forward}`TauCeti.Perfectoid.map_aCrisFrobeniusEqLocus_toAMax`:
  $`A_{\mathrm{cris}}^{\varphi=1} \simeq_{+*} A_{\max}^{\varphi=1}` and
  $`\operatorname{toAMax}(A_{\mathrm{cris}}^{\varphi=1}) = A_{\max}^{\varphi=1}`.
* {forward}`TauCeti.Perfectoid.bMaxPlusFrobeniusEqLocusEquiv`,
  {forward}`TauCeti.Perfectoid.coe_bMaxPlusFrobeniusEqLocusEquiv_apply`,
  {forward}`TauCeti.Perfectoid.coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply`,
  {forward}`TauCeti.Perfectoid.map_bCrisPlusFrobeniusEqLocus_toBMaxPlus`:
  $`(B_{\mathrm{cris}}^{+})^{\varphi=1} \simeq_{+*} (B^{+}_{\max})^{\varphi=1}` and
  $`\operatorname{toBMaxPlus}((B_{\mathrm{cris}}^{+})^{\varphi=1}) = (B^{+}_{\max})^{\varphi=1}`.
* {forward}`TauCeti.Perfectoid.frobeniusToBCrisAway`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisAway_algebraMap`,
  {forward}`TauCeti.Perfectoid.bCrisAwayFrobenius`,
  {forward}`TauCeti.Perfectoid.bCrisAwayFrobenius_algebraMap`,
  {forward}`TauCeti.Perfectoid.bMaxAwayFrobenius`,
  {forward}`TauCeti.Perfectoid.bMaxAwayFrobenius_algebraMap`,
  {forward}`TauCeti.Perfectoid.awayMap_toBMaxPlus_comp_frobeniusToBCrisAway`,
  {forward}`TauCeti.Perfectoid.awayMap_toBMaxPlus_frobeniusToBCrisAway`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisAway_comp_awayMap_toBMaxPlus`,
  {forward}`TauCeti.Perfectoid.frobeniusToBCrisAway_awayMap_toBMaxPlus`,
  {forward}`TauCeti.Perfectoid.bMaxAwayFrobenius_awayMap_toBMaxPlus`: localized Frobenius
  factorization on {name}`Localization.Away` $`t` and {name}`Localization.Away`
  $`\operatorname{toBMaxPlus}(t)` compatible with the map {name}`Localization.awayMap` along
  {name}`TauCeti.Perfectoid.toBMaxPlus`.
* {forward}`TauCeti.Perfectoid.bMaxAwayFrobeniusEqLocusEquiv`,
  {forward}`TauCeti.Perfectoid.coe_bMaxAwayFrobeniusEqLocusEquiv_apply`,
  {forward}`TauCeti.Perfectoid.coe_bMaxAwayFrobeniusEqLocusEquiv_symm_apply`,
  {forward}`TauCeti.Perfectoid.map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus`:
  Frobenius-fixed subring isomorphism and image equality between {name}`Localization.Away` $`t` and
  {name}`Localization.Away` $`\operatorname{toBMaxPlus}(t)`.

## References

* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque *223* (1994), §§2.2–2.3.
* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), §III.

## Provenance

Original formalization built on {module}`TauCeti.RingTheory.Perfectoid.AMax.ACris` and
{module}`TauCeti.Algebra.Ring.Subring.EqLocus`.
-/

public section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] (ε : S)

local notation "W" => WittVector p S
local notation "Dhat" => periodPDEnvelopeCompletion p W (xi p ε)
local notation "BCrisPlus" => Localization.Away (p : Dhat)
local notation "φACris" => periodPDEnvelopeCompletion.wittFrobenius p S (xi p ε)
local notation "φBCrisPlus" => Localization.awayNatCastMap p φACris

/-- {name}`toAMax` and {name}`frobeniusToACris` restrict to inverse ring isomorphisms
$`A_{\mathrm{cris}}^{\varphi=1} \simeq_{+*} A_{\max}^{\varphi=1}`. -/
noncomputable def aMaxFrobeniusEqLocusEquiv :
    (φACris).eqLocus (RingHom.id Dhat) ≃+* (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.eqLocusIdEquivOfFactor (frobeniusToACris p ε)
    (RingHom.ext (toAMax_frobeniusToACris p ε)) (RingHom.ext (frobeniusToACris_toAMax p ε))

/-- Coercion of {lean}`aMaxFrobeniusEqLocusEquiv p ε y` to {lean}`AMax p ε` is
{lean}`toAMax p ε y`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_apply (y : (φACris).eqLocus (RingHom.id Dhat)) :
    (aMaxFrobeniusEqLocusEquiv p ε y : AMax p ε) = toAMax p ε y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of {lean}`(aMaxFrobeniusEqLocusEquiv p ε).symm x` to $`A_{\mathrm{cris}}` is
{lean}`frobeniusToACris p ε x`. -/
@[simp]
theorem coe_aMaxFrobeniusEqLocusEquiv_symm_apply
    (x : (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε))) :
    ((aMaxFrobeniusEqLocusEquiv p ε).symm x : Dhat) = frobeniusToACris p ε x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- $`A_{\max}^{\varphi=1} = \operatorname{toAMax}(A_{\mathrm{cris}}^{\varphi=1})`. -/
theorem map_aCrisFrobeniusEqLocus_toAMax :
    ((φACris).eqLocus (RingHom.id Dhat)).map (toAMax p ε : Dhat →+* AMax p ε) =
      (AMax.frobenius p ε).eqLocus (RingHom.id (AMax p ε)) :=
  (toAMax p ε).toRingHom.map_eqLocus_id_eq_of_factor (frobeniusToACris p ε)
    (RingHom.ext (toAMax_frobeniusToACris p ε)) (RingHom.ext (frobeniusToACris_toAMax p ε))

/-- {name}`toBMaxPlus` and {name}`frobeniusToBCrisPlus` restrict to inverse ring isomorphisms
$`(B_{\mathrm{cris}}^{+})^{\varphi=1} \simeq_{+*} (B^{+}_{\max})^{\varphi=1}`. -/
noncomputable def bMaxPlusFrobeniusEqLocusEquiv :
    (φBCrisPlus).eqLocus (RingHom.id BCrisPlus) ≃+*
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).eqLocusIdEquivOfFactor (frobeniusToBCrisPlus p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p ε))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p ε))

/-- Coercion of {lean}`bMaxPlusFrobeniusEqLocusEquiv p ε y` to {lean}`BMaxPlus p ε` is
{lean}`toBMaxPlus p ε y`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_apply (y : (φBCrisPlus).eqLocus (RingHom.id BCrisPlus)) :
    (bMaxPlusFrobeniusEqLocusEquiv p ε y : BMaxPlus p ε) = toBMaxPlus p ε y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of {lean}`(bMaxPlusFrobeniusEqLocusEquiv p ε).symm x` to $`B_{\mathrm{cris}}^{+}` is
{lean}`frobeniusToBCrisPlus p ε x`. -/
@[simp]
theorem coe_bMaxPlusFrobeniusEqLocusEquiv_symm_apply
    (x : (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε))) :
    ((bMaxPlusFrobeniusEqLocusEquiv p ε).symm x : BCrisPlus) = frobeniusToBCrisPlus p ε x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- $`(B^{+}_{\max})^{\varphi=1} = \operatorname{toBMaxPlus}((B_{\mathrm{cris}}^{+})^{\varphi=1})`.
-/
theorem map_bCrisPlusFrobeniusEqLocus_toBMaxPlus :
    ((φBCrisPlus).eqLocus (RingHom.id BCrisPlus)).map (toBMaxPlus p ε) =
      (BMaxPlus.frobenius p ε).eqLocus (RingHom.id (BMaxPlus p ε)) :=
  (toBMaxPlus p ε).map_eqLocus_id_eq_of_factor (frobeniusToBCrisPlus p ε)
    (RingHom.ext (toBMaxPlus_frobeniusToBCrisPlus p ε))
    (RingHom.ext (frobeniusToBCrisPlus_toBMaxPlus p ε))

section Away

/-- Localized Frobenius factorization
{lean}`Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t` whenever the Frobenius image of
{lean}`t` becomes a unit in {lean}`Localization.Away t`. -/
noncomputable def frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away t :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp (frobeniusToBCrisPlus p ε))
    (by simpa only [RingHom.comp_apply, frobeniusToBCrisPlus_toBMaxPlus] using ht)

/-- {name}`frobeniusToBCrisAway` extends {name}`frobeniusToBCrisPlus` along {name}`algebraMap`. -/
@[simp]
theorem frobeniusToBCrisAway_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) (y : BMaxPlus p ε) :
    frobeniusToBCrisAway p ε t ht
        (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t)) y) =
      algebraMap BCrisPlus (Localization.Away t) (frobeniusToBCrisPlus p ε y) :=
  IsLocalization.Away.lift_eq (toBMaxPlus p ε t) _ y

/-- Localized Frobenius endomorphism on {lean}`Localization.Away t`. -/
noncomputable def bCrisAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away t →+* Localization.Away t :=
  IsLocalization.Away.lift t
    (g := (algebraMap BCrisPlus (Localization.Away t)).comp φBCrisPlus) ht

/-- {name}`bCrisAwayFrobenius` extends the Frobenius of $`B_{\mathrm{cris}}^{+}`
along {name}`algebraMap`. -/
@[simp]
theorem bCrisAwayFrobenius_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) (y : BCrisPlus) :
    bCrisAwayFrobenius p ε t ht (algebraMap BCrisPlus (Localization.Away t) y) =
      algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus y) :=
  IsLocalization.Away.lift_eq t _ y

/-- Localized Frobenius endomorphism on {lean}`Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobenius (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    Localization.Away (toBMaxPlus p ε t) →+* Localization.Away (toBMaxPlus p ε t) :=
  IsLocalization.Away.lift (toBMaxPlus p ε t)
    (g := (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))).comp
      (BMaxPlus.frobenius p ε))
    (by
      have hmap := ht.map (Localization.awayMap (toBMaxPlus p ε) t)
      have hcomm :
          Localization.awayMap (toBMaxPlus p ε) t
              (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)) =
            algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
              (BMaxPlus.frobenius p ε (toBMaxPlus p ε t)) := by
        simp [Localization.awayMap, frobenius_toBMaxPlus]
      simpa only [RingHom.comp_apply, hcomm] using hmap)

/-- {name}`bMaxAwayFrobenius` extends {name}`BMaxPlus.frobenius` along {name}`algebraMap`. -/
@[simp]
theorem bMaxAwayFrobenius_algebraMap (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) (y : BMaxPlus p ε) :
    bMaxAwayFrobenius p ε t ht
        (algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t)) y) =
      algebraMap (BMaxPlus p ε) (Localization.Away (toBMaxPlus p ε t))
        (BMaxPlus.frobenius p ε y) :=
  IsLocalization.Away.lift_eq (toBMaxPlus p ε t) _ y

/-- {lean}`⇑(Localization.awayMap (toBMaxPlus p ε) t) ∘ ⇑(frobeniusToBCrisAway p ε t ht)` equals
{lean}`⇑(bMaxAwayFrobenius p ε t ht)`. -/
theorem awayMap_toBMaxPlus_comp_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (Localization.awayMap (toBMaxPlus p ε) t).comp (frobeniusToBCrisAway p ε t ht) =
      bMaxAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε t))
  ext x
  simp [Localization.awayMap]

/-- Element-wise form of {name}`awayMap_toBMaxPlus_comp_frobeniusToBCrisAway`. -/
@[simp]
theorem awayMap_toBMaxPlus_frobeniusToBCrisAway (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (y : Localization.Away (toBMaxPlus p ε t)) :
    Localization.awayMap (toBMaxPlus p ε) t (frobeniusToBCrisAway p ε t ht y) =
      bMaxAwayFrobenius p ε t ht y :=
  RingHom.congr_fun (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht) y

/-- {lean}`⇑(frobeniusToBCrisAway p ε t ht) ∘ ⇑(Localization.awayMap (toBMaxPlus p ε) t)` equals
{lean}`⇑(bCrisAwayFrobenius p ε t ht)`. -/
theorem frobeniusToBCrisAway_comp_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (frobeniusToBCrisAway p ε t ht).comp (Localization.awayMap (toBMaxPlus p ε) t) =
      bCrisAwayFrobenius p ε t ht := by
  apply IsLocalization.ringHom_ext (Submonoid.powers t)
  ext x
  simp [Localization.awayMap]

/-- Element-wise form of {name}`frobeniusToBCrisAway_comp_awayMap_toBMaxPlus`. -/
@[simp]
theorem frobeniusToBCrisAway_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (x : Localization.Away t) :
    frobeniusToBCrisAway p ε t ht (Localization.awayMap (toBMaxPlus p ε) t x) =
      bCrisAwayFrobenius p ε t ht x :=
  RingHom.congr_fun (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht) x

/-- {lean}`Localization.awayMap (toBMaxPlus p ε) t` intertwines {name}`bCrisAwayFrobenius` and
{name}`bMaxAwayFrobenius`. -/
theorem bMaxAwayFrobenius_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (x : Localization.Away t) :
    bMaxAwayFrobenius p ε t ht (Localization.awayMap (toBMaxPlus p ε) t x) =
      Localization.awayMap (toBMaxPlus p ε) t (bCrisAwayFrobenius p ε t ht x) := by
  rw [← frobeniusToBCrisAway_awayMap_toBMaxPlus p ε t ht, awayMap_toBMaxPlus_frobeniusToBCrisAway]

/-- {lean}`Localization.awayMap (toBMaxPlus p ε) t` and {name}`frobeniusToBCrisAway` restrict to
inverse ring isomorphisms between the Frobenius-fixed subrings of {lean}`Localization.Away t` and
{lean}`Localization.Away (toBMaxPlus p ε t)`. -/
noncomputable def bMaxAwayFrobeniusEqLocusEquiv (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t)) ≃+*
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).eqLocusIdEquivOfFactor (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

/-- Coercion of {lean}`bMaxAwayFrobeniusEqLocusEquiv p ε t ht y` to
{lean}`Localization.Away (toBMaxPlus p ε t)` is {lean}`Localization.awayMap (toBMaxPlus p ε) t y`.
-/
theorem coe_bMaxAwayFrobeniusEqLocusEquiv_apply (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (y : (bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))) :
    (bMaxAwayFrobeniusEqLocusEquiv p ε t ht y : Localization.Away (toBMaxPlus p ε t)) =
      Localization.awayMap (toBMaxPlus p ε) t y :=
  RingHom.coe_eqLocusIdEquivOfFactor_apply _ _ _ _ y

/-- Coercion of {lean}`(bMaxAwayFrobeniusEqLocusEquiv p ε t ht).symm x` to
{lean}`Localization.Away t` is {lean}`frobeniusToBCrisAway p ε t ht x`. -/
theorem coe_bMaxAwayFrobeniusEqLocusEquiv_symm_apply (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t)))
    (x : (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t)))) :
    ((bMaxAwayFrobeniusEqLocusEquiv p ε t ht).symm x : Localization.Away t) =
      frobeniusToBCrisAway p ε t ht x :=
  RingHom.coe_eqLocusIdEquivOfFactor_symm_apply _ _ _ _ x

/-- The image of the Frobenius-fixed subring of {lean}`Localization.Away t` under
{lean}`Localization.awayMap (toBMaxPlus p ε) t` equals the Frobenius-fixed subring of
{lean}`Localization.Away (toBMaxPlus p ε t)`. -/
theorem map_bCrisAwayFrobeniusEqLocus_awayMap_toBMaxPlus (t : Localization.Away (p : Dhat))
    (ht : IsUnit (algebraMap BCrisPlus (Localization.Away t) (φBCrisPlus t))) :
    ((bCrisAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away t))).map
        (Localization.awayMap (toBMaxPlus p ε) t) =
      (bMaxAwayFrobenius p ε t ht).eqLocus (RingHom.id (Localization.Away (toBMaxPlus p ε t))) :=
  (Localization.awayMap (toBMaxPlus p ε) t).map_eqLocus_id_eq_of_factor
    (frobeniusToBCrisAway p ε t ht)
    (awayMap_toBMaxPlus_comp_frobeniusToBCrisAway p ε t ht)
    (frobeniusToBCrisAway_comp_awayMap_toBMaxPlus p ε t ht)

end Away

end TauCeti.Perfectoid
