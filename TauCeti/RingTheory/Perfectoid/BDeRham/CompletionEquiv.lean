/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Canonical completion presentation of {name}`BDeRhamPlus`

Given an $`A`-algebra homomorphism $`f \colon W(R^\flat)[1/p] \to B` where
$`\ker(\operatorname{fontaineThetaInvertP}(R, p)) = (\xi)`, such that $`f` is surjective modulo
$`f \xi` and divisibility by $`\xi^n` descends along $`f` for every $`n`, the generic isomorphism
{name}`AdicCompletion.mapEquivOfSpanSingleton` identifies Mathlib's {name}`BDeRhamPlus` of $`R` and
$`p` canonically with the $`(f \xi)`-adic completion
$`\operatorname{AdicCompletion}(\operatorname{span}\{f \xi\}, B)`
({forward}`AlgHom.bDeRhamPlusEquiv`), compatibly with
{name (full := TauCeti.fontaineThetaBDeRhamPlus)}`fontaineThetaBDeRhamPlus`
({forward}`AlgHom.bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus`).

## Main definitions and results

* {forward}`AlgHom.bDeRhamPlusEquiv`: canonical ring isomorphism
  $`\operatorname{BDeRhamPlus}(R, p) \simeq_{+*} \operatorname{AdicCompletion}(\operatorname{span}\{f \xi\}, B)`,
  specializing {name}`AdicCompletion.mapEquivOfSpanSingleton` to
  $`\ker(\operatorname{fontaineThetaInvertP}(R, p)) = \operatorname{span}\{\xi\}`, with
  {forward}`AlgHom.bDeRhamPlusEquiv_apply`, {forward}`AlgHom.evalₐ_bDeRhamPlusEquiv`,
  {forward}`AlgHom.bDeRhamPlusEquiv_of`, and {forward}`AlgHom.bDeRhamPlusEquiv_symm_of`.
* {forward}`AlgHom.bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus`: compatibility with
  $`\operatorname{fontaineThetaBDeRhamPlus}(R, p)`.
* {forward}`AlgHom.bDeRhamPlusEquiv_mem_span_pow_iff` and
  {forward}`AlgHom.evalₐ_bDeRhamPlusEquiv_eq_zero_iff`: preservation of the principal ideal
  filtration $`(\xi)^n` and truncation kernels $`\ker` of {name}`AdicCompletion.evalₐ` at level
  $`n`.
* {forward}`AlgHom.bDeRhamEquiv` ({forward}`AlgHom.bDeRhamEquiv_algebraMap`,
  {forward}`AlgHom.bDeRhamEquiv_symm_algebraMap`): extension of
  {forward (full := AlgHom.bDeRhamPlusEquiv)}`bDeRhamPlusEquiv` after localizing away from $`\xi` to
  Mathlib's {name}`BDeRham` of $`R` and $`p`.

## Provenance

Adapted to Mathlib's native {name}`BDeRhamPlus` from the source's definition New.Period.BdRPlus
([src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean][CrystallineRings]) in
[grh-lean](https://github.com/lsernau/grh-lean) (at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), 485–571.
* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque *223* (1994), 59–111.

[CrystallineRings]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal WittVector TauCeti

namespace AlgHom

section BDeRhamPlusEquiv

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))] [Algebra A B]
  (f : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[A] B)
  {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
  (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
  (hsurj : ∀ y : B, ∃ x, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt R p))),
    f ξ ^ n ∣ f x → ξ ^ n ∣ x)

include hI hsurj hdvd in
/-- Canonical ring isomorphism identifying Mathlib's {lean}`BDeRhamPlus R p` (which is
definitionally
$`\operatorname{AdicCompletion}(\ker(\operatorname{fontaineThetaInvertP}(R, p)), \_)`) with the
{lean}`(f ξ)`-adic completion of {lean}`B` under $`f \colon W(R^\flat)[1/p] \to B` (an $`A`-algebra
homomorphism). -/
noncomputable def bDeRhamPlusEquiv :
    BDeRhamPlus R p ≃+* AdicCompletion (span {f ξ}) B :=
  -- `BDeRhamPlus R p` is definitionally `AdicCompletion (ker (fontaineThetaInvertP R p)) _`.
  (AdicCompletion.mapEquivOfSpanSingleton f hI hsurj hdvd).toRingEquiv

/-- {name}`bDeRhamPlusEquiv` agrees pointwise with {name}`AdicCompletion.mapEquivOfSpanSingleton`.
-/
theorem bDeRhamPlusEquiv_apply (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd z =
      AdicCompletion.mapEquivOfSpanSingleton f hI hsurj hdvd z := by
  unfold bDeRhamPlusEquiv; rfl

/-- {name}`bDeRhamPlusEquiv` intertwines {name}`AdicCompletion.evalₐ` with
{name}`Ideal.quotientMap`. -/
@[simp]
theorem evalₐ_bDeRhamPlusEquiv (n : ℕ) (z : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.quotientMap (span {f ξ} ^ n) f.toRingHom
        ((Ideal.pow_right_mono
          (hI ▸ (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span rfl)) n).trans
          (Ideal.le_comap_pow f.toRingHom n))
        (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z) :=
  AdicCompletion.evalₐ_mapEquivOfSpanSingleton f hI hsurj hdvd n z

/-- {name}`bDeRhamPlusEquiv` intertwines {name}`AdicCompletion.of` along {lean}`f`. -/
@[simp]
theorem bDeRhamPlusEquiv_of (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    bDeRhamPlusEquiv f hI hsurj hdvd
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x) =
      AdicCompletion.of (span {f ξ}) B (f x) :=
  AdicCompletion.mapEquivOfSpanSingleton_of f hI hsurj hdvd x

/-- The inverse of {name}`bDeRhamPlusEquiv` sends $`\operatorname{of}(\_, B, f(x))` back to
{lean}`AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x`. -/
@[simp]
theorem bDeRhamPlusEquiv_symm_of (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    (bDeRhamPlusEquiv f hI hsurj hdvd).symm (AdicCompletion.of (span {f ξ}) B (f x)) =
      AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ x :=
  (bDeRhamPlusEquiv f hI hsurj hdvd).injective (by simp)

/-- Compatibility of {name}`bDeRhamPlusEquiv` with {lean}`fontaineThetaBDeRhamPlus R p`: if $`b : B`
represents {lean}`AdicCompletion.evalOneₐ (span {f ξ}) (bDeRhamPlusEquiv f hI hsurj hdvd z)`, then
{lean}`θB b = fontaineThetaBDeRhamPlus R p z`. -/
theorem bDeRhamPlusEquiv_fontaineThetaBDeRhamPlus (θB : B →+* Localization.Away (p : R))
    (hθ : θB.comp f.toRingHom = fontaineThetaInvertP R p) (z : BDeRhamPlus R p) (b : B)
    (hb : AdicCompletion.evalOneₐ (span {f ξ}) (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.Quotient.mk (span {f ξ}) b) :
    θB b = fontaineThetaBDeRhamPlus R p z := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) 1 z)
  have hmap : AdicCompletion.evalₐ (span {f ξ}) 1 (bDeRhamPlusEquiv f hI hsurj hdvd z) =
      Ideal.Quotient.mk (span {f ξ} ^ 1) (f x) := by
    rw [evalₐ_bDeRhamPlusEquiv, ← hx, Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
  have hbfx : Ideal.Quotient.mk (span {f ξ}) b = Ideal.Quotient.mk (span {f ξ}) (f x) :=
    hb.symm.trans (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hmap)
  have hspan : span {f ξ} ≤ RingHom.ker θB := by
    rw [span_singleton_le_iff_mem, RingHom.mem_ker]
    have h0 : (θB.comp f.toRingHom) ξ = 0 := by
      rw [hθ, ← RingHom.mem_ker, hI]; exact subset_span rfl
    simpa [RingHom.comp_apply] using h0
  have hsub : b - f x ∈ RingHom.ker θB := hspan (Ideal.Quotient.eq.mp hbfx)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hsub
  exact (hsub.trans (RingHom.congr_fun hθ x)).trans
    (fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p z x
      (AdicCompletion.evalOneₐ_eq_mk_of_evalₐ_one hx.symm)).symm

/-- {name}`bDeRhamPlusEquiv` preserves the principal ideal filtration generated by the image of
{lean}`ξ`. -/
theorem bDeRhamPlusEquiv_mem_span_pow_iff (n : ℕ) (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd z ∈
        span {AdicCompletion.of (span {f ξ}) B (f ξ)} ^ n ↔
      z ∈ span (α := BDeRhamPlus R p)
        {AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ} ^ n := by
  let x : BDeRhamPlus R p := AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ
  have hmap : (span {x} ^ n).map (bDeRhamPlusEquiv f hI hsurj hdvd : BDeRhamPlus R p →+* _) =
      span {AdicCompletion.of (span {f ξ}) B (f ξ)} ^ n := by
    rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, RingHom.coe_coe]
    exact congrArg (fun a ↦ span {a} ^ n) (bDeRhamPlusEquiv_of f hI hsurj hdvd ξ)
  rw [← hmap]
  exact Ideal.apply_mem_of_equiv_iff

/-- {name}`bDeRhamPlusEquiv` preserves the {lean}`n`-th truncation kernels $`\ker` of
{name}`AdicCompletion.evalₐ` at level $`n` (hence the canonical adic topology on
{lean}`BDeRhamPlus R p`). -/
theorem evalₐ_bDeRhamPlusEquiv_eq_zero_iff (n : ℕ) (z : BDeRhamPlus R p) :
    AdicCompletion.evalₐ (span {f ξ}) n (bDeRhamPlusEquiv f hI hsurj hdvd z) = 0 ↔
      AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z = 0 := by
  rw [evalₐ_bDeRhamPlusEquiv]
  exact _root_.map_eq_zero_iff _
    (Ideal.quotientMap_pow_bijective f.toRingHom hI hsurj n (hdvd n)).injective

/-- {name}`bDeRhamPlusEquiv` maps
{lean}`Submonoid.powers (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ)` onto
{lean}`Submonoid.powers (AdicCompletion.of (span {f ξ}) B (f ξ))`. -/
theorem map_powers_bDeRhamPlusEquiv :
    (Submonoid.powers (M := BDeRhamPlus R p)
        (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ)).map
        (bDeRhamPlusEquiv f hI hsurj hdvd).toMonoidHom =
      Submonoid.powers (AdicCompletion.of (span {f ξ}) B (f ξ)) :=
  (Submonoid.map_powers (bDeRhamPlusEquiv f hI hsurj hdvd).toMonoidHom
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP R p)) _ ξ : BDeRhamPlus R p)).trans
    (congrArg Submonoid.powers (bDeRhamPlusEquiv_of f hI hsurj hdvd ξ))

include hI hsurj hdvd in
/-- Canonical ring isomorphism extending {name}`bDeRhamPlusEquiv` after localizing away from
{lean}`ξ`, identifying Mathlib's {lean}`BDeRham R p` with
{lean}`Localization.Away (AdicCompletion.of (span {f ξ}) B (f ξ))`. -/
noncomputable def bDeRhamEquiv :
    BDeRham R p ≃+* Localization.Away (AdicCompletion.of (span {f ξ}) B (f ξ)) := by
  letI := isLocalization_away_bDeRham R p hI
  exact IsLocalization.ringEquivOfRingEquiv _ _ (bDeRhamPlusEquiv f hI hsurj hdvd)
    (map_powers_bDeRhamPlusEquiv f hI hsurj hdvd)

/-- {name}`bDeRhamEquiv` extends {name}`bDeRhamPlusEquiv` along
{lean}`algebraMap (BDeRhamPlus R p) (BDeRham R p)`. -/
@[simp]
theorem bDeRhamEquiv_algebraMap (z : BDeRhamPlus R p) :
    bDeRhamEquiv f hI hsurj hdvd (algebraMap (BDeRhamPlus R p) (BDeRham R p) z) =
      algebraMap _ _ (bDeRhamPlusEquiv f hI hsurj hdvd z) := by
  let := isLocalization_away_bDeRham R p hI
  exact IsLocalization.ringEquivOfRingEquiv_eq (map_powers_bDeRhamPlusEquiv f hI hsurj hdvd) z

/-- The inverse of {name}`bDeRhamEquiv` extends {lean}`(bDeRhamPlusEquiv f hI hsurj hdvd).symm`
along {name}`algebraMap`.
-/
@[simp]
theorem bDeRhamEquiv_symm_algebraMap (y : AdicCompletion (span {f ξ}) B) :
    (bDeRhamEquiv f hI hsurj hdvd).symm (algebraMap _ _ y) =
      algebraMap (BDeRhamPlus R p) (BDeRham R p) ((bDeRhamPlusEquiv f hI hsurj hdvd).symm y) := by
  rw [RingEquiv.symm_apply_eq, bDeRhamEquiv_algebraMap, RingEquiv.apply_symm_apply]

end BDeRhamPlusEquiv

end AlgHom
