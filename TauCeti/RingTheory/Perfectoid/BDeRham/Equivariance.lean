/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.CompletionEquiv
public import TauCeti.RingTheory.Perfectoid.BDeRham.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivariance of the de Rham completion presentation

When $`\ker(\operatorname{fontaineThetaInvertP}(R, p)) = \operatorname{span}\{\xi\}` is principal,
this file proves that the canonical completion isomorphism {name}`AlgHom.bDeRhamPlusEquiv`, a ring
isomorphism
$`\operatorname{BDeRhamPlus}(R, p) \simeq_{+*} \operatorname{AdicCompletion}(\operatorname{span}\{f(\xi)\}, B)`,
intertwines the functorial action {name}`TauCeti.bDeRhamPlusMap` applied to $`p` and σR with
{name}`AdicCompletion.mapₐ` of any compatible ring endomorphism $`\sigma_B : B \to_{+*} B`
preserving $`\operatorname{span}\{f(\xi)\}`.

## Main results

* {forward}`AlgHom.bDeRhamPlusEquiv_bDeRhamPlusMap`: equivariance of
  {name (full := AlgHom.bDeRhamPlusEquiv)}`bDeRhamPlusEquiv` with respect to
  $`\operatorname{bDeRhamPlusMap}(p, \sigma_R)`.

## Provenance

Adapted to Mathlib's native {name}`BDeRhamPlus` from the source's definition New.Period.actBdRPlus
([src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean][DeRhamPeriods]) in grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), 485–571.
* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque *223* (1994), 59–111.

[DeRhamPeriods]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Ideal WittVector TauCeti

namespace AlgHom

section BDeRhamEquivariance

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] {p : ℕ} [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Algebra A (Localization.Away (p : WittVector p (PreTilt R p)))] [Algebra A B]
  (f : Localization.Away (p : WittVector p (PreTilt R p)) →ₐ[A] B)
  {ξ : Localization.Away (p : WittVector p (PreTilt R p))}
  (hI : RingHom.ker (fontaineThetaInvertP R p) = span {ξ})
  (hsurj : ∀ y : B, ∃ x, f ξ ∣ y - f x)
  (hdvd : ∀ (n : ℕ) (x : Localization.Away (p : WittVector p (PreTilt R p))),
    f ξ ^ n ∣ f x → ξ ^ n ∣ x)

/-- Compatibility of {name}`bDeRhamPlusEquiv` with the functorial action
{lean}`TauCeti.bDeRhamPlusMap p σR` and any compatible endomorphism {lean}`σB : B →+* B` preserving
{lean}`span {f ξ}`. -/
theorem bDeRhamPlusEquiv_bDeRhamPlusMap (σR : R →+* R) (σB : B →+* B)
    (hσB : span {f ξ} ≤ (span {f ξ}).comap σB)
    (hcomm : ∀ x,
      σB (f x) = f (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p σR)) x))
    (z : BDeRhamPlus R p) :
    bDeRhamPlusEquiv f hI hsurj hdvd (bDeRhamPlusMap p σR z) =
      AdicCompletion.mapₐ σB.toIntAlgHom hσB (bDeRhamPlusEquiv f hI hsurj hdvd z) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (RingHom.ker (fontaineThetaInvertP R p)) n z)
  simp only [evalₐ_bDeRhamPlusEquiv, evalₐ_bDeRhamPlusMap,
    AdicCompletion.evalₐ_mapₐ σB.toIntAlgHom hσB, ← hx, fontaineThickeningMap_mk,
    Ideal.quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.toIntAlgHom_apply,
    ← hcomm]

end BDeRhamEquivariance

end AlgHom
