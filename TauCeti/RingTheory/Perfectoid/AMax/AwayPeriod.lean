/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm
public import TauCeti.RingTheory.Perfectoid.AMax.Invariants
import scripts.DocRoles

set_option doc.verso true

/-!
# The localization $`B^+_{\max}[1/t]` and its Frobenius

Let $`S` be a perfect ring of characteristic $`p` and $`\varepsilon : S`. Write $`\hat{D}` for the
$`p`-adically completed divided-power envelope of $`(\xi)` in $`W(S)`
({forward_lean (ns := TauCeti.Perfectoid.BMaxAwayPeriod)}`periodPDEnvelopeCompletion`), and
$`B^+_{\mathrm{cris}}` for $`\hat{D}[1/p]`. The period $`t = \log[\varepsilon]` attached to the
supplied $`\varepsilon` is the image $`\operatorname{bCrisPlusPeriod}(p, \varepsilon)` of
$`\operatorname{cyclotomicLogarithm}(p, \varepsilon)` in $`B^+_{\mathrm{cris}}`; its image under
{forward_lean (ns := TauCeti.Perfectoid.BMaxAwayPeriod)}`toBMaxPlus` is the period of $`B^+_{\max}`
= {forward_lean (ns := TauCeti.Perfectoid)}`BMaxPlus p ε`. This file defines the principal
localization $`B^+_{\max}[1/t]` of $`B^+_{\max}` at that image. For $`S` the tilt of
$`\mathcal{O}_{\mathbb{C}_p}` and $`\varepsilon = (1, \zeta_p, \zeta_{p^2}, \ldots)` a compatible
system of primitive $`p`-power roots of unity, it is Colmez's period ring $`B_{\max}`. For other
data it is just the localization (for $`\varepsilon = 1`, $`t = 0` and the ring is zero).

Since $`\varphi(t) = p t` and $`p` is a unit of $`B^+_{\mathrm{cris}}`, the Frobenius image of $`t`
is a unit of $`B^+_{\mathrm{cris}}[1/t]`
({name (full := TauCeti.Perfectoid.isUnit_algebraMap_frobenius_bCrisPlusPeriod)}`isUnit_algebraMap_frobenius_bCrisPlusPeriod`),
so the generic {forward_lean (ns := TauCeti.Perfectoid.BMaxAwayPeriod)}`bMaxAwayFrobenius` extends
Frobenius to $`B^+_{\max}[1/t]` for every $`\varepsilon`. The comparison map
$`B^+_{\mathrm{cris}}[1/t] \to B^+_{\max}[1/t]` and the isomorphism of Frobenius-fixed subrings are
the generic {name}`Localization.awayMap` applied to
{forward_lean (ns := TauCeti.Perfectoid)}`toBMaxPlus p ε`,
{name (full := TauCeti.Perfectoid.bMaxAwayFrobenius_awayMap_toBMaxPlus)}`bMaxAwayFrobenius_awayMap_toBMaxPlus`
and {forward_lean (ns := TauCeti.Perfectoid.BMaxAwayPeriod)}`bMaxAwayFrobeniusEqLocusEquiv` at this
$`t`.

Over the tilt of a $`p`-adically complete domain $`A` in which $`p` is not a unit, if $`\xi`
generates the kernel of Fontaine's map and $`\varepsilon^{1 / p}` does not untilt to $`1`, then $`t`
is a nonzerodivisor of $`B^+_{\max}`, so $`B^+_{\max} \to B^+_{\max}[1/t]` is injective.

## Main definitions

* {forward}`TauCeti.Perfectoid.BMaxAwayPeriod`: the principal localization $`B^+_{\max}[1/t]`.
* {forward}`TauCeti.Perfectoid.BMaxAwayPeriod.frobenius`: the Frobenius endomorphism of
  $`B^+_{\max}[1/t]`.

## Main results

* {forward}`TauCeti.Perfectoid.BMaxAwayPeriod.frobenius_period`: $`\varphi(t) = p t` in
  $`B^+_{\max}[1/t]`.
* {forward}`TauCeti.Perfectoid.BMaxAwayPeriod.algebraMap_injective`:
  $`B^+_{\max} \to B^+_{\max}[1/t]` is injective over the tilt of a $`p`-adically complete domain in
  which $`p` is not a unit, when $`\xi` generates the kernel of Fontaine's map and
  $`\varepsilon^{1 / p}` does not untilt to $`1`.

## Implementation notes

The ring depends on the supplied $`\varepsilon`, like $`\operatorname{AMax}(p, \varepsilon)` and
$`\operatorname{BMaxPlus}(p, \varepsilon)`: it is the localization at the period attached to
$`\varepsilon`. When $`\varepsilon` comes from a basis of the Tate module, this is the localization
at the line of periods spanned by $`t`. Galois actions are not treated here.

## References

* P. Colmez, _Théorie d'Iwasawa des représentations de de Rham d'un corps local_, Ann. of Math.
  *148* (1998), §III.2.
* J.-M. Fontaine, _Le corps des périodes p-adiques_, Astérisque *223* (1994), §§2.3–4.1.

## Provenance

Original formalization built on {module}`TauCeti.RingTheory.Perfectoid.AMax.Invariants` and
{module}`TauCeti.RingTheory.Perfectoid.AMax.CyclotomicLogarithm`.
-/

public section

namespace TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)]

/-- The principal localization $`B^+_{\max}[1/t]` of $`B^+_{\max}` at the period
$`t = \log[\varepsilon]` attached to {lean}`ε`. For {lean}`S` the tilt of
$`\mathcal{O}_{\mathbb{C}_p}` and {lean}`ε` a compatible system of primitive {lean}`p`-power roots
of unity, this is Colmez's period ring $`B_{\max}`.
-/
noncomputable abbrev BMaxAwayPeriod (ε : S) :=
  Localization.Away (toBMaxPlus p ε (bCrisPlusPeriod p ε))

namespace BMaxAwayPeriod

/-- The Frobenius endomorphism of $`B^+_{\max}[1/t]`: the generic {name}`bMaxAwayFrobenius` at the
period $`t`, which extends {name}`BMaxPlus.frobenius`. -/
noncomputable abbrev frobenius (ε : S) : BMaxAwayPeriod p ε →+* BMaxAwayPeriod p ε :=
  bMaxAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)

/-- Frobenius multiplies the period $`t` of $`B^+_{\max}[1/t]` by {lean}`p`. -/
theorem frobenius_period (ε : S) :
    frobenius p ε (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (toBMaxPlus p ε (bCrisPlusPeriod p ε))) =
      p * algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)) := by
  simp

end BMaxAwayPeriod

section Tilt

variable {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))]

/-- Let {lean}`A` be a {lean}`p`-adically complete domain in which {lean}`p` is not a unit. The map
$`B^+_{\max} \to B^+_{\max}[1/t]` is injective when $`\xi` generates the kernel of Fontaine's map
and $`\varepsilon^{1 / p}` does not untilt to $`1`. Regularity of $`\xi` modulo {lean}`p` follows
from these hypotheses ({name}`isSMulRegular_xi`), since the tilt of a domain is a domain. -/
theorem BMaxAwayPeriod.algebraMap_injective [IsDomain A] (ε : PreTilt A p)
    (hker : RingHom.ker (WittVector.fontaineTheta A p) = Ideal.span {xi p ε})
    (hε : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε) ≠ 1) :
    Function.Injective (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)) := by
  have hξ := ε.isSMulRegular_xi_of_untilt_ne_one hε
  have h : toBMaxPlus p ε (bCrisPlusPeriod p ε) ∈ nonZeroDivisors (BMaxPlus p ε) := by
    rw [bCrisPlusPeriod_def]
    exact toBMaxPlus_cyclotomicLogarithm_mem_nonZeroDivisors p ε hξ hker hε
  exact IsLocalization.injective _ (Submonoid.powers_le.mpr h)

end Tilt

end TauCeti.Perfectoid
