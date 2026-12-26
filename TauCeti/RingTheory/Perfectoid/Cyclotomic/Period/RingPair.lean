/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Period ring pairs

For a perfect ring $`B` of characteristic $`p` with a cyclotomic element $`\varepsilon : B` and Witt
ring $`A_{\mathrm{inf}} = \operatorname{WittVector}(p, B)`, a _period ring pair_ $`(\Lambda, K)`
consists of:

* an $`A_{\mathrm{inf}}`-algebra $`\Lambda` that is $`p`-torsion-free
  ($`\operatorname{IsRegular}(p : \Lambda)`) and $`p`-adically complete
  ({name}`IsAdicComplete` for the ideal $`(p)` of $`\Lambda`), with $`p` dividing the image of
  $`\xi = xi p \varepsilon` in $`\Lambda`;
* a $`\Lambda`-algebra $`K` in which the image of $`\varphi^{-1}(\mu)` is a unit.

The motivating example is $`(O_C, \mathbb{C}_p)` with $`A_{\mathrm{inf}} = W(O_C^\flat) \to O_C`
given by Fontaine's map $`\theta` ({forward}`TauCeti.Perfectoid.IsPeriodRingPair.of_fontaineTheta`,
instantiated for $`({\mathcal{O}_{\mathbb{C}}}_p, \mathbb{C}_p)` in
{module -checked}`TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex`), where
$`\theta(\xi) = 0` and $`\theta(\varphi^{-1}(\mu)) = \zeta - 1 \ne 0` is a unit of $`\mathbb{C}_p`.
On the mod-$`p` reduction $`B \otimes_{A_{\mathrm{inf}}} \Lambda`, whenever $`p` divides the image
of $`\xi` in $`\Lambda`, the class $`\operatorname{constantCoeff}(xi(p, \varepsilon))`
(corresponding to $`p^\flat`) acts as zero
({forward}`TauCeti.Perfectoid.constantCoeff_xi_smul_eq_zero_of_dvd`).

## Main definitions and results

* {forward}`TauCeti.Perfectoid.IsPeriodRingPair`: the period ring pair predicate on $`(\Lambda, K)`
  over $`\operatorname{WittVector}(p, B)` relative to $`\varepsilon : B`.
* {forward}`TauCeti.Perfectoid.map_algebraMap_xi_eq_zero_of_dvd`: if $`p` divides the image of
  $`\xi` in $`\Lambda`, then any ring homomorphism $`f` from $`\Lambda` to $`M` into a ring $`M`
  with $`(p : M) = 0` sends $`\xi` to $`0`.
* {forward}`TauCeti.Perfectoid.constantCoeff_xi_smul_eq_zero_of_dvd`: if $`p` divides the image of
  $`\xi` in $`\Lambda`, then on $`B \otimes_{\operatorname{WittVector}(p, B)} \Lambda` (with
  $`\operatorname{WittVector}(p, B) \to B` given by {name}`WittVector.constantCoeff`),
  $`\operatorname{constantCoeff}(\xi)` annihilates every element.
* {forward}`TauCeti.Perfectoid.IsPeriodRingPair.of_isScalarTower`: pushing
  {forward (full := TauCeti.Perfectoid.IsPeriodRingPair)}`IsPeriodRingPair` forward along a
  $`K`-algebra $`K'` in a scalar tower $`\Lambda \to K \to K'`.
* {forward}`TauCeti.Perfectoid.IsPeriodRingPair.map_algebraMap_xi_eq_zero`,
  {forward}`TauCeti.Perfectoid.IsPeriodRingPair.constantCoeff_xi_smul_eq_zero`: dot-notation
  corollaries for period ring pairs.
* {forward}`TauCeti.Perfectoid.IsPeriodRingPair.of_fontaineTheta`: any $`p`-adically complete domain
  $`A` with $`\neg\operatorname{IsUnit}(p : A)`, Fontaine's map $`\theta : W(A^\flat) \to A`, and a
  field $`K` receiving an injective map from $`A` forms a period ring pair when
  $`(\varepsilon^{1/p})^\sharp` is a primitive $`p`-th root of unity.

## Provenance

Adapted and generalized from the source's period ring pair structure, the source's lemma that $`O_C`
gives a period ring pair, and the source's lemma that $`p^\flat` acts as zero in
[src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients] of grh-lean
(https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open TensorProduct

namespace TauCeti.Perfectoid

/-- A _period ring pair_ $`(\Lambda, K)` over {lean}`WittVector p B` (relative to
$`\varepsilon : B`): {lean}`Λ` is a {lean}`p`-torsion-free, {lean}`p`-adically complete
{lean}`WittVector p B`-algebra in which {lean}`p` divides the image of $`\xi = xi p \varepsilon`,
and {lean}`K` is a {lean}`Λ`-algebra in which the image of $`\varphi^{-1}(\mu)` is a unit. -/
structure IsPeriodRingPair {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p]
    [PerfectRing B p] (ε : B) (Λ : Type*) [CommRing Λ] [Algebra (WittVector p B) Λ]
    (K : Type*) [CommRing K] [Algebra Λ K] : Prop where
  /-- {lean}`p` is regular (a non-zero-divisor) in {lean}`Λ`. -/
  isRegular_natCast : IsRegular (p : Λ)
  /-- {lean}`Λ` is {lean}`p`-adically complete and separated. -/
  isAdicComplete : IsAdicComplete (Ideal.span {(p : Λ)}) Λ
  /-- {lean}`p` divides the image of $`\xi = xi p \varepsilon` in {lean}`Λ`. -/
  dvd_xi : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)
  /-- The image of $`\varphi^{-1}(\mu)` in {lean}`K` is a unit. -/
  isUnit_frobeniusEquiv_symm_mu : IsUnit (algebraMap Λ K
    (algebraMap (WittVector p B) Λ ((WittVector.frobeniusEquiv p B).symm (mu p ε))))

section Divisibility

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  {ε : B} {Λ : Type*} [CommRing Λ] [Algebra (WittVector p B) Λ]

/-- If {lean}`p` divides the image of $`\xi = xi p \varepsilon` in {lean}`Λ`, then for any ring
homomorphism {lean}`f : Λ →+* M` into a ring {lean}`M` in which $`p = 0`, the image of $`\xi`
vanishes. -/
theorem map_algebraMap_xi_eq_zero_of_dvd
    (hdvd : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)) {M : Type*} [CommRing M]
    (f : Λ →+* M) (hpM : (p : M) = 0) :
    f (algebraMap (WittVector p B) Λ (xi p ε)) = 0 := by
  have h : (p : M) ∣ f (algebraMap (WittVector p B) Λ (xi p ε)) := by
    simpa only [map_natCast] using map_dvd f hdvd
  rwa [hpM, zero_dvd_iff] at h

/-- If {lean}`p` divides the image of $`\xi = xi p \varepsilon` in {lean}`Λ`, then on the base
change {lean}`B ⊗[WittVector p B] Λ` (where {lean}`WittVector p B → B` is
{name}`WittVector.constantCoeff`), the constant coefficient of $`\xi` annihilates every element. -/
theorem constantCoeff_xi_smul_eq_zero_of_dvd
    (hdvd : (p : Λ) ∣ algebraMap (WittVector p B) Λ (xi p ε)) [Algebra (WittVector p B) B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (x : B ⊗[WittVector p B] Λ) :
    WittVector.constantCoeff (xi p ε) • x = 0 := by
  have hpT : (p : B ⊗[WittVector p B] Λ) = 0 := by
    have hpB : (p : B) = 0 := CharP.cast_eq_zero B p
    simpa only [map_natCast, map_zero] using
      congrArg (Algebra.TensorProduct.includeLeftRingHom
        (R := WittVector p B) (A := B) (B := Λ)) hpB
  have hzero : algebraMap (WittVector p B) (B ⊗[WittVector p B] Λ) (xi p ε) = 0 := by
    rw [Algebra.TensorProduct.algebraMap_apply']
    exact map_algebraMap_xi_eq_zero_of_dvd hdvd
      (Algebra.TensorProduct.includeRight (R := WittVector p B) (A := B) (B := Λ)).toRingHom hpT
  rw [← hcc, algebraMap_smul B, Algebra.smul_def, hzero, zero_mul]

end Divisibility

namespace IsPeriodRingPair

section General

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [CharP B p] [PerfectRing B p]
  {ε : B} {Λ : Type*} [CommRing Λ] [Algebra (WittVector p B) Λ]
  {K : Type*} [CommRing K] [Algebra Λ K]

/-- Pushing the unit condition forward along a {lean}`K`-algebra {lean}`K'` in a scalar tower
$`\Lambda \to K \to K'` preserves the period ring pair property. -/
theorem of_isScalarTower (h : IsPeriodRingPair ε Λ K) (K' : Type*) [CommRing K'] [Algebra Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] :
    IsPeriodRingPair ε Λ K' where
  isRegular_natCast := h.isRegular_natCast
  isAdicComplete := h.isAdicComplete
  dvd_xi := h.dvd_xi
  isUnit_frobeniusEquiv_symm_mu := by
    rw [IsScalarTower.algebraMap_apply Λ K K']
    exact h.isUnit_frobeniusEquiv_symm_mu.map (algebraMap K K')

/-- For any ring homomorphism {lean}`f : Λ →+* M` into a ring {lean}`M` in which $`p = 0`, the image
of $`\xi = xi p \varepsilon` vanishes. -/
theorem map_algebraMap_xi_eq_zero (h : IsPeriodRingPair ε Λ K) {M : Type*} [CommRing M]
    (f : Λ →+* M) (hpM : (p : M) = 0) :
    f (algebraMap (WittVector p B) Λ (xi p ε)) = 0 :=
  map_algebraMap_xi_eq_zero_of_dvd h.dvd_xi f hpM

/-- On the base change {lean}`B ⊗[WittVector p B] Λ` (where {lean}`WittVector p B → B` is
{name}`WittVector.constantCoeff`), the constant coefficient of $`\xi` annihilates every element. -/
theorem constantCoeff_xi_smul_eq_zero (h : IsPeriodRingPair ε Λ K) [Algebra (WittVector p B) B]
    (hcc : algebraMap (WittVector p B) B = WittVector.constantCoeff)
    (x : B ⊗[WittVector p B] Λ) :
    WittVector.constantCoeff (xi p ε) • x = 0 :=
  constantCoeff_xi_smul_eq_zero_of_dvd h.dvd_xi hcc x

end General

/-- Any {lean}`p`-adically complete domain {lean}`A` with {lean}`¬IsUnit (p : A)`,
$`W(A^\flat)`-algebra structure given by Fontaine's map {lean}`WittVector.fontaineTheta A p`, and a
field {lean}`K` receiving an injective ring homomorphism from {lean}`A` (for example
$`(O_C, \mathbb{C}_p)`) forms a period ring pair whenever the sharp of $`\varepsilon^{1/p}` is a
primitive {lean}`p`-th root of unity. -/
theorem of_fontaineTheta {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (Ideal.span {(p : A)}) A]
    [Algebra (WittVector p (PreTilt A p)) A]
    (hθ : algebraMap (WittVector p (PreTilt A p)) A = WittVector.fontaineTheta A p)
    (ε : PreTilt A p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt A p) p).symm ε)) p)
    (K : Type*) [Field K] [Algebra A K] (hinj : Function.Injective (algebraMap A K)) :
    IsPeriodRingPair ε A K where
  isRegular_natCast := IsRegular.of_ne_zero (have : NeZero p := ⟨hp.out.ne_zero⟩; hε.neZero').out
  isAdicComplete := inferInstance
  dvd_xi := by
    rw [hθ, PreTilt.fontaineTheta_xi_eq_zero ε hε]
    exact dvd_zero _
  isUnit_frobeniusEquiv_symm_mu := by
    rw [hθ, isUnit_iff_ne_zero]
    intro h0
    have hne : WittVector.fontaineTheta A p
        ((WittVector.frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) ≠ 0 :=
      PreTilt.fontaineTheta_frobeniusEquiv_symm_mu_ne_zero ε (hε.ne_one hp.out.one_lt)
    exact hne (hinj (h0.trans (map_zero _).symm))

end IsPeriodRingPair

end TauCeti.Perfectoid
