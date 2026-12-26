/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Perfectoid.BDeRham
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.Etale.Lifting
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinitesimal Fontaine thickenings

For a $`p`-adically complete commutative ring $`R` in which $`p` is not a unit, we define the
$`n`-th infinitesimal Fontaine thickening
$`\operatorname{fontaineThickening}(R, p, n) := W(R^\flat)[1/p] / (\ker \theta[1/p])^n` (giving a
square-zero thickening for $`n = 2`), its projection to $`R[1/p]`, its functoriality in a ring
homomorphism $`f \colon R \to S`, and unique lifting of maps from formally étale algebras.

## Main definitions and results

* {forward}`TauCeti.fontaineThickening`, {forward}`TauCeti.fontaineThickeningProj`,
  {forward}`TauCeti.fontaineThickeningMap`: the $`n`-th thickening, its projection for $`n \ne 0`,
  and its functoriality.
* {forward}`TauCeti.fontaineThickening_ringHom_ext`: extensionality for ring homomorphisms out of
  $`\operatorname{fontaineThickening}(R, p, n)` on Witt vector generators.
* {forward}`TauCeti.fontaineThetaInvertP_algebraMap`, {forward}`TauCeti.fontaineThickeningProj_mk`,
  {forward}`TauCeti.fontaineThickeningProj_algebraMap`,
  {forward}`TauCeti.fontaineThickeningProj_surjective`,
  {forward}`TauCeti.ker_fontaineThickeningProj_pow_eq_bot`,
  {forward}`TauCeti.mul_eq_zero_of_mem_ker_fontaineThickeningProj`: evaluation, surjectivity, kernel
  nilpotency, and square-zero multiplication ($`n = 2`).
* {forward}`TauCeti.fontaineThetaInvertP_natural_comp`,
  {forward}`TauCeti.ker_fontaineThetaInvertP_le_comap`, {forward}`TauCeti.fontaineThickeningMap_mk`,
  {forward}`TauCeti.fontaineThickeningMap_algebraMap`, {forward}`TauCeti.fontaineThickeningMap_id`,
  {forward}`TauCeti.fontaineThickeningMap_comp`,
  {forward}`TauCeti.fontaineThickeningProj_comp_fontaineThickeningMap`,
  {forward}`TauCeti.fontaineThickeningProj_fontaineThickeningMap`: naturality and functoriality on
  Fontaine thickenings.
* {forward}`TauCeti.existsUnique_lift_fontaineThickening`,
  {forward}`TauCeti.fontaineThickeningMap_apply_eq_of_formallyUnramified`: unique lifting from
  formally étale $`A`-algebras and compatibility of maps from formally unramified $`A`-algebras with
  {forward (full := TauCeti.fontaineThickeningMap)}`fontaineThickeningMap`.

## Provenance

Adapted and generalized from the source module New.Variety.PadicTest.Thickening, the source's
thickening projection, its surjectivity lemma, the lemma that its kernel squares to zero, the
square-zero multiplication lemma, the unique lifting lemma for the thickening, the generic-fibre
map, the induced map on thickenings, the compatibility of the projection with that induced map, and
the unique-lifting compatibility lemma for the induced map in grh-lean
(https://github.com/lsernau/grh-lean, commit cf8d57980d503952316f62ee86a46790e7d60e8c,
[src/Lib/PadicComparison/HodgeTate/GenericFibre.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/PadicComparison/HodgeTate/GenericFibre.lean);
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Ideal WittVector

namespace TauCeti

section Basic

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

@[simp]
theorem fontaineThetaInvertP_algebraMap (w : WittVector p (PreTilt R p)) :
    fontaineThetaInvertP R p (algebraMap _ _ w) = algebraMap R _ (fontaineTheta R p w) := by
  simp [fontaineThetaInvertP, Localization.awayLift]

/-- The {lean}`n`-th infinitesimal Fontaine thickening $`W(R^\flat)[1/p] / (\ker \theta[1/p])^n`. -/
abbrev fontaineThickening (n : ℕ) : Type _ :=
  Localization.Away (p : WittVector p (PreTilt R p)) ⧸ RingHom.ker (fontaineThetaInvertP R p) ^ n

/-- Two ring homomorphisms out of {lean}`fontaineThickening R p n` are equal if they agree on the
images of Witt vectors
{lean}`fun w : WittVector p (PreTilt R p) => (Ideal.Quotient.mk _ (algebraMap _ _ w) : fontaineThickening R p n)`.
-/
@[ext high]
theorem fontaineThickening_ringHom_ext {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R] {T : Type*} [Semiring T] {n : ℕ}
    {φ ψ : fontaineThickening R p n →+* T}
    (h : ∀ w : WittVector p (PreTilt R p),
      φ (Ideal.Quotient.mk _ (algebraMap _ _ w)) =
        ψ (Ideal.Quotient.mk _ (algebraMap _ _ w))) :
    φ = ψ := by
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; exact h w

/-- For $`n \ne 0`, the projection $`W(R^\flat)[1/p] / (\ker \theta[1/p])^n \to R[1/p]` of rings. -/
noncomputable def fontaineThickeningProj (n : ℕ) (hn : n ≠ 0) :
    fontaineThickening R p n →+* Localization.Away (p : R) :=
  Ideal.Quotient.lift (RingHom.ker (fontaineThetaInvertP R p) ^ n) (fontaineThetaInvertP R p)
    (Ideal.pow_le_self hn)

@[simp]
theorem fontaineThickeningProj_mk (n : ℕ) (hn : n ≠ 0)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThickeningProj R p n hn (Ideal.Quotient.mk _ x) = fontaineThetaInvertP R p x :=
  Ideal.Quotient.lift_mk _ _ _

@[simp]
theorem fontaineThickeningProj_algebraMap (n : ℕ) (hn : n ≠ 0)
    (w : WittVector p (PreTilt R p)) :
    fontaineThickeningProj R p n hn (algebraMap _ _ w) =
      algebraMap R _ (fontaineTheta R p w) := by
  rw [← Ideal.Quotient.mk_algebraMap, fontaineThickeningProj_mk, fontaineThetaInvertP_algebraMap]

/-- If the ring homomorphism $`\theta[1/p] \colon W(R^\flat)[1/p] \to R[1/p]` is surjective, then
{lean}`fontaineThickeningProj R p n hn` is surjective. -/
theorem fontaineThickeningProj_surjective (n : ℕ) (hn : n ≠ 0)
    (h : Function.Surjective (fontaineThetaInvertP R p)) :
    Function.Surjective (fontaineThickeningProj R p n hn) := fun y ↦
  let ⟨x, hx⟩ := h y; ⟨Ideal.Quotient.mk _ x, hx⟩

/-- The {lean}`n`-th power of the kernel of {lean}`fontaineThickeningProj R p n hn` is zero. -/
theorem ker_fontaineThickeningProj_pow_eq_bot (n : ℕ) (hn : n ≠ 0) :
    RingHom.ker (fontaineThickeningProj R p n hn) ^ n = ⊥ := by
  rw [fontaineThickeningProj, Ideal.ker_quotient_lift, ← Ideal.map_pow, Ideal.map_quotient_self]

/-- In the square-zero thickening ($`n = 2`), the product of any two kernel elements is zero. -/
theorem mul_eq_zero_of_mem_ker_fontaineThickeningProj {a b : fontaineThickening R p 2}
    (ha : a ∈ RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero))
    (hb : b ∈ RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero)) : a * b = 0 := by
  let I := RingHom.ker (fontaineThickeningProj R p 2 two_ne_zero)
  have hsq : I * I = ⊥ :=
    (pow_two I).symm.trans (ker_fontaineThickeningProj_pow_eq_bot R p 2 two_ne_zero)
  exact Ideal.mem_bot.mp (hsq ▸ Ideal.mul_mem_mul ha hb)

end Basic

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]

/-- {name}`fontaineThetaInvertP` is natural with respect to ring homomorphisms {lean}`f : R →+* S`.
-/
theorem fontaineThetaInvertP_natural_comp (f : R →+* S) :
    (fontaineThetaInvertP S p).comp
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))) =
      (Localization.awayNatCastMap p f).comp (fontaineThetaInvertP R p) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (p : WittVector p (PreTilt R p)))
  ext w; simp [WittVector.theta_natural]

/-- The kernel of {lean}`fontaineThetaInvertP R p` maps into the kernel of
{lean}`fontaineThetaInvertP S p` under
$`\operatorname{awayNatCastMap}(p, \operatorname{map}(\operatorname{map}(p, f)))`. -/
theorem ker_fontaineThetaInvertP_le_comap (f : R →+* S) :
    RingHom.ker (fontaineThetaInvertP R p) ≤
      (RingHom.ker (fontaineThetaInvertP S p)).comap
        (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f))) := fun x hx ↦ by
  have h := RingHom.congr_fun (fontaineThetaInvertP_natural_comp p f) x
  simp only [RingHom.comp_apply] at h
  rw [Ideal.mem_comap, RingHom.mem_ker, h, RingHom.mem_ker.mp hx, map_zero]

/-- The ring homomorphism {lean}`fontaineThickening R p n →+* fontaineThickening S p n` induced by
{lean}`f`. -/
noncomputable def fontaineThickeningMap (n : ℕ) (f : R →+* S) :
    fontaineThickening R p n →+* fontaineThickening S p n :=
  Ideal.quotientMap (RingHom.ker (fontaineThetaInvertP S p) ^ n)
    (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)))
    ((Ideal.pow_right_mono (ker_fontaineThetaInvertP_le_comap p f) n).trans
      (Ideal.le_comap_pow _ n))

@[simp]
theorem fontaineThickeningMap_mk (n : ℕ) (f : R →+* S)
    (x : Localization.Away (p : WittVector p (PreTilt R p))) :
    fontaineThickeningMap p n f (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (Localization.awayNatCastMap p (WittVector.map (PreTilt.map p f)) x) :=
  Ideal.quotientMap_mk

@[simp]
theorem fontaineThickeningMap_algebraMap (n : ℕ) (f : R →+* S)
    (w : WittVector p (PreTilt R p)) :
    fontaineThickeningMap p n f (algebraMap _ _ w) =
      algebraMap _ _ (WittVector.map (PreTilt.map p f) w) := by
  rw [← Ideal.Quotient.mk_algebraMap, fontaineThickeningMap_mk,
    Localization.awayNatCastMap_algebraMap, Ideal.Quotient.mk_algebraMap]

@[simp]
theorem fontaineThickeningMap_id (n : ℕ) :
    fontaineThickeningMap p n (RingHom.id R) = RingHom.id (fontaineThickening R p n) := by
  ext w
  simp only [RingHom.id_apply, fontaineThickeningMap_mk, PreTilt.map_id, WittVector.map_id,
    Localization.awayNatCastMap_id]

/-- {name}`fontaineThickeningMap` respects composition:
{lean}`fontaineThickeningMap p n (g.comp f)` =
{lean}`(fontaineThickeningMap p n g).comp (fontaineThickeningMap p n f)`. -/
theorem fontaineThickeningMap_comp {T : Type*} [CommRing T] [Fact ¬IsUnit (p : T)]
    [IsAdicComplete (span {(p : T)}) T] (n : ℕ) (g : S →+* T) (f : R →+* S) :
    fontaineThickeningMap p n (g.comp f) =
      (fontaineThickeningMap p n g).comp (fontaineThickeningMap p n f) := by
  ext w
  simp only [RingHom.comp_apply, fontaineThickeningMap_mk, PreTilt.map_comp, WittVector.map_comp,
    Localization.awayNatCastMap_comp]

/-- {name}`fontaineThickeningProj` is natural with respect to {name}`fontaineThickeningMap`. -/
theorem fontaineThickeningProj_comp_fontaineThickeningMap (n : ℕ) (hn : n ≠ 0) (f : R →+* S) :
    (fontaineThickeningProj S p n hn).comp (fontaineThickeningMap p n f) =
      (Localization.awayNatCastMap p f).comp (fontaineThickeningProj R p n hn) :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ by
    simpa only [RingHom.comp_apply, fontaineThickeningMap_mk, fontaineThickeningProj_mk] using
      RingHom.congr_fun (fontaineThetaInvertP_natural_comp p f) x)

@[simp]
theorem fontaineThickeningProj_fontaineThickeningMap (n : ℕ) (hn : n ≠ 0) (f : R →+* S)
    (x : fontaineThickening R p n) :
    fontaineThickeningProj S p n hn (fontaineThickeningMap p n f x) =
      Localization.awayNatCastMap p f (fontaineThickeningProj R p n hn x) :=
  RingHom.congr_fun (fontaineThickeningProj_comp_fontaineThickeningMap p n hn f) x

/-- The $`0`-th Fontaine thickening is a subsingleton (quotient by the unit ideal). -/
instance subsingleton_fontaineThickening_zero : Subsingleton (fontaineThickening R p 0) := by
  simp [fontaineThickening]

end Functoriality

section Lifting

variable {A K R : Type*} [CommRing A] [CommRing K] [Algebra A K] [CommRing R] (p n : ℕ)
  [Fact p.Prime] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]

/-- If the ring homomorphism $`\theta[1/p] \colon W(R^\flat)[1/p] \to R[1/p]` is surjective and
{lean}`fontaineThickeningProj R p n hn` is compatible with the {lean}`A`-algebra structures, every
{lean}`A`-algebra map from a formally étale {lean}`A`-algebra {lean}`K` into $`R[1/p]` lifts
uniquely along {lean}`fontaineThickeningProj R p n hn`. -/
theorem existsUnique_lift_fontaineThickening [Algebra.FormallyEtale A K]
    [Algebra A (fontaineThickening R p n)] [Algebra A (Localization.Away (p : R))]
    (hn : n ≠ 0) (hsurj : Function.Surjective (fontaineThetaInvertP R p))
    (hcomp : ∀ a : A, fontaineThickeningProj R p n hn (algebraMap A _ a) = algebraMap A _ a)
    (s : K →ₐ[A] Localization.Away (p : R)) :
    ∃! ρ : K →ₐ[A] fontaineThickening R p n,
      ∀ z : K, fontaineThickeningProj R p n hn (ρ z) = s z := by
  let π : fontaineThickening R p n →ₐ[A] Localization.Away (p : R) :=
    { fontaineThickeningProj R p n hn with commutes' := hcomp }
  simpa only [AlgHom.ext_iff, AlgHom.comp_apply, π, AlgHom.coe_mk] using
    Algebra.FormallyEtale.existsUnique_lift_of_surjective π
      (fontaineThickeningProj_surjective R p n hn hsurj)
      ⟨n, ker_fontaineThickeningProj_pow_eq_bot R p n hn⟩ s

/-- Over a formally unramified {lean}`A`-algebra {lean}`K`, if {lean}`fontaineThickeningMap p n f`
is compatible with the {lean}`A`-algebra structures on the thickenings, then any two
{lean}`A`-algebra maps into infinitesimal Fontaine thickenings whose projections agree via
{lean}`Localization.awayNatCastMap p f` are intertwined by {lean}`fontaineThickeningMap p n f`. -/
theorem fontaineThickeningMap_apply_eq_of_formallyUnramified {S : Type*} [CommRing S]
    [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S] [Algebra.FormallyUnramified A K]
    [Algebra A (fontaineThickening R p n)] [Algebra A (fontaineThickening S p n)]
    (hn : n ≠ 0) (f : R →+* S)
    (hfA : ∀ a : A, fontaineThickeningMap p n f (algebraMap A _ a) = algebraMap A _ a)
    (ρR : K →ₐ[A] fontaineThickening R p n) (ρS : K →ₐ[A] fontaineThickening S p n)
    (hproj : ∀ z : K, Localization.awayNatCastMap p f (fontaineThickeningProj R p n hn (ρR z)) =
      fontaineThickeningProj S p n hn (ρS z)) (z : K) :
    fontaineThickeningMap p n f (ρR z) = ρS z := by
  let φ : fontaineThickening R p n →ₐ[A] fontaineThickening S p n :=
    { fontaineThickeningMap p n f with commutes' := hfA }
  exact AlgHom.congr_fun (Algebra.FormallyUnramified.ext' (fontaineThickeningProj S p n hn)
    ⟨n, ker_fontaineThickeningProj_pow_eq_bot S p n hn⟩ (φ.comp ρR) ρS fun w ↦
      (RingHom.congr_fun (fontaineThickeningProj_comp_fontaineThickeningMap p n hn f)
        (ρR w)).trans (hproj w)) z

end Lifting

end TauCeti
