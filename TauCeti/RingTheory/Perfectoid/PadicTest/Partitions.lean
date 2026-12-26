/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Partitions
public import TauCeti.RingTheory.Perfectoid.PadicTest.Quotient

import TauCeti.RingTheory.Localization.Prod
import TauCeti.RingTheory.Perfectoid.PreTilt.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Partitions and binary-product preservation on $`p`-adic tests

Combines universal idempotent quotients of $`p`-adic tests
({name}`TauCeti.PadicTest.exists_quotient`) with binary-product preservation of tilting
({name}`PreTilt.bijective_prod_map`), Witt vectors ({name}`WittVector.bijective_prod_map`), and
localization ({name}`IsLocalization.Away.bijective_prod_map`) to establish
{name}`CategoryTheory.HasPartitions` for the underlying ring functor, the tilt functor, and the
generic-ring functor $`S \mapsto S[1/p]` on $`p`-adic tests.

## Main results

* {forward}`TauCeti.PadicTest.bijective_prod_tilt`: if maps of $`p`-adic tests
  $`\pi_1 : c \longrightarrow d_1`, $`\pi_2 : c \longrightarrow d_2` identify
  {name}`TauCeti.PadicTest.ProdRing` of $`c` with
  $`\operatorname{ProdRing}(d_1) \times \operatorname{ProdRing}(d_2)`, then their tilts identify
  {name}`TauCeti.PadicTest.TiltRing` of $`c` with
  $`\operatorname{TiltRing}(d_1) \times \operatorname{TiltRing}(d_2)`.
* {forward}`TauCeti.PadicTest.bijective_prod_wittVector_tilt`: the corresponding binary-product
  identification for {name}`WittVector` $`p` applied to {name}`TauCeti.PadicTest.TiltRing` of $`c`.
* {forward}`TauCeti.PadicTest.bijective_prod_genericRing`: the corresponding binary-product
  identification for {name}`TauCeti.PadicTest.GenericRing` of $`c`, that is,
  {name}`TauCeti.PadicTest.ProdRing` of $`c` with $`p` inverted.
* {forward}`TauCeti.PadicTest.hasPartitions_ringFunctor`:
  {name (full := TauCeti.PadicTest.ringFunctor)}`PadicTest.ringFunctor` has partitions.
* {forward}`TauCeti.PadicTest.hasPartitions_tilt`:
  {name (full := TauCeti.PadicTest.tilt)}`PadicTest.tilt` has partitions along
  {name (full := TauCeti.PadicTest.ringFunctor)}`PadicTest.ringFunctor`.
* {forward}`TauCeti.PadicTest.hasPartitions_genericFunctor`:
  {name (full := TauCeti.PadicTest.genericFunctor)}`PadicTest.genericFunctor` has partitions along
  {name (full := TauCeti.PadicTest.ringFunctor)}`PadicTest.ringFunctor`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean][PeriodCoefficients] (the
source's New.Variety.bijective_prod_tilt, the source's New.Variety.hasPartitions_periodAlg) and
[src/Lib/PadicComparison/HodgeTate/Map.lean][Map] (the source's
New.Variety.hasPartitions_genericCoeff).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[PeriodCoefficients]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean
[Map]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicComparison/HodgeTate/Map.lean
-/

public section

universe u

open CategoryTheory

namespace TauCeti.PadicTest

/-- If maps of {lean}`p`-adic tests {lean}`π₁ : c.ProdRing →ₐ[R] d₁.ProdRing` and
{lean}`π₂ : c.ProdRing →ₐ[R] d₂.ProdRing` identify {lean}`c.ProdRing` with
{lean}`d₁.ProdRing × d₂.ProdRing`, then their tilts identify {lean}`c.TiltRing` with
{lean}`d₁.TiltRing × d₂.TiltRing`. -/
theorem bijective_prod_tilt {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] {c d₁ d₂ : PadicTest p R} (π₁ : c.ProdRing →ₐ[R] d₁.ProdRing)
    (π₂ : c.ProdRing →ₐ[R] d₂.ProdRing)
    (hπ : Function.Bijective fun x : c.ProdRing ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun x : c.TiltRing ↦
      (tiltAlgHom (c := c) π₁ x, tiltAlgHom (c := c) π₂ x) := by
  simpa only [tiltAlgHom_apply] using PreTilt.bijective_prod_map π₁.toRingHom π₂.toRingHom hπ

/-- If maps of {lean}`p`-adic tests {lean}`π₁ : c.ProdRing →ₐ[R] d₁.ProdRing` and
{lean}`π₂ : c.ProdRing →ₐ[R] d₂.ProdRing` identify {lean}`c.ProdRing` with
{lean}`d₁.ProdRing × d₂.ProdRing`, then the induced maps on {lean}`WittVector p` of their tilts
identify {lean}`WittVector p c.TiltRing` with
{lean}`WittVector p d₁.TiltRing × WittVector p d₂.TiltRing`. -/
theorem bijective_prod_wittVector_tilt {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Fact ¬IsUnit (p : R)] {c d₁ d₂ : PadicTest p R} (π₁ : c.ProdRing →ₐ[R] d₁.ProdRing)
    (π₂ : c.ProdRing →ₐ[R] d₂.ProdRing)
    (hπ : Function.Bijective fun x : c.ProdRing ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun x : WittVector p c.TiltRing ↦
      (WittVector.map (tiltAlgHom (c := c) π₁).toRingHom x,
        WittVector.map (tiltAlgHom (c := c) π₂).toRingHom x) :=
  WittVector.bijective_prod_map (tiltAlgHom (c := c) π₁).toRingHom
    (tiltAlgHom (c := c) π₂).toRingHom (bijective_prod_tilt π₁ π₂ hπ)

/-- The underlying ring functor of {lean}`p`-adic tests has partitions. -/
theorem hasPartitions_ringFunctor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HasPartitions (ringFunctor (p := p) (R := R))
      (ringFunctor (p := p) (R := R) ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u}) where
  exists_quotient {c e} he h1 := c.exists_quotient e he h1
  bijective_prod _ _ hπ :=
    -- `forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat` preserves underlying maps
    -- definitionally, so `hπ` is already the required bijectivity on `AddCommGrpCat`.
    hπ

/-- Tilting on {lean}`p`-adic tests has partitions along {name}`PadicTest.ringFunctor`. -/
theorem hasPartitions_tilt (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R]
    [Fact ¬IsUnit (p : R)] :
    HasPartitions (ringFunctor (p := p) (R := R))
      (tilt (p := p) (R := R) ⋙
        forget₂ (CommAlgCat.{u} (PreTilt R p)) (AlgCat.{u} (PreTilt R p)) ⋙
        forget₂ (AlgCat.{u} (PreTilt R p)) (ModuleCat.{u} (PreTilt R p)) ⋙
        forget₂ (ModuleCat.{u} (PreTilt R p)) AddCommGrpCat.{u}) where
  exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
  bijective_prod π₁ π₂ hπ :=
    -- The `forget₂` chain from `CommAlgCat (PreTilt R p)` to `AddCommGrpCat` preserves the
    -- underlying map of `tilt.map π = CommAlgCat.ofHom (tiltAlgHom π)` definitionally.
    bijective_prod_tilt π₁ π₂ hπ

/-- If maps of {lean}`p`-adic tests {lean}`π₁ : c.ProdRing →ₐ[R] d₁.ProdRing` and
{lean}`π₂ : c.ProdRing →ₐ[R] d₂.ProdRing` identify {lean}`c.ProdRing` with
{lean}`d₁.ProdRing × d₂.ProdRing`, then the induced maps on generic rings identify
{lean}`c.GenericRing` with {lean}`d₁.GenericRing × d₂.GenericRing`. -/
theorem bijective_prod_genericRing {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    {c d₁ d₂ : PadicTest p R} (π₁ : c.ProdRing →ₐ[R] d₁.ProdRing)
    (π₂ : c.ProdRing →ₐ[R] d₂.ProdRing)
    (hπ : Function.Bijective fun x : c.ProdRing ↦ (π₁ x, π₂ x)) :
    Function.Bijective fun x : c.GenericRing ↦
      (genericRingMap (c := c) π₁ x, genericRingMap (c := c) π₂ x) := by
  have := isLocalizationAway_map c π₁
  have := isLocalizationAway_map c π₂
  simpa only [genericRingMap_apply] using
    IsLocalization.Away.bijective_prod_map (p : c.ProdRing) π₁.toRingHom π₂.toRingHom hπ

/-- The generic-ring functor $`S \mapsto S[1/p]` on {lean}`p`-adic tests has partitions along
{name}`PadicTest.ringFunctor`. -/
theorem hasPartitions_genericFunctor (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] :
    HasPartitions (ringFunctor (p := p) (R := R))
      (genericFunctor (p := p) (R := R) ⋙
        forget₂ (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙
        forget₂ (AlgCat.{u} R) (ModuleCat.{u} R) ⋙
        forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) where
  exists_quotient := (hasPartitions_ringFunctor p R).exists_quotient
  bijective_prod π₁ π₂ hπ :=
    -- The `forget₂` chain from `CommAlgCat R` to `AddCommGrpCat` preserves the underlying map of
    -- `genericFunctor.map π = CommAlgCat.ofHom (genericRingMap π)` definitionally.
    bijective_prod_genericRing π₁ π₂ hπ

end TauCeti.PadicTest
