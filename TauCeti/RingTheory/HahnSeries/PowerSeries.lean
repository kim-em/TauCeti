/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HahnSeries.PowerSeries
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series as scalars on Hahn series

If $`A[[X]]` is an $`S`-algebra, the $`S`-algebra structure on $`A[[\Gamma]]` is inherited from
$`A[[X]]` through {name}`HahnSeries.ofPowerSeries`. This file records that the resulting algebra
actions form a scalar tower $`S \to A[[X]] \to A[[\Gamma]]`, and a scalar tower
$`R \to S \to A[[\Gamma]]` over a scalar tower $`R \to S \to A[[X]]`, and that the $`R`-algebra map
{name}`HahnSeries.ofPowerSeriesAlg`, for the coefficientwise algebra structure of $`A[[\Gamma]]`, is
the ring map {name}`HahnSeries.ofPowerSeries`.

## Main results

* {forward}`HahnSeries.ofPowerSeries_comp_algebraMap`: composing {name}`HahnSeries.ofPowerSeries`
  with {name}`algebraMap` from $`S` to $`A[[X]]` recovers {name}`algebraMap` from $`S` to
  $`A[[\Gamma]]`.
* {forward}`TauCeti.hahnSeries_isScalarTower_powerSeries`: the algebra actions of $`S` on $`A[[X]]`
  and on Hahn series $`A[[\Gamma]]` form a scalar tower.
* {forward}`TauCeti.hahnSeries_isScalarTower_algebra`: for a scalar tower $`R \to S \to A[[X]]`, the
  inherited algebra actions of $`R` and $`S` on $`A[[\Gamma]]` form a scalar tower.
* {forward}`HahnSeries.coe_ofPowerSeriesAlg`: {name}`HahnSeries.ofPowerSeriesAlg` is
  {name}`HahnSeries.ofPowerSeries`.
-/

public section

open scoped PowerSeries

namespace HahnSeries

/-- Composing {name}`HahnSeries.ofPowerSeries` with {lean}`algebraMap S A⟦X⟧` recovers
{lean}`algebraMap S A⟦Γ⟧`. -/
@[simp]
theorem ofPowerSeries_comp_algebraMap {Γ A S : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [CommSemiring A] [CommSemiring S] [Algebra S A⟦X⟧] :
    (ofPowerSeries Γ A).comp (algebraMap S A⟦X⟧) = algebraMap S (HahnSeries Γ A) :=
  RingHom.ext fun s ↦ (algebraMap_apply' Γ s).symm

/-- The {lean}`R`-algebra map {name}`HahnSeries.ofPowerSeriesAlg` is the inclusion
{name}`HahnSeries.ofPowerSeries` of power series into Hahn series. -/
@[simp]
theorem coe_ofPowerSeriesAlg (Γ R : Type*) [CommSemiring R] {A : Type*} [Semiring A]
    [Algebra R A] [Semiring Γ] [PartialOrder Γ] [IsStrictOrderedRing Γ] :
    ⇑(ofPowerSeriesAlg Γ R : A⟦X⟧ →ₐ[R] HahnSeries Γ A) = ofPowerSeries Γ A :=
  rfl

end HahnSeries

namespace TauCeti

/-- If {lean}`A⟦X⟧` is an {lean}`S`-algebra, the scalars of {lean}`S` on the Hahn series
$`A[[\Gamma]]` factor through {lean}`A⟦X⟧`. The {lean}`S`-algebra structure on $`A[[\Gamma]]` is the
one inherited from {lean}`A⟦X⟧`. -/
instance hahnSeries_isScalarTower_powerSeries {Γ A S : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [CommSemiring A] [CommSemiring S] [Algebra S A⟦X⟧] :
    IsScalarTower S A⟦X⟧ (HahnSeries Γ A) :=
  .of_algebraMap_eq fun s ↦ by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply', Algebra.algebraMap_self_apply]

/-- If {lean}`A⟦X⟧` is an algebra over {lean}`R` and over an {lean}`R`-algebra {lean}`S`,
compatibly, then the algebra actions of {lean}`R` and {lean}`S` on the Hahn series $`A[[\Gamma]]`,
both inherited from {lean}`A⟦X⟧`, form a scalar tower. For example,
$`\mathbb{Q} \to \mathbb{C} \to \mathbb{C}(\!(X)\!)` is a scalar tower. -/
instance hahnSeries_isScalarTower_algebra {Γ A R S : Type*} [Semiring Γ] [PartialOrder Γ]
    [IsStrictOrderedRing Γ] [CommSemiring A] [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Algebra R A⟦X⟧] [Algebra S A⟦X⟧] [IsScalarTower R S A⟦X⟧] :
    IsScalarTower R S (HahnSeries Γ A) :=
  .of_algebraMap_eq fun r ↦ by
    rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply',
      IsScalarTower.algebraMap_apply R S A⟦X⟧]

end TauCeti
