/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Action.Group
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Algebra.BigOperators.Finset.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed subrings of finite-order ring endomorphisms

For a ring endomorphism $`\sigma` of a ring $`R`, this file records basic algebraic
infrastructure for the fixed subring {name}`RingHom.eqLocus` of σ and {name}`RingHom.id` $`R`:

* {forward}`TauCeti.pow_apply_eq_self_of_mem_eqLocus`: every iterate $`\sigma^i` fixes elements of
  $`\{x \in R \mid \sigma(x) = x\}`.
* {forward}`TauCeti.eqLocusRetraction`, {forward}`TauCeti.coe_eqLocusRetraction_apply`,
  {forward}`TauCeti.eqLocusRetraction_mul_left`, {forward}`TauCeti.eqLocusRetraction_coe`: when
  $`\sigma^p = 1`, the trace map
  $`x \mapsto \sum_{i \in \operatorname{range}(p)} \sigma^i(e \cdot x)` is an additive map into
  {name}`RingHom.eqLocus` of σ and {name}`RingHom.id` $`R` that commutes with left multiplication by
  fixed elements and is a retraction when $`\sum_{i \in \operatorname{range}(p)} \sigma^i(e) = 1`.
* {forward}`TauCeti.dvd_eqLocus_of_coe_dvd`: divisibility between $`\sigma`-fixed elements descends
  to {name}`RingHom.eqLocus` of σ and {name}`RingHom.id` $`R` when $`\sigma^p = 1` and
  $`\sum_{i \in \operatorname{range}(p)} \sigma^i(e) = 1`.
* {forward}`RingHom.restrictEqLocus`, {forward}`RingHom.coe_restrictEqLocus`: restriction of a
  commuting ring endomorphism $`\rho` to {name}`RingHom.eqLocus` of θ and {name}`RingHom.id` $`R`.
* {forward}`MulSemiringAction.algebraMapEqLocus`: when a group action on a $`k`-algebra $`R`
  commutes with $`k`, the structure map {name}`algebraMap` $`k` $`R` lands in the fixed subring of
  every group element.
-/

public section

open scoped BigOperators

namespace TauCeti

variable {R : Type*} [Ring R]

/-- Every power $`\sigma^i` fixes elements of {lean}`σ.eqLocus (RingHom.id R)`. -/
@[simp]
theorem pow_apply_eq_self_of_mem_eqLocus {σ : R →+* R} (x : σ.eqLocus (RingHom.id R)) (i : ℕ) :
    (σ ^ i) (x : R) = x := by
  rw [RingHom.coe_pow]
  exact Function.iterate_fixed x.property i

/-- For a ring endomorphism {lean}`σ : R →+* R` with $`\sigma^p = 1` and an element $`e : R`, the
trace map {lean}`fun x ↦ ∑ i < p, (σ ^ i) (e * x)` defines an additive homomorphism
{lean}`R →+ σ.eqLocus (RingHom.id R)`. -/
def eqLocusRetraction {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) (e : R) :
    R →+ σ.eqLocus (RingHom.id R) where
  toFun x := ⟨∑ i ∈ Finset.range p, (σ ^ i) (e * x),
    Finset.map_sum_range_eq_self_of_periodic (σ : R →+ R) (fun i ↦ (σ ^ i) (e * x))
      (by rw [hσ, pow_zero]) fun i ↦ by simp [pow_succ']⟩
  map_zero' := by simp
  map_add' x y := Subtype.ext (by simp [mul_add, Finset.sum_add_distrib])

/-- Coercion of {lean}`eqLocusRetraction hσ e x` to {lean}`R`. -/
@[simp]
theorem coe_eqLocusRetraction_apply {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) (e x : R) :
    (eqLocusRetraction hσ e x : R) = ∑ i ∈ Finset.range p, (σ ^ i) (e * x) :=
  (rfl)

/-- When {lean}`∑ i < p, (σ ^ i) e = 1`, {lean}`eqLocusRetraction hσ e` is the identity on
{lean}`σ.eqLocus (RingHom.id R)`. -/
theorem eqLocusRetraction_coe {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) {e : R}
    (he : ∑ i ∈ Finset.range p, (σ ^ i) e = 1) (x : σ.eqLocus (RingHom.id R)) :
    eqLocusRetraction hσ e (x : R) = x := by
  refine Subtype.ext ?_
  simp only [coe_eqLocusRetraction_apply, map_mul, pow_apply_eq_self_of_mem_eqLocus,
    ← Finset.sum_mul, he, one_mul]

section CommRing

variable {R : Type*} [CommRing R]

/-- {lean}`eqLocusRetraction hσ e` commutes with left multiplication by {lean}`σ`-fixed elements. -/
theorem eqLocusRetraction_mul_left {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) (e : R)
    (m : σ.eqLocus (RingHom.id R)) (x : R) :
    eqLocusRetraction hσ e ((m : R) * x) = m * eqLocusRetraction hσ e x := by
  refine Subtype.ext ?_
  simp only [coe_eqLocusRetraction_apply, Subring.coe_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_assoc, mul_comm e m, mul_assoc, map_mul, pow_apply_eq_self_of_mem_eqLocus]

/-- If $`\sigma^p = 1` and {lean}`∑ i < p, (σ ^ i) e = 1`, then divisibility between {lean}`σ`-fixed
elements descends to the fixed subring {lean}`σ.eqLocus (RingHom.id R)`. -/
theorem dvd_eqLocus_of_coe_dvd {σ : R →+* R} {p : ℕ} (hσ : σ ^ p = 1) {e : R}
    (he : ∑ i ∈ Finset.range p, (σ ^ i) e = 1) {m x : σ.eqLocus (RingHom.id R)}
    (hmx : (m : R) ∣ (x : R)) : m ∣ x := by
  obtain ⟨d, hd⟩ := hmx
  refine ⟨eqLocusRetraction hσ e d, ?_⟩
  rw [← eqLocusRetraction_mul_left hσ e m d, ← hd, eqLocusRetraction_coe hσ he]

end CommRing

end TauCeti

namespace RingHom

/-- Restriction of a ring endomorphism {lean}`ρ` to the fixed subring
{lean}`θ.eqLocus (RingHom.id R)` of a commuting endomorphism {lean}`θ`. -/
def restrictEqLocus {R : Type*} [Ring R] (ρ : R →+* R) {θ : R →+* R}
    (h_comm : θ.comp ρ = ρ.comp θ) :
    θ.eqLocus (RingHom.id R) →+* θ.eqLocus (RingHom.id R) :=
  ρ.restrict (θ.eqLocus (RingHom.id R)) (θ.eqLocus (RingHom.id R)) fun x (hx : θ x = x) ↦
    (RingHom.congr_fun h_comm x).trans (congrArg ρ hx)

/-- Coercion of {lean}`ρ.restrictEqLocus h_comm x` to {lean}`R` is {lean}`ρ x`. -/
@[simp]
theorem coe_restrictEqLocus {R : Type*} [Ring R] (ρ : R →+* R) {θ : R →+* R}
    (h_comm : θ.comp ρ = ρ.comp θ) (x : θ.eqLocus (RingHom.id R)) :
    (ρ.restrictEqLocus h_comm x : R) = ρ x :=
  RingHom.coe_restrict_apply _ _ _ _ x

end RingHom

namespace MulSemiringAction

variable {R : Type*} [Ring R] (G : Type*) (k : Type*) [Group G] [CommSemiring k] [Algebra k R]
  [MulSemiringAction G R] [SMulCommClass G k R]

/-- When the action of a group {lean}`G` on a {lean}`k`-algebra {lean}`R` commutes with {lean}`k`,
the structure map {lean}`algebraMap k R` lands in the fixed subring of the ring automorphism defined
by any $`g : G`. -/
def algebraMapEqLocus (g : G) :
    k →+* ((toRingEquiv G R g : R ≃+* R) : R →+* R).eqLocus (RingHom.id R) :=
  (algebraMap k R).codRestrict _ fun c ↦ RingHom.mem_eqLocus.mpr <| by
    -- The ring automorphism defined by `g` acts as `g • ·` on elements.
    change g • algebraMap k R c = algebraMap k R c
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

@[simp]
theorem coe_algebraMapEqLocus_apply (g : G) (c : k) :
    (algebraMapEqLocus (R := R) G k g c : R) = algebraMap k R c :=
  (rfl)

end MulSemiringAction
