/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Algebra.Module.LinearMap.ActionCongruence

import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideal and action congruences across denominators

Ideal, principal-span, and {name}`MulSemiringAction` specializations of bounded-denominator
congruence transfer (built on {module}`TauCeti.Algebra.Module.LinearMap.ActionCongruence`), together
with unit-denominator congruence descent:

* {forward}`LinearMap.pow_two_mul_smul_map_sub_mem_smul_top`: specialization of
  {name}`LinearMap.pow_two_mul_smul_map_sub_mem` to $`I \cdot \top`.
* {forward}`RingHom.pow_two_mul_smul_map_sub_mem_span_singleton`: transfer of principal-span
  congruences across $`E^m \bullet x = \operatorname{algebraMap}(B, K, s)` for an algebra-compatible
  ring endomorphism.
* {forward}`TauCeti.map_sub_mem_of_unit_mul_sub_mem`,
  {forward}`TauCeti.dvd_map_sub_of_unit_mul_sub`: descent of $`\varphi y - y \in I` and
  $`z \mid \varphi y - y` across a $`\varphi`-fixed unit $`u` with $`u \cdot y - w \in I`
  (respectively $`z \mid u \cdot y - w`).
* {forward}`TauCeti.pow_two_mul_smul_sub_mem_smul_top`,
  {forward}`TauCeti.pow_two_mul_smul_sub_mem_span_singleton`,
  {forward}`TauCeti.dvd_smul_sub_of_unit_mul_sub`: {name}`MulSemiringAction` specializations.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), files [src/Lib/PadicHodge/Kisin/FrameTheorem.lean][FrameTheorem] (the source's jump-lattice
lemma on membership of power-scaled Galois differences in a principal span) and
[src/Lib/PadicHodge/Kisin/Bicommutant.lean][Bicommutant] (the source's chart lemma on divisibility
of differences by $`z`).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FrameTheorem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/FrameTheorem.lean
[Bicommutant]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Kisin/Bicommutant.lean
-/

public section

namespace LinearMap

/-- Power-denominator ideal congruence transfer: if {lean}`φ E ∣ E`, {lean}`φ E - E ∈ I`,
$`E^m \cdot x = s`, and $`\psi s - s \in I \cdot \top`, then
$`E^{2 \cdot m} \cdot (\psi x - x) \in I \cdot \top`. -/
theorem pow_two_mul_smul_map_sub_mem_smul_top {B M : Type*} [CommRing B] [AddCommGroup M]
    [Module B M]
    {φ : B →+* B} (ψ : M →ₛₗ[φ] M) {I : Ideal B} {E : B} {m : ℕ} {x s : M}
    (hE : φ E ∣ E) (hEI : φ E - E ∈ I) (hx : E ^ m • x = s)
    (hs : ψ s - s ∈ I • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (ψ x - x) ∈ I • (⊤ : Submodule B M) :=
  ψ.pow_two_mul_smul_map_sub_mem hE hx hs (Submodule.smul_mem_smul hEI Submodule.mem_top)

end LinearMap

namespace RingHom

/-- Algebra specialization of bounded-denominator congruence transfer: if {lean}`ψ : K →+* K`
extends {lean}`φ : B →+* B` along {lean}`algebraMap B K`, {lean}`φ E ∣ E`, {lean}`d ∣ φ E - E`,
{lean}`d ∣ φ s - s`, and {lean}`E ^ m • x = algebraMap B K s`, then {lean}`E ^ (2 * m) • (ψ x - x)`
lies in the {lean}`B`-span of {lean}`algebraMap B K d`. -/
theorem pow_two_mul_smul_map_sub_mem_span_singleton {B K : Type*} [CommRing B] [Ring K]
    [Algebra B K] (ψ : K →+* K) {φ : B →+* B}
    (hφψ : ∀ b : B, ψ (algebraMap B K b) = algebraMap B K (φ b))
    {d E s : B} {m : ℕ} {x : K} (hE : φ E ∣ E) (hdE : d ∣ φ E - E) (hds : d ∣ φ s - s)
    (hx : E ^ m • x = algebraMap B K s) :
    E ^ (2 * m) • (ψ x - x) ∈ Submodule.span B {algebraMap B K d} := by
  let ψ' := ψ.toSemilinearMapOfAlgebra hφψ
  obtain ⟨t, ht⟩ := hds
  obtain ⟨r, hr⟩ := hdE
  have hs : ψ' (algebraMap B K s) - algebraMap B K s ∈ Submodule.span B {algebraMap B K d} := by
    refine Submodule.mem_span_singleton.mpr ⟨t, ?_⟩
    simp only [ψ', toSemilinearMapOfAlgebra_apply, hφψ, Algebra.smul_def, ← map_mul, ← map_sub]
    congr 1
    rw [ht]
    ring
  have hEs : (φ E - E) • algebraMap B K s ∈ Submodule.span B {algebraMap B K d} := by
    refine Submodule.mem_span_singleton.mpr ⟨r * s, ?_⟩
    simp only [Algebra.smul_def, ← map_mul]
    congr 1
    rw [hr]
    ring
  simpa [ψ'] using ψ'.pow_two_mul_smul_map_sub_mem hE hx hs hEs

end RingHom

namespace TauCeti

section IdealDecomposition

/-- Unit-denominator congruence descent: if a left ideal {lean}`I` of a ring {lean}`B` is preserved
by {lean}`φ : B →+* B`, {lean}`u` is a {lean}`φ`-fixed unit, {lean}`φ w - w ∈ I`, and
$`u \cdot y - w \in I`, then {lean}`φ y - y ∈ I`. -/
theorem map_sub_mem_of_unit_mul_sub_mem {B : Type*} [Ring B] {φ : B →+* B} {I : Ideal B}
    (hI : ∀ a ∈ I, φ a ∈ I) {u y w : B} (hu : IsUnit u) (hφu : φ u = u) (hφw : φ w - w ∈ I)
    (hy : u * y - w ∈ I) : φ y - y ∈ I := by
  have hmul : u * (φ y - y) ∈ I := by
    have heq : u * (φ y - y) = φ (u * y - w) - (u * y - w) + (φ w - w) := by
      rw [map_sub, map_mul, hφu, mul_sub]; abel
    exact heq ▸ I.add_mem (I.sub_mem (hI _ hy) hy) hφw
  exact (I.unit_mul_mem_iff_mem hu).mp hmul

/-- Divisibility specialization of {name}`map_sub_mem_of_unit_mul_sub_mem`: if {lean}`z ∣ φ z`,
{lean}`u` is a {lean}`φ`-fixed unit, {lean}`z ∣ φ w - w`, and $`z \mid u \cdot y - w`, then
{lean}`z ∣ φ y - y`. -/
theorem dvd_map_sub_of_unit_mul_sub {B : Type*} [CommRing B] {φ : B →+* B} {z u y w : B}
    (hz : z ∣ φ z) (hu : IsUnit u) (hφu : φ u = u) (hφw : z ∣ φ w - w) (hy : z ∣ u * y - w) :
    z ∣ φ y - y := by
  rw [← Ideal.mem_span_singleton] at hφw hy ⊢
  refine map_sub_mem_of_unit_mul_sub_mem (fun a ha ↦ ?_) hu hφu hφw hy
  rw [Ideal.mem_span_singleton] at ha ⊢
  exact hz.trans (map_dvd φ ha)

end IdealDecomposition

section MulSemiringAction

variable {G B : Type*} [Monoid G] [CommRing B] [MulSemiringAction G B]

/-- {name}`MulSemiringAction` version of {name}`LinearMap.pow_two_mul_smul_map_sub_mem_smul_top`. -/
theorem pow_two_mul_smul_sub_mem_smul_top {M : Type*} [AddCommGroup M] [Module B M]
    [DistribMulAction G M] [SMulDistribClass G B M] (g : G) {I : Ideal B} {E : B} {m : ℕ}
    {x s : M} (hE : g • E ∣ E) (hEI : g • E - E ∈ I) (hx : E ^ m • x = s)
    (hs : g • s - s ∈ I • (⊤ : Submodule B M)) :
    E ^ (2 * m) • (g • x - x) ∈ I • (⊤ : Submodule B M) :=
  pow_two_mul_smul_sub_mem g hE hx hs (Submodule.smul_mem_smul hEI Submodule.mem_top)

/-- {name}`MulSemiringAction` version of
{name}`RingHom.pow_two_mul_smul_map_sub_mem_span_singleton`. -/
theorem pow_two_mul_smul_sub_mem_span_singleton {K : Type*} [Ring K] [Algebra B K]
    [MulSemiringAction G K] [SMulDistribClass G B K] (g : G) {d E s : B} {m : ℕ} {x : K}
    (hE : g • E ∣ E) (hdE : d ∣ g • E - E) (hds : d ∣ g • s - s)
    (hx : E ^ m • x = algebraMap B K s) :
    E ^ (2 * m) • (g • x - x) ∈ Submodule.span B {algebraMap B K d} :=
  (MulSemiringAction.toRingHom G K g).pow_two_mul_smul_map_sub_mem_span_singleton
    (φ := MulSemiringAction.toRingHom G B g)
    (fun b ↦ by
      simp [MulSemiringAction.toRingHom_apply, Algebra.algebraMap_eq_smul_one, smul_distrib_smul])
    hE hdE hds hx

/-- {name}`MulSemiringAction` version of {name}`dvd_map_sub_of_unit_mul_sub`. -/
theorem dvd_smul_sub_of_unit_mul_sub (g : G) {z u y w : B}
    (hz : z ∣ g • z) (hu : IsUnit u) (hgu : g • u = u) (hgw : z ∣ g • w - w)
    (hy : z ∣ u * y - w) : z ∣ g • y - y :=
  dvd_map_sub_of_unit_mul_sub (φ := MulSemiringAction.toRingHom G B g) hz hu hgu hgw hy

end MulSemiringAction

end TauCeti
