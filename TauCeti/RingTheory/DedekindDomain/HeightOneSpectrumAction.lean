/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Invariant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Group actions on the height-one spectrum

A group $`G` acting on a commutative ring $`R` by ring automorphisms acts on its height-one
spectrum, the nonzero prime ideals of $`R` (the finite places, when $`R` is a Dedekind domain):
$`\sigma \cdot w` is the place whose ideal is the pointwise image of the ideal
{name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` $`w` under $`\sigma`, which is the preimage of
{name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` $`w` under $`\sigma^{-1}`. This file defines the
action, available in the Pointwise scope like Mathlib's pointwise action on ideals and on valuation
subrings, and records its basic properties.

* The stabilizer of a place is the stabilizer of its ideal, Mathlib's decomposition group
  {name}`MulAction.stabilizer` $`G` of {name}`IsDedekindDomain.HeightOneSpectrum.asIdeal` $`w`.
* Contraction to $`A` is unchanged by the action when $`R` is an $`A`-algebra on which $`G` acts
  $`A`-linearly. When moreover $`G` is finite and $`A` is its ring of invariants (for instance
  $`\operatorname{Gal}(L/K)` acting on $`\mathcal{O} L` over $`\mathcal{O} K`), the orbit of a place
  is exactly the set of places with the same contraction.

## Main declarations

* {forward}`IsDedekindDomain.HeightOneSpectrum.pointwiseMulAction`: the action of $`G` on the places
  of $`R`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.asIdeal_smul`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.asIdeal_smul_eq_comap)}`asIdeal_smul_eq_comap`:
  its effect on ideals.
* {forward}`IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv_toRingEquiv`,
  {forward (full := IsDedekindDomain.HeightOneSpectrum.image_equivOfRingEquiv_toRingEquiv)}`image_equivOfRingEquiv_toRingEquiv`:
  the action of $`\sigma` is Mathlib's transport
  {name (full := IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv)}`equivOfRingEquiv` along the
  ring automorphism {name}`MulSemiringAction.toRingEquiv` of $`\sigma`.
* {forward}`IsDedekindDomain.HeightOneSpectrum.stabilizer_eq_stabilizer_asIdeal`: stabilizers.
* {forward}`IsDedekindDomain.HeightOneSpectrum.under_smul`: contraction is invariant.
* {forward}`IsDedekindDomain.HeightOneSpectrum.mem_orbit_iff_under_asIdeal_eq`,
  {forward}`IsDedekindDomain.HeightOneSpectrum.mem_orbit_iff_under_eq`,
  {forward}`IsDedekindDomain.HeightOneSpectrum.setOf_under_asIdeal_eq_eq_orbit`,
  {forward}`IsDedekindDomain.HeightOneSpectrum.setOf_under_eq_eq_orbit`: orbits are the fibres of
  contraction.

## References

* {cite "Neukirch1992"}[J. Neukirch, _Algebraic Number Theory_], Chapter I, §9.
* {forward (full := IsDedekindDomain.HeightOneSpectrum.setOf_under_asIdeal_eq_eq_orbit)}`setOf_under_asIdeal_eq_eq_orbit`
  and
  {forward (full := IsDedekindDomain.HeightOneSpectrum.setOf_under_eq_eq_orbit)}`setOf_under_eq_eq_orbit`
  follow the earlier Tau Ceti formalization by @weiwensangsang in Tau Ceti PR #53318.
-/

public section

open scoped Pointwise

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R]

variable {G : Type*} [Group G] [MulSemiringAction G R]

/-- A group acting on a commutative ring by ring automorphisms acts on its height-one spectrum,
by the pointwise action on ideals. This is available as an instance in the Pointwise scope. -/
@[instance_reducible]
def pointwiseMulAction : MulAction G (HeightOneSpectrum R) where
  smul σ w := ⟨σ • w.asIdeal, inferInstance, fun h ↦ w.ne_bot <| by
    rw [← inv_smul_smul σ w.asIdeal, h]
    exact Ideal.smul_bot σ⁻¹⟩
  one_smul w := HeightOneSpectrum.ext (one_smul G w.asIdeal)
  mul_smul σ τ w := HeightOneSpectrum.ext (mul_smul σ τ w.asIdeal)

scoped[Pointwise] attribute [instance] IsDedekindDomain.HeightOneSpectrum.pointwiseMulAction

@[simp]
theorem asIdeal_smul (σ : G) (w : HeightOneSpectrum R) : (σ • w).asIdeal = σ • w.asIdeal := by
  rfl

/-- The ideal of $`\sigma \cdot w` is the preimage of the ideal of {lean}`w` under $`\sigma^{-1}`.
-/
theorem asIdeal_smul_eq_comap (σ : G) (w : HeightOneSpectrum R) :
    (σ • w).asIdeal = w.asIdeal.comap (MulSemiringAction.toRingHom G R σ⁻¹) :=
  Ideal.pointwise_smul_eq_comap w.asIdeal

/-- Acting on a height-one prime does not change which natural numbers it contains. -/
theorem natCast_mem_smul_iff (w : HeightOneSpectrum R) (σ : G) (n : ℕ) :
    (n : R) ∈ (σ • w).asIdeal ↔ (n : R) ∈ w.asIdeal := by
  simp only [asIdeal_smul_eq_comap, Ideal.mem_comap, map_natCast]

/-- Transporting a place along the ring automorphism {lean}`MulSemiringAction.toRingEquiv G R σ` is
acting on it by {lean}`σ`. -/
theorem equivOfRingEquiv_toRingEquiv (σ : G) (w : HeightOneSpectrum R) :
    equivOfRingEquiv (MulSemiringAction.toRingEquiv G R σ) w = σ • w := by
  have hσ : (((MulSemiringAction.toRingEquiv G R σ).symm : R ≃+* R) : R →+* R) =
      MulSemiringAction.toRingHom G R σ⁻¹ :=
    RingHom.ext fun x ↦ by
      rw [RingHom.coe_coe, MulSemiringAction.toRingEquiv_apply_symm_apply,
        MulSemiringAction.toRingHom_apply]
  refine HeightOneSpectrum.ext ?_
  -- `simp only`, not `rw`: Mathlib's `equivOfRingEquiv_apply` carries a surjectivity proof whose
  -- type mentions the coercion being rewritten, so `rw` cannot abstract it
  simp only [equivOfRingEquiv_apply, comap_asIdeal, asIdeal_smul_eq_comap, hσ]

/-- Transporting a set of places along {lean}`MulSemiringAction.toRingEquiv G R σ` is the pointwise
action of {lean}`σ` on the set. -/
theorem image_equivOfRingEquiv_toRingEquiv (σ : G) (S : Set (HeightOneSpectrum R)) :
    equivOfRingEquiv (MulSemiringAction.toRingEquiv G R σ) '' S = σ • S := by
  rw [← Set.image_smul]
  exact Set.image_congr fun w _ ↦ equivOfRingEquiv_toRingEquiv σ w

/-- The stabilizer of a place is the stabilizer of its ideal. -/
theorem stabilizer_eq_stabilizer_asIdeal (w : HeightOneSpectrum R) :
    MulAction.stabilizer G w = MulAction.stabilizer G w.asIdeal := by
  ext σ
  simp [HeightOneSpectrum.ext_iff]

variable {A : Type*} [CommRing A] [Algebra A R]

/-- For a finite group {lean}`G` acting on {lean}`R` with invariants {lean}`A`, two places of
{lean}`R` lie in one orbit exactly when their ideals have the same contraction to {lean}`A`. -/
theorem mem_orbit_iff_under_asIdeal_eq [Finite G] [SMulCommClass G A R]
    [Algebra.IsInvariant A R G] {w w' : HeightOneSpectrum R} :
    w' ∈ MulAction.orbit G w ↔ w'.asIdeal.under A = w.asIdeal.under A := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨σ, rfl⟩
    simp
  · obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A R G w.asIdeal w'.asIdeal h.symm
    exact ⟨σ, HeightOneSpectrum.ext hσ.symm⟩

/-- For a finite group {lean}`G` acting on {lean}`R` with invariants {lean}`A`, the nonzero prime
ideals of {lean}`R` with the same contraction to {lean}`A` as {lean}`w.asIdeal` form the orbit of
{lean}`w` (the finite places above a finite place, when $`R = \mathcal{O} L` and
$`A = \mathcal{O} K` for an extension $`L / K` of number fields). -/
theorem setOf_under_asIdeal_eq_eq_orbit [Finite G] [SMulCommClass G A R]
    [Algebra.IsInvariant A R G] (w : HeightOneSpectrum R) :
    {w' : HeightOneSpectrum R | w'.asIdeal.under A = w.asIdeal.under A} = MulAction.orbit G w :=
  Set.ext fun _ ↦ (mem_orbit_iff_under_asIdeal_eq (A := A) (G := G)).symm

section IsDomain

variable [IsDomain A] [IsDomain R] [Algebra.IsIntegral A R]

/-- A group acting on {lean}`R` over {lean}`A` does not change the contraction
{name}`HeightOneSpectrum.under` of a place to {lean}`A`. -/
@[simp]
theorem under_smul [SMulCommClass G A R] (σ : G) (w : HeightOneSpectrum R) :
    (σ • w).under A = w.under A :=
  HeightOneSpectrum.ext (Ideal.under_smul A w.asIdeal σ)

/-- For a finite group {lean}`G` acting on a domain {lean}`R` with invariants {lean}`A`, two places
of {lean}`R` lie in one orbit exactly when they have the same contraction
{name}`HeightOneSpectrum.under` to {lean}`A`. -/
theorem mem_orbit_iff_under_eq [Finite G] [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    {w w' : HeightOneSpectrum R} :
    w' ∈ MulAction.orbit G w ↔ w'.under A = w.under A := by
  rw [mem_orbit_iff_under_asIdeal_eq (A := A), HeightOneSpectrum.ext_iff, under_asIdeal,
    under_asIdeal]

/-- For a finite group {lean}`G` acting on a domain {lean}`R` with invariants {lean}`A`, the nonzero
primes of {lean}`R` with the same contraction {name}`HeightOneSpectrum.under` to {lean}`A` as
{lean}`w` form the orbit of {lean}`w`. -/
theorem setOf_under_eq_eq_orbit [Finite G] [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    (w : HeightOneSpectrum R) :
    {w' : HeightOneSpectrum R | w'.under A = w.under A} = MulAction.orbit G w :=
  Set.ext fun _ ↦ (mem_orbit_iff_under_eq (A := A) (G := G)).symm

end IsDomain

end IsDedekindDomain.HeightOneSpectrum
