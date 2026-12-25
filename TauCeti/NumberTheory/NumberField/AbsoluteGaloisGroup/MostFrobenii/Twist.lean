/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.Polynomial.SupNorm.Basic
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly.Twist
import TauCeti.RepresentationTheory.Semisimple.CharacterTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting attached Galois representations by continuous characters

Let $`\rho` be a continuous representation of a topological monoid $`H` on a finite-dimensional
normed vector space $`M` over a normed field $`K`, attached to a system of polynomials $`Q` along
$`\operatorname{mostFrobenii}(F)` through $`j : H \to G_F`
({name}`TauCeti.ContinuousRep.IsAttached`). Twisting $`\rho` by a continuous character $`\chi`, a
continuous monoid homomorphism from $`H` to $`K^\times` scales the characteristic polynomial at each
$`x : H` via {name}`Polynomial.scaleRoots`:
$`\operatorname{charpoly}(\operatorname{twist}(\rho, \chi)(x)) = \operatorname{scaleRoots}(\operatorname{charpoly}(\rho(x)), \chi(x))`.

Consequently, whenever along $`\operatorname{mostFrobenii}(F)` we have $`\|(\chi x : K)\| \le 1`,
$`(\chi x : K) = z w`, $`\operatorname{natDegree}(Q(w)) = \operatorname{finrank}_K(M)`, and
$`\operatorname{scaleRoots}(Q(w), z(w)) = P(w)` for all $`x` with $`j(x) = \operatorname{frob}(y)`,
the twisted representation $`\operatorname{twist}(\rho, \chi)` is attached to $`P`
({forward}`TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq`). When $`H` is compact (for
example $`H = G_F`), every continuous character into $`K^x` automatically satisfies
$`\|(\chi x : K)\| = 1`, giving the norm-free version
{forward}`TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq_of_compactSpace`.

## Main results

* {forward}`TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq`: twisting an attached
  representation by a continuous character whose values at most Frobenii have norm at most $`1` and
  match $`z` produces a representation attached to
  $`w \mapsto \operatorname{scaleRoots}(Q(w), z(w))`.
* {forward}`TauCeti.ContinuousRep.IsAttached.twist_of_scaleRoots_eq_of_compactSpace`: specialization
  for a compact topological monoid $`H`, where the norm bound holds automatically.

## Provenance

Adapted and generalized from the source's twist-by-character lemma for attached Galois
representations in [src/Lib/GaloisRep/Main/AllRanks.lean][AllRanks] of grh-lean
(https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[AllRanks]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/AllRanks.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Filter Topology NumberField IsDedekindDomain Polynomial
open scoped Polynomial

namespace TauCeti.ContinuousRep

open GaloisRep

namespace IsAttached

variable {F H K M : Type*} [Field F] [Monoid H] [TopologicalSpace H] [NormedField K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] [TopologicalSpace M] [ContinuousSMul K M]
  {ρ : ContinuousRep H K M} {P Q : HeightOneSpectrum (𝓞 F) → K[X]}
  {z : HeightOneSpectrum (𝓞 F) → K} {j : H → Field.absoluteGaloisGroup F}

/-- If {lean}`ρ` is attached to {lean}`Q` through {lean}`j` and {lean}`χ : H →ₜ* Kˣ` is a continuous
character such that, along {lean}`mostFrobenii F` for every $`x : H` with
$`j(x) = \operatorname{frob}(y)`, we have $`\|(\chi x : K)\| \le 1`,
$`(\chi(x) : K) = z(\operatorname{place}(y))`,
{lean}`∀ y : FrobeniusDatum F, (Q y.place).natDegree = Module.finrank K M`, and
{lean}`∀ y : FrobeniusDatum F, (Q y.place).scaleRoots (z y.place) = P y.place`, then
{lean}`ρ.twist χ` is attached to {lean}`P` through {lean}`j`.
-/
theorem twist_of_scaleRoots_eq (hρ : ρ.IsAttached Q j) (χ : H →ₜ* Kˣ)
    (hev : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      ‖(χ x : K)‖ ≤ 1 ∧ (χ x : K) = z y.place ∧
        (Q y.place).natDegree = Module.finrank K M ∧
        (Q y.place).scaleRoots (z y.place) = P y.place) :
    (ρ.twist χ).IsAttached P j := by
  obtain ⟨hρ_ss, hρ_open, hρ_approx⟩ := isAttached_iff_supNorm_le.mp hρ
  rw [isAttached_iff_supNorm_le]
  refine ⟨by
    rw [toRepresentation_twist]
    exact (Representation.isSemisimpleRepresentation_charTwist_iff (χ : H →* Kˣ)
      ρ.toRepresentation).mpr hρ_ss, hρ_open, fun η hη ↦ ?_⟩
  exact (eventually_norm_coeff_charpoly_twist_sub_le
      (l := mostFrobenii F) (R := fun y x ↦ j x = y.frob)
      (Q := fun y ↦ Q y.place) (P := fun y ↦ P y.place) (z := fun y ↦ z y.place) ρ χ
      ((hρ_approx η hη).mono fun _ hy x hx ↦ Polynomial.supNorm_le_iff.mp (hy x hx))
      hev).mono fun _ hy x hx ↦ Polynomial.supNorm_le_iff.mpr (hy x hx)

/-- If {lean}`H` is compact, {lean}`ρ` is attached to {lean}`Q` through {lean}`j`, and
{lean}`χ : H →ₜ* Kˣ` is a continuous character whose values along {lean}`mostFrobenii F` match
{lean}`z` with {lean}`∀ y : FrobeniusDatum F, (Q y.place).natDegree = Module.finrank K M` and
{lean}`∀ y : FrobeniusDatum F, (Q y.place).scaleRoots (z y.place) = P y.place`, then
{lean}`ρ.twist χ` is attached to {lean}`P` through {lean}`j`. -/
theorem twist_of_scaleRoots_eq_of_compactSpace [CompactSpace H] (hρ : ρ.IsAttached Q j)
    (χ : H →ₜ* Kˣ)
    (hev : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∀ x : H, j x = y.frob →
      (χ x : K) = z y.place ∧ (Q y.place).natDegree = Module.finrank K M ∧
        (Q y.place).scaleRoots (z y.place) = P y.place) :
    (ρ.twist χ).IsAttached P j :=
  hρ.twist_of_scaleRoots_eq χ <| hev.mono fun _ hy x hx ↦
    ⟨(ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace χ x).le, hy x hx⟩

end IsAttached

end TauCeti.ContinuousRep
