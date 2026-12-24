/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals over lattice tori as integrals over fundamental domains

Let $`L` be a full lattice in $`\mathbb{R}^d` and $`\mathcal{F}` a fundamental domain of $`L`. The
covering map $`\mathbb{R}^d \to \mathbb{R}^d / L` is measure preserving from Lebesgue measure
restricted to $`\mathcal{F}` to the measure of the torus
({forward}`TauCeti.HardSphere.LatticeTorus.measurePreserving_mk`), so the measure of the torus is
the image of Lebesgue measure restricted to $`\mathcal{F}`, whichever fundamental domain is used.
Hence the integral of a function $`G` on the torus is the integral of $`G \circ mk` over
$`\mathcal{F}`. A measurable $`L`-periodic function $`g` on $`\mathbb{R}^d` descends to a measurable
function {name}`QuotientAddGroup.liftPeriodic` applied to the additive subgroup L.toAddSubgroup of
$`L`, to $`g` and to the periodicity proof hg on the torus, whose integral is the integral of $`g`
over $`\mathcal{F}`. Every basis parallelepiped {name}`ZSpan.fundamentalDomain` of $`L` is such a
fundamental domain ({name}`ZLattice.isAddFundamentalDomain`).

These specialise the statements for the lattice quotient measure {name}`ZLattice.quotientHaar` of
{module}`TauCeti.Algebra.Module.ZLattice.Quotient.Haar` to Lebesgue measure on $`\mathbb{R}^d`.

## Main results

* {forward}`TauCeti.HardSphere.LatticeTorus.measurePreserving_mk`: the covering map is measure
  preserving from Lebesgue measure restricted to a fundamental domain.
* {forward}`TauCeti.HardSphere.LatticeTorus.map_restrict_eq_volume`: the measure of the torus is the
  image of Lebesgue measure restricted to any fundamental domain.
* {forward}`TauCeti.HardSphere.LatticeTorus.lintegral_eq_setLIntegral`,
  {forward}`TauCeti.HardSphere.LatticeTorus.integral_eq_setIntegral`: integrals over the torus are
  integrals over a fundamental domain.
* {forward}`TauCeti.HardSphere.LatticeTorus.lintegral_eq_setLIntegral_fundamentalDomain`: the same
  over the parallelepiped of a lattice basis.
* {forward}`TauCeti.HardSphere.LatticeTorus.lintegral_liftPeriodic`,
  {forward}`TauCeti.HardSphere.LatticeTorus.integral_liftPeriodic`: the integral over the torus of
  the function induced by a measurable $`L`-periodic function is its integral over a fundamental
  domain.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.HardSphere.LatticeTorus

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ} (L : Submodule ℤ E[d]) [DiscreteTopology L] [IsZLattice ℝ L]
  {𝓕 : Set E[d]}

/-- The covering map of a lattice torus is measure preserving from Lebesgue measure restricted to
a fundamental domain of the lattice to the measure of the torus. -/
theorem measurePreserving_mk (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) :
    MeasurePreserving (mk L) (volume.restrict 𝓕) volume := by
  rw [coe_mk]
  exact ZLattice.measurePreserving_quotientHaar L h𝓕

/-- The measure of a lattice torus is the image of Lebesgue measure restricted to any fundamental
domain of the lattice. -/
theorem map_restrict_eq_volume (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) :
    (volume.restrict 𝓕).map (mk L) = volume :=
  (measurePreserving_mk L h𝓕).map_eq

/-- The integral of a measurable function $`G \ge 0` over a lattice torus is the integral of
$`G \circ mk` over any fundamental domain of the lattice. -/
theorem lintegral_eq_setLIntegral (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume)
    {G : LatticeTorus L → ℝ≥0∞} (hG : AEMeasurable G volume) :
    ∫⁻ x, G x = ∫⁻ a in 𝓕, G (mk L a) := by
  rw [coe_mk]
  exact ZLattice.lintegral_quotientHaar_eq_setLIntegral L h𝓕 hG

/-- The integral of a function {lean}`G` over a lattice torus is the integral of $`G \circ mk` over
any fundamental domain of the lattice. -/
theorem integral_eq_setIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) {G : LatticeTorus L → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫ x, G x = ∫ a in 𝓕, G (mk L a) := by
  rw [coe_mk]
  exact ZLattice.integral_quotientHaar_eq_setIntegral L h𝓕 hG

/-- The integral of a measurable function $`G \ge 0` over a lattice torus is the integral of
$`G \circ mk` over the parallelepiped spanned by any basis of the lattice. -/
theorem lintegral_eq_setLIntegral_fundamentalDomain {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ L) {G : LatticeTorus L → ℝ≥0∞} (hG : AEMeasurable G volume) :
    ∫⁻ x, G x = ∫⁻ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G (mk L a) :=
  lintegral_eq_setLIntegral L (ZLattice.isAddFundamentalDomain b volume) hG

/-- The integral of a function {lean}`G` over a lattice torus is the integral of $`G \circ mk` over
the parallelepiped spanned by any basis of the lattice. -/
theorem integral_eq_setIntegral_fundamentalDomain {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ L) {G : LatticeTorus L → F}
    (hG : AEStronglyMeasurable G volume) :
    ∫ x, G x = ∫ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G (mk L a) :=
  integral_eq_setIntegral L (ZLattice.isAddFundamentalDomain b volume) hG

/-- The integral over a lattice torus of the function induced by a measurable {lean}`L`-periodic
function $`g \ge 0` on $`\mathbb{R}^d` is the integral of {lean}`g` over any fundamental domain of
the lattice. -/
theorem lintegral_liftPeriodic (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume)
    {g : E[d] → ℝ≥0∞} (hg : ∀ a, ∀ v ∈ L.toAddSubgroup, g (a + v) = g a) (hm : Measurable g) :
    ∫⁻ x : LatticeTorus L, QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg x = ∫⁻ a in 𝓕, g a :=
  ZLattice.lintegral_quotientHaar_liftPeriodic L h𝓕 hg hm

/-- The integral over a lattice torus of the function induced by a strongly measurable
{lean}`L`-periodic function {lean}`g` on $`\mathbb{R}^d` is the integral of {lean}`g` over any
fundamental domain of the lattice. -/
theorem integral_liftPeriodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 volume) {g : E[d] → F}
    (hg : ∀ a, ∀ v ∈ L.toAddSubgroup, g (a + v) = g a) (hm : StronglyMeasurable g) :
    ∫ x : LatticeTorus L, QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg x = ∫ a in 𝓕, g a :=
  ZLattice.integral_quotientHaar_liftPeriodic L h𝓕 hg hm

end TauCeti.HardSphere.LatticeTorus
