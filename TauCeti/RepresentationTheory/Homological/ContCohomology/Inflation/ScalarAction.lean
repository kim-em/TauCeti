/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ScalarAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Inflation is $`R`-linear

For a normal subgroup $`N` of a topological group $`G` and a discrete $`G`-module $`M` that is a
module over a semiring $`R` whose scalars commute with the action of $`G`, the invariants $`M^N` are
an $`R`-module as well ({name}`TauCeti.moduleFixedPointsAddSubgroup`), and both $`H^n(G / N, M^N)`
and $`H^n(G, M)` carry the action {name}`TauCeti.ContinuousCohomology.instModuleOfDiscreteModule` of
$`R`. This file shows that inflation between them commutes with these actions.

## Main results

* {forward}`TauCeti.ContinuousCohomology.infl_coeffMap_ofDiscreteModuleQuotient_smul`: inflation
  $`H^n(G / N, M^N) \longrightarrow H^n(G, M)`, read through the coefficient dictionary
  {name}`TauCeti.ofDiscreteModuleQuotient`, is $`R`-linear.

## References

It builds on the existing Tau Ceti files
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.ScalarAction` (the $`R`-module
structure and the $`R`-linearity of maps of compatible pairs) and
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison` (inflation
read through the coefficient dictionary as the map of a compatible pair).
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousCohomology

open _root_.ContinuousCohomology

universe v w

variable {R : Type w} [Semiring R] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {M : Type v} [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [SMulCommClass G R M] (N : Subgroup G) [N.Normal]

/-- *Inflation is {lean}`R`-linear.* Inflation $`H^n(G / N, M^N) \longrightarrow H^n(G, M)`, read
through the coefficient dictionary {name}`ofDiscreteModuleQuotient` between $`M^N` and the canonical
{lean}`N`-invariants of {lean}`M`, commutes with the actions of {lean}`R`. The scalars act on $`M^N`
as on {lean}`M` ({name}`TauCeti.moduleFixedPointsAddSubgroup`). -/
theorem infl_coeffMap_ofDiscreteModuleQuotient_smul (n : ℕ) (r : R)
    (x : continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M))) :
    infl N (ofDiscreteModule ℤ G M) n (coeffMap (ofDiscreteModuleQuotient G M N) n (r • x)) =
      r • infl N (ofDiscreteModule ℤ G M) n (coeffMap (ofDiscreteModuleQuotient G M N) n x) := by
  -- Read through the dictionary, inflation is the map of the compatible pair of `G → G ⧸ N` and
  -- the inclusion `M ^ N ↪ M`, which is the `R`-linear `fixedPointsLinearSubtype R`.
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ContCohomology.coeffMap_ofDiscreteModuleQuotient_comp_infl]
  simpa only [toAddMonoidHom_fixedPointsLinearSubtype] using
    map_ofDiscreteModulePair_smul (Subgroup.quotientMkContinuousMonoidHom N)
      (fixedPointsLinearSubtype R) (fun g m ↦ by
        simpa only [fixedPointsLinearSubtype_apply, AddSubgroup.coe_subtype] using
          N.fixedPoints_subtype_quotientMk_smul g m)
      n r x

end ContinuousCohomology

end TauCeti
