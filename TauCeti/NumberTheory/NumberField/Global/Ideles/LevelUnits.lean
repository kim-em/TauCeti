/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Units.Log.FiniteIndex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import scripts.DocRoles

set_option doc.verso true

/-!
# The units of a number field at a level of the finite ideles

Let $`K` be a number field with ring of integers $`\mathcal{O} K`, and let $`U` be an open subgroup
of the finite ideles $`\mathbb{A}_{K,f}^x`. This file shows that the weighted logarithms of the
units at level $`U` form a full lattice of rank $`r_1 + r_2 - 1` in the hyperplane of vectors on the
infinite places with coordinate sum zero.

{module}`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup` defines
{name}`Subgroup.levelUnits`, the units of $`\mathcal{O} K` whose principal finite ideles lie in
$`U`. It identifies these units with $`K^x \cap U` when $`U` is contained in the everywhere-integral
ideles ({name}`Subgroup.map_levelUnits_eq_comap_unitEmbedding`). The finite-index theorem
{name}`Subgroup.finiteIndex_levelUnits` is in
{module}`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology`.

## Main results

* {forward}`TauCeti.isZLattice_unitLogLattice_levelUnits` and
  {forward}`TauCeti.finrank_unitLogLattice_levelUnits`: for open $`U`, their logarithms form a full
  lattice of rank $`r_1 + r_2 - 1`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent.
  Math. 211 (2018), §8.2.
-/

public noncomputable section

open IsDedekindDomain Module NumberField
open scoped NumberField

namespace TauCeti

variable {K : Type*} [Field K] [NumberField K]

/-- *Units at an open level form a full logarithmic lattice.* If {lean}`U` is an open subgroup of
the finite ideles, then the weighted logarithms of the units at level {lean}`U` form a full lattice
in the hyperplane of vectors on the infinite places with coordinate sum zero. -/
theorem isZLattice_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    IsZLattice ℝ U.levelUnits.unitLogLattice :=
  have := U.finiteIndex_levelUnits hU
  inferInstance

/-- *Units at an open level form a lattice of rank $`r_1 + r_2 - 1`.* If {lean}`U` is an open
subgroup of the finite ideles, then the logarithmic lattice of the units at level {lean}`U` has rank
{lean}`NumberField.Units.rank K`, which equals r₁ + r₂ − 1. -/
theorem finrank_unitLogLattice_levelUnits {U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hU : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    finrank ℤ U.levelUnits.unitLogLattice = Units.rank K :=
  have := U.finiteIndex_levelUnits hU
  U.levelUnits.finrank_unitLogLattice

end TauCeti
