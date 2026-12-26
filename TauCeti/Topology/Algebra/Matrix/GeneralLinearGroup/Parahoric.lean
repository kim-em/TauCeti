/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular

import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of parahoric subgroups of $`\operatorname{GL}_m`

Let $`K` be a valued field with valuation $`v : \operatorname{Valuation}(K, \Gamma_0)` and valuation
subring $`\mathcal{O}`, and let $`m` be a finite index type. This file deduces the openness and
compactness of the parahoric subgroup
$`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(\mathcal{O}))` inside
$`\operatorname{GL}_m(K)` from the general residue-preimage results in
{module}`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring`.

## Main results

* {forward}`TauCeti.isOpen_map_parahoricSubgroup`:
  $`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(\mathcal{O}))` is open in
  $`\operatorname{GL}_m(K)`.
* {forward}`TauCeti.isCompact_map_parahoricSubgroup`: when $`\mathcal{O}` is compact,
  $`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(\mathcal{O}))` is compact in
  $`\operatorname{GL}_m(K)`.

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
PBC), [src/Lib/LocalGL/Iwahori/ParahoricStructure.lean][ParahoricStructure]
(the source's {name}`CompactSpace` instance for its block parahoric subgroup blockParahoric $`b`).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ParahoricStructure]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/ParahoricStructure.lean
-/

public section

namespace TauCeti

open Matrix

variable {K Γ₀ m α : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]
  [Fintype m] [DecidableEq m] [LinearOrder α]

/-- Every parahoric subgroup
$`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(\mathcal{O}))` is open in
$`\operatorname{GL}_m(K)`. -/
theorem isOpen_map_parahoricSubgroup (τ : m → α) :
    IsOpen (((parahoricSubgroup τ
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_blockTriangularGroup]
  exact isOpen_map_comap_residue (K := K) (blockTriangularGroup _ (OrderDual.toDual ∘ τ))

/-- When $`\mathcal{O}` is compact,
$`\operatorname{parahoricSubgroup}(\tau, \operatorname{maximalIdeal}(\mathcal{O}))` is compact in
$`\operatorname{GL}_m(K)`. -/
theorem isCompact_map_parahoricSubgroup [CompactSpace (Valued.v (R := K)).valuationSubring]
    (τ : m → α) :
    IsCompact (((parahoricSubgroup τ
      (IsLocalRing.maximalIdeal (Valued.v (R := K)).valuationSubring)).map
      (GeneralLinearGroup.map (algebraMap _ K)) : Subgroup (GL m K)) : Set (GL m K)) := by
  rw [← comap_generalLinearGroupMap_residue_blockTriangularGroup]
  exact isCompact_map_comap_residue (K := K) (blockTriangularGroup _ (OrderDual.toDual ∘ τ))

end TauCeti
