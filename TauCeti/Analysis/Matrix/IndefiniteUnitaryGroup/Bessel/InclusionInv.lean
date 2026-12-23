/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Inclusion
-- Public so that importers find `μ.IsInvInvariant` for a Haar measure `μ` on `U(κ)`: a finite
-- left-invariant measure is inversion-invariant (an instance), and `U(κ)` is second countable.
public import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
-- Proof-only: the general linear group is a topological group, so inversion is measurable.
import Mathlib.Topology.Algebra.Group.Units
-- Proof-only: images of inversion-invariant measures under homomorphisms.
import TauCeti.MeasureTheory.Group.Measure
import scripts.DocRoles

set_option doc.verso true

/-!
# The image of Haar measure of $`U(X_0)` in the split unitary group is inversion-invariant

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}` and
$`\iota = \operatorname{splitInclusion}(\varrho, N)` the embedding of the unitary group $`U(\kappa)`
of $`X_0 = \mathbb{k}^{\kappa}` in the unitary group of the split form of
$`\operatorname{diag}(1_{\kappa}, -N)`. Since $`\iota` is a continuous homomorphism, the image
$`\iota_* \mu` of an inversion-invariant measure $`\mu` on $`U(\kappa)` is inversion-invariant. This
applies to the Haar measure of the compact group $`U(\kappa)`: instance search finds its
inversion-invariance through
{name}`MeasureTheory.Measure.IsMulLeftInvariant.isInvInvariant_of_isFiniteMeasure`.

## Main results

* {forward}`TauCeti.isInvInvariant_map_splitInclusion`: $`\iota_* \mu` is inversion-invariant for
  every inversion-invariant measure $`\mu` on $`U(\kappa)` (an instance).

## References

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
  PBC), file [grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean][FloorFibre], the
  inversion-invariance instance for $`\operatorname{embedH}_* \operatorname{volume}`. There
  $`\mathbb{k} = \mathbb{C}`, $`N = 1` and $`\mu` is the Haar measure; here $`\mu` is any
  inversion-invariant measure.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[FloorFibre]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorFibre.lean
-/

public section

open Matrix MeasureTheory

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- *The image of Haar measure of $`U(X_0)` is inversion-invariant.* For an inversion-invariant
measure {lean}`μ` on $`U(\kappa)`, such as its Haar measure, the image $`\iota_* \mu` under the
inclusion $`\iota` in the split unitary group is invariant under inversion. -/
instance isInvInvariant_map_splitInclusion {N : 𝕜} [MeasurableSpace (unitaryGroup κ 𝕜)]
    [BorelSpace (unitaryGroup κ 𝕜)]
    [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    [BorelSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) N)))]
    (μ : Measure (unitaryGroup κ 𝕜)) [μ.IsInvInvariant] :
    (μ.map (splitInclusion ϱ N)).IsInvInvariant :=
  Measure.isInvInvariant_map μ (continuous_splitInclusion ϱ N).measurable.aemeasurable

end TauCeti
