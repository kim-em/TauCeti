/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Volume
import TauCeti.Topology.MetricSpace.Polish.LocallyCompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Disintegration of the volume of a floor over its quadrics

Let $`A` be a place ({name}`TauCeti.HermitianPlace`), $`h = \operatorname{splitGram}(\varrho, T)`
the split form on $`A^{\operatorname{SplitIndex}(\varrho, \mu)}`, and $`V_b` the span of the basis
vectors of floor at least $`b`, with the Haar measure
$`\operatorname{floorVolume}(A, \varrho, \mu, b)`. Suppose that $`\det T` is a unit $`u` of modulus
$`\operatorname{distribHaarChar}(A, u) = 1`. Then for a hyperbolic basis $`F` of the middle block
the quadric measures {name}`TauCeti.HyperbolicBasis.floorQuadricMeasure` of floor $`b \le \varrho`
disintegrate this Haar measure along $`h`. As disintegrations are unique, a matrix that preserves
$`h` and the Haar measure of $`V_b` preserves each of the quadric measures of floor $`b`; such
matrices are given by {name}`TauCeti.HermitianPlace.map_mulVec_floorVolume`.

## Main results

* {forward}`TauCeti.HyperbolicBasis.isDisintegration_floorQuadricMeasure`: when $`\det T` is a unit
  of modulus $`1`, the quadric measures of floor $`b` disintegrate the Haar measure of $`V_b`.
* {forward}`TauCeti.HyperbolicBasis.map_mulVec_floorQuadricMeasure`: when $`\det T` is a unit of
  modulus $`1`, a left-invertible matrix that preserves the form and the Haar measure of $`V_b`
  preserves the quadric measures of floor $`b`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
[grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean][FloorMeasures], declaration on the
disintegration of the floor volume by the quadric measures of a hyperbolic basis, and
[grh/src/New/Spanning/Frames/Levels.lean][Levels], declaration on the preservation of measure by
matrix-vector multiplication at orbit points, whose step about the quadric measures of $`V_b` is
stated here for matrices.

[FloorMeasures]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean
[Levels]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Levels.lean
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {μ : Type*} [Fintype μ]
  [DecidableEq μ] {ϱ : ℕ} [ContinuousStar A] [T2Space A] [SecondCountableTopology A]
  [BorelSpace A]

namespace HyperbolicBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : Matrix μ μ A} {m : ℕ}
  (F : HyperbolicBasis T ι m) {b : ℕ} {u : Aˣ}

/-- For $`b \le \varrho`, the quadric measures of floor {lean}`b` disintegrate the Haar measure of
$`V_b` along the split form, when {lean}`det T` is a unit of modulus $`1`. -/
theorem isDisintegration_floorQuadricMeasure (hb : b ≤ ϱ) (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) :
    P.IsDisintegration (splitGram ϱ T) (floorVolume A ϱ μ b) (F.floorQuadricMeasure P ϱ b) := by
  classical
  have := P.isAddHaarMeasure_volume
  let G : Matrix (FloorPairs ϱ b m ⊕ ι ⊕ FloorPairs ϱ b m) _ A :=
    hyperbolicGram (FloorPairs ϱ b m) (1 : Matrix ι ι A)
  -- the Gram matrix of `F.floorBasis ϱ b` has square one, which gives a left inverse
  have h_sq : splitGram 1 G * splitGram 1 G = 1 := by
    have hG : G * G = 1 := by
      ext (i | i | i) (j | j | j) <;>
        simp [G, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [splitGram_mul_splitGram, hG, fromBlocks_one, fromBlocks_one]
    congr!
  have h_left : splitGram 1 G * ((F.floorBasis ϱ b)ᴴ * splitGram ϱ T) * F.floorBasis ϱ b = 1 := by
    rw [Matrix.mul_assoc, F.gram_floorBasis, h_sq]
  have h := (P.isDisintegration_quadricMeasure (isHermitian_hyperbolicGram
    (κ := FloorPairs ϱ b m) (isHermitian_one (n := ι) (α := A)))).map P (F.gram_floorBasis b) h_left
  rw [← F.map_floorBasis_volume b P hb hu h_mod]
  rw [funext (F.floorQuadricMeasure_def P ϱ b)]
  exact h

/-- A matrix {lean}`M` with a left inverse that preserves the split form and the Haar measure of
$`V_b`, $`b \le \varrho`, preserves every quadric measure of floor {lean}`b`, when {lean}`det T` is
a unit of modulus $`1`. -/
theorem map_mulVec_floorQuadricMeasure (hb : b ≤ ϱ) (hu : T.det = u)
    (h_mod : distribHaarChar A u = 1) {M L : Matrix (SplitIndex ϱ μ) (SplitIndex ϱ μ) A}
    (hL : L * M = 1) (h_form : Mᴴ * splitGram ϱ T * M = splitGram ϱ T)
    (h_vol : (floorVolume A ϱ μ b).map (M *ᵥ ·) = floorVolume A ϱ μ b) (β : skewAdjoint A) :
    (F.floorQuadricMeasure P ϱ b β).map (M *ᵥ ·) = F.floorQuadricMeasure P ϱ b β := by
  have := polishSpace_of_weaklyLocallyCompactSpace A
  have h := F.isDisintegration_floorQuadricMeasure P hb hu h_mod
  have h_image := h.map P h_form hL
  exact congrFun ((h_vol ▸ h_image).unique P h) β

end HyperbolicBasis

end TauCeti
