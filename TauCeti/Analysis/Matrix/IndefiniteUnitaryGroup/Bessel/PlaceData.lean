/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.LowerFloorMeasure
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Quadric
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import scripts.DocRoles

set_option doc.verso true

/-!
# Place data and the measures of the floors

Let $`A` be a place ({name}`TauCeti.HermitianPlace`), $`T` a hermitian matrix on
{forward_lean}`κ ⊕ Unit`, and $`G` the unitary group of the split form
$`h = \operatorname{splitGram}(\varrho, T)` on $`A^{\operatorname{BesselIndex}(\varrho, \kappa)}`,
with the frame $`f = (e_0, \ldots, e_{\varrho-1}, z)` ({name}`TauCeti.besselFrame`). Let
$`G_l = \operatorname{floorFixingSubgroup}(\varrho, T, l)` ({name}`TauCeti.floorFixingSubgroup`) be
the fixer of the basis vectors of floor below $`l`, $`H = G_{\varrho+1}` and
$`U = \operatorname{besselU}(\varrho, T)` ({name}`TauCeti.besselU`).

A *place datum* ({forward}`TauCeti.PlaceData`) consists of a hyperbolic basis of the middle block, a
measure $`\theta_{\mathrm{top}}` of the top floor $`G_{\varrho}`, a measure $`\mu_H` of $`H`, a
level, a set of close pairs of vectors, a compact set $`K` of $`G` and a set of positions. This file
uses only the hyperbolic basis and the two measures, to build the measures of the floors. The other
data are carried for the later steps of the construction at one place: the level is a self-adjoint
unit, the close pairs form an open neighbourhood of $`(0, 0)` with compact closure, the box $`K` is
compact with $`\mu_H\{h \mid h g \in U K\} \le 1` for every $`g`, and the positions form a
measurable set. The structure asks nothing more of them. The condition on $`\theta_{\mathrm{top}}`
is that its image under $`\sigma \mapsto \sigma^{-1} z` ({name}`TauCeti.frameOrbitPoint`, measurable
by {forward}`TauCeti.measurable_frameOrbitPoint`) is the quadric measure of the top floor, that is
the one on the quadric $`h(y, y) = h(z, z)` of the span of the middle block. The measure
{name}`TauCeti.HyperbolicBasis.floorQuadricMeasure` with skew parameter $`\beta` lives on
$`h(y, y) = \delta^{-1}\beta`, so the parameter of the quadric through $`f_b` is
$`\beta = \delta h(f_b, f_b)` ({forward}`TauCeti.HermitianPlace.frameSkew`): this is
$`\delta h(z, z)` on the top floor, and $`0` on the floors $`b < \varrho`.

From these data one gets a measure $`\theta_l` on $`G_l` for every floor $`l`
({forward}`TauCeti.PlaceData.floorMeasure`): the measure
{name}`TauCeti.HermitianPlace.lowerFloorMeasure` for $`l < \varrho`, then
$`\theta_{\varrho} = \theta_{\mathrm{top}}` and $`\theta_{\varrho+1} = \mu_H`, and the unit mass at
$`1` for $`l \ge \varrho + 2`.

## Main definitions

* {forward}`TauCeti.HermitianPlace.frameSkew`: the skew element $`\delta h(f_b, f_b)`.
* {forward}`TauCeti.PlaceData`: place data.
* {forward}`TauCeti.PlaceData.floorMeasure`: the measure $`\theta_l` of floor $`l`.

## Main results

* {forward}`TauCeti.PlaceData.floorMeasure_of_lt`, {forward}`TauCeti.PlaceData.floorMeasure_top`,
  {forward}`TauCeti.PlaceData.floorMeasure_succ_top`,
  {forward}`TauCeti.PlaceData.floorMeasure_of_gt`: the measure $`\theta_l` on each floor.
* {forward}`TauCeti.measurable_frameOrbitPoint`: $`\sigma \mapsto \sigma^{-1} f_b` is measurable.
* {forward}`TauCeti.PlaceData.ae_floorMeasure_mem_floorFixingSubgroup`: $`\theta_l` is carried by
  $`G_l`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
[grh/src/New/Spanning/Frames/Levels.lean][Levels], declarations New.Floors.PlaceData (here
{forward}`TauCeti.PlaceData`), New.Floors.PlaceData.floorMeasure (here
{forward}`TauCeti.PlaceData.floorMeasure`) and the source's lemma that each floor measure is carried
by its floor group, and [grh/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean][FloorGroups],
declaration New.Floors.FloorGroups.orbitPoint (here {name}`TauCeti.frameOrbitPoint`). The
conjunctions among the fields of grh-lean's structure are separate fields here, and the condition on
$`\det T`, a field of grh-lean's hyperbolic bases, is a field of the place datum.

[Levels]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Levels.lean
[FloorGroups]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Bruhat/FloorGroups.lean
-/

public section

open MeasureTheory Matrix
open scoped ENNReal MeasureTheory Pointwise

namespace TauCeti

/-! ### The frame vectors and their quadrics -/

/-- The vector $`\sigma^{-1} f_b` of a frame vector $`f_b` is measurable in $`\sigma`. -/
@[fun_prop]
theorem measurable_frameOrbitPoint {R : Type*} [CommRing R] [StarRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [MeasurableSpace R] [SecondCountableTopology R] [BorelSpace R] {ϱ : ℕ}
    {κ : Type*} [Fintype κ] [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) R}
    [OpensMeasurableSpace (unitaryGroupOf (splitGram ϱ T))] (b : Fin (ϱ + 1)) :
    Measurable (frameOrbitPoint (T := T) b) :=
  (continuous_frameOrbitPoint b).measurable

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*}
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}

namespace HermitianPlace

variable (P : HermitianPlace A) (hT : T.IsHermitian)

/-- The skew element $`\beta = \delta h(f_b, f_b)` for a vector $`f_b` of the frame
$`(e_0, \ldots, e_{\varrho-1}, z)`: the quadric $`h(y, y) = \delta^{-1}\beta` is the one through
$`f_b`. -/
def frameSkew (b : Fin (ϱ + 1)) : skewAdjoint A :=
  ⟨P.δ * splitGram ϱ T (besselFrame b) (besselFrame b), by
    rw [← smul_eq_mul]
    exact (show IsSelfAdjoint (splitGram ϱ T (besselFrame b) (besselFrame b)) from
      (isHermitian_hyperbolicGram hT).apply _ _).smul_mem_skewAdjoint
      (skewAdjoint.mem_iff.mpr P.star_δ)⟩

@[simp]
theorem coe_frameSkew (b : Fin (ϱ + 1)) :
    (P.frameSkew hT b : A) = P.δ * splitGram ϱ T (besselFrame b) (besselFrame b) := (rfl)

/-- On a floor $`b < \varrho` the frame vector $`e_b` is isotropic and the skew element is $`0`. -/
@[simp]
theorem frameSkew_castSucc (b : Fin ϱ) : P.frameSkew hT b.castSucc = 0 := by
  ext
  simp

/-- On the top floor the skew element is $`\delta h(z, z)`. -/
theorem coe_frameSkew_last :
    (P.frameSkew hT (Fin.last ϱ) : A) = P.δ * T (.inr ()) (.inr ()) := by
  simp

end HermitianPlace

/-! ### Place data -/

variable [Fintype κ] [DecidableEq κ]

/-- A *place datum* for the unitary group $`G` of the split form of a hermitian {lean}`T`, at the
place {lean}`P`: a hyperbolic basis of the middle block with {lean}`m` further pairs and orthonormal
part indexed by {lean}`ι`, where {lean}`det T` has modulus $`1`; a measure of the top floor and a
measure of $`H = \operatorname{besselH}(\varrho, T)`; the level, a unit; a set of close pairs of
vectors; a compact set $`K` of $`G`, the box; and a set of positions in $`G`. -/
structure PlaceData (P : HermitianPlace A) (ϱ : ℕ) (hT : T.IsHermitian) (ι : Type*) [Fintype ι]
    [DecidableEq ι] (m : ℕ) extends HyperbolicBasis T ι m where
  /-- The determinant of {lean}`T` is a unit of modulus $`1`. -/
  exists_det_eq : ∃ u : Aˣ, T.det = u ∧ distribHaarChar A u = 1
  /-- The measure $`\theta_{\mathrm{top}}` of the top floor. -/
  topFloorMeasure : Measure (unitaryGroupOf (splitGram ϱ T))
  /-- $`\theta_{\mathrm{top}}` is s-finite. -/
  [sFinite_topFloorMeasure : SFinite topFloorMeasure]
  /-- $`\theta_{\mathrm{top}}` is carried by the fixer $`G_{\varrho}` of the hyperbolic pairs. -/
  ae_topFloorMeasure_mem_floorFixingSubgroup : ∀ᵐ σ ∂topFloorMeasure, σ ∈ floorFixingSubgroup ϱ T ϱ
  /-- The image of $`\theta_{\mathrm{top}}` under $`\sigma \mapsto \sigma^{-1} z` is the quadric
  measure of the top floor, the one of the quadric $`h(y, y) = h(z, z)`. -/
  map_topFloorMeasure : topFloorMeasure.map (frameOrbitPoint (Fin.last ϱ)) =
    toHyperbolicBasis.floorQuadricMeasure P ϱ ϱ (P.frameSkew hT (Fin.last ϱ))
  /-- The measure $`\mu_H` of $`H`. -/
  measureH : Measure (unitaryGroupOf (splitGram ϱ T))
  /-- $`\mu_H` is s-finite. -/
  [sFinite_measureH : SFinite measureH]
  /-- $`\mu_H` is not zero. -/
  [neZero_measureH : NeZero measureH]
  /-- $`\mu_H` is carried by $`H`. -/
  ae_measureH_mem_besselH : ∀ᵐ h ∂measureH, h ∈ besselH ϱ T
  /-- $`\mu_H` is invariant under right translation by $`H`. -/
  map_mul_right_measureH : ∀ s ∈ besselH ϱ T, measureH.map (· * s) = measureH
  /-- The level, a unit. -/
  level : Aˣ
  /-- The level is fixed by the involution. -/
  star_level : star (level : A) = level
  /-- The set of close pairs of vectors. -/
  closePairs : Set ((BesselIndex ϱ κ → A) × (BesselIndex ϱ κ → A))
  /-- The set of close pairs is open. -/
  isOpen_closePairs : IsOpen closePairs
  /-- The pair $`(0, 0)` is close. -/
  zero_mem_closePairs : 0 ∈ closePairs
  /-- The set of close pairs has compact closure. -/
  isCompact_closure_closePairs : IsCompact (closure closePairs)
  /-- The box $`K`. -/
  box : Set (unitaryGroupOf (splitGram ϱ T))
  /-- The box is compact. -/
  isCompact_box : IsCompact box
  /-- For every {lean}`g`, the $`h` with $`h g \in U K` have mass at most $`1` for $`\mu_H`. -/
  measureH_setOf_mul_mem_le_one : ∀ g : unitaryGroupOf (splitGram ϱ T),
    measureH {h | h * g ∈ (besselU ϱ T : Set (unitaryGroupOf (splitGram ϱ T))) * box} ≤ 1
  /-- A set of positions in $`G`. -/
  positions : Set (unitaryGroupOf (splitGram ϱ T))
  /-- The set of positions is measurable. -/
  measurableSet_positions : MeasurableSet positions

namespace PlaceData

attribute [instance] sFinite_topFloorMeasure sFinite_measureH neZero_measureH

variable {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : ℕ} (F : PlaceData P ϱ hT ι m) {l : ℕ}

/-! ### The measures of the floors -/

/-- The measure $`\theta_l` of floor {lean}`l`, on the fixer $`G_l` of the basis vectors of floor
below {lean}`l`: the measure {name}`TauCeti.HermitianPlace.lowerFloorMeasure` for $`l < \varrho`,
the measure $`\theta_{\mathrm{top}}` for $`l = \varrho`, the measure $`\mu_H` for
$`l = \varrho + 1`, and the unit mass at $`1` for higher floors. -/
noncomputable def floorMeasure (l : ℕ) : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  if h : l < ϱ then P.lowerFloorMeasure hT ⟨l, h⟩
  else if l = ϱ then F.topFloorMeasure
  else if l = ϱ + 1 then F.measureH
  else .dirac 1

/-- $`\theta_l` for $`l < \varrho`. -/
theorem floorMeasure_of_lt (h : l < ϱ) : F.floorMeasure l = P.lowerFloorMeasure hT ⟨l, h⟩ := by
  simp [floorMeasure, h]

/-- $`\theta_{\varrho} = \theta_{\mathrm{top}}`. -/
@[simp]
theorem floorMeasure_top : F.floorMeasure ϱ = F.topFloorMeasure := by
  simp [floorMeasure]

/-- $`\theta_{\varrho+1} = \mu_H`. -/
@[simp]
theorem floorMeasure_succ_top : F.floorMeasure (ϱ + 1) = F.measureH := by
  simp [floorMeasure]

/-- $`\theta_l` is the unit mass at $`1` for $`l \ge \varrho + 2`. -/
theorem floorMeasure_of_gt (h : ϱ + 1 < l) : F.floorMeasure l = .dirac 1 := by
  have h1 : ¬ l < ϱ := by omega
  simp [floorMeasure, h1, h.ne', show l ≠ ϱ by omega]

/-- Every floor measure is s-finite. -/
instance [ContinuousStar A] [SecondCountableTopology A] [BorelSpace A] (l : ℕ) :
    SFinite (F.floorMeasure l) := by
  have := P.sigmaFinite_volume
  unfold floorMeasure
  split_ifs <;> infer_instance

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

/-- The measure $`\theta_l` is carried by the fixer $`G_l` of the basis vectors of floor below
{lean}`l`. -/
theorem ae_floorMeasure_mem_floorFixingSubgroup (l : ℕ) :
    ∀ᵐ σ ∂F.floorMeasure l, σ ∈ floorFixingSubgroup ϱ T l := by
  unfold floorMeasure
  split_ifs with h h h
  · exact P.ae_lowerFloorMeasure_mem_floorFixingSubgroup hT ⟨l, h⟩
  · exact h ▸ F.ae_topFloorMeasure_mem_floorFixingSubgroup
  · exact h ▸ F.ae_measureH_mem_besselH
  · exact (ae_dirac_iff (measurableSet_floorFixingSubgroup T l)).2
      (floorFixingSubgroup ϱ T l).one_mem

end PlaceData

end TauCeti
