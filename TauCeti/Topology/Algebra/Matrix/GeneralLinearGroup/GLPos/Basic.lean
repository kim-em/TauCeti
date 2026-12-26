/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
public import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of the matrices of positive determinant

Over a linearly ordered topological commutative ring whose open half-lines $`(a, \infty)` are open,
the invertible matrices of positive determinant form an open subgroup $`\operatorname{GLPos}(n, R)`
of $`\operatorname{GL}(n, R)`, as the preimage of $`(0, \infty)` under the continuous determinant;
as an open subgroup it is also closed, so the determinant keeps its sign on each connected component
of $`\operatorname{GL}(n, R)`. Over $`\mathbb{R}` the determinant-one rescaling
{name}`Matrix.GLPos.toSL`, a monoid homomorphism from {name}`Matrix.GLPos` of $`n` and $`\mathbb{R}`
(ℝ) to {name}`Matrix.SpecialLinearGroup` of $`n` and $`\mathbb{R}`, by $`(\det g)^{-1 / n}` in
positive dimension $`n`, is continuous, and so is its projectivization {name}`Matrix.GLPos.toPSL` to
$`\operatorname{PSL}(n, \mathbb{R})`.

## Main results

* {forward}`Matrix.GLPos.isOpen`, {forward}`Matrix.GLPos.isClosed`,
  {forward}`Matrix.GLPos.isClopen`: {name}`Matrix.GLPos` of $`n` and $`R` is open and closed in
  $`\operatorname{GL}(n, R)`.
* {forward}`Matrix.GLPos.isOpenEmbedding_coe_matrix`,
  {forward}`Matrix.GLPos.instLocallyEquiconnectedSpace`: {name}`Matrix.GLPos` of $`n` and $`R` is an
  open subset of the matrices when the units of $`R` are open, so {name}`Matrix.GLPos` of $`n` and ℝ
  is locally equiconnected.
* {forward}`Matrix.GeneralLinearGroup.det_mul_det_pos_of_mem_connectedComponent`: the determinant
  keeps its sign on each connected component of $`\operatorname{GL}(n, R)`.
* {forward}`Matrix.GLPos.continuous_toSL`, {forward}`Matrix.GLPos.continuous_toPSL`: the
  determinant-one rescaling and its projectivization are continuous.
-/

public section

namespace Matrix.GLPos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a linearly ordered topological commutative ring whose open half-lines $`(a, \infty)` are
open, the matrices of positive determinant form an open subgroup of {lean}`GL n R`. -/
theorem isOpen {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] :
    IsOpen (GLPos n R : Set (GL n R)) := by
  have h : (GLPos n R : Set (GL n R)) = (fun g : GL n R ↦ (g.det : R)) ⁻¹' Set.Ioi 0 := by
    ext g
    rw [SetLike.mem_coe, mem_glpos, Set.mem_preimage, Set.mem_Ioi]
  rw [h]
  exact isOpen_Ioi.preimage (Units.continuous_val.comp GeneralLinearGroup.continuous_det)

/-- Over a linearly ordered topological commutative ring whose open half-lines $`(a, \infty)` are
open, the matrices of positive determinant form a closed subgroup of {lean}`GL n R`: an open
subgroup of a topological group is closed. -/
theorem isClosed {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] :
    IsClosed (GLPos n R : Set (GL n R)) :=
  Subgroup.isClosed_of_isOpen _ isOpen

/-- Over a linearly ordered topological commutative ring whose open half-lines $`(a, \infty)` are
open, the matrices of positive determinant form a clopen subgroup of {lean}`GL n R`. -/
theorem isClopen {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] :
    IsClopen (GLPos n R : Set (GL n R)) :=
  ⟨isClosed, isOpen⟩

/-- Over a linearly ordered topological commutative ring with open units whose open half-lines
$`(a, \infty)` are open, the matrix of an element of {lean}`GLPos n R` is an open embedding into the
matrices.
-/
theorem isOpenEmbedding_coe_matrix {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] [IsOpenUnits R] :
    Topology.IsOpenEmbedding fun T : GLPos n R ↦ ((T : GL n R) : Matrix n n R) :=
  -- The coercion is the composite `Units.val ∘ Subtype.val`.
  IsOpenUnits.isOpenEmbedding_unitsVal.comp (isOpen (n := n) (R := R)).isOpenEmbedding_subtypeVal

/-- $`\operatorname{GL}^+(n, \mathbb{R})` is locally equiconnected, as an open subgroup of the units
of the real matrices. So it is locally path-connected and semilocally simply connected. -/
instance instLocallyEquiconnectedSpace : TauCeti.LocallyEquiconnectedSpace (GLPos n ℝ) :=
  (isOpen (n := n) (R := ℝ)).locallyEquiconnectedSpace

/-- The determinant-one rescaling
$`\operatorname{GLPos}(n, \mathbb{R}) \to \operatorname{SL}(n, \mathbb{R})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toSL : Continuous (toSL : GLPos n ℝ → SpecialLinearGroup n ℝ) := by
  have hdet : Continuous fun g : GLPos n ℝ ↦ ((g : GL n ℝ).det : ℝ) :=
    (Units.continuous_val.comp GeneralLinearGroup.continuous_det).comp continuous_subtypeVal
  have h : Continuous fun g : GLPos n ℝ ↦ ((toSL g : SpecialLinearGroup n ℝ) : Matrix n n ℝ) := by
    simp only [toSL_coe_matrix]
    exact ((hdet.rpow_const fun _ ↦ Or.inr (by positivity)).inv₀
      fun g ↦ (Real.rpow_pos_of_pos ((mem_glpos _).mp g.property) _).ne').smul
        (Units.continuous_val.comp continuous_subtypeVal)
  exact continuous_induced_rng.mpr h

/-- The projectivized determinant-one rescaling
$`\operatorname{GLPos}(n, \mathbb{R}) \to \operatorname{PSL}(n, \mathbb{R})` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toPSL : Continuous (toPSL : GLPos n ℝ → ProjectiveSpecialLinearGroup n ℝ) :=
  (QuotientGroup.continuous_mk.comp continuous_toSL).congr fun g ↦ (toPSL_apply g).symm

end Matrix.GLPos

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R]

/-- The determinant keeps its sign on a connected component of {lean}`GL n R`: two invertible
matrices in the same connected component have determinants of the same sign. The matrices {lean}`h`
with $`0 < \det g \cdot \det h` form the preimage of the clopen subgroup {lean}`GLPos n R` under
left multiplication by {lean}`g`. -/
theorem det_mul_det_pos_of_mem_connectedComponent {g h : GL n R}
    (hh : h ∈ connectedComponent g) : 0 < (g.det : R) * (h.det : R) := by
  have hset : {h : GL n R | 0 < (g.det : R) * (h.det : R)} =
      (g * ·) ⁻¹' (GLPos n R : Set (GL n R)) := by
    ext h
    simp [mem_glpos]
  have hclopen : IsClopen {h : GL n R | 0 < (g.det : R) * (h.det : R)} :=
    hset ▸ GLPos.isClopen.preimage (continuous_const.mul continuous_id)
  exact hclopen.connectedComponent_subset (mul_self_pos.2 g.det.ne_zero) hh

end Matrix.GeneralLinearGroup
