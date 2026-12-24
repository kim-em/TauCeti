/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Topology.Constructions.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The product chart of a collar of the boundary

Let $`M` be a charted space modelled with corners on a finite-dimensional real space, and let
$`c : \partial M \times [0, 1) \to M` be a collar of its boundary ({name}`TauCeti.IsCollar`). The
part of positive depth of the collar, reparametrized by the sigmoid, is an open embedding
$`\mathbb{R} \times \partial M \to M^\circ`, $`(s, y) \mapsto c(y, \operatorname{sigmoid}(s))`, into
the interior of $`M` ({forward}`TauCeti.IsCollar.productChart`,
{forward}`TauCeti.IsCollar.isOpenEmbedding_productChart`), whose normal coordinate $`s` increases
with the depth.

Following the collar from depth $`1 / 2` down to depth $`0` is a homotopy from the slice
$`y \mapsto c (y, 1 / 2)` of the product chart at normal coordinate $`0` to the inclusion of the
boundary ({forward}`TauCeti.IsCollar.rayHomotopy`). Its path over a boundary point $`y` is the
collar ray $`t \mapsto c (y, (1 - t) / 2)` ({forward}`TauCeti.IsCollar.collarRay`).

These are the geometric input of the identification of the orientation local system of the boundary
in {module -checked}`TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Boundary`.

## Main definitions

* {forward}`TauCeti.IsCollar.sigmoidDepth`, {forward}`TauCeti.IsCollar.rayDepth`: the depths
  {forward_lean}`Real.sigmoid s` of the normal coordinate $`s` of the product chart and
  $`(1 - \tau) / 2` of the collar ray at time $`\tau`.
* {forward}`TauCeti.IsCollar.productChart`: the open embedding
  $`\mathbb{R} \times \partial M \to M^\circ` of the interior part of a collar.
* {forward}`TauCeti.IsCollar.rayHomotopy`: the homotopy along the collar from the slice of the
  product chart at normal coordinate $`0` to the inclusion of the boundary.
* {forward}`TauCeti.IsCollar.collarRay`: the path along the collar from the product chart down to a
  boundary point.

## Main results

* {forward}`TauCeti.IsCollar.isOpenEmbedding_productChart`: the product chart is an open embedding.
-/

public section

noncomputable section

open Set Topology

namespace TauCeti

namespace IsCollar

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {c : I.boundary M × Ico (0 : ℝ) 1 → M}

/-- The depth $`\operatorname{sigmoid}(s) \in (0, 1)` of the normal coordinate $`s` of the product
chart of a collar ({forward}`TauCeti.IsCollar.productChart`). -/
def sigmoidDepth : ℝ → Ico (0 : ℝ) 1 :=
  (Ico 0 1).codRestrict Real.sigmoid fun s ↦ ⟨(Real.sigmoid_pos s).le, Real.sigmoid_lt_one s⟩

/-- The depth of the normal coordinate {lean}`s` is {lean}`Real.sigmoid s`. -/
@[simp]
theorem coe_sigmoidDepth (s : ℝ) : (sigmoidDepth s : ℝ) = Real.sigmoid s :=
  (rfl)

/-- The depth of the normal coordinate of the product chart is an open embedding
$`\mathbb{R} \to [0, 1)`, onto the depths in $`(0, 1)`. -/
theorem isOpenEmbedding_sigmoidDepth : IsOpenEmbedding sigmoidDepth :=
  Real.isOpenEmbedding_sigmoid.codRestrict _ _

/-- The depth $`(1 - \tau) / 2` at time {lean}`τ` of the collar ray
({forward}`TauCeti.IsCollar.collarRay`), from the depth {lean}`Real.sigmoid 0 = 1 / 2` of the slice
of the product chart down to the boundary. -/
def rayDepth (τ : unitInterval) : Ico (0 : ℝ) 1 :=
  ⟨(1 - τ) * 2⁻¹, by
    have h₀ := τ.property
    constructor <;> linarith [h₀.1, h₀.2]⟩

/-- The depth of the collar ray at time {lean}`τ` is $`(1 - \tau) / 2`. -/
@[simp]
theorem coe_rayDepth (τ : unitInterval) : (rayDepth τ : ℝ) = (1 - τ) * 2⁻¹ :=
  (rfl)

/-- The depth of the collar ray is continuous in time. -/
theorem continuous_rayDepth : Continuous rayDepth :=
  (by fun_prop : Continuous fun τ : unitInterval ↦ (1 - (τ : ℝ)) * 2⁻¹).subtype_mk _

variable (hc : IsCollar (Subtype.val : I.boundary M → M) c)
include hc

/-- *The product chart of a collar.* The interior part of a collar {lean}`c` of the boundary, read
as the map $`\mathbb{R} \times \partial M \to M^\circ`,
$`(s, y) \mapsto c(y, \operatorname{sigmoid}(s))`, whose normal coordinate $`s` increases with the
depth. It is an open embedding ({forward}`TauCeti.IsCollar.isOpenEmbedding_productChart`).
-/
def productChart : C(ℝ × I.boundary M, I.interior M) where
  toFun p := ⟨c (p.2, sigmoidDepth p.1), (hc.apply_mem_interior_iff _).2 (Real.sigmoid_pos p.1).ne'⟩
  continuous_toFun := (hc.isOpenEmbedding.continuous.comp (continuous_snd.prodMk
    (isOpenEmbedding_sigmoidDepth.continuous.comp continuous_fst))).subtype_mk _

/-- The product chart sends $`(s, y)` to the point $`c(y, \operatorname{sigmoid}(s))` of the collar,
at depth {forward_lean}`TauCeti.IsCollar.sigmoidDepth s`. -/
@[simp]
theorem coe_productChart_apply (p : ℝ × I.boundary M) :
    (hc.productChart p : M) = c (p.2, sigmoidDepth p.1) :=
  (rfl)

/-- The product chart of a collar is an open embedding. -/
theorem isOpenEmbedding_productChart [FiniteDimensional ℝ E] :
    IsOpenEmbedding hc.productChart := by
  refine (IsOpenEmbedding.of_comp_iff _
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal).1 ?_
  exact hc.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap isOpenEmbedding_sigmoidDepth).comp
    (Homeomorph.prodComm ℝ _).isOpenEmbedding)

/-- *The homotopy along the collar rays.* The homotopy $`(\tau, y) \mapsto c (y, (1 - \tau) / 2)`
from the slice $`y \mapsto c (y, 1 / 2)` of the product chart at normal coordinate $`0` to the
inclusion of the boundary. -/
def rayHomotopy : ContinuousMap.Homotopy
    ((ContinuousMap.subtypeVal _).comp (hc.productChart.comp
      ((ContinuousMap.const (I.boundary M) (0 : ℝ)).prodMk (ContinuousMap.id _))))
    (ContinuousMap.subtypeVal (I.boundary M)) where
  toFun q := c (q.2, rayDepth q.1)
  continuous_toFun := hc.isOpenEmbedding.continuous.comp
    (continuous_snd.prodMk (continuous_rayDepth.comp continuous_fst))
  map_zero_left y := congrArg (fun t ↦ c (y, t)) (Subtype.ext (by simp [rayDepth, sigmoidDepth]))
  map_one_left y := (congrArg (fun t ↦ c (y, t)) (Subtype.ext (by simp [rayDepth]))).trans
    (hc.apply_zero y)

/-- At time $`\tau` the homotopy along the collar rays is at the point $`c (y, (1 - \tau) / 2)` of
the collar, at depth {forward_lean}`TauCeti.IsCollar.rayDepth τ`. -/
@[simp]
theorem rayHomotopy_apply (q : unitInterval × I.boundary M) :
    hc.rayHomotopy q = c (q.2, rayDepth q.1) :=
  (rfl)

/-- *The collar ray.* The path $`t \mapsto c (y, (1 - t) / 2)` along the collar from the point of
the product chart over a boundary point {lean}`y` at normal coordinate $`0` down to {lean}`y`. -/
def collarRay (y : I.boundary M) : Path (hc.productChart ((0 : ℝ), y) : M) y :=
  hc.rayHomotopy.evalAt y

/-- The path of the homotopy along the collar rays over a boundary point is its collar ray. -/
@[simp]
theorem evalAt_rayHomotopy (y : I.boundary M) : hc.rayHomotopy.evalAt y = hc.collarRay y :=
  (rfl)

/-- At time {lean}`t` the collar ray over {lean}`y` is at the point $`c(y, (1 - t) / 2)` of the
collar, at depth {lean}`TauCeti.IsCollar.rayDepth t`. -/
@[simp]
theorem collarRay_apply (y : I.boundary M) (t : unitInterval) :
    hc.collarRay y t = c (y, rayDepth t) :=
  (rfl)

end IsCollar

end TauCeti
