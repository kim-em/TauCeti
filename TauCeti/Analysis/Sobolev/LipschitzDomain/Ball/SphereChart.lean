/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth boundary charts of balls

At a point $`\nu` of the unit sphere of a real inner product space $`E`, the rigid coordinates
{forward}`TauCeti.unitSphereChart` ν send $`\nu` to the origin and the inward normal $`-\nu` to the
first axis of $`\mathbb{R} \times (\mathbb{R} \cdot \nu)^{\perp}`, so that
$`\operatorname{unitSphereChart}(\nu)^{-1}(t, v) = \nu - t \nu + v`. In these coordinates the lower
boundary of the unit ball is the graph of $`v \mapsto 1 - \sqrt{1 - \|v\|^2}`. Cut off by a bump
function, this is the smooth compactly supported function {forward}`TauCeti.unitSphereGraph`, whose
derivative is Hölder continuous for every exponent at most one. Inside the cylinder of half-height
and radius $`1/4`, the unit ball is exactly the region above this graph
({forward}`TauCeti.unitSphereChart_symm_mem_ball_iff`). This is the boundary chart that the
$`C^{1,\beta}` estimates up to the boundary take as input. The Lipschitz charts of balls are in
{module -checked}`TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Graph`.

The global $`C^{1,\beta}` estimates take one chart at every boundary point, all with the same model
space. When $`E` has dimension $`n + 1`, every point of the sphere of radius $`r` about $`c` has
rigid coordinates in $`\mathbb{R} \times \mathbb{R}^n`, $`\mathbb{R}^n` =
{forward_lean (ns := TauCeti)}`EuclideanSpace ℝ (Fin n)`, in which the ball of radius $`r` about
$`c` ({forward}`TauCeti.exists_affineIsometryEquiv_graph_ball`) or the complement of the closed ball
({forward}`TauCeti.exists_affineIsometryEquiv_graph_compl_closedBall`) is, inside a cylinder of size
$`r / 4`, the region above the graph of the rescaled sphere graph $`v \mapsto \pm r g(v / r)`, which
is of class $`C^{1,\alpha}` for every $`\alpha \le 1`. So an annulus, for instance, has a
$`C^{1,\alpha}` boundary in the sense of these estimates.

## Main declarations

* {forward}`TauCeti.unitSphereGraph`: the cut-off lower boundary of the unit ball over the tangent
  space, with {forward}`TauCeti.contDiff_unitSphereGraph` and
  {forward}`TauCeti.exists_holderWith_fderiv_unitSphereGraph`.
* {forward}`TauCeti.unitSphereChart`: the rigid coordinates at a point of the unit sphere, with
  {forward}`TauCeti.unitSphereChart_symm_apply`, {forward}`TauCeti.unitSphereChart_apply_fst`,
  {forward}`TauCeti.unitSphereChart_linearIsometryEquiv_apply_self` and
  {forward}`TauCeti.norm_unitSphereChart_symm_sq`.
* {forward}`TauCeti.unitSphereChart_symm_mem_ball_iff`: near the chart centre the unit ball is the
  region above {forward}`TauCeti.unitSphereGraph`.
* {forward}`TauCeti.exists_affineIsometryEquiv_unitSphereGraph_chart`: such charts at every point of
  the unit sphere, all with values in one model space.
* {forward}`TauCeti.exists_affineIsometryEquiv_graph_ball` and
  {forward}`TauCeti.exists_affineIsometryEquiv_graph_compl_closedBall`: $`C^{1,\alpha}` boundary
  charts in the model $`\mathbb{R} \times \mathbb{R}^n` of a ball and of the exterior of a closed
  ball, at every point of their sphere.
-/

public section

noncomputable section

open Metric Set
open scoped NNReal InnerProductSpace

namespace TauCeti

section Graph

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The bump function equal to one on {lean}`closedBall 0 (1/4)` and supported in
{lean}`ball 0 (1/2)`. -/
private def unitSphereBump : ContDiffBump (0 : K) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The lower boundary of the unit ball seen from the tangent space at a point of the unit sphere,
$`v \mapsto 1 - \sqrt{1 - \|v\|^2}`, cut off by a bump function supported in {lean}`ball 0 (1/2)`
and equal to one on {lean}`closedBall 0 (1/4)`, so that it is smooth with compact support. -/
def unitSphereGraph (v : K) : ℝ :=
  unitSphereBump (K := K) v * (1 - √(1 - ‖v‖ ^ 2))

/-- The cut-off sphere graph is smooth. -/
theorem contDiff_unitSphereGraph {k : ℕ∞} : ContDiff ℝ k (unitSphereGraph (K := K)) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  by_cases hv : ‖v‖ < 1
  · refine (unitSphereBump (K := K)).contDiff.contDiffAt.mul (contDiffAt_const.sub ?_)
    refine ContDiffAt.sqrt (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) ?_
    nlinarith [norm_nonneg v]
  · -- Off `closedBall 0 (1/2)` the bump function, hence the graph, vanishes nearby.
    have hout : v ∉ closedBall (0 : K) (unitSphereBump (K := K)).rOut := by
      rw [mem_closedBall, dist_zero_right]
      -- The outer radius of `unitSphereBump` is `1/2` by definition.
      change ¬ ‖v‖ ≤ 1 / 2
      linarith
    have hev : unitSphereGraph (K := K) =ᶠ[nhds v] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with w hw
      rw [unitSphereGraph, image_eq_zero_of_notMem_tsupport (f := ⇑(unitSphereBump (K := K)))
        (by rwa [ContDiffBump.tsupport_eq]), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The cut-off sphere graph is compactly supported. -/
theorem hasCompactSupport_unitSphereGraph [FiniteDimensional ℝ K] :
    HasCompactSupport (unitSphereGraph (K := K)) := by
  have h : unitSphereGraph (K := K) =
      ⇑(unitSphereBump (K := K)) * fun v : K => 1 - √(1 - ‖v‖ ^ 2) :=
    rfl
  rw [h]
  exact (unitSphereBump (K := K)).hasCompactSupport.mul_right

/-- The cut-off sphere graph has a Hölder continuous derivative, for every exponent at most one. -/
theorem exists_holderWith_fderiv_unitSphereGraph [FiniteDimensional ℝ K] {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ≥0, HolderWith C α (fderiv ℝ (unitSphereGraph (K := K))) := by
  obtain ⟨C, hC, -⟩ := ((contDiff_unitSphereGraph (k := 2)).fderiv_right (m := 1) (by norm_num)
    ).exists_holderWith_and_norm_le_of_hasCompactSupport
      ((hasCompactSupport_unitSphereGraph (K := K)).fderiv (𝕜 := ℝ)) hα
  exact ⟨C, hC⟩

/-- The cut-off sphere graph vanishes at the origin. -/
@[simp]
theorem unitSphereGraph_zero : unitSphereGraph (0 : K) = 0 := by
  simp [unitSphereGraph]

/-- On {lean}`closedBall 0 (1/4)` the cut-off sphere graph is $`1 - \sqrt{1 - \|v\|^2}`. -/
theorem unitSphereGraph_of_norm_le {v : K} (hv : ‖v‖ ≤ 1 / 4) :
    unitSphereGraph v = 1 - √(1 - ‖v‖ ^ 2) := by
  rw [unitSphereGraph,
    (unitSphereBump (K := K)).one_of_mem_closedBall (by simpa [unitSphereBump] using hv), one_mul]

/-- On {lean}`closedBall 0 (r/4)` the rescaled sphere graph $`r \, g(v / r)` is
$`r - \sqrt{r^2 - \|v\|^2}`. -/
private theorem mul_unitSphereGraph_inv_smul_of_norm_le {r : ℝ} (hr : 0 < r) {v : K}
    (hv : ‖v‖ ≤ r / 4) : r * unitSphereGraph (r⁻¹ • v) = r - √(r ^ 2 - ‖v‖ ^ 2) := by
  have hnorm : ‖r⁻¹ • v‖ = r⁻¹ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  have hv' : ‖r⁻¹ • v‖ ≤ 1 / 4 := by
    rw [hnorm, inv_mul_le_iff₀ hr]
    linarith
  have hsq : r ^ 2 - ‖v‖ ^ 2 = r ^ 2 * (1 - ‖r⁻¹ • v‖ ^ 2) := by
    rw [hnorm]
    field_simp
  rw [unitSphereGraph_of_norm_le hv', hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  ring

/-- Near the centre of the chart, $`\nu`-coordinate $`r - s` and tangential coordinate {lean}`v`
describe a point of the open ball of radius {lean}`r` exactly when {lean}`s` lies strictly above the
sphere graph $`r \left(1 - \sqrt{1 - \|v / r\|^2}\right)`. -/
theorem sub_sq_add_norm_sq_lt_sq_iff_mul_unitSphereGraph_lt {r s : ℝ} (hr : 0 < r) {v : K}
    (hs : s < r) (hv : ‖v‖ ≤ r / 4) :
    (r - s) ^ 2 + ‖v‖ ^ 2 < r ^ 2 ↔ r * unitSphereGraph (r⁻¹ • v) < s := by
  rw [mul_unitSphereGraph_inv_smul_of_norm_le hr hv, sub_lt_comm,
    Real.lt_sqrt (by linarith), lt_sub_iff_add_lt]

/-- Near the centre of the chart, $`\nu`-coordinate $`r - s` and tangential coordinate {lean}`v`
describe a point of the closed ball of radius {lean}`r` exactly when {lean}`s` lies above the sphere
graph $`r \left(1 - \sqrt{1 - \|v / r\|^2}\right)`. -/
theorem sub_sq_add_norm_sq_le_sq_iff_mul_unitSphereGraph_le {r s : ℝ} (hr : 0 < r) {v : K}
    (hs : s < r) (hv : ‖v‖ ≤ r / 4) :
    (r - s) ^ 2 + ‖v‖ ^ 2 ≤ r ^ 2 ↔ r * unitSphereGraph (r⁻¹ • v) ≤ s := by
  rw [mul_unitSphereGraph_inv_smul_of_norm_le hr hv, sub_le_comm,
    Real.le_sqrt' (by linarith), le_sub_iff_add_le]

end Graph

section Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal splitting $`x \mapsto (-\langle x, \nu \rangle, x - \langle x, \nu \rangle \nu)`
along a unit vector {lean}`ν`. -/
private def unitSplitting (ν : E) (hν : ‖ν‖ = 1) : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ) :=
  (ℝ ∙ ν).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2
      ((LinearIsometryEquiv.toSpanUnitSingleton ν hν).symm.trans (LinearIsometryEquiv.neg ℝ))
      (LinearIsometryEquiv.refl ℝ (ℝ ∙ ν)ᗮ))

private theorem unitSplitting_symm_apply (ν : E) (hν : ‖ν‖ = 1) (z : WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ)) :
    (unitSplitting ν hν).symm z = (-z.fst) • ν + (z.snd : E) := by
  obtain ⟨⟨t, v⟩⟩ := z
  simp [unitSplitting, LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.coe_refl]

/-- The rigid coordinates at a point {lean}`ν` of the unit sphere: {lean}`ν` goes to the origin and
the inward normal $`-\nu` to the first axis,
$`\operatorname{unitSphereChart}(\nu, h\nu)^{-1}(t, v) = \nu - t \nu + v`. -/
def unitSphereChart (ν : E) (hν : ‖ν‖ = 1) : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ) :=
  (AffineIsometryEquiv.vaddConst ℝ ν).symm.trans (unitSplitting ν hν).toAffineIsometryEquiv

/-- The inverse of the rigid coordinates at {lean}`ν` is $`(t, v) \mapsto \nu - t \nu + v`. -/
@[simp]
theorem unitSphereChart_symm_apply (ν : E) (hν : ‖ν‖ = 1) (z : WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ)) :
    (unitSphereChart ν hν).symm z = ν - z.fst • ν + (z.snd : E) := by
  rw [AffineIsometryEquiv.symm_apply_eq]
  have h : ν - z.fst • ν + (z.snd : E) -ᵥ ν = (unitSplitting ν hν).symm z := by
    rw [unitSplitting_symm_apply, vsub_eq_sub, neg_smul]
    abel
  simp only [unitSphereChart, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst_symm, LinearIsometryEquiv.coe_toAffineIsometryEquiv]
  rw [h, LinearIsometryEquiv.apply_symm_apply]

/-- The rigid coordinates at {lean}`ν` send {lean}`ν` to the origin. -/
@[simp]
theorem unitSphereChart_apply_self (ν : E) (hν : ‖ν‖ = 1) : unitSphereChart ν hν ν = 0 := by
  simp [unitSphereChart]

/-- The first coordinate of {lean}`z` in the rigid coordinates at {lean}`ν` is {lean}`1 - ⟪z, ν⟫_ℝ`.
-/
@[simp]
theorem unitSphereChart_apply_fst (ν : E) (hν : ‖ν‖ = 1) (z : E) :
    (unitSphereChart ν hν z).fst = 1 - ⟪z, ν⟫_ℝ := by
  have h := congrArg (⟪·, ν⟫_ℝ) ((unitSphereChart ν hν).symm_apply_apply z)
  have h0 : ⟪((unitSphereChart ν hν z).snd : E), ν⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (unitSphereChart ν hν z).snd.property
  simp only [unitSphereChart_symm_apply, inner_add_left, inner_sub_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hν, one_pow, conj_trivial, mul_one, h0, add_zero] at h
  linarith

/-- The linear part of the rigid coordinates at {lean}`ν` sends {lean}`ν` to $`(-1, 0)`. -/
@[simp]
theorem unitSphereChart_linearIsometryEquiv_apply_self (ν : E) (hν : ‖ν‖ = 1) :
    (unitSphereChart ν hν).linearIsometryEquiv ν = WithLp.toLp 2 ((-1 : ℝ), 0) := by
  set e := unitSphereChart ν hν
  -- `ν` is the difference of the points with coordinates `(-1, 0)` and `0`.
  have hν' : e.symm (WithLp.toLp 2 ((-1 : ℝ), 0)) -ᵥ e.symm 0 = ν := by
    simp [e, unitSphereChart_symm_apply]
  have h := e.map_vsub (e.symm (WithLp.toLp 2 ((-1 : ℝ), 0))) (e.symm 0)
  rwa [hν', e.apply_symm_apply, e.apply_symm_apply, vsub_eq_sub, sub_zero] at h

/-- The squared norm of the point with coordinates $`(t, v)` at {lean}`ν` is $`(1 - t)^2 + \|v\|^2`.
-/
theorem norm_unitSphereChart_symm_sq (ν : E) (hν : ‖ν‖ = 1) (z : WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ)) :
    ‖(unitSphereChart ν hν).symm z‖ ^ 2 = (1 - z.fst) ^ 2 + ‖z.snd‖ ^ 2 := by
  have hinner : ⟪ν, (z.snd : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 z.snd.property
  have h1 : ν - z.fst • ν + (z.snd : E) = (1 - z.fst) • ν + (z.snd : E) := by
    rw [sub_smul, one_smul]
  rw [unitSphereChart_symm_apply, h1, norm_add_sq_real, norm_smul, inner_smul_left, hinner, hν,
    Real.norm_eq_abs, Submodule.norm_coe]
  simp [sq_abs]

/-- *The unit ball in the chart.* In the cylinder of half-height and radius $`1/4` about the
centre of the rigid coordinates at a point {lean}`ν` of the unit sphere, the unit ball is the region
above the cut-off sphere graph. -/
theorem unitSphereChart_symm_mem_ball_iff (ν : E) (hν : ‖ν‖ = 1)
    {z : WithLp 2 (ℝ × (ℝ ∙ ν)ᗮ)} (hz : z ∈ normalCylinder (1 / 4) (1 / 4)) :
    (unitSphereChart ν hν).symm z ∈ ball 0 1 ↔ unitSphereGraph z.snd < z.fst := by
  rw [mem_normalCylinder] at hz
  obtain ⟨-, ht2, hv⟩ := hz
  have h := sub_sq_add_norm_sq_lt_sq_iff_mul_unitSphereGraph_lt one_pos (s := z.fst) (by linarith)
    (v := z.snd) (by linarith)
  rwa [inv_one, one_smul, one_mul, one_pow, ← norm_unitSphereChart_symm_sq ν hν,
    sq_lt_one_iff₀ (norm_nonneg _), ← mem_ball_zero_iff] at h

/-- *Charts of the unit ball with one model space.* Fix a unit vector {lean}`e₀`. At every point
{lean}`x` of the unit sphere there are rigid coordinates with values in {lean}`ℝ × (ℝ ∙ e₀)ᗮ`,
sending {lean}`x` to the origin, in which the unit ball is the region above the cut-off sphere graph
inside the cylinder of half-height and radius $`1/4`: the coordinates
{lean}`TauCeti.unitSphereChart e₀` after the reflection exchanging {lean}`x` and {lean}`e₀`. So the
unit ball is a bounded open set with smooth boundary, in the form that the global estimates up to
the boundary take as input, with charts sharing one model space. -/
theorem exists_affineIsometryEquiv_unitSphereGraph_chart {e₀ x : E} (he₀ : ‖e₀‖ = 1)
    (hx : ‖x‖ = 1) :
    ∃ e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × (ℝ ∙ e₀)ᗮ), e x = 0 ∧
      ∀ z ∈ normalCylinder (1 / 4) (1 / 4),
        (e.symm z ∈ ball 0 1 ↔ unitSphereGraph z.snd < z.fst) := by
  set R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (x - e₀))ᗮ.reflection
  refine ⟨R.toAffineIsometryEquiv.trans (unitSphereChart e₀ he₀), ?_, fun z hz => ?_⟩
  · simp [R, Submodule.reflection_sub (hx.trans he₀.symm)]
  · rw [← unitSphereChart_symm_mem_ball_iff e₀ he₀ hz, mem_ball_zero_iff, mem_ball_zero_iff,
      AffineIsometryEquiv.coe_symm_trans, Function.comp_apply]
    have h0 : R.toAffineIsometryEquiv.symm (0 : E) = 0 := by
      rw [AffineIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        map_zero]
    rw [← dist_zero_right, ← h0, AffineIsometryEquiv.dist_map, dist_zero_right]

end Chart

/-! ### Boundary charts of balls and of their exteriors, in a fixed model -/

section GraphChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]

/-- The rigid coordinates at the point $`r \cdot \nu` of the sphere of radius {lean}`r`, with the
orthogonal complement of {lean}`ν` identified with {lean}`EuclideanSpace ℝ (Fin n)` by an
orthonormal basis $`L` and the first axis turned by {lean}`σ`:
$`(t, v) \mapsto (r - \sigma^{-1} t) \nu + L^{-1} v`. -/
private def sphereChart (σ : ℝ ≃ₗᵢ[ℝ] ℝ) (r : ℝ) (ν : E) (hν : ‖ν‖ = 1) :
    E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  ((AffineIsometryEquiv.vaddConst ℝ ((r - 1) • ν)).symm.trans (unitSphereChart ν hν)).trans
    (LinearIsometryEquiv.withLpProdCongr 2 σ
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
        (norm_ne_zero_iff.1 (hν ▸ one_ne_zero))).repr).toAffineIsometryEquiv

private theorem sphereChart_apply_smul (σ : ℝ ≃ₗᵢ[ℝ] ℝ) (r : ℝ) (ν : E) (hν : ‖ν‖ = 1) :
    sphereChart (n := n) σ r ν hν (r • ν) = 0 := by
  have h : r • ν - (r - 1) • ν = ν := by rw [← sub_smul, sub_sub_cancel, one_smul]
  simp [sphereChart, h]

/-- The inverse of {name}`sphereChart`: undo {lean}`σ` and the orthonormal basis, then the
unit-sphere chart, then translate by $`(r - 1) \cdot \nu`. -/
@[simp]
private theorem sphereChart_symm_apply (σ : ℝ ≃ₗᵢ[ℝ] ℝ) (r : ℝ) (ν : E) (hν : ‖ν‖ = 1)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (sphereChart σ r ν hν).symm z = (unitSphereChart ν hν).symm (WithLp.toLp 2 (σ.symm z.fst,
      (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
        (norm_ne_zero_iff.1 (hν ▸ one_ne_zero))).repr.symm z.snd)) + (r - 1) • ν := by
  simp [sphereChart]

/-- The squared norm of the point with coordinates {lean}`z` is
$`(r - \sigma^{-1}(z_1))^2 + \|z_2\|^2`, where $`z_1` and $`z_2` are the two components of
{lean}`z`. -/
private theorem norm_sphereChart_symm_sq (σ : ℝ ≃ₗᵢ[ℝ] ℝ) (r : ℝ) (ν : E) (hν : ‖ν‖ = 1)
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    ‖(sphereChart σ r ν hν).symm z‖ ^ 2 = (r - σ.symm z.fst) ^ 2 + ‖z.snd‖ ^ 2 := by
  set L := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (norm_ne_zero_iff.1 (hν ▸ one_ne_zero))).repr
  have hinner : ⟪ν, ((L.symm z.snd : (ℝ ∙ ν)ᗮ) : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 (L.symm z.snd).property
  have h1 : (sphereChart σ r ν hν).symm z =
      (r - σ.symm z.fst) • ν + ((L.symm z.snd : (ℝ ∙ ν)ᗮ) : E) := by
    rw [sphereChart_symm_apply, unitSphereChart_symm_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    module
  rw [h1, norm_add_sq_real, norm_smul, inner_smul_left, hinner, hν, Real.norm_eq_abs,
    Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  simp [sq_abs]

/-- The cut-off sphere graph rescaled to radius {lean}`r`, $`v \mapsto r g(v / r)`, is smooth,
vanishes at the origin, is compactly supported, and has an {lean}`α`-Hölder derivative for every
$`\alpha \le 1`. -/
private theorem sphereGraph_scaled {r : ℝ} (hr : 0 < r) (s : ℝ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ Kγ : ℝ≥0, (fun v : EuclideanSpace ℝ (Fin n) => s * (r * unitSphereGraph (r⁻¹ • v))) 0 = 0 ∧
      ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin n) => s * (r * unitSphereGraph (r⁻¹ • v))) ∧
      HolderWith Kγ α
        (fderiv ℝ fun v : EuclideanSpace ℝ (Fin n) => s * (r * unitSphereGraph (r⁻¹ • v))) := by
  set γ : EuclideanSpace ℝ (Fin n) → ℝ := fun v => s * (r * unitSphereGraph (r⁻¹ • v))
  have hγ : ∀ k : ℕ∞, ContDiff ℝ k γ := fun k =>
    contDiff_const.mul (contDiff_const.mul
      ((contDiff_unitSphereGraph (k := k)).comp (contDiff_id.const_smul r⁻¹)))
  have hc : HasCompactSupport γ :=
    ((hasCompactSupport_unitSphereGraph.comp_smul (inv_ne_zero hr.ne')).mul_left
      (f := fun _ => r)).mul_left (f := fun _ => s)
  obtain ⟨K, hK, -⟩ := ((hγ 2).fderiv_right (m := 1) (by norm_num)
    ).exists_holderWith_and_norm_le_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ)) hα
  exact ⟨K, by simp [γ], hγ 1, hK⟩

/-- The chart of {name}`sphereChart`, read on the cylinder of half-height and radius $`r / 4`: with
$`\sigma` the identity it puts the ball of radius {lean}`r` above the graph of
$`v \mapsto r g(v / r)`, and with $`\sigma = -1` it puts the complement of the closed ball above the
graph of $`v \mapsto -r g(v / r)`. -/
private theorem sphereChart_symm_mem_iff {r : ℝ} (hr : 0 < r) (ν : E) (hν : ‖ν‖ = 1)
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} (hz : z ∈ normalCylinder (r / 4) (r / 4)) :
    ((sphereChart (LinearIsometryEquiv.refl ℝ ℝ) r ν hν).symm z ∈ ball (0 : E) r ↔
        r * unitSphereGraph (r⁻¹ • z.snd) < z.fst) ∧
      ((sphereChart (LinearIsometryEquiv.neg ℝ) r ν hν).symm z ∈ (closedBall (0 : E) r)ᶜ ↔
        -1 * (r * unitSphereGraph (r⁻¹ • z.snd)) < z.fst) := by
  rw [mem_normalCylinder] at hz
  obtain ⟨ht1, ht2, hv⟩ := hz
  have hrefl : (LinearIsometryEquiv.refl ℝ ℝ).symm z.fst = z.fst := by
    rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.coe_refl, id]
  have hneg : (LinearIsometryEquiv.neg ℝ).symm z.fst = -z.fst := by
    rw [LinearIsometryEquiv.symm_neg, LinearIsometryEquiv.coe_neg]
  constructor
  · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, norm_sphereChart_symm_sq, hrefl]
    exact sub_sq_add_norm_sq_lt_sq_iff_mul_unitSphereGraph_lt hr (by linarith) hv.le
  · rw [mem_compl_iff, mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr.le,
      norm_sphereChart_symm_sq, hneg,
      sub_sq_add_norm_sq_le_sq_iff_mul_unitSphereGraph_le hr (by linarith) hv.le, not_le,
      neg_one_mul]
    constructor <;> intro h <;> linarith

/-- Translating the chart of {name}`sphereChart` to the centre {lean}`c`. -/
private theorem sphereChart_translate {σ : ℝ ≃ₗᵢ[ℝ] ℝ} {c x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ sphere c r) :
    ∃ (ν : E) (hν : ‖ν‖ = 1),
      ((AffineIsometryEquiv.vaddConst ℝ c).symm.trans (sphereChart (n := n) σ r ν hν)) x = 0 ∧
      ∀ z, ((AffineIsometryEquiv.vaddConst ℝ c).symm.trans (sphereChart (n := n) σ r ν hν)).symm z =
        (sphereChart (n := n) σ r ν hν).symm z + c := by
  have hxc : ‖x - c‖ = r := by rwa [mem_sphere_iff_norm] at hx
  have hν : ‖r⁻¹ • (x - c)‖ = 1 := by
    rw [norm_smul, hxc, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), inv_mul_cancel₀ hr.ne']
  have hxν : r • r⁻¹ • (x - c) = x - c := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  refine ⟨_, hν, ?_, fun z => by
    simp only [AffineIsometryEquiv.coe_symm_trans, Function.comp_apply,
      AffineIsometryEquiv.symm_symm, AffineIsometryEquiv.coe_vaddConst, vadd_eq_add]⟩
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst_symm, vsub_eq_sub]
  have h := sphereChart_apply_smul (n := n) σ r _ hν
  rwa [hxν] at h

/-- *A $`C^{1,\alpha}` boundary chart of a ball.* Let {lean}`E` have dimension $`n + 1` and let
{lean}`x` lie on the sphere of radius $`r > 0` about {lean}`c`. There are rigid coordinates $`e`, an
affine isometric equivalence of $`E` with $`\mathbb{R} \times \mathbb{R}^n`, sending {lean}`x` to
the origin and a $`C^1` function $`\gamma` vanishing at the origin, whose derivative is
{lean}`α`-Hölder for a given $`\alpha \le 1`, such that inside the cylinder of half-height and
radius $`r / 4` the ball of radius {lean}`r` about {lean}`c` is the region above the graph of
$`\gamma`. The model space $`\mathbb{R}^n` does not depend on {lean}`x`.
-/
theorem exists_affineIsometryEquiv_graph_ball {c x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ sphere c r) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (γ : EuclideanSpace ℝ (Fin n) → ℝ) (Kγ : ℝ≥0), e x = 0 ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
      HolderWith Kγ α (fderiv ℝ γ) ∧
      ∀ z ∈ normalCylinder (r / 4) (r / 4), (e.symm z ∈ ball c r ↔ γ z.snd < z.fst) := by
  obtain ⟨ν, hν, he, hsymm⟩ := sphereChart_translate (n := n)
    (σ := LinearIsometryEquiv.refl ℝ ℝ) hr hx
  obtain ⟨Kγ, h0, hγ, hK⟩ := sphereGraph_scaled (n := n) hr 1 hα
  refine ⟨_, _, Kγ, he, h0, hγ, hK, fun z hz => ?_⟩
  rw [hsymm, mem_ball, dist_eq_norm, add_sub_cancel_right, ← mem_ball_zero_iff, one_mul]
  exact (sphereChart_symm_mem_iff hr ν hν hz).1

/-- *A $`C^{1,\alpha}` boundary chart of the exterior of a ball.* Let {lean}`E` have dimension
$`n + 1` and let {lean}`x` lie on the sphere of radius $`r > 0` about {lean}`c`. There are rigid
coordinates $`e`, an affine isometric equivalence of $`E` with $`\mathbb{R} \times \mathbb{R}^n`,
sending {lean}`x` to the origin and a $`C^1` function $`\gamma` vanishing at the origin, whose
derivative is {lean}`α`-Hölder for a given $`\alpha \le 1`, such that inside the cylinder of
half-height and radius $`r / 4` the complement of the closed ball of radius {lean}`r` about
{lean}`c` is the region above the graph of $`\gamma`. -/
theorem exists_affineIsometryEquiv_graph_compl_closedBall {c x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ sphere c r) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (γ : EuclideanSpace ℝ (Fin n) → ℝ) (Kγ : ℝ≥0), e x = 0 ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
      HolderWith Kγ α (fderiv ℝ γ) ∧
      ∀ z ∈ normalCylinder (r / 4) (r / 4), (e.symm z ∈ (closedBall c r)ᶜ ↔ γ z.snd < z.fst) := by
  obtain ⟨ν, hν, he, hsymm⟩ := sphereChart_translate (n := n)
    (σ := LinearIsometryEquiv.neg ℝ) hr hx
  obtain ⟨Kγ, h0, hγ, hK⟩ := sphereGraph_scaled (n := n) hr (-1) hα
  refine ⟨_, _, Kγ, he, h0, hγ, hK, fun z hz => ?_⟩
  rw [hsymm, mem_compl_iff, mem_closedBall, dist_eq_norm, add_sub_cancel_right,
    ← mem_closedBall_zero_iff, ← mem_compl_iff]
  exact (sphereChart_symm_mem_iff hr ν hν hz).2

end GraphChart

end TauCeti
