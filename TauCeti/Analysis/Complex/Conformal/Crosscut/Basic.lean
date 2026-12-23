/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import TauCeti.Analysis.Normed.Module.Ball.Cut
public import TauCeti.Topology.ClusterSet
import TauCeti.Topology.Circle.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# The circular crosscut of a disc at a boundary point

Fix a disc $`\operatorname{ball}(c, r)` and a point $`\zeta` of its boundary circle. For
$`0 < \rho < 2 \cdot r` the circle $`\operatorname{sphere}(\zeta, \rho)` meets the disc in an arc,
the *circular crosscut* of $`\operatorname{ball}(c, r)` at $`\zeta` of radius $`\rho`, and that arc
cuts the disc in two: the _crosscut neighbourhood_
$`\operatorname{ball}(c, r) \cap \operatorname{ball}(\zeta, \rho)` of $`\zeta`, and the rest,
$`\operatorname{ball}(c, r) \setminus \operatorname{closedBall}(\zeta, \rho)`. This file proves that
decomposition, and then uses the crosscut neighbourhoods as the approach regions along which the
boundary behaviour of a holomorphic function is read off: an estimate on the crosscut arcs and on a
collar of the boundary circle, propagated inside by the maximum modulus principle, yields a boundary
limit and a continuous extension to the closed disc, as in Carathéodory's boundary correspondence.

## The decomposition

That $`\operatorname{ball}(c, r) \cap \operatorname{ball}(\zeta, \rho)` is connected is immediate —
it is an intersection of two balls, hence convex — and is proved in a seminormed real vector space,
together with the rest of what the crosscut neighbourhood is, in
{module}`TauCeti.Analysis.Normed.Module.Ball.Cut`. The other piece is not convex, and it is handled
by a *Möbius reduction*: the inversion $`z \mapsto (z - \zeta)^{-1}` at the boundary point $`\zeta`
carries the disc to a half-plane, because a circle through the centre of an inversion goes to a
line. Concretely, writing $`a = c - \zeta`, a point $`z \ne \zeta` lies in
$`\operatorname{ball}(c, r)` exactly when $`1 < 2 \cdot \operatorname{Re}(a \cdot (z - \zeta)^{-1})`
({forward}`TauCeti.mem_ball_iff_one_lt_two_mul_re_mul_inv`): the disc becomes the open half-plane
$`\{w \mid 1 < 2 \cdot \operatorname{Re}(a \cdot w)\}`. The inversion simultaneously turns the
_complement_ of $`\operatorname{closedBall}(\zeta, \rho)` into the ball
$`\operatorname{ball}(0, \rho^{-1})`, since $`\|(z - \zeta)^{-1}\| = \|z - \zeta\|^{-1}`. So
$`\operatorname{ball}(c, r) \setminus \operatorname{closedBall}(\zeta, \rho)` is carried onto an
intersection of a half-plane with a ball — convex, and nonempty exactly when $`\rho < 2 \cdot r` —
and is therefore connected, being the image of a connected set under the continuous inverse
inversion $`w \mapsto \zeta + w^{-1}`.

The two pieces are open, disjoint and cover
$`\operatorname{ball}(c, r) \setminus \operatorname{sphere}(\zeta, \rho)`, so they _are_ its
connected components: a circular crosscut separates the disc into exactly two parts. That the
crosscut neighbourhood is one of the two components is
{name}`TauCeti.connectedComponentIn_ball_diff_sphere_eq_ball_inter_ball` of
{module}`TauCeti.Analysis.Normed.Module.Ball.Cut`, which needs no complex structure; that the other
piece is the other component is
{forward}`TauCeti.connectedComponentIn_ball_diff_sphere_eq_ball_diff_closedBall` below.

## The angular description

Which _angles_ the crosscut occupies is settled in {module}`TauCeti.Topology.Circle.Metric`, where
nothing ties the cutting circle to the disc: writing $`\alpha = \arg (c - \zeta)` for the direction
from $`\zeta` to the centre and $`d = \operatorname{dist} \zeta c`, the point of
$`\operatorname{sphere}(\zeta, \rho)` at angle $`\theta` lies in $`\operatorname{ball}(c, r)`
exactly when $`\rho^2 + d^2 - r^2 < 2 \cdot \rho \cdot d \cdot \cos (\theta - \alpha)`
({name}`TauCeti.circleMap_mem_ball_iff_sq`). This file adds the _boundary-point_ case $`d = r`,
where the condition becomes $`\rho < 2 \cdot r \cdot \cos (\theta - \alpha)`
({forward}`TauCeti.circleMap_mem_ball_iff`, with the {tactic}`simp`-normal form
{forward}`TauCeti.dist_circleMap_lt_iff` beside it): for $`0 < \rho < 2 \cdot r` the crosscut
consists of the angles _strictly_ within $`\operatorname{arccos}(\rho / (2 \cdot r))` of $`\alpha`,
while for $`2 \cdot r \le \rho` the circle $`\operatorname{sphere}(\zeta, \rho)` misses the disc.

## The boundary criterion

The frontier of the crosscut neighbourhood is contained in the arc
$`\operatorname{closedBall}(c, r) \cap \operatorname{sphere}(\zeta, \rho)` together with the cap
$`\operatorname{sphere}(c, r) \cap \operatorname{closedBall}(\zeta, \rho)`
({name}`TauCeti.frontier_ball_inter_ball_subset`), so the maximum modulus principle bounds $`f` on
the closed crosscut neighbourhood by its values on those two pieces
({forward}`TauCeti.norm_sub_le_of_mem_ball_inter_ball`).

Reading $`f` on the cap presupposes continuity up to the boundary, which is the conclusion one is
after. So {forward}`TauCeti.norm_sub_le_of_mem_ball_inter_ball_of_differentiableOn` assumes only
holomorphy on the open disc, asks for the arc bound on
$`\operatorname{ball}(c, r) \cap \operatorname{sphere}(\zeta, \rho)`, and replaces the cap bound by
a bound on a _collar_ $`r_0 \le \operatorname{dist} w c` of the boundary inside the crosscut
neighbourhood — all of it data about $`f` inside the disc. Those oscillation bounds, one for each
tolerance $`\varepsilon`, give:

> a holomorphic function on a disc, with values in a complex Banach space, has a limit at a >
boundary point $`\zeta` as soon as, for every $`\varepsilon > 0`, there is _some_ radius $`\rho > 0`
at which $`f` is > within $`\varepsilon` of a single value on the part
$`\operatorname{ball}(c, r) \cap \operatorname{sphere}(\zeta, \rho)` of the circle around $`\zeta`
inside > the disc and on a collar of the boundary.

The radius $`\rho`, the collar and the value approximated may all depend on $`\varepsilon`, and
$`\rho` is not asked to stay below $`2 \cdot r`. This is
{forward}`TauCeti.exists_tendsto_nhdsWithin_ball`, and
{forward}`TauCeti.exists_continuousOn_closedBall_eqOn` is its global form, a continuous extension to
the closed disc. No boundedness of $`f` is assumed: the estimate makes $`f` Cauchy along the disc at
$`\zeta`, and completeness of the codomain supplies the limit. Neither injectivity of $`f` nor any
hypothesis on the image is used.

## Generality

The domain is the complex plane throughout: the decomposition of the far side is performed by the
complex inversion $`z \mapsto (z - \zeta)^{-1}`. The analytic half allows values in any complex
normed space, complete for the two theorems that produce a limit. The set lemmas that split a set by
a sphere live in {module}`TauCeti.Topology.MetricSpace.Cut`, and the near side of the crosscut,
including the bound on its frontier, in {module}`TauCeti.Analysis.Normed.Module.Ball.Cut`.

## Main results

* {forward}`TauCeti.mem_ball_iff_one_lt_two_mul_re_mul_inv` — the inversion at a boundary point
  carries a disc to a half-plane.
* {forward}`TauCeti.circleMap_mem_ball_iff` — the angular description of a circular crosscut.
* {forward}`TauCeti.isConnected_ball_diff_closedBall` — the part of a disc outside a circular
  crosscut is connected.
* {forward}`TauCeti.connectedComponentIn_ball_diff_sphere_eq_ball_diff_closedBall` — together with
  its companion {name}`TauCeti.connectedComponentIn_ball_diff_sphere_eq_ball_inter_ball`, a circular
  crosscut separates the disc into exactly two connected components.
* {forward}`TauCeti.norm_sub_le_of_mem_ball_inter_ball` and
  {forward}`TauCeti.norm_sub_le_of_mem_ball_inter_ball_of_differentiableOn` — the maximum modulus
  principle on a crosscut neighbourhood, and its form assuming only holomorphy on the open disc,
  with the cap replaced by a collar of the boundary.
* {forward}`TauCeti.exists_tendsto_nhdsWithin_ball` and
  {forward}`TauCeti.exists_continuousOn_closedBall_eqOn` — the crosscut criterion for a boundary
  limit, and for a continuous extension to the closed disc.

## References

* C. Carathéodory, _Über die gegenseitige Beziehung der Ränder bei der konformen Abbildung_,
  Math. Ann. *73* (1913).
* Ch. Pommerenke, _Boundary Behaviour of Conformal Maps_, §2.2 (crosscuts).
-/

public section

namespace TauCeti

open Complex Filter Metric Set Topology
open scoped Real

variable {c ζ z : ℂ} {r ρ : ℝ}

/-! ## The inversion at a boundary point -/

/-- *The inversion at a boundary point carries a disc to a half-plane.* If {lean}`ζ` lies on the
circle {lean}`sphere c r`, then a point {lean}`z` lies in {lean}`ball c r` exactly when its image
$`(z - \zeta)^{-1}` under the inversion centred at {lean}`ζ` lies in the open half-plane
{lean}`{w | 1 < 2 * ((c - ζ) * w).re}`.

This is the classical fact that a Möbius map sends a circle through the centre of the inversion to
a line, in the form the crosscut decomposition needs: which _side_ of that line the disc goes to.
Multiplied by {lean}`normSq (z - ζ)`, the half-plane condition becomes
$`\operatorname{normSq}(z - c) < \operatorname{normSq}(c - \zeta) = r^2`. -/
theorem mem_ball_iff_one_lt_two_mul_re_mul_inv (hζ : dist ζ c = r) :
    z ∈ ball c r ↔ 1 < 2 * ((c - ζ) * (z - ζ)⁻¹).re := by
  -- at `z = ζ` both sides are false
  obtain rfl | hz := eq_or_ne z ζ
  · simp [hζ]
  have hns : 0 < normSq (z - ζ) := normSq_pos.mpr (sub_ne_zero.mpr hz)
  -- the half-plane condition, cleared of the denominator `normSq (z - ζ)`
  have key : (2 * ((c - ζ) * (z - ζ)⁻¹).re - 1) * normSq (z - ζ) =
      normSq (c - ζ) - normSq (z - c) := by
    rw [mul_re, inv_re, inv_im]
    field_simp
    simp only [normSq_apply, sub_re, sub_im]
    ring
  -- membership in the disc, compared through squared distances
  have hball : z ∈ ball c r ↔ normSq (z - c) < normSq (c - ζ) := by
    rw [mem_ball, ← hζ, dist_comm ζ, dist_eq, dist_eq, normSq_eq_norm_sq, normSq_eq_norm_sq,
      sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [hball]
  constructor <;> intro h <;> nlinarith

/-! ## The angular description of a circular crosscut -/

/-- *A circular crosscut is an arc of angles around the direction of the centre.* For {lean}`ζ` on
the circle {lean}`sphere c r` and $`\rho > 0`, the point of {lean}`sphere ζ ρ` at angle {lean}`θ`
lies in {lean}`ball c r` exactly when $`\rho < 2 \cdot r \cdot \cos (\theta - \arg (c - \zeta))`.

This is the boundary-point case {lean}`dist ζ c = r` of {name}`TauCeti.circleMap_mem_ball_iff_sq`.
For $`r = 0` both sides are false.

This is not a {tactic}`simp` lemma, since {name}`Metric.mem_ball` rewrites its left-hand side; the
{tactic}`simp`-normal companion is {forward}`TauCeti.dist_circleMap_lt_iff`. -/
theorem circleMap_mem_ball_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    circleMap ζ ρ θ ∈ ball c r ↔ ρ < 2 * r * Real.cos (θ - (c - ζ).arg) := by
  rw [circleMap_mem_ball_iff_sq (hζ ▸ dist_nonneg) ρ θ, hζ]
  constructor <;> intro h <;> nlinarith

/-- *A circular crosscut is an arc of angles around the direction of the centre*, stated in
{tactic}`simp` normal form: {name}`TauCeti.circleMap_mem_ball_iff` with the membership in
{lean}`ball c r` unfolded by {name}`Metric.mem_ball`. -/
@[simp]
theorem dist_circleMap_lt_iff (hζ : dist ζ c = r) (hρ : 0 < ρ) (θ : ℝ) :
    dist (circleMap ζ ρ θ) c < r ↔ ρ < 2 * r * Real.cos (θ - (c - ζ).arg) :=
  circleMap_mem_ball_iff hζ hρ θ

/-- Every point of a circle has an angular representative in the period of length $`2 \cdot \pi`
centred at any prescribed angle. This also covers radius zero; a negative-radius sphere is empty. -/
theorem exists_mem_Icc_circleMap_eq (α : ℝ) {z : ℂ} (hz : z ∈ sphere ζ ρ) :
    ∃ t ∈ Icc (-π) π, circleMap ζ ρ (α + t) = z := by
  obtain ⟨θ, hθ, rfl⟩ : z ∈ circleMap ζ ρ '' Icc (α - π) (α - π + 2 * π) := by
    rwa [(periodic_circleMap ζ ρ).image_Icc Real.two_pi_pos, range_circleMap,
      abs_of_nonneg (nonneg_of_mem_sphere hz)]
  exact ⟨θ - α, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, by rw [add_sub_cancel]⟩

/-! ## The far side of a circular crosscut

The _near_ side $`\operatorname{ball}(c, r) \cap \operatorname{ball}(\zeta, \rho)` is convex, and is
treated without any complex structure in {module}`TauCeti.Analysis.Normed.Module.Ball.Cut`. The far
side is not convex, and is where the Möbius reduction is needed. -/

/-- The inversion model of a disc punctured by a crosscut: the intersection of the open half-plane
$`\{w \mid 1 < 2 \cdot \operatorname{Re}(a \cdot w)\}` with {lean}`ball 0 R` is convex, being an
intersection of a half-space with a ball. -/
private lemma convex_halfPlane_inter_ball (a : ℂ) (R : ℝ) :
    Convex ℝ ({w : ℂ | 1 < 2 * (a * w).re} ∩ ball 0 R) := by
  have hlin : IsLinearMap ℝ fun w : ℂ => 2 * (a * w).re :=
    { map_add := by intro x y; simp [mul_add, Complex.mul_re]
      map_smul := by intro s x; simp [Complex.real_smul, Complex.mul_re]; ring }
  exact (convex_halfSpace_gt hlin 1).inter (convex_ball _ _)

/-- A point of the half-plane {lean}`{w | 1 < 2 * (a * w).re}` is nonzero, since at $`w = 0` the
defining quantity is $`0`. -/
private lemma ne_zero_of_one_lt_two_mul_re_mul {a w : ℂ} (hw : 1 < 2 * (a * w).re) : w ≠ 0 := by
  rintro rfl
  rw [mul_zero, Complex.zero_re] at hw
  linarith

/-- The inversion model region is nonempty when the crosscut radius is less than the diameter,
$`\rho < 2 \cdot \|a\|`; a witness is a real multiple $`s / a` with $`1 / 2 < s < \|a\| / \rho`. -/
private lemma nonempty_halfPlane_inter_ball {a : ℂ} (hρ : 0 < ρ) (hρ' : ρ < 2 * ‖a‖) :
    ({w : ℂ | 1 < 2 * (a * w).re} ∩ ball 0 ρ⁻¹).Nonempty := by
  have hr : 0 < ‖a‖ := by linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (show (1 : ℝ) / 2 < ‖a‖ / ρ by
    rw [lt_div_iff₀ hρ]; linarith)
  refine ⟨(s : ℂ) / a, ?_, ?_⟩
  · rw [mem_ofPred_eq, mul_div_cancel₀ _ (norm_pos_iff.mp hr), ofReal_re]
    linarith
  · rwa [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg (by linarith),
      div_lt_iff₀ hr, inv_mul_eq_div]

/-- The inversion $`w \mapsto \zeta + w^{-1}` carries the model region onto the disc-minus-crosscut
region: the half-plane factor becomes {lean}`ball c r` by
{name}`TauCeti.mem_ball_iff_one_lt_two_mul_re_mul_inv`, and the ball factor becomes the complement
of {lean}`closedBall ζ ρ`. -/
private lemma image_add_inv_halfPlane_inter_ball (hζ : dist ζ c = r) (hρ : 0 < ρ) :
    (fun w : ℂ => ζ + w⁻¹) '' ({w : ℂ | 1 < 2 * ((c - ζ) * w).re} ∩ ball 0 ρ⁻¹)
      = ball c r \ closedBall ζ ρ := by
  ext y
  constructor
  · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hw0 : w ≠ 0 := ne_zero_of_one_lt_two_mul_re_mul hw1
    have hne : ζ + w⁻¹ ≠ ζ := by simpa using hw0
    refine ⟨by rwa [mem_ball_iff_one_lt_two_mul_re_mul_inv hζ, add_sub_cancel_left, inv_inv],
      ?_⟩
    rw [mem_ball_zero_iff, lt_inv_comm₀ (norm_pos_iff.mpr hw0) hρ, ← norm_inv] at hw2
    simpa [dist_eq_norm] using hw2
  · rintro ⟨hy1, hy2⟩
    have hyne : y ≠ ζ := by rintro rfl; exact hy2 (mem_closedBall_self hρ.le)
    refine ⟨(y - ζ)⁻¹, ⟨(mem_ball_iff_one_lt_two_mul_re_mul_inv hζ).mp hy1, ?_⟩, by simp⟩
    rw [mem_closedBall, not_le, dist_eq_norm] at hy2
    rwa [mem_ball_zero_iff, norm_inv, inv_lt_inv₀ (hρ.trans hy2) hρ]

/-- *The part of a disc outside a circular crosscut is connected.* For {lean}`ζ` on the circle
{lean}`sphere c r` and $`0 < \rho < 2 \cdot r`, the set {lean}`ball c r \ closedBall ζ ρ` is
connected, and in particular nonempty.

The set is not convex; it is the image of a convex set under the inversion
$`w \mapsto \zeta + w^{-1}`, as explained in the module docstring. -/
theorem isConnected_ball_diff_closedBall (hζ : dist ζ c = r) (hρ : 0 < ρ)
    (hρ' : ρ < 2 * r) : IsConnected (ball c r \ closedBall ζ ρ) := by
  have hac : ‖c - ζ‖ = r := by rw [← dist_eq_norm, dist_comm, hζ]
  rw [← image_add_inv_halfPlane_inter_ball hζ hρ]
  refine ((convex_halfPlane_inter_ball _ _).isConnected
    (nonempty_halfPlane_inter_ball hρ (by rw [hac]; exact hρ'))).image _ fun w hw => ?_
  exact (continuousAt_const.add
    (continuousAt_inv₀ (ne_zero_of_one_lt_two_mul_re_mul hw.1))).continuousWithinAt

/-- *The far side of a circular crosscut is a connected component of the cut disc.* The companion of
{name}`TauCeti.connectedComponentIn_ball_diff_sphere_eq_ball_inter_ball` of
{module}`TauCeti.Analysis.Normed.Module.Ball.Cut`; here the connectedness of the piece is
{name}`TauCeti.isConnected_ball_diff_closedBall` rather than convexity, which is why this half is
stated in the plane. -/
theorem connectedComponentIn_ball_diff_sphere_eq_ball_diff_closedBall
    (hζ : dist ζ c = r) (hz : z ∈ ball c r \ closedBall ζ ρ) :
    connectedComponentIn (ball c r \ sphere ζ ρ) z = ball c r \ closedBall ζ ρ := by
  -- the crosscut radius is below `2 * r`, since otherwise the disc lies inside `closedBall ζ ρ`;
  -- positivity is not implied, and is handled by the case split below
  have hρ' : ρ < 2 * r := by
    have h1 := dist_triangle z c ζ
    rw [Set.mem_sdiff, mem_ball, mem_closedBall, not_le] at hz
    rw [dist_comm c ζ, hζ] at h1
    linarith [hz.1, hz.2]
  rcases lt_or_ge 0 ρ with hρ | hρ
  swap
  · -- a degenerate crosscut misses the disc, which is its own component
    have hd : Disjoint (ball c r) (closedBall ζ ρ) :=
      ball_disjoint_closedBall (by rw [dist_comm c ζ, hζ]; linarith)
    have hdisj' : ball c r \ closedBall ζ ρ = ball c r := sdiff_eq_left.mpr hd
    have hdisj : ball c r \ sphere ζ ρ = ball c r :=
      sdiff_eq_left.mpr (hd.mono_right sphere_subset_closedBall)
    rw [hdisj, hdisj']
    exact (convex_ball c r).isPreconnected.connectedComponentIn (hdisj' ▸ hz)
  have hsub : ball c r \ closedBall ζ ρ ⊆ ball c r \ sphere ζ ρ :=
    sdiff_sphere_eq_inter_ball_union_sdiff_closedBall (x := ζ) (s := ball c r) ▸ subset_union_right
  refine Subset.antisymm ?_ ((isConnected_ball_diff_closedBall hζ hρ hρ').isPreconnected
    |>.subset_connectedComponentIn hz hsub)
  rcases subset_inter_ball_or_subset_sdiff_closedBall (x := ζ) (s := ball c r)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) with h | h
  · exact absurd hz (Set.disjoint_left.mp disjoint_inter_ball_sdiff_closedBall
      (h (mem_connectedComponentIn (hsub hz))))
  · exact h

/-! ## The maximum modulus principle on a crosscut neighbourhood -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E} {a : E} {C r₀ : ℝ}

/-- *The maximum modulus principle on a crosscut neighbourhood.* A function holomorphic on the
crosscut neighbourhood {lean}`ball c r ∩ ball ζ ρ` and continuous up to its closure that stays
within {lean}`C` of a value {lean}`a` on the closed crosscut arc and on the boundary cap stays
within {lean}`C` of {lean}`a` on the closure of the crosscut neighbourhood.

The frontier of the crosscut neighbourhood is covered by those two pieces
({name}`TauCeti.frontier_ball_inter_ball_subset`). A caller holding
{lean}`DiffContOnCl ℂ f (ball c r)` supplies the regularity hypothesis by
{name}`DiffContOnCl.mono` applied with {name}`inter_subset_left`. -/
theorem norm_sub_le_of_mem_ball_inter_ball (hf : DiffContOnCl ℂ f (ball c r ∩ ball ζ ρ))
    (harc : ∀ w ∈ closedBall c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ C)
    (hcap : ∀ w ∈ sphere c r ∩ closedBall ζ ρ, ‖f w - a‖ ≤ C)
    (hz : z ∈ closure (ball c r ∩ ball ζ ρ)) : ‖f z - a‖ ≤ C := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball.subset inter_subset_left) (hf.sub_const a) (fun w hw => ?_) hz
  rcases frontier_ball_inter_ball_subset hw with h | h
  · exact hcap w h
  · exact harc w h

/-- *The maximum modulus principle on a crosscut neighbourhood, from interior values alone.* A
function holomorphic on {lean}`ball c r`, with _no_ regularity assumed at the boundary circle, that
stays within {lean}`C` of a value {lean}`a` on the part {lean}`ball c r ∩ sphere ζ ρ` of the
crosscut circle inside the disc and on the collar $`r_0 \le \operatorname{dist} w c` of the crosscut
neighbourhood, stays within {lean}`C` of {lean}`a` throughout that neighbourhood.

The hypotheses constrain only the values {lean}`f` takes _inside_ the disc, so that in the boundary
criteria below a boundary limit is a conclusion rather than a restatement of an assumed continuity
up to the boundary. -/
theorem norm_sub_le_of_mem_ball_inter_ball_of_differentiableOn
    (hd : DifferentiableOn ℂ f (ball c r)) (hr₀ : r₀ < r)
    (harc : ∀ w ∈ ball c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ C)
    (hcap : ∀ w ∈ ball c r ∩ closedBall ζ ρ, r₀ ≤ dist w c → ‖f w - a‖ ≤ C)
    (hz : z ∈ ball c r ∩ ball ζ ρ) : ‖f z - a‖ ≤ C := by
  -- run the maximum modulus principle on a concentric disc `ball c s` with
  -- `max r₀ (dist z c) < s < r`, on whose closure `f` is continuous
  have hzr : dist z c < r := mem_ball.mp hz.1
  obtain ⟨s, hzs, hr₀s, hsr⟩ : ∃ s, dist z c < s ∧ r₀ ≤ s ∧ s < r :=
    ⟨(max r₀ (dist z c) + r) / 2, by
      have h₁ := le_max_left r₀ (dist z c)
      have h₂ := le_max_right r₀ (dist z c)
      have h₃ := max_lt hr₀ hzr
      exact ⟨by linarith, by linarith, by linarith⟩⟩
  have hsub : closedBall c s ⊆ ball c r := closedBall_subset_ball hsr
  refine norm_sub_le_of_mem_ball_inter_ball (r := s)
    ((hd.diffContOnCl_ball hsub).mono inter_subset_left)
    (fun w hw => harc w ⟨hsub hw.1, hw.2⟩) (fun w hw => ?_)
    (subset_closure ⟨mem_ball.mpr hzs, hz.2⟩)
  have hwc : dist w c = s := mem_sphere.mp hw.1
  exact hcap w ⟨hsub (mem_closedBall.mpr hwc.le), hw.2⟩ (hwc ▸ hr₀s)

/-- *The oscillation of a holomorphic function on a crosscut neighbourhood* is at most twice a
bound holding, around a common value, on the crosscut arc and on the collar of the boundary. -/
theorem dist_le_of_mem_ball_inter_ball (hd : DifferentiableOn ℂ f (ball c r)) (hr₀ : r₀ < r)
    (harc : ∀ w ∈ ball c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ C)
    (hcap : ∀ w ∈ ball c r ∩ closedBall ζ ρ, r₀ ≤ dist w c → ‖f w - a‖ ≤ C)
    {x y : ℂ} (hx : x ∈ ball c r ∩ ball ζ ρ) (hy : y ∈ ball c r ∩ ball ζ ρ) :
    dist (f x) (f y) ≤ 2 * C := by
  have hx' := norm_sub_le_of_mem_ball_inter_ball_of_differentiableOn hd hr₀ harc hcap hx
  have hy' := norm_sub_le_of_mem_ball_inter_ball_of_differentiableOn hd hr₀ harc hcap hy
  rw [← dist_eq_norm] at hx' hy'
  linarith [dist_triangle_right (f x) (f y) a]

/-! ## The crosscut criterion for boundary behaviour -/

/-- The crosscut estimate as an oscillation bound: on the trace on the disc of a small enough ball
around {lean}`ζ`, the values of {lean}`f` are within {lean}`ε` of one another. -/
private lemma forall_exists_dist_le_of_crosscut (hd : DifferentiableOn ℂ f (ball c r))
    (h : ∀ ε > 0, ∃ ρ > 0, ∃ r₀ < r, ∃ a : E, (∀ w ∈ ball c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ ε) ∧
      ∀ w ∈ ball c r ∩ closedBall ζ ρ, r₀ ≤ dist w c → ‖f w - a‖ ≤ ε) :
    ∀ ε > 0, ∃ ρ > 0, ∀ x ∈ ball c r ∩ ball ζ ρ, ∀ y ∈ ball c r ∩ ball ζ ρ,
      dist (f x) (f y) ≤ ε := fun ε hε => by
  obtain ⟨ρ, hρ, r₀, hr₀, a, harc, hcap⟩ := h (ε / 2) (by positivity)
  refine ⟨ρ, hρ, fun x hx y hy => ?_⟩
  linarith [dist_le_of_mem_ball_inter_ball hd hr₀ harc hcap hx hy]

/-- *The crosscut criterion, cluster-set form.* If for every $`\varepsilon > 0` there is _some_
radius $`\rho > 0` at which the function {lean}`f` is within $`\varepsilon` of a single value on the
part $`\operatorname{ball}(c, r) \cap \operatorname{sphere}(\zeta, \rho)` of the circle around
{lean}`ζ` inside the disc and on a collar of the boundary, then {lean}`f` has at most one cluster
value at {lean}`ζ` along the disc.

Only the values of {lean}`f` on the _open_ disc are constrained, and only holomorphy there is
assumed. The point {lean}`ζ` need not lie on the boundary circle, $`\rho`, $`r_0` and $`a` may all
depend on $`\varepsilon`, and $`\rho` is not bounded above by $`2 \cdot r`, so a witness need not
cut a circular crosscut. -/
theorem subsingleton_clusterSetOn_ball (hd : DifferentiableOn ℂ f (ball c r))
    (h : ∀ ε > 0, ∃ ρ > 0, ∃ r₀ < r, ∃ a : E, (∀ w ∈ ball c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ ε) ∧
      ∀ w ∈ ball c r ∩ closedBall ζ ρ, r₀ ≤ dist w c → ‖f w - a‖ ≤ ε) :
    (clusterSetOn f (ball c r) ζ).Subsingleton :=
  subsingleton_clusterSetOn_of_forall_exists (forall_exists_dist_le_of_crosscut hd h)

/-- *The crosscut criterion for a boundary limit.* A holomorphic function on a disc, with values in
a complex Banach space, has a limit at {lean}`ζ` along the disc as soon as for every
$`\varepsilon > 0` there is some radius $`\rho > 0` at which it is within $`\varepsilon` of a single
value on the part $`\operatorname{ball}(c, r) \cap \operatorname{sphere}(\zeta, \rho)` of the circle
around {lean}`ζ` inside the disc and on a collar of the boundary.

The content is at a boundary point {lean}`ζ`, but none is required: inside the disc the limit exists
by continuity, and away from its closure the filter {lean}`𝓝[ball c r] ζ` is trivial. Nothing is
assumed at the boundary circle itself, and no boundedness of {lean}`f`: the estimate makes {lean}`f`
Cauchy along the disc at {lean}`ζ`. As in {name}`TauCeti.subsingleton_clusterSetOn_ball`, no upper
bound on $`\rho` is imposed. -/
theorem exists_tendsto_nhdsWithin_ball [CompleteSpace E] (hd : DifferentiableOn ℂ f (ball c r))
    (h : ∀ ε > 0, ∃ ρ > 0, ∃ r₀ < r, ∃ a : E, (∀ w ∈ ball c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ ε) ∧
      ∀ w ∈ ball c r ∩ closedBall ζ ρ, r₀ ≤ dist w c → ‖f w - a‖ ≤ ε) :
    ∃ v, Tendsto f (𝓝[ball c r] ζ) (𝓝 v) :=
  exists_tendsto_of_forall_exists (forall_exists_dist_le_of_crosscut hd h)

/-- *The crosscut criterion for a continuous extension to the closed disc.* If the hypothesis of
{name}`TauCeti.exists_tendsto_nhdsWithin_ball` holds at _every_ point of the boundary circle, the
holomorphic function {lean}`f`, with values in a complex Banach space, extends continuously to
{lean}`closedBall c r`.

Only holomorphy on the _open_ disc is assumed, so the extension is produced rather than assumed.
Nothing here asserts that the extension is injective. -/
theorem exists_continuousOn_closedBall_eqOn [CompleteSpace E] (hr : 0 < r)
    (hd : DifferentiableOn ℂ f (ball c r))
    (h : ∀ ζ ∈ sphere c r, ∀ ε > 0, ∃ ρ > 0, ∃ r₀ < r, ∃ a : E,
      (∀ w ∈ ball c r ∩ sphere ζ ρ, ‖f w - a‖ ≤ ε) ∧
        ∀ w ∈ ball c r ∩ closedBall ζ ρ, r₀ ≤ dist w c → ‖f w - a‖ ≤ ε) :
    ∃ F : ℂ → E, ContinuousOn F (closedBall c r) ∧ EqOn F f (ball c r) :=
  closure_ball c hr.ne' ▸ exists_continuousOn_closure_eqOn_of_forall_exists hd.continuousOn
    fun ζ hζ => forall_exists_dist_le_of_crosscut hd (h ζ (frontier_ball c hr.ne' ▸ hζ))

end TauCeti
