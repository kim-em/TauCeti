/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import scripts.DocRoles

set_option doc.verso true

/-!
# Balls under rescaling, and balls of half the norm

In a real seminormed space, the rescaling $`w \mapsto c + \varepsilon \cdot w` with
$`\varepsilon > 0` maps the ball of radius $`r` about $`0` into the ball of radius $`\varepsilon r`
about $`c` ({forward}`TauCeti.add_smul_mem_ball`), and likewise for closed balls and spheres with
$`\varepsilon \ge 0` ({forward}`TauCeti.add_smul_mem_closedBall`,
{forward}`TauCeti.add_smul_mem_sphere`), in particular the unit sphere into the sphere of radius
$`\varepsilon` about $`c` ({forward}`TauCeti.add_smul_mem_sphere_one`). It maps the ball of radius
$`\|w_0\| - 1` about $`w_0` into the annulus of radii $`\varepsilon` and $`2 \varepsilon \|w_0\|`
about $`c` ({forward}`TauCeti.mapsTo_add_smul_ball_norm_sub_one`). It maps the closed ball of radius
$`r` about $`0` into a ball about $`z_0` once $`c` is close to $`z_0`
({forward}`TauCeti.add_smul_mem_ball_of_mem_ball`,
{forward}`TauCeti.add_smul_mem_closedBall_of_mem_closedBall`). It maps the ball of radius $`r` about
$`z` onto the ball of radius $`\varepsilon r` about $`c + \varepsilon \cdot z`
({forward}`TauCeti.image_add_smul_ball`), and along scales $`\varepsilon \to 0` and centres
$`c \to z_0` these balls eventually lie in any given ball about $`z_0`
({forward}`TauCeti.eventually_ball_add_smul_subset_ball`). Along scales $`\varepsilon` that merely
converge and centres $`x \to z_0` in any pseudometric space, the balls of radius $`\varepsilon r`
about $`x` eventually do for some small $`r`
({forward}`TauCeti.exists_mem_Ioc_eventually_ball_mul_subset_ball`).

A dilation $`e z = \delta z` with $`\delta \ge 0` multiplies distances by $`\delta`
({forward}`TauCeti.dist_dilation`), so it is $`\delta`-Lipschitz
({forward}`TauCeti.lipschitzWith_dilation`), and for $`\delta > 0` it pulls
$`\operatorname{closedBall}(x, \rho)` and $`\operatorname{ball}(x, \rho)` back to the closed ball
and the ball of radius $`\rho / \delta` about $`\delta^{-1} x`
({forward}`TauCeti.preimage_closedBall_dilation`, {forward}`TauCeti.preimage_ball_dilation`).

The ball of radius $`\|z - z_0\| / 2` about a point $`z \ne z_0` stays away from $`z_0` and within
$`2 \|z - z_0\|` of it ({forward}`TauCeti.ball_half_norm_sub_subset`), and the ball of radius
$`\|z\| / 2` about $`z` lies outside the closed ball of radius $`\|z\| / 2` about $`0`
({forward}`TauCeti.ball_half_norm_subset`). These are the discs on which decay estimates at a
puncture and at infinity are applied.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c w : E} {ε r : ℝ}

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon > 0`, maps the ball of radius
{lean}`r` about $`0` into the ball of radius $`\varepsilon r` about {lean}`c`. -/
theorem add_smul_mem_ball (hε : 0 < ε) (hw : w ∈ ball 0 r) : c + ε • w ∈ ball c (ε * r) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hw) hε

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon > 0`, maps the ball of radius
$`\|w_0\| - 1` about {lean}`w₀` into the annulus of radii {lean}`ε` and $`2 \varepsilon \|w_0\|`
about {lean}`c`: the points of that ball have norm between $`1` and $`2 \|w_0\|`. -/
theorem mapsTo_add_smul_ball_norm_sub_one (hε : 0 < ε) (w₀ : E) :
    MapsTo (fun w ↦ c + ε • w) (ball w₀ (‖w₀‖ - 1)) (ball c (ε * (2 * ‖w₀‖)) \ ball c ε) := by
  intro y hy
  have hy' : ‖y - w₀‖ < ‖w₀‖ - 1 := mem_ball_iff_norm.1 hy
  have hd : ‖c + ε • y - c‖ = ε * ‖y‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
  refine ⟨mem_ball_iff_norm.2 (hd ▸ mul_lt_mul_of_pos_left
    (by linarith [norm_le_insert' y w₀]) hε), fun hb ↦ ?_⟩
  rw [mem_ball_iff_norm, hd] at hb
  nlinarith [mul_lt_mul_of_pos_left
    (show 1 < ‖y‖ by linarith [norm_sub_norm_le w₀ y, norm_sub_rev w₀ y]) hε]

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon \ge 0`, maps the closed ball
of radius {lean}`r` about $`0` into the closed ball of radius $`\varepsilon r` about {lean}`c`. -/
theorem add_smul_mem_closedBall (hε : 0 ≤ ε) (hw : w ∈ closedBall 0 r) :
    c + ε • w ∈ closedBall c (ε * r) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) hε

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon \ge 0`, maps the sphere of
radius {lean}`r` about $`0` into the sphere of radius $`\varepsilon r` about {lean}`c`. -/
theorem add_smul_mem_sphere (hε : 0 ≤ ε) (hw : w ∈ sphere 0 r) :
    c + ε • w ∈ sphere c (ε * r) := by
  rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε,
    ← mem_sphere_zero_iff_norm.1 hw]

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon \ge 0`, maps the unit sphere
about $`0` into the sphere of radius {lean}`ε` about {lean}`c`. -/
theorem add_smul_mem_sphere_one (hε : 0 ≤ ε) (hw : w ∈ sphere (0 : E) 1) :
    c + ε • w ∈ sphere c ε := by
  simpa only [mul_one] using add_smul_mem_sphere hε hw

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon \ge 0`, maps the closed ball
of radius {lean}`r` about $`0` into the closed ball of radius $`s + \varepsilon r` about {lean}`z₀`,
for a centre {lean}`c` in the closed ball of radius {lean}`s` about {lean}`z₀`. -/
theorem add_smul_mem_closedBall_of_mem_closedBall {z₀ : E} {s : ℝ} (hc : c ∈ closedBall z₀ s)
    (hε : 0 ≤ ε) (hw : w ∈ closedBall 0 r) : c + ε • w ∈ closedBall z₀ (s + ε * r) := by
  have h := add_smul_mem_closedBall (c := c) hε hw
  rw [mem_closedBall] at hc h ⊢
  linarith [dist_triangle (c + ε • w) c z₀]

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon \ge 0`, maps the closed ball
of radius {lean}`r` about $`0` into the ball of radius $`s + \varepsilon r` about {lean}`z₀`, for a
centre {lean}`c` in the ball of radius {lean}`s` about {lean}`z₀`. -/
theorem add_smul_mem_ball_of_mem_ball {z₀ : E} {s : ℝ} (hc : c ∈ ball z₀ s) (hε : 0 ≤ ε)
    (hw : w ∈ closedBall 0 r) : c + ε • w ∈ ball z₀ (s + ε * r) := by
  have h := add_smul_mem_closedBall (c := c) hε hw
  rw [mem_ball] at hc ⊢
  rw [mem_closedBall] at h
  linarith [dist_triangle (c + ε • w) c z₀]

/-- The rescaling $`w \mapsto c + \varepsilon \cdot w`, $`\varepsilon > 0`, maps the ball of radius
{lean}`r` about {lean}`z` onto the ball of radius $`\varepsilon r` about $`c + \varepsilon \cdot z`.
-/
theorem image_add_smul_ball (hε : 0 < ε) (z : E) (r : ℝ) :
    (fun w ↦ c + ε • w) '' ball z r = ball (c + ε • z) (ε * r) := by
  have h : (fun w ↦ c + ε • w) = (IsometryEquiv.addLeft c) ∘ (ε • ·) := rfl
  rw [h, image_comp, image_smul, smul_ball hε.ne', Real.norm_of_nonneg hε.le,
    IsometryEquiv.image_ball]
  rfl

/-- Along scales $`\varepsilon \to 0` and centres $`c \to z_0`, the ball of radius $`\varepsilon r`
about $`c + \varepsilon \cdot w` eventually lies in the ball of radius $`\delta > 0` about
{lean}`z₀`, for any {lean}`w` and {lean}`r`. -/
theorem eventually_ball_add_smul_subset_ball {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {c : ι → E}
    {z₀ : E} {δ : ℝ} (hδ : 0 < δ) (hε : Tendsto ε l (𝓝 0)) (hc : Tendsto c l (𝓝 z₀)) (w : E)
    (r : ℝ) : ∀ᶠ n in l, ball (c n + ε n • w) (ε n * r) ⊆ ball z₀ δ := by
  have hlim : Tendsto (fun n ↦ dist (c n + ε n • w) z₀ + ε n * r) l (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ c n + ε n • w) l (𝓝 z₀) := by
      simpa using hc.add (hε.smul_const w)
    simpa using (tendsto_iff_dist_tendsto_zero.1 h₁).add (hε.mul_const r)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  exact ball_subset_ball' (by linarith)

/-- In a pseudometric space, along scales $`\varepsilon \to \varepsilon_0` and centres $`x \to z_0`,
some radius $`0 < r \le r_0` makes the balls of radius $`\varepsilon r` about {lean}`x` eventually
lie in the ball of radius $`\delta > 0` about {lean}`z₀`. Unlike
{name}`TauCeti.eventually_ball_add_smul_subset_ball`, the scales need not tend to $`0`. -/
theorem exists_mem_Ioc_eventually_ball_mul_subset_ball {X ι : Type*} [PseudoMetricSpace X]
    {l : Filter ι} {ε : ι → ℝ} {x : ι → X} {z₀ : X} {ε₀ δ r₀ : ℝ} (hε : Tendsto ε l (𝓝 ε₀))
    (hx : Tendsto x l (𝓝 z₀)) (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    ∃ r ∈ Ioc 0 r₀, ∀ᶠ n in l, ball (x n) (ε n * r) ⊆ ball z₀ δ := by
  set r := min r₀ (δ / (2 * (|ε₀| + 1)))
  have hr : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨r, ⟨hr, min_le_left _ _⟩, ?_⟩
  -- The limit `ε₀ r` of the radii is at most `δ / 2`.
  have hlt : 0 + ε₀ * r < δ := by
    have h₁ : |ε₀| * r ≤ |ε₀| * (δ / (2 * (|ε₀| + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    have h₂ : |ε₀| * (δ / (2 * (|ε₀| + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg ε₀]
    linarith [mul_le_mul_of_nonneg_right (le_abs_self ε₀) hr.le]
  have hlim : Tendsto (fun n ↦ dist (x n) z₀ + ε n * r) l (𝓝 (0 + ε₀ * r)) :=
    (tendsto_iff_dist_tendsto_zero.1 hx).add (hε.mul_const r)
  filter_upwards [hlim.eventually (gt_mem_nhds hlt)] with n hn
  exact ball_subset_ball' (by linarith)

section Dilation

open scoped NNReal

/-- *Distances under a dilation.* If $`e z = \delta z` with $`\delta \ge 0`, then {lean}`e`
multiplies distances by {lean}`δ`. -/
theorem dist_dilation {e : E → E} {δ : ℝ≥0} (he : ∀ z, e z = (δ : ℝ) • z) (y z : E) :
    dist (e y) (e z) = δ * dist y z := by
  rw [he, he, dist_smul₀, Real.norm_of_nonneg δ.coe_nonneg]

/-- A dilation $`e z = \delta z` with $`\delta \ge 0` is {lean}`δ`-Lipschitz. -/
theorem lipschitzWith_dilation {e : E → E} {δ : ℝ≥0} (he : ∀ z, e z = (δ : ℝ) • z) :
    LipschitzWith δ e :=
  LipschitzWith.of_dist_le_mul fun y z ↦ (dist_dilation he y z).le

/-- A dilation $`e z = \delta z` with $`\delta > 0` pulls {lean}`closedBall x ρ` back to
$`\operatorname{closedBall}(\delta^{-1}(x), \rho / \delta)`. -/
theorem preimage_closedBall_dilation {e : E → E} {δ : ℝ≥0} (hδ : 0 < δ)
    (he : ∀ z, e z = (δ : ℝ) • z) (x : E) (ρ : ℝ) :
    e ⁻¹' closedBall x ρ = closedBall ((δ : ℝ)⁻¹ • x) (ρ / δ) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hx : e ((δ : ℝ)⁻¹ • x) = x := by rw [he, smul_inv_smul₀ hδ'.ne']
  ext y
  rw [mem_preimage, mem_closedBall, mem_closedBall, le_div_iff₀ hδ', mul_comm,
    ← dist_dilation he, hx]

/-- A dilation $`e z = \delta z` with $`\delta > 0` pulls {lean}`ball x ρ` back to
$`\operatorname{ball}(\delta^{-1}(x), \rho / \delta)`. -/
theorem preimage_ball_dilation {e : E → E} {δ : ℝ≥0} (hδ : 0 < δ)
    (he : ∀ z, e z = (δ : ℝ) • z) (x : E) (ρ : ℝ) :
    e ⁻¹' ball x ρ = ball ((δ : ℝ)⁻¹ • x) (ρ / δ) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hx : e ((δ : ℝ)⁻¹ • x) = x := by rw [he, smul_inv_smul₀ hδ'.ne']
  ext y
  rw [mem_preimage, mem_ball, mem_ball, lt_div_iff₀ hδ', mul_comm, ← dist_dilation he, hx]

end Dilation

end Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The ball of radius $`\|z\| / 2` about a point {lean}`z` with $`\|z\| > 2 \max T 0` lies outside
the closed balls of radii $`\|z\| / 2` and {lean}`T` about $`0`. -/
theorem ball_half_norm_subset {z : E} {T : ℝ} (hz : 2 * max T 0 < ‖z‖) :
    ball z (‖z‖ / 2) ⊆ (closedBall 0 (‖z‖ / 2))ᶜ ∩ (closedBall 0 T)ᶜ := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have h₁ : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa using norm_add_le (z - y) y
  rw [norm_sub_rev] at h₁
  have hT := le_max_left T 0
  refine ⟨?_, ?_⟩ <;> simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] <;>
    linarith

/-- The ball of radius $`\|z - z_0\| / 2` about a point {lean}`z` of the punctured ball
{lean}`ball z₀ (R / 2) \ {z₀}` lies in the punctured ball {lean}`ball z₀ R \ {z₀}` and in the ball
of radius $`2 \|z - z_0\|` about {lean}`z₀`. -/
theorem ball_half_norm_sub_subset {E : Type*} [NormedAddCommGroup E] {z z₀ : E} {R : ℝ}
    (hz : z ∈ ball z₀ (R / 2) \ {z₀}) :
    ball z (‖z - z₀‖ / 2) ⊆ (ball z₀ R \ {z₀}) ∩ ball z₀ (2 * ‖z - z₀‖) := by
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  have hz' : ‖z - z₀‖ < R / 2 := by simpa [dist_eq_norm] using hz.1
  have h₁ : ‖y - z₀‖ ≤ ‖y - z‖ + ‖z - z₀‖ := by simpa using norm_add_le (y - z) (z - z₀)
  have h₂ : ‖z - z₀‖ ≤ ‖z - y‖ + ‖y - z₀‖ := by simpa using norm_add_le (z - y) (y - z₀)
  rw [norm_sub_rev z y] at h₂
  have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    linarith
  · rintro rfl
    rw [sub_self, norm_zero] at h₂
    linarith
  · rw [mem_ball, dist_eq_norm]
    linarith

end TauCeti
