/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
public import TauCeti.Analysis.SpecialFunctions.Artanh
import scripts.DocRoles

set_option doc.verso true

/-!
# The infinitesimal density of the Poincaré metric

{module}`TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance` defines the hyperbolic (Poincaré)
distance on the complex open unit disc in closed form,
{forward_lean (ns := TauCeti)}`hyperbolicDist z w = Real.artanh (pseudoHyperbolicExpr z w)`, and its
docstring asserts that this normalisation "agrees with the infinitesimal Poincaré metric
$`|dz| / (1 - |z|^2)`". Nothing in the disc files proved that assertion: the closed form and the
conformal density were never connected. This file connects them, in the two ways the statement is
normally read.

_Differentially._ Along any approach to a point $`z` of the disc, the ratio of hyperbolic to
Euclidean distance tends to $`(1 - \|z\|^2)^{-1}`
({forward}`TauCeti.tendsto_hyperbolicDist_div_norm_sub`). The proof factors the ratio as

$`\operatorname{hyperbolicDist}(z, w) / \|w - z\| = (\operatorname{artanh}(p) / p) \cdot \|1 - \overline{w} z\|^{-1}`

for {forward_lean (ns := TauCeti)}`p = pseudoHyperbolicExpr z w`, which is legitimate off the
diagonal because $`p` is exactly $`\|w - z\| / \|1 - \overline{w} z\|`. As $`w \to z` the first
factor tends to $`1` — this is {name}`Real.tendsto_artanh_div_nhdsNE_zero`, the derivative of
{name}`Real.artanh` at the origin read as a limit of slopes — while the Moebius denominator tends to
$`1 - \|z\|^2`, which is where the density comes from.

_Integrally._ The hyperbolic distance from the origin along a radius is the integral of the density
over that radius,
{forward_lean (ns := TauCeti)}`∫ t in (0)..r, (1 - t ^ 2)⁻¹ = hyperbolicDist 0 (r * u)` for a unit
vector $`u` ({forward}`TauCeti.integral_one_sub_sq_inv_eq_hyperbolicDist_zero`): the hyperbolic
distance to a point is the length, in the density, of the radius joining it to the origin — and
{module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic` shows those radii to be the
geodesics through the origin. Only radii are treated here. The density-weighted length of a general
curve, and the identification of {forward_lean (ns := TauCeti)}`hyperbolicDist` as the length metric
induced by the density, are in
{module -checked}`TauCeti.Analysis.Complex.Conformal.Hyperbolic.Length`.

Bounding the density between its values at the endpoints of a radius also gives the two-sided
comparison of the hyperbolic distance with the pseudo-hyperbolic expression,
$`p \le \operatorname{hyperbolicDist} \le p / (1 - p^2)`; the lower bound sharpens the crude
Euclidean estimate $`\|z - w\| \le 2 \cdot p` of
{module -checked}`TauCeti.Analysis.Complex.Conformal.Poincare.Topology` into
$`\|z - w\| / \|1 - \overline{w} z\| \le \operatorname{hyperbolicDist}`.

## Main declarations

* {forward}`TauCeti.pseudoHyperbolicExpr_le_hyperbolicDist` and
  {forward}`TauCeti.hyperbolicDist_le_pseudoHyperbolicExpr_div_one_sub_sq` — the two-sided
  comparison of the hyperbolic distance with the pseudo-hyperbolic expression.
* {forward}`TauCeti.tendsto_hyperbolicDist_div_norm_sub` — the infinitesimal Poincaré density
  $`(1 - \|z\|^2)^{-1}` at a point $`z` of the disc.
* {forward}`TauCeti.tendsto_hyperbolicDist_zero_div_norm` — the density at the origin is $`1`, so
  the hyperbolic and Euclidean metrics are infinitesimally equal there.
* {forward}`TauCeti.integral_one_sub_sq_inv_eq_hyperbolicDist_zero` — the radial form of the
  density.

These results describe the infinitesimal side of the hyperbolic metric on $`\mathbb{D}`, and reuse
Tau Ceti's pseudo-hyperbolic and hyperbolic-distance API throughout. Mathlib has the hyperbolic
metric on the upper half-plane ({module -checked}`Mathlib.Analysis.Complex.UpperHalfPlane.Metric`),
but records no density statement for it.
-/

public section

namespace TauCeti

open Filter Metric Set

open scoped ComplexConjugate Topology

/-! ### Comparison with the pseudo-hyperbolic expression -/

/-- The hyperbolic distance dominates the pseudo-hyperbolic expression: {name}`Real.artanh` moves
$`[0, 1)` upwards because the Poincaré density is at least $`1`.

All that is needed is that the pseudo-hyperbolic expression lies below $`1`; for two points of
the open unit disc that is {name}`TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one`. -/
theorem pseudoHyperbolicExpr_le_hyperbolicDist {z w : ℂ} (h : pseudoHyperbolicExpr z w < 1) :
    pseudoHyperbolicExpr z w ≤ hyperbolicDist z w := by
  rw [hyperbolicDist_def]
  exact Real.self_le_artanh (pseudoHyperbolicExpr_nonneg z w) h

/-- The hyperbolic distance is bounded above by $`p / (1 - p^2)`, where $`p` is the
pseudo-hyperbolic expression: the Poincaré density on $`[0, p]` is at most its value at $`p`.

As for the lower bound, only $`p < 1` is needed, which holds for two points of the open unit
disc by {name}`TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one`. -/
theorem hyperbolicDist_le_pseudoHyperbolicExpr_div_one_sub_sq {z w : ℂ}
    (h : pseudoHyperbolicExpr z w < 1) :
    hyperbolicDist z w ≤ pseudoHyperbolicExpr z w / (1 - pseudoHyperbolicExpr z w ^ 2) := by
  rw [hyperbolicDist_def]
  exact Real.artanh_le_self_div_one_sub_sq (pseudoHyperbolicExpr_nonneg z w) h

/-- The Euclidean distance divided by the Moebius denominator is a lower bound for the hyperbolic
distance, sharpening the crude estimate {lean}`‖z - w‖ ≤ 2 * pseudoHyperbolicExpr z w`. -/
theorem norm_sub_div_norm_one_sub_conj_mul_le_hyperbolicDist {z w : ℂ}
    (h : pseudoHyperbolicExpr z w < 1) :
    ‖z - w‖ / ‖1 - (starRingEnd ℂ) w * z‖ ≤ hyperbolicDist z w := by
  rw [← pseudoHyperbolicExpr_eq_norm_div_norm]
  exact pseudoHyperbolicExpr_le_hyperbolicDist h

/-! ### The infinitesimal density -/

/-- The pseudo-hyperbolic expression {lean}`pseudoHyperbolicExpr z w`, viewed as a function of its
second argument, is continuous at any point {lean}`w` of the disc: the joint continuity
{name}`TauCeti.continuousOn_pseudoHyperbolicExpr` restricted to a slice of the open product. -/
private lemma continuousAt_pseudoHyperbolicExpr_right {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ContinuousAt (fun v : ℂ => pseudoHyperbolicExpr z v) w := by
  have hjoint : ContinuousAt (fun p : ℂ × ℂ => pseudoHyperbolicExpr p.1 p.2) (z, w) :=
    continuousOn_pseudoHyperbolicExpr.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨mem_ball_zero_iff.2 hz, mem_ball_zero_iff.2 hw⟩)
  exact hjoint.comp (continuousAt_const.prodMk continuousAt_id)

/-- Through points of the disc other than {lean}`z`, the pseudo-hyperbolic expression tends to $`0`
without attaining it. -/
private theorem tendsto_pseudoHyperbolicExpr_nhdsNE {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun w => pseudoHyperbolicExpr z w) (𝓝[{z}ᶜ ∩ ball (0 : ℂ) 1] z) (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun w hw => ?_⟩
  · have h := (continuousAt_pseudoHyperbolicExpr_right hz hz).tendsto
    rw [pseudoHyperbolicExpr_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · have hne : z ≠ w := fun h => hw.1 h.symm
    simpa [pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball (mem_ball_zero_iff.2 hz) hw.2] using hne

/-- At points {lean}`z`, {lean}`w` of the disc the difference quotient
{lean}`hyperbolicDist z w / ‖w - z‖` factors as the {name (full := Real.artanh)}`artanh` quotient of
the pseudo-hyperbolic expression times the reciprocal of the Moebius denominator
{lean}`‖1 - conj w * z‖`. -/
private theorem artanh_div_mul_inv_norm_eq_hyperbolicDist_div {z w : ℂ}
    (hzB : z ∈ ball (0 : ℂ) 1) (hwB : w ∈ ball (0 : ℂ) 1) :
    Real.artanh (pseudoHyperbolicExpr z w) / pseudoHyperbolicExpr z w *
        ‖1 - (starRingEnd ℂ) w * z‖⁻¹ = hyperbolicDist z w / ‖w - z‖ := by
  have hdne : ‖1 - (starRingEnd ℂ) w * z‖ ≠ 0 :=
    norm_ne_zero_iff.2 (one_sub_conj_mul_ne_zero_of_mem_ball hzB hwB)
  have hfac : pseudoHyperbolicExpr z w * ‖1 - (starRingEnd ℂ) w * z‖ = ‖w - z‖ := by
    rw [pseudoHyperbolicExpr_eq_norm_div_norm, div_mul_cancel₀ _ hdne, norm_sub_rev]
  rw [hyperbolicDist_def, ← hfac, ← div_div]
  exact (div_eq_mul_inv _ _).symm

/-- *The infinitesimal Poincaré density.* At a point {lean}`z` of the open unit disc the ratio of
the hyperbolic distance to the Euclidean distance tends to $`(1 - \|z\|^2)^{-1}`.

This is the precise sense in which {name}`TauCeti.hyperbolicDist` has infinitesimal density
$`|dz| / (1 - |z|^2)`: the closed form {name}`Real.artanh` of the pseudo-hyperbolic expression is
only a reparametrisation, and the density it produces at {lean}`z` is read off from the Moebius
denominator {lean}`1 - conj z * z`. It is a statement about the first order behaviour at {lean}`z`
alone; calling {name}`hyperbolicDist` the distance _induced_ by that density would need the
density-weighted length of a curve, which is defined nowhere in the tree (see the module docstring).
-/
theorem tendsto_hyperbolicDist_div_norm_sub {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun w => hyperbolicDist z w / ‖w - z‖) (𝓝[≠] z) (𝓝 (1 - ‖z‖ ^ 2)⁻¹) := by
  have hzB : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hdenval : ‖1 - (starRingEnd ℂ) z * z‖ = 1 - ‖z‖ ^ 2 :=
    norm_one_sub_conj_mul_self_of_norm_le_one hz.le
  have hdenpos : (0 : ℝ) < 1 - ‖z‖ ^ 2 := one_sub_sq_norm_pos_of_norm_lt_one hz
  -- the first factor of the product decomposition
  have hquot : Tendsto
      (fun w => Real.artanh (pseudoHyperbolicExpr z w) / pseudoHyperbolicExpr z w)
      (𝓝[{z}ᶜ ∩ ball (0 : ℂ) 1] z) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.comp (tendsto_pseudoHyperbolicExpr_nhdsNE hz)
  -- the second factor of the product decomposition
  have hinv : Tendsto (fun w : ℂ => ‖1 - (starRingEnd ℂ) w * z‖⁻¹)
      (𝓝[{z}ᶜ ∩ ball (0 : ℂ) 1] z) (𝓝 (1 - ‖z‖ ^ 2)⁻¹) := by
    have hden : Tendsto (fun v : ℂ => ‖1 - (starRingEnd ℂ) v * z‖) (𝓝 z) (𝓝 (1 - ‖z‖ ^ 2)) := by
      rw [← hdenval]
      exact (continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.tendsto z
    exact (hden.inv₀ hdenpos.ne').mono_left nhdsWithin_le_nhds
  have hmul := hquot.mul hinv
  rw [one_mul] at hmul
  rw [nhdsWithin_restrict' _ (isOpen_ball.mem_nhds hzB)]
  exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun w hw =>
    artanh_div_mul_inv_norm_eq_hyperbolicDist_div hzB hw.2) hmul

/-- *The Poincaré density at the origin is $`1`.* The hyperbolic and Euclidean metrics of the
disc agree to first order at the centre. -/
theorem tendsto_hyperbolicDist_zero_div_norm :
    Tendsto (fun w : ℂ => hyperbolicDist 0 w / ‖w‖) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
  simpa using tendsto_hyperbolicDist_div_norm_sub (z := (0 : ℂ)) (by simp)

/-! ### The radial form of the density -/

/-- *The hyperbolic distance along a radius is the integral of the density.* For a unit vector
{lean}`u` and a radius {lean}`r` in $`[0, 1)`, the hyperbolic distance from the origin to
$`r \cdot u` is {lean}`∫ t in (0)..r, (1 - t ^ 2)⁻¹`.

This is the radial case of the agreement between {name}`TauCeti.hyperbolicDist` and the density
$`|dz| / (1 - |z|^2)`, and only that case: the radii through the origin are geodesics of the
Poincaré disc
({name (scope := "TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic")}`TauCeti.PoincareDisc.isometry_radialGeodesic`),
but the density-weighted length of a general curve is not defined here, so this does not identify
{name}`hyperbolicDist` with the length metric of the density between arbitrary points. -/
theorem integral_one_sub_sq_inv_eq_hyperbolicDist_zero {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∫ t in (0 : ℝ)..r, (1 - t ^ 2)⁻¹) = hyperbolicDist ((r : ℂ) * u) 0 := by
  rw [Real.integral_one_sub_sq_inv_eq_artanh ⟨by linarith, hr₁⟩, hyperbolicDist_zero_right,
    norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

end TauCeti
