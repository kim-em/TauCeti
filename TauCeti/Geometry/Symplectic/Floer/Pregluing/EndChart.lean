/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre-gluing a Floer cylinder at a cylindrical end

Let $`u` be a map on a Riemann surface with a cylindrical end, in real coordinates
$`\mathbb{R} \times \mathbb{R}`. The end is described by a chart
$`\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}` of period one in $`t`, in
which it is the half-cylinder $`s > 0`, together with end coordinates
$`e : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}` inverting it there:
$`\varphi(e(z)) = z` where $`(e(z))_1 > 0`, and the end coordinates of $`\varphi (s, t)` are
$`(s, t)` up to an integer in $`t` ({forward}`TauCeti.Floer.IsEndChart`). The ends of a pair of
pants and of a PSS plane are of this kind.

Given a Floer cylinder $`v` whose loops converge as $`s \to -\infty` to the orbit $`x` that
$`u \circ \varphi` converges to as $`s \to \infty`, the _pre-glued map_
{forward}`TauCeti.Floer.preglueEndChart` applied to φ, e, x, u, v and R is $`u` up to the height
$`R - 1` of the end and further out the pre-glued map {name}`TauCeti.Floer.preglue` applied to x, u
∘ φ, v and R of {module}`TauCeti.Geometry.Symplectic.Floer.Pregluing`, moved out along the end by
$`R`. It interpolates through $`x` on the neck $`R - 1 \le s \le R + 1` and is the translate
$`v(s - 2R, t)` beyond $`R + 1`.

* *Away from the neck it is $`u`.* At a point of height at most $`R - 1` it is $`u`
  ({forward}`TauCeti.Floer.preglueEndChart_of_le`), and near a point of height less than $`R - 1` at
  which the height is continuous it agrees with $`u`
  ({forward}`TauCeti.Floer.preglueEndChart_eventuallyEq_of_lt`).
* *In the end chart it is the translated pre-glued cylinder.* If $`x` and $`v` have period one in
  $`t`, the integer ambiguity of the angular coordinate is absorbed, and for $`R \ge 1` the
  pre-glued map read in $`\varphi` is
  $`y \mapsto \operatorname{preglue}(x, u \circ \varphi, v, R)(y - (R, 0))`
  ({forward}`TauCeti.Floer.preglueEndChart_comp_chart`); beyond the height $`R + 1` it is
  $`v(s - 2R, t)` ({forward}`TauCeti.Floer.preglueEndChart_chart_of_add_one_le`), so near a point of
  height greater than $`R + 1` it is $`y \mapsto v(y - (2R, 0))` in $`\varphi`
  ({forward}`TauCeti.Floer.preglueEndChart_comp_chart_eventuallyEq`). At any point $`\varphi(s, t)`
  with $`s > 0` the pre-glued map is within $`\|u(\varphi(s, t)) - x(t)\| + \|v(s - 2R, t) - x(t)\|`
  of $`x(t)` ({forward}`TauCeti.Floer.norm_preglueEndChart_chart_sub_le`).
* *Through a common stationary piece there is no interpolation.* If $`u \circ \varphi` is the loop
  $`x` beyond a height $`T_0` and $`v` is $`x` for $`s \le 0`, then for $`R \ge T_0 + 1` the
  pre-glued map is exactly $`u` up to the height $`2R`
  ({forward}`TauCeti.Floer.preglueEndChart_of_le_two_mul`) and exactly $`v(s - 2R, t)` beyond $`T_0`
  ({forward}`TauCeti.Floer.preglueEndChart_chart_of_le`): on the neck both pieces are $`x`. This is
  how a continuation cylinder from $`x` to another orbit is glued to a map ending at $`x` with no
  pre-gluing error.
* *Moving the end.* If $`g` is a bijection of $`\mathbb{R} \times \mathbb{R}` with inverse $`g'`,
  then $`g \circ \varphi` is an end chart with end coordinates $`e \circ g'`
  ({forward}`TauCeti.Floer.IsEndChart.comp_left`), and the pre-glued map for it is the pre-glued map
  of $`u \circ g` for $`\varphi`, read through $`g'`
  ({forward}`TauCeti.Floer.preglueEndChart_comp_left`). The ends of spheres with moving punctures
  are ends of the pair of pants moved by affine maps in this way.
* *It is smooth.* Where $`\varphi` is smooth with invertible derivative and $`u \circ \varphi` is
  $`C^n`, the pre-glued map of $`C^n` data is $`C^n`
  ({forward}`TauCeti.Floer.contDiffAt_preglueEndChart`): it is the translated pre-glued cylinder
  composed with a local inverse of $`\varphi`.
* *The pre-gluing error vanishes off the neck.* If $`u \circ \varphi` solves the cylindrical Floer
  equation beyond a height $`T_0` for $`t \in [0, 1]` and $`v` solves it everywhere, then for
  $`R \ge 1` the Floer operator of the pre-glued map read in $`\varphi` vanishes beyond $`T_0` for
  $`t \in [0, 1]` off the neck
  ({forward}`TauCeti.SymplecticForm.floerOperator_preglueEndChart_comp_eq_zero`).
* *The pre-gluing error is exponentially small.* If $`u \circ \varphi` and $`v` converge to $`x` in
  $`C^1` at an exponential rate $`\kappa` and solve the cylindrical Floer equation, then for every
  large $`R` the Floer operator of the pre-glued map read in $`\varphi` is at most
  $`C' e^{-\kappa R}` beyond the height where $`u \circ \varphi` solves it
  ({forward}`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEndChart_comp_le`).
  If $`v` solves it only on $`S \times [0, 1]`, the bound holds at the heights $`s` with
  $`s - 2R \in S`
  ({forward}`TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn`).

## Main definitions

* {forward_lean}`TauCeti.Floer.IsEndChart φ e`: $`\varphi` is a chart of period one of a cylindrical
  end $`s > 0`, with end coordinates $`e`.
* {forward}`TauCeti.Floer.preglueEndChart` applied to φ, e, x, u, v and R: the pre-glued map of $`u`
  and of the Floer cylinder $`v` at that end, with gluing parameter $`R`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the pre-gluing construction and its error estimate.
-/

public section

open Filter Set Topology Function ContinuousLinearMap

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-- *A cylindrical end chart.* The map
$`\varphi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}` is a chart of period one
in $`t` of a cylindrical end, the half-cylinder $`s > 0`, with end coordinates
$`e : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}`: the chart recovers a point of
the end from its end coordinates, and the end coordinates of $`\varphi (s, t)` are $`(s, t)` up to
an integer in $`t`. -/
structure IsEndChart (φ e : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The chart recovers a point of the end from its end coordinates. -/
  chart_endCoord : ∀ z, 0 < (e z).1 → φ (e z) = z
  /-- The end coordinates of $`\varphi (s, t)` are $`(s, t)` up to an integer in $`t`. -/
  exists_endCoord_chart : ∀ y, ∃ k : ℤ, (e (φ y)).1 = y.1 ∧ (e (φ y)).2 = y.2 + k
  /-- The chart has period one in {lean}`t`. -/
  chart_add_one : ∀ s t, φ (s, t + 1) = φ (s, t)

/-- *Moving an end chart by a bijection.* If {lean}`g` is a bijection of
$`\mathbb{R} \times \mathbb{R}` with inverse {lean}`g'`, then $`g \circ \varphi` is a cylindrical
end chart with end coordinates $`e \circ g'` whenever {lean}`φ` is one with end coordinates
{lean}`e`. The ends of a sphere with moving punctures are ends of the pair of pants moved by affine
maps in this way. -/
theorem IsEndChart.comp_left {φ e : ℝ × ℝ → ℝ × ℝ} (hφ : IsEndChart φ e)
    {g g' : ℝ × ℝ → ℝ × ℝ} (hg : ∀ z, g (g' z) = z) (hg' : ∀ z, g' (g z) = z) :
    IsEndChart (g ∘ φ) (e ∘ g') where
  chart_endCoord z h₀ := by
    rw [comp_apply, comp_apply, hφ.chart_endCoord _ h₀, hg]
  exists_endCoord_chart y := by
    simpa only [comp_apply, hg'] using hφ.exists_endCoord_chart y
  chart_add_one s t := by
    rw [comp_apply, comp_apply, hφ.chart_add_one]

/-- *The pre-glued map at a cylindrical end* of a map {lean}`u` and a map {lean}`v` on the cylinder,
through the loop {lean}`x`, with gluing parameter {lean}`R`, for the end chart {lean}`φ` with end
coordinates {lean}`e`. At a point {lean}`z` with end coordinates $`e(z) = (s, t)`, $`s > 0`, it is
the pre-glued map {lean}`preglue x (u ∘ φ) v R` at $`(s - R, t)`; elsewhere it is {lean}`u`. -/
noncomputable def preglueEndChart (φ e : ℝ × ℝ → ℝ × ℝ) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ)
    (z : ℝ × ℝ) : V :=
  if 0 < (e z).1 then preglue x (u ∘ φ) v R ((e z).1 - R, (e z).2) else u z

theorem preglueEndChart_def (φ e : ℝ × ℝ → ℝ × ℝ) (x : ℝ → V) (u v : ℝ × ℝ → V) (R : ℝ)
    (z : ℝ × ℝ) :
    preglueEndChart φ e x u v R z =
      if 0 < (e z).1 then preglue x (u ∘ φ) v R ((e z).1 - R, (e z).2) else u z :=
  (rfl)

variable {φ e : ℝ × ℝ → ℝ × ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V} {R : ℝ} {z : ℝ × ℝ}

/-- *The pre-glued map at a moved end.* If {lean}`g` has the right inverse {lean}`g'`, the pre-glued
map for the end chart $`g \circ \varphi` with end coordinates $`e \circ g'` is the pre-glued map of
$`u \circ g` for {lean}`φ` and {lean}`e`, read through {lean}`g'`. -/
theorem preglueEndChart_comp_left {g g' : ℝ × ℝ → ℝ × ℝ} (hg : ∀ z, g (g' z) = z) :
    preglueEndChart (g ∘ φ) (e ∘ g') x u v R = preglueEndChart φ e x (u ∘ g) v R ∘ g' := by
  funext z
  simp only [preglueEndChart_def, comp_apply, hg, comp_assoc]

/-- *Away from the neck the pre-glued map is {lean}`u`.* At a point of height at most $`R - 1` on
the end, the pre-glued map is {lean}`u`. -/
theorem preglueEndChart_of_le (hφ : IsEndChart φ e) (h : (e z).1 ≤ R - 1) :
    preglueEndChart φ e x u v R z = u z := by
  rw [preglueEndChart_def]
  split_ifs with h₀
  · rw [preglue_of_le_neg_one (by dsimp only; linarith), Prod.mk_add_mk, sub_add_cancel, add_zero,
      comp_apply, Prod.mk.eta, hφ.chart_endCoord z h₀]
  · rfl

/-- Near a point of height less than $`R - 1` at which the height is continuous, the pre-glued map
agrees with {lean}`u`. -/
theorem preglueEndChart_eventuallyEq_of_lt (hφ : IsEndChart φ e)
    (hc : ContinuousAt (fun w ↦ (e w).1) z) (h : (e z).1 < R - 1) :
    preglueEndChart φ e x u v R =ᶠ[𝓝 z] u :=
  (hc.eventually_lt continuousAt_const h).mono fun _ hw ↦ preglueEndChart_of_le hφ hw.le

/-- *The pre-glued map on the end.* At the image under the end chart of a point $`(s, t)` with
$`s > 0`, the pre-glued map is {lean}`preglue x (u ∘ φ) v R` at $`(s - R, t)`, when the loop
{lean}`x` and the map {lean}`v` have period one in {lean}`t`. -/
theorem preglueEndChart_chart (hφ : IsEndChart φ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    preglueEndChart φ e x u v R (φ (s, t)) = preglue x (u ∘ φ) v R (s - R, t) := by
  obtain ⟨k, h₁, h₂⟩ := hφ.exists_endCoord_chart (s, t)
  have hU (s : ℝ) : Periodic (fun t ↦ (u ∘ φ) (s, t)) 1 := fun t ↦ by
    simp only [comp_apply, hφ.chart_add_one]
  have hper := (periodic_preglue hx hU hv (R := R) (s - R)).int_mul k t
  rw [mul_one] at hper
  simpa only [preglueEndChart_def, h₁, h₂, hs, ↓reduceIte] using hper

/-- *The pre-glued map in the end chart.* If the loop {lean}`x` and the map {lean}`v` have period
one in $`t` and $`R \ge 1`, the pre-glued map read in the end chart {lean}`φ` is the pre-glued map
of $`u \circ \varphi` and {lean}`v`, translated by {lean}`R`. -/
theorem preglueEndChart_comp_chart (hφ : IsEndChart φ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 1 ≤ R) :
    preglueEndChart φ e x u v R ∘ φ = fun y ↦ preglue x (u ∘ φ) v R (y - (R, 0)) := by
  funext ⟨s, t⟩
  rw [comp_apply, Prod.mk_sub_mk, sub_zero]
  rcases lt_or_ge 0 s with hs | hs
  · exact preglueEndChart_chart hφ hx hv hs t
  · obtain ⟨k, h₁, -⟩ := hφ.exists_endCoord_chart (s, t)
    rw [preglueEndChart_of_le hφ (by rw [h₁]; dsimp only; linarith),
      preglue_of_le_neg_one (by dsimp only; linarith), Prod.mk_add_mk, sub_add_cancel, add_zero,
      comp_apply]

/-- *Far out on the end the pre-glued map is the cylinder.* If the loop {lean}`x` and the map
{lean}`v` have period one in {lean}`t` and $`R \ge 0`, then at the image under the end chart of a
point $`(s, t)` with $`s \ge R + 1` the pre-glued map is $`v(s - 2R, t)`. -/
theorem preglueEndChart_chart_of_add_one_le (hφ : IsEndChart φ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {s : ℝ} (hs : R + 1 ≤ s) (t : ℝ) :
    preglueEndChart φ e x u v R (φ (s, t)) = v (s - 2 * R, t) := by
  rw [preglueEndChart_chart hφ hx hv (by linarith) t, preglue_of_one_le (by dsimp only; linarith),
    Prod.mk_sub_mk, sub_zero, sub_sub, ← two_mul]

/-- *Pre-gluing through a common stationary piece, up to the height $`2R`.* Suppose that
$`u \circ \varphi` is the loop {lean}`x` beyond the height $`T_0 \ge 0` of the end and that
{lean}`v` is {lean}`x` for $`s \le 0`. For $`R \ge T_0 + 1`, the pre-glued map is {lean}`u` at every
point of height at most $`2R`: on the neck both pieces are {lean}`x`. -/
theorem preglueEndChart_of_le_two_mul (hφ : IsEndChart φ e) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (φ ζ) = x ζ.2) (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2)
    (hR : T₀ + 1 ≤ R) (h : (e z).1 ≤ 2 * R) : preglueEndChart φ e x u v R z = u z := by
  rcases le_or_gt (e z).1 (R - 1) with h₁ | h₁
  · exact preglueEndChart_of_le hφ h₁
  -- Beyond the height `R - 1 ≥ T₀`, `u` is the loop `x` at the end coordinates of `z`.
  have huz : u z = x (e z).2 :=
    (congrArg u (hφ.chart_endCoord z (by linarith))).symm.trans (hux (e z) (by linarith))
  have h₂ : (u ∘ φ) (((e z).1 - R, (e z).2) + (R, 0)) = x (e z).2 := by
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero, comp_apply, hφ.chart_endCoord z (by linarith),
      huz]
  have h₃ : v (((e z).1 - R, (e z).2) - (R, 0)) = x (e z).2 := by
    rw [Prod.mk_sub_mk, sub_zero]
    exact hvx _ (by dsimp only; linarith)
  rw [preglueEndChart_def, ite_eq_left (show 0 < (e z).1 by linarith), huz]
  exact preglue_eq_of_eq h₂ h₃

/-- *Pre-gluing through a common stationary piece, beyond the height {lean}`T₀`.* Suppose
$`T_0 > 0`, that $`u \circ \varphi` is the loop {lean}`x` beyond the height {lean}`T₀` of the end,
and that {lean}`v` has period one in $`t` and is {lean}`x` for $`s \le 0`. For $`R \ge T_0 + 1`, the
pre-glued map read in the end chart is the translate $`v(s - 2R, t)` at every point $`(s, t)` with
$`s \ge T_0`. -/
theorem preglueEndChart_chart_of_le (hφ : IsEndChart φ e) (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    {T₀ : ℝ} (hT₀ : 0 < T₀) (hux : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → u (φ ζ) = x ζ.2)
    (hvx : ∀ ζ : ℝ × ℝ, ζ.1 ≤ 0 → v ζ = x ζ.2) (hR : T₀ + 1 ≤ R) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) :
    preglueEndChart φ e x u v R (φ ζ) = v (ζ.1 - 2 * R, ζ.2) := by
  -- The loop `x = v(0, ·)` has period one.
  have hx : Periodic x 1 := fun t ↦ by
    rw [← hvx (0, t + 1) le_rfl, ← hvx (0, t) le_rfl]
    exact hv 0 t
  rcases le_or_gt (R + 1) ζ.1 with h | h
  · exact preglueEndChart_chart_of_add_one_le hφ hx hv (by linarith) h ζ.2
  have h₂ : (u ∘ φ) ((ζ.1 - R, ζ.2) + (R, 0)) = x ζ.2 := by
    rw [Prod.mk_add_mk, sub_add_cancel, add_zero, comp_apply]
    exact hux _ hζ
  have h₃ : v ((ζ.1 - R, ζ.2) - (R, 0)) = x ζ.2 := by
    rw [Prod.mk_sub_mk, sub_zero]
    exact hvx _ (by dsimp only; linarith)
  rw [preglueEndChart_chart hφ hx hv (by linarith), hvx _ (by dsimp only; linarith)]
  exact preglue_eq_of_eq h₂ h₃

/-- *Far out on the end the pre-glued map is locally the translated cylinder.* If the loop {lean}`x`
and the map {lean}`v` have period one in $`t` and $`R \ge 0`, then near a point $`\zeta = (s, t)`
with $`s > R + 1`, the pre-glued map read in the end chart is $`y \mapsto v(y - (2R, 0))`. -/
theorem preglueEndChart_comp_chart_eventuallyEq (hφ : IsEndChart φ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) (hR : 0 ≤ R) {ζ : ℝ × ℝ} (hζ : R + 1 < ζ.1) :
    preglueEndChart φ e x u v R ∘ φ =ᶠ[𝓝 ζ] fun y ↦ v (y - (2 * R, 0)) := by
  filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt hζ] with y hy
  obtain ⟨s, t⟩ := y
  rw [comp_apply, preglueEndChart_chart_of_add_one_le hφ hx hv hR hy.le, Prod.mk_sub_mk, sub_zero]

/-- *The pre-glued map stays near the orbit.* If the loop {lean}`x` and the map {lean}`v` have
period one in {lean}`t`, then at the image under the end chart of a point $`(s, t)` with $`s > 0`
the pre-glued map is within $`\|u(\varphi(s, t)) - x(t)\| + \|v(s - 2R, t) - x(t)\|` of $`x(t)`. -/
theorem norm_preglueEndChart_chart_sub_le (hφ : IsEndChart φ e) (hx : Periodic x 1)
    (hv : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ‖preglueEndChart φ e x u v R (φ (s, t)) - x t‖ ≤
      ‖u (φ (s, t)) - x t‖ + ‖v (s - 2 * R, t) - x t‖ := by
  rw [preglueEndChart_chart hφ hx hv hs t]
  have h₁ : (s - R, t) + (R, 0) = (s, t) := by ext <;> simp
  have h₂ : (s - R, t) - (R, 0) = (s - 2 * R, t) := by ext <;> simp [sub_sub, two_mul]
  simpa only [h₁, h₂, comp_apply] using
    norm_preglue_sub_le (x := x) (u := u ∘ φ) (v := v) (R := R) (z := (s - R, t))

/-- *The pre-glued map is smooth.* Let the end chart {lean}`φ` be smooth at {lean}`y` with
invertible derivative there, $`u \circ \varphi` be $`C^n` at {lean}`y`, the loop {lean}`x` be
$`C^n`, {lean}`x` and the map {lean}`v` have period one in $`t`, {lean}`v` be $`C^n` at
$`y - (2R, 0)`, and $`R \ge 1`. Then the pre-glued map is $`C^n` at {lean}`φ y`. -/
theorem contDiffAt_preglueEndChart {n : ℕ∞} (hφ : IsEndChart φ e) {y : ℝ × ℝ}
    (hφy : ContDiffAt ℝ (⊤ : ℕ∞) φ y) (hdet : (fderiv ℝ φ y).det ≠ 0) (hx : ContDiff ℝ n x)
    (hxper : Periodic x 1) (hu : ContDiffAt ℝ n (u ∘ φ) y)
    (hv : ContDiffAt ℝ n v (y - (2 * R, 0))) (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hR : 1 ≤ R) :
    ContDiffAt ℝ n (preglueEndChart φ e x u v R) (φ y) := by
  refine ContDiffAt.of_comp_right (L := (LinearMap.equivOfDetNeZero _ hdet).toContinuousLinearEquiv)
    ?_ hφy (hφy.differentiableAt (by simp)).hasFDerivAt (by simp) (by exact_mod_cast le_top)
  rw [preglueEndChart_comp_chart hφ hxper hvper hR]
  refine (contDiffAt_preglue hx.contDiffAt ?_ ?_).comp y (contDiffAt_id.sub contDiffAt_const)
  · rwa [sub_add_cancel]
  · rwa [sub_sub, Prod.mk_add_mk, add_zero, ← two_mul]

end Floer

namespace SymplecticForm

open Floer

variable [FiniteDimensional ℝ V] {φ e : ℝ × ℝ → ℝ × ℝ}

/-- *The pre-gluing error vanishes off the neck.* Let $`R \ge 1`, let $`u \circ \varphi` solve the
Floer equation of the cylindrical data $`(J_t, H_t dt)` of the end at the points with
{lean}`ζ.1 ≥ T₀` and {lean}`ζ.2 ∈ [0, 1]`, and let {lean}`v` solve it everywhere. Then the Floer
operator of these data along the pre-glued map read in {lean}`φ` vanishes at the points {lean}`ζ`
with {lean}`ζ.1 ≥ T₀` and {lean}`ζ.2 ∈ [0, 1]` that lie off the neck, {lean}`ζ.1 ∉ [R - 1, R + 1]`.
-/
theorem floerOperator_preglueEndChart_comp_eq_zero (ω : SymplecticForm V) (hφ : IsEndChart φ e)
    (J : ℝ → V → V →L[ℝ] V) (H : ℝ → V → ℝ) {T₀ R : ℝ} (hR : 1 ≤ R) {x : ℝ → V}
    {u v : ℝ × ℝ → V} (hxp : Periodic x 1) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (huF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ φ) ζ = 0)
    (hvF : ∀ z, ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (hζt : ζ.2 ∈ Icc (0 : ℝ) 1) (hN : ζ.1 ∉ Icc (R - 1) (R + 1)) :
    ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
      (preglueEndChart φ e x u v R ∘ φ) ζ = 0 := by
  -- In the chart the pre-glued map is the translated pre-glued cylinder.
  rw [preglueEndChart_comp_chart hφ hxp hvp hR, floerOperator_comp_sub]
  refine ω.floerOperator_preglue_eq_zero J H x R (fun _ ↦ ?_) (fun _ ↦ hvF _) fun h ↦ ?_
  · rw [sub_add_cancel]
    exact huF ζ hζ hζt
  · simp only [Prod.fst_sub] at h
    exact hN ⟨by linarith [h.1], by linarith [h.2]⟩

/-- *The pre-gluing error at a cylindrical end, on the heights where {lean}`v` solves the Floer
equation.* Let {lean}`H` be a $`C^2` Hamiltonian and $`J_t(y)` a continuous family of endomorphisms,
the cylindrical data of the end in its chart {lean}`φ`, and let {lean}`x` be an orbit of $`X_{H_t}`
of period one. Suppose that $`U = u \circ \varphi` converges to {lean}`x` in $`C^1` at the
exponential rate $`\kappa > 0` as $`s \to \infty` and solves the Floer equation of the datum
$`H_t dt` beyond the height {lean}`T`, and that {lean}`v`, of period one in $`t`, converges to
{lean}`x` in $`C^1` at the rate {lean}`κ` as $`s \to -\infty` and solves the Floer equation on
$`S \times [0, 1]`. Then for every large gluing parameter $`R`, the Floer operator of the pre-glued
map, read in the end chart, is at most $`C' e^{-\kappa R}` at every point $`(s, t)` of
$`(T, \infty) \times [0, 1]` with $`s - 2R \in S`. -/
theorem exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn (ω : SymplecticForm V)
    (hφ : IsEndChart φ e) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {C κ T : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (u ∘ φ) (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (φ (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ φ) (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ φ) z = 0)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {S : Set ℝ}
    (hvF : EqOn (ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) 0
      (S ×ˢ Icc (0 : ℝ) 1)) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1, z.1 - 2 * R ∈ S →
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglueEndChart φ e x u v R ∘ φ) z‖ ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglue_le_of_eqOn hH hJ hx hκ hud
    hu hdu hvd hv hdv (fun z hz ↦ huF z hz) hvF
  refine ⟨C', (hC'.and (eventually_ge_atTop 1)).mono fun R ⟨hR, hR₁⟩ z hz hzS ↦ ?_⟩
  rw [preglueEndChart_comp_chart hφ hxper hvper hR₁, floerOperator_comp_sub]
  refine hR _ (by simpa using hz.2) (fun _ ↦ ⟨?_, by simpa using hz.2⟩)
    fun _ ↦ ⟨?_, by simpa using hz.2⟩
  · simpa using hz.1
  · simpa [sub_sub, ← two_mul] using hzS

/-- *The pre-gluing error at a cylindrical end is exponentially small.* Let {lean}`H` be a $`C^2`
Hamiltonian and $`J_t(y)` a continuous family of endomorphisms, the cylindrical data of the end in
its chart {lean}`φ`, and let {lean}`x` be an orbit of $`X_{H_t}` of period one. Suppose that
$`U = u \circ \varphi` converges to {lean}`x` in $`C^1` at the exponential rate $`\kappa > 0` as
$`s \to \infty` and solves the Floer equation of the datum $`H_t dt` beyond the height {lean}`T`,
and that {lean}`v`, of period one in $`t`, converges to {lean}`x` in $`C^1` at the rate {lean}`κ` as
$`s \to -\infty` and solves the Floer equation on $`\mathbb{R} \times [0, 1]`. Then for every large
gluing parameter $`R`, the Floer operator of the pre-glued map, read in the end chart, is at most
$`C' e^{-\kappa R}` on $`(T, \infty) \times [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueEndChart_comp_le (ω : SymplecticForm V)
    (hφ : IsEndChart φ e) {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {C κ T : ℝ} (hH : ContDiff ℝ 2 (uncurry H)) (hJ : Continuous (uncurry J))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxper : Periodic x 1)
    (hκ : 0 < κ)
    (hud : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (u ∘ φ) (s, t))
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ‖u (φ (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ φ) (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (huF : ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (u ∘ φ) z = 0)
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi T ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglueEndChart φ e x u v R ∘ φ) z‖ ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨C', hC'⟩ := ω.exists_eventually_norm_floerOperator_preglueEndChart_comp_le_of_eqOn hφ
    hH hJ hx hxper hκ hud hu hdu huF hvd hv hdv hvper fun z hz ↦ hvF z hz
  exact ⟨C', hC'.mono fun R hR z hz ↦ hR z hz (mem_univ _)⟩

end SymplecticForm

end TauCeti
