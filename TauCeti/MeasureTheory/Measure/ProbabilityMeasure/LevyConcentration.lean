/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.IsometricSMul
import scripts.DocRoles

set_option doc.verso true

/-!
# The concentration function of a real law

For a probability measure $`\nu` on $`\mathbb{R}` and a real radius $`\delta`, the concentration
function $`Q(\nu, \delta) = \sup_u \nu((u - \delta, u + \delta))`, also called the Lévy
concentration function, is the supremum of the masses of the strict intervals of radius $`\delta`.
The intervals are open and $`\delta` is the radius, not the length. For $`\delta \le 0` every
interval is empty, so $`Q(\nu, \delta) = 0`.

The value is the real supremum {name}`sSup` of the interval masses. All masses lie in $`[0, 1]`, so
the set of masses is bounded above and nonempty. The open interval $`(u - \delta, u + \delta)` is
the ball $`\operatorname{ball}(u, \delta)`, so translations and nonzero scalings of the law reindex
the balls.

## Main definitions

* {forward}`MeasureTheory.ProbabilityMeasure.concentration`: the concentration function
  $`Q(\nu, \delta)`.

## Main statements

* {forward}`MeasureTheory.ProbabilityMeasure.concentration_def`,
  {forward}`MeasureTheory.ProbabilityMeasure.concentration_eq_iSup` and
  {forward}`MeasureTheory.ProbabilityMeasure.concentration_eq_iSup_ball`: $`Q(\nu, \delta)` is the
  supremum of the interval masses, or of the ball masses.
* {forward}`MeasureTheory.ProbabilityMeasure.concentration_nonneg`,
  {forward}`MeasureTheory.ProbabilityMeasure.concentration_le_one` and
  {forward}`MeasureTheory.ProbabilityMeasure.concentration_of_nonpos`: $`0 \le Q(\nu, \delta) \le 1`
  for every real $`\delta`, and $`Q(\nu, \delta) = 0` for $`\delta \le 0`.
* {forward}`MeasureTheory.ProbabilityMeasure.concentration_mono`: $`Q(\nu, \cdot)` is monotone.
* {forward}`MeasureTheory.ProbabilityMeasure.concentration_map_add_const`: a translation of the law
  does not change $`Q`.
* {forward}`MeasureTheory.ProbabilityMeasure.concentration_map_const_mul`: for $`a \ne 0`, the law
  of $`a x` has $`Q(\operatorname{map}(a \cdot{}, \nu), \delta) = Q(\nu, \delta / |a|)`.
* {forward}`MeasureTheory.ProbabilityMeasure.concentration_diracProba_of_pos`: a point mass has
  concentration $`1` at each positive radius.

## References

* Lior Bary-Soroker, Dimitris Koukoulopoulos and Gady Kozma, *Irreducibility of random
  polynomials: general measures*, arXiv:2007.14567v3 (2023), Lemma 7.2 (the concentration
  convention).
-/

public section

noncomputable section

open Metric Set

namespace MeasureTheory.ProbabilityMeasure

/-- The concentration function $`Q(\nu, \delta) = \sup_u \nu((u - \delta, u + \delta))` of a real
law {lean}`ν`: the supremal mass of strict intervals of radius {lean}`δ`. Nonpositive radii give
zero. -/
def concentration (ν : ProbabilityMeasure ℝ) (δ : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ u : ℝ, v = (ν : Measure ℝ).real (Set.Ioo (u-δ) (u+δ))}

/-- The concentration function is the real supremum of the masses of the open intervals of
radius {lean}`δ`. -/
theorem concentration_def (ν : ProbabilityMeasure ℝ) (δ : ℝ) :
    ν.concentration δ =
      sSup {v : ℝ | ∃ u : ℝ, v = (ν : Measure ℝ).real (Set.Ioo (u-δ) (u+δ))} :=
  (rfl)

/-- The concentration function is the supremum over centres $`u` of the masses of the open
intervals $`(u - \delta, u + \delta)`. -/
theorem concentration_eq_iSup (ν : ProbabilityMeasure ℝ) (δ : ℝ) :
    ν.concentration δ = ⨆ u, (ν : Measure ℝ).real (Ioo (u - δ) (u + δ)) := by
  rw [concentration_def, ← sSup_range]
  congr 1
  ext v
  simp [eq_comm]

/-- The concentration function is the supremum over centres $`u` of the masses of the open balls
$`\operatorname{ball}(u, \delta)`. -/
theorem concentration_eq_iSup_ball (ν : ProbabilityMeasure ℝ) (δ : ℝ) :
    ν.concentration δ = ⨆ u, (ν : Measure ℝ).real (ball u δ) := by
  simp_rw [concentration_eq_iSup, Real.ball_eq_Ioo]

/-- Each open interval of radius {lean}`δ` has mass at most the concentration function at {lean}`δ`.
-/
theorem measureReal_Ioo_le_concentration (ν : ProbabilityMeasure ℝ) (u δ : ℝ) :
    (ν : Measure ℝ).real (Ioo (u - δ) (u + δ)) ≤ ν.concentration δ := by
  rw [concentration_eq_iSup]
  exact le_ciSup (f := fun u ↦ (ν : Measure ℝ).real (Ioo (u - δ) (u + δ)))
    ⟨1, by rintro _ ⟨u, rfl⟩; exact measureReal_le_one⟩ u

/-- A bound on the mass of each open interval of radius {lean}`δ` bounds the concentration function
at {lean}`δ`. -/
theorem concentration_le_of_forall {ν : ProbabilityMeasure ℝ} {δ c : ℝ}
    (h : ∀ u, (ν : Measure ℝ).real (Ioo (u - δ) (u + δ)) ≤ c) : ν.concentration δ ≤ c := by
  rw [concentration_eq_iSup]
  exact ciSup_le h

/-- The concentration function is nonnegative. -/
theorem concentration_nonneg (ν : ProbabilityMeasure ℝ) (δ : ℝ) : 0 ≤ ν.concentration δ :=
  measureReal_nonneg.trans (measureReal_Ioo_le_concentration ν 0 δ)

/-- The concentration function is at most $`1`. -/
theorem concentration_le_one (ν : ProbabilityMeasure ℝ) (δ : ℝ) : ν.concentration δ ≤ 1 :=
  concentration_le_of_forall fun _ ↦ measureReal_le_one

/-- At a nonpositive radius every open interval $`(u - \delta, u + \delta)` is empty, so the
concentration function is $`0`. -/
theorem concentration_of_nonpos (ν : ProbabilityMeasure ℝ) {δ : ℝ} (hδ : δ ≤ 0) :
    ν.concentration δ = 0 := by
  have h (u : ℝ) : Ioo (u - δ) (u + δ) = ∅ := Ioo_eq_empty (not_lt.2 (by linarith))
  simp [concentration_eq_iSup, h]

/-- At radius $`0` the concentration function is $`0`. -/
@[simp]
theorem concentration_zero (ν : ProbabilityMeasure ℝ) : ν.concentration 0 = 0 :=
  concentration_of_nonpos ν le_rfl

/-- The concentration function is monotone in the radius. -/
theorem concentration_mono (ν : ProbabilityMeasure ℝ) : Monotone ν.concentration :=
  fun δ δ' h ↦ concentration_le_of_forall fun u ↦
    (measureReal_mono (Ioo_subset_Ioo (by linarith) (by linarith))).trans
      (measureReal_Ioo_le_concentration ν u δ')

/-- A translation of a real law does not change its concentration function. -/
@[simp]
theorem concentration_map_add_const (ν : ProbabilityMeasure ℝ) (c δ : ℝ) :
    (ν.map (· + c)).concentration δ = ν.concentration δ := by
  simp_rw [concentration_eq_iSup_ball, toMeasure_map,
    map_measureReal_apply (measurable_add_const c) measurableSet_ball, preimage_add_right_ball]
  exact Function.Surjective.iSup_comp (f := fun u : ℝ ↦ u - c)
    (fun y ↦ ⟨y + c, add_sub_cancel_right y c⟩) fun u ↦ (ν : Measure ℝ).real (ball u δ)

/-- For $`a \ne 0`, the law of $`a x` has concentration $`Q(\nu, \delta / |a|)` at radius {lean}`δ`.
-/
theorem concentration_map_const_mul (ν : ProbabilityMeasure ℝ) {a : ℝ} (ha : a ≠ 0) (δ : ℝ) :
    (ν.map (a * ·)).concentration δ = ν.concentration (δ / |a|) := by
  -- The preimage of `ball u δ` under `x ↦ a * x` is `a⁻¹ • ball u δ`, the ball of centre
  -- `a⁻¹ * u` and radius `‖a⁻¹‖ * δ = δ / |a|`, for either sign of `a`.
  have hpre (u : ℝ) : (a * ·) ⁻¹' ball u δ = ball (a⁻¹ * u) (δ / |a|) := by
    have h := preimage_smul₀ ha (ball u δ)
    rw [smul_ball (inv_ne_zero ha)] at h
    simpa [norm_inv, div_eq_inv_mul] using h
  simp_rw [concentration_eq_iSup_ball, toMeasure_map,
    map_measureReal_apply (measurable_const_mul a) measurableSet_ball,
    hpre]
  exact Function.Surjective.iSup_comp (f := fun u : ℝ ↦ a⁻¹ * u)
    (fun y ↦ ⟨a * y, inv_mul_cancel_left₀ ha y⟩) fun u ↦ (ν : Measure ℝ).real (ball u (δ / |a|))

/-- A point mass has concentration $`1` at each positive radius: the interval centred at the atom
contains it. -/
theorem concentration_diracProba_of_pos (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (diracProba x).concentration δ = 1 := by
  have hx : x ∈ Ioo (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  refine le_antisymm (concentration_le_one _ _) ?_
  simpa [measureReal_def, diracProba_toMeasure_apply_of_mem hx] using
    measureReal_Ioo_le_concentration (diracProba x) x δ

end MeasureTheory.ProbabilityMeasure
