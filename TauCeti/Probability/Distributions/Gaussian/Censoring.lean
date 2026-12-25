/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Censoring
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import scripts.DocRoles

set_option doc.verso true

/-!
# Censored Gaussian laws

Projecting a Gaussian random variable $`X \sim N(m, v)` onto a closed interval $`[l, r]` (or onto a
closed half-line $`[l, \infty)` or $`(-\infty, r]`) produces a censored Gaussian law: the
probability mass of each clipped tail becomes a point mass at the corresponding boundary point,
while the restriction to the open interior remains unchanged.

At positive variance and for $`l < r`, the two-sided censored Gaussian law puts positive point
masses $`\Phi ((l - m) / \sqrt{v})` at $`l` and $`\Phi ((m - r) / \sqrt{v})` at $`r`, and zero mass
on every other singleton
({forward (full := TauCeti.Probability.map_coe_projIcc_gaussianReal_singleton_ne_zero_iff)}`map_coe_projIcc_gaussianReal_singleton_ne_zero_iff`).
Across all variances $`v : \mathbb{R}\ge0` (including the Dirac boundary $`v = 0`) and all
$`l \le r`, a censored Gaussian law never has null singletons
({forward (full := TauCeti.Probability.not_nullSingletonClass_map_coe_projIcc_gaussianReal)}`not_nullSingletonClass_map_coe_projIcc_gaussianReal`)
and its cumulative distribution function is never continuous
({forward (full := TauCeti.Probability.not_continuous_cdf_map_coe_projIcc_gaussianReal)}`not_continuous_cdf_map_coe_projIcc_gaussianReal`).
The same phenomena hold for one-sided lower and upper censoring via {name}`Set.projIci` and
{name}`Set.projIic`. For the structural contrast with positive-variance conditionally truncated
normal laws
({name (scope := "TauCeti.Probability.Distributions.TruncatedNormal.Basic")}`TauCeti.Probability.truncatedNormalMeasure`),
see {module -checked}`TauCeti.Probability.Distributions.TruncatedNormal.Censoring`.

## Main results

* {forward}`TauCeti.Probability.map_coe_projIcc_gaussianReal_real_singleton_left` and
  {forward}`TauCeti.Probability.map_coe_projIcc_gaussianReal_real_singleton_right` — standardized
  endpoint atom weights $`\Phi ((l - m) / \sqrt{v})` and $`\Phi ((m - r) / \sqrt{v})` for $`l < r`
  and $`v \ne 0`;
* {forward}`TauCeti.Probability.map_coe_projIcc_gaussianReal_singleton_ne_zero_iff` — at positive
  variance, the atoms of the $`[l, r]`-clipped Gaussian law are precisely
  {forward_lean (ns := TauCeti.Probability)}`({l, r} : Set ℝ)`;
* {forward}`TauCeti.Probability.not_nullSingletonClass_map_coe_projIcc_gaussianReal`,
  {forward}`TauCeti.Probability.not_nullSingletonClass_map_coe_projIci_gaussianReal`, and
  {forward}`TauCeti.Probability.not_nullSingletonClass_map_coe_projIic_gaussianReal` — censored
  Gaussian laws never have null singletons;
* {forward}`TauCeti.Probability.continuousAt_cdf_map_coe_projIcc_gaussianReal_iff` and
  {forward}`TauCeti.Probability.not_continuous_cdf_map_coe_projIcc_gaussianReal` — exact cdf
  continuity locus away from the clipping endpoints (with one-sided counterparts).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace TauCeti.Probability

local notation "clip[" l ", " r "; " h "]" =>
  (fun x : ℝ ↦ (Set.projIcc l r h x : ℝ))

/-! ### Two-sided censored Gaussian laws -/

/-- At positive variance and for $`l < r`, the real mass of the lower endpoint atom
{lean}`({l} : Set ℝ)` of the $`[l, r]`-censored Gaussian law is $`\Phi ((l - m) / \sqrt{v})`. -/
theorem map_coe_projIcc_gaussianReal_real_singleton_left (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l < r) :
    ((gaussianReal m v).map clip[l, r; hlr.le]).real {l} =
      cdf (gaussianReal 0 1) ((l - m) / √(v : ℝ)) := by
  rw [Measure.map_coe_projIcc_real_singleton_left _ hlr, ← cdf_eq_real,
    cdf_gaussianReal_eq_cdf_zero_one m hv l]

/-- At positive variance and for $`l < r`, the real mass of the upper endpoint atom
{lean}`({r} : Set ℝ)` of the $`[l, r]`-censored Gaussian law is $`\Phi ((m - r) / \sqrt{v})`. -/
theorem map_coe_projIcc_gaussianReal_real_singleton_right (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l < r) :
    ((gaussianReal m v).map clip[l, r; hlr.le]).real {r} =
      cdf (gaussianReal 0 1) ((m - r) / √(v : ℝ)) := by
  rw [Measure.map_coe_projIcc_real_singleton_right _ hlr,
    measureReal_Ici_gaussianReal_eq_cdf m hv r]

/-- At positive variance and for any $`l \le r`, the singletons of nonzero mass under the
$`[l, r]`-censored Gaussian law are precisely the endpoints {lean}`l` and {lean}`r`. -/
theorem map_coe_projIcc_gaussianReal_singleton_ne_zero_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l ≤ r) (x : ℝ) :
    (gaussianReal m v).map clip[l, r; hlr] {x} ≠ 0 ↔ x = l ∨ x = r := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [Measure.map_coe_projIcc_singleton_ne_zero_iff_of_nullSingletonClass _ hlr x,
    (gaussianReal_Iic_pos m hv l).ne', (gaussianReal_Ici_pos m hv r).ne']

/-- At positive variance, the lower endpoint {lean}`l` carries positive mass under
$`[l, r]`-censoring. -/
theorem map_coe_projIcc_gaussianReal_singleton_left_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l ≤ r) :
    0 < (gaussianReal m v).map clip[l, r; hlr] {l} :=
  pos_iff_ne_zero.mpr
    ((map_coe_projIcc_gaussianReal_singleton_ne_zero_iff m hv hlr l).mpr (Or.inl rfl))

/-- At positive variance, the upper endpoint {lean}`r` carries positive mass under
$`[l, r]`-censoring. -/
theorem map_coe_projIcc_gaussianReal_singleton_right_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l ≤ r) :
    0 < (gaussianReal m v).map clip[l, r; hlr] {r} :=
  pos_iff_ne_zero.mpr
    ((map_coe_projIcc_gaussianReal_singleton_ne_zero_iff m hv hlr r).mpr (Or.inr rfl))

/-- Across all parameters {lean}`m`, {lean}`v` (including $`v = 0`) and all $`l \le r`, the
$`[l, r]`-censored Gaussian law never has null singletons. -/
@[simp]
theorem not_nullSingletonClass_map_coe_projIcc_gaussianReal (m : ℝ) (v : ℝ≥0)
    {l r : ℝ} (hlr : l ≤ r) :
    ¬ NullSingletonClass ((gaussianReal m v).map clip[l, r; hlr]) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, Measure.map_dirac' (by fun_prop)]
    exact not_nullSingletonClass_dirac _
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    rw [Measure.nullSingletonClass_map_coe_projIcc_iff_of_nullSingletonClass _ hlr]
    exact fun h ↦ (gaussianReal_Iic_pos m hv l).ne' h.1

/-- At positive variance, the cdf of the $`[l, r]`-censored Gaussian law is continuous at {lean}`x`
if and only if {lean}`x` is neither endpoint {lean}`l` nor {lean}`r`. -/
theorem continuousAt_cdf_map_coe_projIcc_gaussianReal_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {l r : ℝ} (hlr : l ≤ r) (x : ℝ) :
    ContinuousAt (cdf ((gaussianReal m v).map clip[l, r; hlr])) x ↔ x ≠ l ∧ x ≠ r := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [Measure.continuousAt_cdf_map_coe_projIcc_iff_of_nullSingletonClass _ hlr x,
    (gaussianReal_Iic_pos m hv l).ne', (gaussianReal_Ici_pos m hv r).ne']

/-- Across all parameters {lean}`m`, {lean}`v` (including $`v = 0`) and all $`l \le r`, the cdf of
the $`[l, r]`-censored Gaussian law is not continuous. -/
theorem not_continuous_cdf_map_coe_projIcc_gaussianReal (m : ℝ) (v : ℝ≥0)
    {l r : ℝ} (hlr : l ≤ r) :
    ¬ Continuous (cdf ((gaussianReal m v).map clip[l, r; hlr])) := by
  rw [Measure.continuous_cdf_iff]
  exact not_nullSingletonClass_map_coe_projIcc_gaussianReal m v hlr

/-! ### Lower-censored Gaussian laws -/

/-- At positive variance, the real mass of the cutoff atom {lean}`({l} : Set ℝ)` of the
lower-censored Gaussian law is $`\Phi ((l - m) / \sqrt{v})`. -/
theorem map_coe_projIci_gaussianReal_real_singleton_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (l : ℝ) :
    ((gaussianReal m v).map fun x : ℝ ↦ (Set.projIci l x : ℝ)).real {l} =
      cdf (gaussianReal 0 1) ((l - m) / √(v : ℝ)) := by
  rw [Measure.map_coe_projIci_real_singleton_self, ← cdf_eq_real,
    cdf_gaussianReal_eq_cdf_zero_one m hv l]

/-- At positive variance, {lean}`({l} : Set ℝ)` is the unique singleton of nonzero mass under lower
censoring at {lean}`l`. -/
theorem map_coe_projIci_gaussianReal_singleton_ne_zero_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (l x : ℝ) :
    (gaussianReal m v).map (fun y : ℝ ↦ (Set.projIci l y : ℝ)) {x} ≠ 0 ↔ x = l := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [Measure.map_coe_projIci_singleton_ne_zero_iff_of_nullSingletonClass _ l x,
    (gaussianReal_Iic_pos m hv l).ne']

/-- At positive variance, the cutoff {lean}`l` carries positive mass under lower censoring. -/
theorem map_coe_projIci_gaussianReal_singleton_self_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (l : ℝ) :
    0 < (gaussianReal m v).map (fun y : ℝ ↦ (Set.projIci l y : ℝ)) {l} :=
  pos_iff_ne_zero.mpr ((map_coe_projIci_gaussianReal_singleton_ne_zero_iff m hv l l).mpr rfl)

/-- Across all parameters {lean}`m`, {lean}`v` (including $`v = 0`) and {lean}`l`, the
lower-censored Gaussian law never has null singletons. -/
@[simp]
theorem not_nullSingletonClass_map_coe_projIci_gaussianReal (m : ℝ) (v : ℝ≥0) (l : ℝ) :
    ¬ NullSingletonClass ((gaussianReal m v).map fun x : ℝ ↦ (Set.projIci l x : ℝ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, Measure.map_dirac' (by simp only [Set.coe_projIci]; fun_prop)]
    exact not_nullSingletonClass_dirac _
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    rw [Measure.nullSingletonClass_map_coe_projIci_iff_of_nullSingletonClass]
    exact (gaussianReal_Iic_pos m hv l).ne'

/-- At positive variance, the cdf of the lower-censored Gaussian law at {lean}`l` is continuous at
{lean}`x` if and only if $`x \ne l`. -/
theorem continuousAt_cdf_map_coe_projIci_gaussianReal_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (l x : ℝ) :
    ContinuousAt (cdf ((gaussianReal m v).map fun y : ℝ ↦ (Set.projIci l y : ℝ))) x ↔ x ≠ l := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [Measure.continuousAt_cdf_map_coe_projIci_iff_of_nullSingletonClass _ l x,
    (gaussianReal_Iic_pos m hv l).ne']

/-- Across all parameters {lean}`m`, {lean}`v` and {lean}`l`, the cdf of the lower-censored Gaussian
law is not continuous. -/
theorem not_continuous_cdf_map_coe_projIci_gaussianReal (m : ℝ) (v : ℝ≥0) (l : ℝ) :
    ¬ Continuous (cdf ((gaussianReal m v).map fun y : ℝ ↦ (Set.projIci l y : ℝ))) := by
  rw [Measure.continuous_cdf_iff]
  exact not_nullSingletonClass_map_coe_projIci_gaussianReal m v l

/-! ### Upper-censored Gaussian laws -/

/-- At positive variance, the real mass of the cutoff atom {lean}`({r} : Set ℝ)` of the
upper-censored Gaussian law is $`\Phi ((m - r) / \sqrt{v})`. -/
theorem map_coe_projIic_gaussianReal_real_singleton_self (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (r : ℝ) :
    ((gaussianReal m v).map fun x : ℝ ↦ (Set.projIic r x : ℝ)).real {r} =
      cdf (gaussianReal 0 1) ((m - r) / √(v : ℝ)) := by
  rw [Measure.map_coe_projIic_real_singleton_self,
    measureReal_Ici_gaussianReal_eq_cdf m hv r]

/-- At positive variance, {lean}`({r} : Set ℝ)` is the unique singleton of nonzero mass under upper
censoring at {lean}`r`. -/
theorem map_coe_projIic_gaussianReal_singleton_ne_zero_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (r x : ℝ) :
    (gaussianReal m v).map (fun y : ℝ ↦ (Set.projIic r y : ℝ)) {x} ≠ 0 ↔ x = r := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [Measure.map_coe_projIic_singleton_ne_zero_iff_of_nullSingletonClass _ r x,
    (gaussianReal_Ici_pos m hv r).ne']

/-- At positive variance, the cutoff {lean}`r` carries positive mass under upper censoring. -/
theorem map_coe_projIic_gaussianReal_singleton_self_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    0 < (gaussianReal m v).map (fun y : ℝ ↦ (Set.projIic r y : ℝ)) {r} :=
  pos_iff_ne_zero.mpr ((map_coe_projIic_gaussianReal_singleton_ne_zero_iff m hv r r).mpr rfl)

/-- Across all parameters {lean}`m`, {lean}`v` (including $`v = 0`) and {lean}`r`, the
upper-censored Gaussian law never has null singletons. -/
@[simp]
theorem not_nullSingletonClass_map_coe_projIic_gaussianReal (m : ℝ) (v : ℝ≥0) (r : ℝ) :
    ¬ NullSingletonClass ((gaussianReal m v).map fun x : ℝ ↦ (Set.projIic r x : ℝ)) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, Measure.map_dirac' (by simp only [Set.coe_projIic]; fun_prop)]
    exact not_nullSingletonClass_dirac _
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    rw [Measure.nullSingletonClass_map_coe_projIic_iff_of_nullSingletonClass]
    exact (gaussianReal_Ici_pos m hv r).ne'

/-- At positive variance, the cdf of the upper-censored Gaussian law at {lean}`r` is continuous at
{lean}`x` if and only if $`x \ne r`. -/
theorem continuousAt_cdf_map_coe_projIic_gaussianReal_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (r x : ℝ) :
    ContinuousAt (cdf ((gaussianReal m v).map fun y : ℝ ↦ (Set.projIic r y : ℝ))) x ↔ x ≠ r := by
  have := nullSingletonClass_gaussianReal (μ := m) hv
  simp [Measure.continuousAt_cdf_map_coe_projIic_iff_of_nullSingletonClass _ r x,
    (gaussianReal_Ici_pos m hv r).ne']

/-- Across all parameters {lean}`m`, {lean}`v` and {lean}`r`, the cdf of the upper-censored Gaussian
law is not continuous. -/
theorem not_continuous_cdf_map_coe_projIic_gaussianReal (m : ℝ) (v : ℝ≥0) (r : ℝ) :
    ¬ Continuous (cdf ((gaussianReal m v).map fun y : ℝ ↦ (Set.projIic r y : ℝ))) := by
  rw [Measure.continuous_cdf_iff]
  exact not_nullSingletonClass_map_coe_projIic_gaussianReal m v r

end TauCeti.Probability
