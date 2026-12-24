/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Convergence
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Distribution.TestFunction.SmoothDensity
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Stationary varifolds and the total first variation in a Euclidean space

Let $`E` be a finite-dimensional real inner product space, $`W \subseteq E` open and $`V` a
$`k`-varifold on $`W`, a Radon measure on $`W \times G(E, k)`, with first variation $`\delta V`
({name}`Euclidean.firstVariation`).

* $`V` is *stationary* in $`W` when $`\delta V(X) = 0` for every $`C^1` vector field $`X` with
  compact support in $`W` ({forward}`Euclidean.IsStationary`).
* $`V` has *locally bounded first variation* in $`W` when for each compact $`K \subseteq W` there is
  $`C` with $`|\delta V(X)| \le C` for every such $`X` supported in $`K` with $`|X| \le 1`
  ({forward}`Euclidean.HasLocallyBoundedFirstVariation`).
* The *total first variation* of a set $`U` is
  $`\|\delta V\|(U) = \sup \{\delta V(X) : X \text{ of class } C^1 \text{ with compact support in } U \cap W,\ |X| \le 1\} \in [0, \infty]`
  ({forward}`Euclidean.firstVariationMass`). It is defined for every varifold.

The definitions accept any measure $`V`. When $`V` is not finite on compact sets, $`\delta V` is
$`0` by convention, so $`V` is then trivially stationary.

These are Simon, _Lectures on Geometric Measure Theory_, 39.3, in Euclidean space. The
identification of $`\|\delta V\|` with the total variation measure of the extension of $`\delta V`
to continuous vector fields, through the Riesz representation for vector fields, is in
{module -checked}`TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure`.

## Main results

* {forward}`Euclidean.abs_firstVariation_le_mul_firstVariationMass`:
  $`|\delta V(X)| \le c \|\delta V\|(U)` when $`\|\delta V\|(U) < \infty` and $`X` is supported in
  $`U` with $`|X| \le c`.
* {forward}`Euclidean.isStationary_iff_firstVariationMass_eq_zero`: $`V` is stationary in $`W` if
  and only if $`\|\delta V\|(W) = 0`.
* {forward}`Euclidean.hasLocallyBoundedFirstVariation_iff`: $`V` has locally bounded first variation
  if and only if $`\|\delta V\|(U) < \infty` for every open $`U` with compact closure in $`W`.
* {forward}`Euclidean.firstVariationMass_add_le`, {forward}`Euclidean.firstVariationMass_smul`:
  $`\|\delta(V + V')\| \le \|\delta V\| + \|\delta V'\|` and $`\|\delta(cV)\| = c \|\delta V\|`.
* {forward}`Euclidean.firstVariationMass_le_liminf`: lower semicontinuity of $`\|\delta V\|(U)`
  under varifold convergence (Simon, 40.7(1)), and its consequences
  {forward}`Euclidean.hasLocallyBoundedFirstVariation_of_varifoldTendsto` and
  {forward}`Euclidean.IsStationary.of_varifoldTendsto`: limits of stationary varifolds are
  stationary.

## References

* W. K. Allard, _On the first variation of a varifold_, Ann. of Math. 95 (1972), Section 4.
* L. Simon, _Lectures on Geometric Measure Theory_, §39 and §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped Distributions Topology NNReal ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E}
  {V V₁ V₂ : Measure (W × grassmannian ℝ E k)} {U U' : Set E}

/-- A varifold {lean}`V` on an open set {lean}`W` of a Euclidean space is *stationary* in {lean}`W`
when its first variation $`\delta V(X)` vanishes for every $`C^1` vector field $`X` with compact
support in {lean}`W` (Simon, _Lectures on Geometric Measure Theory_, 39.3). If {lean}`V` is not
finite on compact sets, then $`\delta V` is $`0` by convention, so {lean}`V` is trivially stationary
({forward}`isStationary_of_not_isFiniteMeasureOnCompacts`).
-/
def IsStationary (V : Measure (W × grassmannian ℝ E k)) : Prop :=
  firstVariation V = 0

/-- A varifold {lean}`V` on an open set {lean}`W` of a Euclidean space has *locally bounded first
variation* in {lean}`W` when for each compact $`K \subseteq W` there is $`C` with
$`|\delta V(X)| \le C` for every $`C^1` vector field $`X` supported in $`K` with $`|X| \le 1`
pointwise (Simon, _Lectures on Geometric Measure Theory_, 39.3). If {lean}`V` is not finite on
compact sets, then $`\delta V` is $`0` by convention, so this holds trivially. -/
def HasLocallyBoundedFirstVariation (V : Measure (W × grassmannian ℝ E k)) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ, ∀ X : 𝓓^{1}(W, E), tsupport X ⊆ K →
    (∀ x, ‖X x‖ ≤ 1) → |firstVariation V X| ≤ C

/-- The *total first variation*
$`\|\delta V\|(U) = \sup \{\delta V(X) : X \in C^1_c(U \cap W),\ |X| \le 1\}` of a set {lean}`U`, in
$`[0, \infty]`. It is defined for every varifold. By Simon 39.3 it agrees on open sets with the
total variation measure of $`\delta V` when {lean}`V` has locally bounded first variation
({name (scope := "TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure")}`Euclidean.firstVariationMeasure_preimage_coe`).
-/
def firstVariationMass (V : Measure (W × grassmannian ℝ E k)) (U : Set E) : ℝ≥0∞ :=
  ⨆ (X : 𝓓^{1}(W, E)) (_ : tsupport X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
    ENNReal.ofReal (firstVariation V X)

/-- Unfolding lemma for {name}`Euclidean.IsStationary`. -/
theorem isStationary_iff : IsStationary V ↔ ∀ X : 𝓓^{1}(W, E), firstVariation V X = 0 :=
  (ContinuousLinearMap.ext_iff)

/-- Stationarity is equivalent to vanishing of the first variation on smooth compactly supported
test fields. The inclusion {name (full := TestFunction.monoCLM)}`monoCLM` regards each smooth field
as a $`C^1` field. -/
theorem isStationary_iff_forall_smooth_test :
    IsStationary V ↔ ∀ X : 𝓓(W, E), firstVariation V (TestFunction.monoCLM ℝ X) = 0 := by
  rw [isStationary_iff]
  refine ⟨fun h X ↦ h _, fun h X ↦ ?_⟩
  have hzero := Distribution.eq_zero_of_forall_monoCLM_apply_eq_zero (firstVariation V) le_top h
  rw [hzero, zero_apply]

/-- Unfolding lemma for {name}`Euclidean.firstVariationMass`. -/
theorem firstVariationMass_def (V : Measure (W × grassmannian ℝ E k)) (U : Set E) :
    firstVariationMass V U = ⨆ (X : 𝓓^{1}(W, E)) (_ : tsupport X ⊆ U) (_ : ∀ x, ‖X x‖ ≤ 1),
      ENNReal.ofReal (firstVariation V X) :=
  (rfl)

/-- Unfolding lemma for {name}`Euclidean.HasLocallyBoundedFirstVariation`. -/
theorem hasLocallyBoundedFirstVariation_def :
    HasLocallyBoundedFirstVariation V ↔ ∀ K : Set E, IsCompact K → K ⊆ W → ∃ C : ℝ,
      ∀ X : 𝓓^{1}(W, E), tsupport X ⊆ K → (∀ x, ‖X x‖ ≤ 1) → |firstVariation V X| ≤ C :=
  Iff.rfl

/-- Every admissible vector field bounds the total first variation from below. -/
theorem ofReal_firstVariation_le_firstVariationMass {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U)
    (hX : ∀ x, ‖X x‖ ≤ 1) : ENNReal.ofReal (firstVariation V X) ≤ firstVariationMass V U :=
  le_iSup₂_of_le X hXU (le_iSup_of_le hX le_rfl)

/-- The total first variation is bounded by {lean}`a` if and only if every admissible vector field
$`X` has $`\delta V(X) \le a`. -/
theorem firstVariationMass_le_iff {a : ℝ≥0∞} :
    firstVariationMass V U ≤ a ↔ ∀ X : 𝓓^{1}(W, E), tsupport X ⊆ U → (∀ x, ‖X x‖ ≤ 1) →
      ENNReal.ofReal (firstVariation V X) ≤ a := by
  simp only [firstVariationMass_def, iSup_le_iff]

/-- The total first variation is monotone in the set. -/
@[gcongr]
theorem firstVariationMass_mono (h : U ⊆ U') : firstVariationMass V U ≤ firstVariationMass V U' :=
  firstVariationMass_le_iff.2 fun _ hXU hX ↦
    ofReal_firstVariation_le_firstVariationMass (hXU.trans h) hX

/-- The total first variation of a set {lean}`U` only sees $`U \cap W`. -/
theorem firstVariationMass_inter_opens (V : Measure (W × grassmannian ℝ E k)) (U : Set E) :
    firstVariationMass V (U ∩ W) = firstVariationMass V U :=
  le_antisymm (firstVariationMass_mono inter_subset_left) <|
    firstVariationMass_le_iff.2 fun X hXU hX ↦
      ofReal_firstVariation_le_firstVariationMass (subset_inter hXU X.tsupport_subset) hX

/-- The total first variation of the empty set is $`0`. -/
@[simp]
theorem firstVariationMass_empty (V : Measure (W × grassmannian ℝ E k)) :
    firstVariationMass V ∅ = 0 := by
  refine nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X hX _ ↦ ?_)
  have hX0 : X = 0 := by
    ext x
    exact image_eq_zero_of_notMem_tsupport fun hx ↦ hX hx
  simp [hX0]

/-- *The bound by the total first variation.* If $`\|\delta V\|(U) < \infty`, {lean}`X` is supported
in {lean}`U` and $`|X| \le c`, then $`|\delta V(X)| \le c \|\delta V\|(U)`. -/
theorem abs_firstVariation_le_mul_firstVariationMass (hU : firstVariationMass V U ≠ ∞)
    {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U) {c : ℝ} (hX : ∀ x, ‖X x‖ ≤ c) :
    |firstVariation V X| ≤ c * (firstVariationMass V U).toReal := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hX 0)
  rcases hc.eq_or_lt with rfl | hc
  · have hX0 : X = 0 := by
      ext x
      exact norm_le_zero_iff.1 (hX x)
    simp [hX0]
  -- Normalise `X` to `Y = c⁻¹ X` with `|Y| ≤ 1`, and test with `Y` and `-Y`.
  set Y : 𝓓^{1}(W, E) := c⁻¹ • X
  have hY (x : E) : ‖Y x‖ ≤ 1 := by
    rw [smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    exact (inv_mul_le_one₀ hc).2 (hX x)
  have hYU : tsupport Y ⊆ U := by
    rw [FunLike.coe_smul]
    exact (tsupport_smul_subset_right _ _).trans hXU
  have hnY : tsupport (-Y) ⊆ U := by
    rw [FunLike.coe_neg, tsupport_neg]
    exact hYU
  have h₁ := (ENNReal.ofReal_le_iff_le_toReal hU).1
    (ofReal_firstVariation_le_firstVariationMass hYU hY)
  have h₂ := (ENNReal.ofReal_le_iff_le_toReal hU).1
    (ofReal_firstVariation_le_firstVariationMass (V := V) hnY fun x ↦ by
      simpa using hY x)
  rw [map_neg] at h₂
  have hXY : X = c • Y := by simp [Y, smul_smul, hc.ne']
  rw [hXY, map_smul, smul_eq_mul, abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, h₁⟩) hc.le

/-- *Stationarity is the vanishing of the total first variation.* -/
theorem isStationary_iff_firstVariationMass_eq_zero :
    IsStationary V ↔ firstVariationMass V W = 0 := by
  refine ⟨fun h ↦ nonpos_iff_eq_zero.1 (firstVariationMass_le_iff.2 fun X _ _ ↦ ?_), fun h ↦ ?_⟩
  · simp [isStationary_iff.1 h X]
  refine isStationary_iff.2 fun X ↦ ?_
  obtain ⟨c, hc⟩ := (map_continuous X).bounded_above_of_compact_support X.hasCompactSupport
  have := abs_firstVariation_le_mul_firstVariationMass (h ▸ ENNReal.zero_ne_top)
    X.tsupport_subset hc
  rw [h, ENNReal.toReal_zero, mul_zero] at this
  exact abs_nonpos_iff.1 this

/-- A stationary varifold has total first variation $`0` on every set. -/
theorem IsStationary.firstVariationMass_eq_zero (h : IsStationary V) (U : Set E) :
    firstVariationMass V U = 0 :=
  nonpos_iff_eq_zero.1 <| (firstVariationMass_inter_opens V U).symm.trans_le
    (firstVariationMass_mono inter_subset_right) |>.trans_eq
      (isStationary_iff_firstVariationMass_eq_zero.1 h)

/-- *Local boundedness through the total first variation.* A varifold has locally bounded first
variation in {lean}`W` if and only if $`\|\delta V\|(U) < \infty` for every open $`U` with compact
closure in {lean}`W`. -/
theorem hasLocallyBoundedFirstVariation_iff :
    HasLocallyBoundedFirstVariation V ↔ ∀ U : Set E, IsOpen U → IsCompact (closure U) →
      closure U ⊆ W → firstVariationMass V U ≠ ∞ := by
  refine ⟨fun h U _ hUc hUW ↦ ?_, fun h K hK hKW ↦ ?_⟩
  · obtain ⟨C, hC⟩ := h _ hUc hUW
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
      (firstVariationMass_le_iff.2 fun X hXU hX ↦ ENNReal.ofReal_le_ofReal ?_)
    exact (le_abs_self _).trans (hC X (hXU.trans subset_closure) hX)
  · obtain ⟨U, hU, hKU, hUW, hUc⟩ :=
      exists_open_between_and_isCompact_closure hK W.isOpen hKW
    exact ⟨(firstVariationMass V U).toReal, fun X hXK hX ↦ by
      simpa using abs_firstVariation_le_mul_firstVariationMass (h U hU hUc hUW)
        (hXK.trans hKU) hX⟩

/-- A stationary varifold has locally bounded first variation. -/
theorem IsStationary.hasLocallyBoundedFirstVariation (h : IsStationary V) :
    HasLocallyBoundedFirstVariation V :=
  fun _ _ _ ↦ ⟨0, fun X _ _ ↦ by simp [isStationary_iff.1 h X]⟩

/-- A measure that is not finite on compact sets has first variation $`0` by convention, so it is
stationary. -/
theorem isStationary_of_not_isFiniteMeasureOnCompacts (hV : ¬IsFiniteMeasureOnCompacts V) :
    IsStationary V :=
  firstVariation_of_not_isFiniteMeasureOnCompacts hV

/-- *Subadditivity in the varifold.*
$`\|\delta(V_1 + V_2)\|(U) \le \|\delta V_1\|(U) + \|\delta V_2\|(U)`. -/
theorem firstVariationMass_add_le (U : Set E) :
    firstVariationMass (V₁ + V₂) U ≤ firstVariationMass V₁ U + firstVariationMass V₂ U := by
  by_cases h : IsFiniteMeasureOnCompacts (V₁ + V₂)
  · obtain ⟨_, _⟩ := isFiniteMeasureOnCompacts_add_iff.1 h
    refine firstVariationMass_le_iff.2 fun X hXU hX ↦ ?_
    rw [firstVariation_add_measure, add_apply]
    exact ENNReal.ofReal_add_le.trans (add_le_add
      (ofReal_firstVariation_le_firstVariationMass hXU hX)
      (ofReal_firstVariation_le_firstVariationMass hXU hX))
  · simp [(isStationary_of_not_isFiniteMeasureOnCompacts h).firstVariationMass_eq_zero U]

/-- *Homogeneity in the varifold.* $`\|\delta(cV)\|(U) = c \|\delta V\|(U)` for $`c \ge 0`. -/
theorem firstVariationMass_smul (c : ℝ≥0) (V : Measure (W × grassmannian ℝ E k)) (U : Set E) :
    firstVariationMass (c • V) U = c * firstVariationMass V U := by
  simp only [firstVariationMass_def, firstVariation_smul_measure, smul_apply,
    smul_eq_mul, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.mul_iSup]

/-- For $`c \ne 0`, $`cV` has locally bounded first variation if and only if {lean}`V` does. -/
theorem hasLocallyBoundedFirstVariation_smul_iff {c : ℝ≥0} (hc : c ≠ 0) :
    HasLocallyBoundedFirstVariation (c • V) ↔ HasLocallyBoundedFirstVariation V := by
  simp only [hasLocallyBoundedFirstVariation_iff, firstVariationMass_smul, ne_eq,
    ENNReal.mul_eq_top, ENNReal.coe_ne_top, false_and, ENNReal.coe_eq_zero, hc, not_false_eq_true,
    true_and, or_false]

/-- The first variation of a field supported in a set of zero weight is $`0`. -/
theorem firstVariation_eq_zero_of_weight_eq_zero {X : 𝓓^{1}(W, E)} (hXU : tsupport X ⊆ U)
    (h : weight V U = 0) : firstVariation V X = 0 := by
  by_cases hV : IsFiniteMeasureOnCompacts V
  swap
  · simp [firstVariation_of_not_isFiniteMeasureOnCompacts hV]
  rw [firstVariation_apply]
  refine integral_eq_zero_of_ae ?_
  rw [← measure_toMeasurable, weight_apply (measurableSet_toMeasurable _ _)] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp
  exact tangentialDivergence_eq_zero_of_notMem_tsupport
    (fun hx ↦ hp (subset_toMeasurable _ _ (hXU hx))) _

/-- *Lower semicontinuity of the total first variation* (Simon, *Lectures on Geometric Measure
Theory*, 40.7(1)). If $`V_j \to V` as varifolds, then
$`\|\delta V\|(U) \le \liminf_j \|\delta V_j\|(U)` for every set {lean}`U`. -/
theorem firstVariationMass_le_liminf {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    (h : TauCeti.VarifoldTendsto V V₀) (U : Set E) :
    firstVariationMass V₀ U ≤ liminf (fun j ↦ firstVariationMass (V j) U) atTop := by
  by_cases hV₀ : IsFiniteMeasureOnCompacts V₀
  swap
  · simp [(isStationary_of_not_isFiniteMeasureOnCompacts hV₀).firstVariationMass_eq_zero U]
  refine firstVariationMass_le_iff.2 fun X hXU hX ↦ ?_
  have hlim : Tendsto (fun j ↦ ENNReal.ofReal (firstVariation (V j) X)) atTop
      (𝓝 (ENNReal.ofReal (firstVariation V₀ X))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_firstVariation (TauCeti.varifoldTendsto_iff.1 h) X)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun j ↦
    ofReal_firstVariation_le_firstVariationMass hXU hX)

/-- *Local bounds pass to varifold limits.* If $`V_j \to V` and
$`\liminf_j \|\delta V_j\|(U) < \infty` for every open $`U` with compact closure in {lean}`W`, then
{lean}`V` has locally bounded first variation in {lean}`W`. -/
theorem hasLocallyBoundedFirstVariation_of_varifoldTendsto
    {V : ℕ → Measure (W × grassmannian ℝ E k)} {V₀ : Measure (W × grassmannian ℝ E k)}
    [∀ j, IsFiniteMeasureOnCompacts (V j)] (h : TauCeti.VarifoldTendsto V V₀)
    (hV : ∀ U : Set E, IsOpen U → IsCompact (closure U) → closure U ⊆ W →
      liminf (fun j ↦ firstVariationMass (V j) U) atTop ≠ ∞) :
    HasLocallyBoundedFirstVariation V₀ :=
  hasLocallyBoundedFirstVariation_iff.2 fun U hU hUc hUW ↦
    ne_top_of_le_ne_top (hV U hU hUc hUW) (firstVariationMass_le_liminf h U)

/-- *Limits of stationary varifolds are stationary.* -/
theorem IsStationary.of_varifoldTendsto {V : ℕ → Measure (W × grassmannian ℝ E k)}
    {V₀ : Measure (W × grassmannian ℝ E k)} [∀ j, IsFiniteMeasureOnCompacts (V j)]
    (h : TauCeti.VarifoldTendsto V V₀) (hV : ∀ j, IsStationary (V j)) : IsStationary V₀ := by
  by_cases hV₀ : IsFiniteMeasureOnCompacts V₀
  swap
  · exact isStationary_of_not_isFiniteMeasureOnCompacts hV₀
  exact isStationary_iff.2 fun X ↦ tendsto_nhds_unique
    (tendsto_firstVariation (TauCeti.varifoldTendsto_iff.1 h) X)
    (by simp [isStationary_iff.1 (hV _) X])

/-- A varifold of $`0`-planes is stationary. -/
@[simp]
theorem isStationary_zero_dim (V : Measure (W × grassmannian ℝ E 0)) : IsStationary V :=
  firstVariation_zero_dim V

/-- The zero varifold is stationary. -/
@[simp]
theorem isStationary_zero : IsStationary (0 : Measure (W × grassmannian ℝ E k)) :=
  firstVariation_zero_measure

/-- The zero varifold has total first variation $`0` on every set. -/
@[simp]
theorem firstVariationMass_zero (U : Set E) :
    firstVariationMass (0 : Measure (W × grassmannian ℝ E k)) U = 0 :=
  isStationary_zero.firstVariationMass_eq_zero U

/-- Sums of stationary varifolds are stationary. -/
theorem IsStationary.add (h₁ : IsStationary V₁) (h₂ : IsStationary V₂) :
    IsStationary (V₁ + V₂) := by
  by_cases h : IsFiniteMeasureOnCompacts (V₁ + V₂)
  · obtain ⟨_, _⟩ := isFiniteMeasureOnCompacts_add_iff.1 h
    rw [IsStationary, firstVariation_add_measure, h₁, h₂, add_zero]
  · exact isStationary_of_not_isFiniteMeasureOnCompacts h

/-- Nonnegative multiples of stationary varifolds are stationary. -/
theorem IsStationary.smul (h : IsStationary V) (c : ℝ≥0) : IsStationary (c • V) := by
  rw [IsStationary, firstVariation_smul_measure, h, smul_zero]

end Euclidean
