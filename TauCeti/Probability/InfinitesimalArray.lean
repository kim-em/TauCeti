/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration
import scripts.DocRoles

set_option doc.verso true

/-!
# Infinitesimal triangular arrays

A triangular array $`X(n, j)`, $`j < m(n)`, in a seminormed group on measure spaces
$`(\Omega n, \mu n)` is _infinitesimal_ (a _null array_) if
$`\max_j \mu(n)\{\|X(n, j)\| > \varepsilon\} \to 0` for every $`\varepsilon > 0`
({forward}`TauCeti.IsInfinitesimalArray`). For almost everywhere measurable variables in a
finite-dimensional real inner product space on probability spaces, this holds iff the characteristic
functions $`\varphi_{n j}` of the laws of $`X(n, j)` satisfy $`\max_j |1 - \varphi_{n j}(t)| \to 0`
for every $`t` ({forward}`TauCeti.isInfinitesimalArray_iff_charFun`, Kallenberg, Lemma 6.6).

Both directions are the law-level results of
{module}`TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration`, applied to the laws of
the $`X(n, j)`:
{name (full := TauCeti.tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt)}`tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt`,
through the modulus of continuity
{name (scope := "TauCeti.MeasureTheory.Measure.CharacteristicFunction.Continuity")}`MeasureTheory.Measure.norm_charFun_sub_charFun_le`
at the frequencies $`0` and $`t`, and
{name (full := TauCeti.tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun)}`tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun`
through Mathlib's tail bound
{name (scope := "Mathlib.MeasureTheory.Measure.IntegralCharFun")}`MeasureTheory.measureReal_abs_inner_gt_le_integral_charFun`
and dominated convergence. A row may be empty, and then both maxima are $`0`.

The truncation $`x \mathbf{1}\{|x| \le 1\}` used with infinitesimal arrays is
{name (scope := "TauCeti.Data.Real.Truncation")}`Real.truncate` at $`1`, in
{module -checked}`TauCeti.Data.Real.Truncation`.

## Main definitions

* {forward}`TauCeti.IsInfinitesimalArray` of $`\mu` and $`X`: the array $`X` is infinitesimal.

## Main results

* {forward}`TauCeti.isInfinitesimalArray_iff_charFun`: the characteristic-function form of
  infinitesimality for arrays of almost everywhere measurable variables.

## References

* V. V. Petrov, _Sums of Independent Random Variables_, Springer, 1975, Chapter IV, §1, (1.2),
  p. 63.
* O. Kallenberg, _Foundations of Modern Probability_, 3rd ed., Springer, 2021, null arrays and
  Lemma 6.6, p. 130.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TauCeti

/-! ### Infinitesimal arrays -/

variable {E : Type*} [SeminormedAddCommGroup E]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}

/-- A triangular array $`X(n, j)`, $`j < m(n)`, in a seminormed group on $`(\Omega n, \mu n)` is
*infinitesimal* (a null array) if $`\max_j \mu(n)\{\|X(n, j)\| > \varepsilon\} \to 0` for every
$`\varepsilon > 0`. An empty row has maximum $`0`. -/
def IsInfinitesimalArray (μ : ∀ n, Measure (Ω n)) (X : ∀ n, Fin (m n) → Ω n → E) : Prop :=
  ∀ ε > 0, Tendsto (fun n ↦ ⨆ j, μ n {ω | ε < ‖X n j ω‖}) atTop (𝓝 0)

/-- The defining property of {name}`IsInfinitesimalArray`. -/
theorem isInfinitesimalArray_iff {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Fin (m n) → Ω n → E} :
    IsInfinitesimalArray μ X ↔
      ∀ ε > 0, Tendsto (fun n ↦ ⨆ j, μ n {ω | ε < ‖X n j ω‖}) atTop (𝓝 0) :=
  Iff.rfl

/-- *The characteristic-function form of infinitesimality* (Kallenberg, Lemma 6.6): an array of
almost everywhere measurable variables in a finite-dimensional real inner product space on
probability spaces is infinitesimal iff $`\max_j |1 - \varphi_{n j}(t)| \to 0` for every $`t`, where
$`\varphi_{n j}` is the characteristic function of the law of $`X(n, j)`. -/
theorem isInfinitesimalArray_iff_charFun [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → E} (hX : ∀ n j, AEMeasurable (X n j) (μ n)) :
    IsInfinitesimalArray μ X ↔
      ∀ t, Tendsto (fun n ↦ ⨆ j, ‖1 - charFun ((μ n).map (X n j)) t‖) atTop (𝓝 0) := by
  -- `μ n {‖X n j‖ > ε}` is the mass of `{‖x‖ > ε}` under the law of `X n j`
  have hm ε n j : (μ n).map (X n j) {x | ε < ‖x‖} = μ n {ω | ε < ‖X n j ω‖} :=
    Measure.map_apply_of_aemeasurable (hX n j)
      (measurableSet_lt measurable_const continuous_norm.measurable)
  simp only [IsInfinitesimalArray, ← hm]
  exact ⟨tendsto_iSup_norm_one_sub_charFun_of_tendsto_iSup_measure_norm_gt,
    fun h ε hε ↦ tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun h hε⟩

end TauCeti
