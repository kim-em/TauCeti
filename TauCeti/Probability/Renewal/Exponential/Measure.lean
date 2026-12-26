/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Equation
public import TauCeti.Probability.Renewal.Intensity
import TauCeti.Probability.Independence.InfinitePi
import scripts.DocRoles

set_option doc.verso true

/-!
# The renewal measure of exponential increments

For the exponential law {forward_lean (ns := TauCeti.Probability)}`F = nnrealExpMeasure r` of rate
$`r` on $`\mathbb{R}\ge0`, the renewal measure $`U = \sum_n F^{*n}` is explicit: once the artificial
point mass $`\delta_0 = F^{*0}` is removed, what remains is $`r` times Lebesgue measure on the
half-line,

$`U - \delta_0 = F * U = r \cdot \operatorname{nnvolume}`, so
$`U = \delta_0 + r \cdot \operatorname{nnvolume}`.

Consequently the renewal function is linear, $`m(t) = r \cdot t`, so its increments
$`m(t + h) - m(t) = r \cdot h` do not depend on $`t`. The convolution of a forcing function $`h`
against $`U - \delta_0` is $`r \int_0^t h`, and it converges to $`r \int_0^\infty h` for every
forcing that is integrable on the half-line, monotone or not.

These are the measure-level forms of the expected-count identities of
{module}`TauCeti.Probability.Renewal.Exponential.Basic` and of the intensity identity
{name}`TauCeti.Probability.bind_renewalArrivalMeasure_of_expMeasure`: the proof realizes the
exponential increments on the canonical product space and identifies the intensity of the arrival
measure in two ways. The convolution identities then follow from the Lebesgue-measure case
{name}`TauCeti.Probability.renewalConv_smul_nnvolume`. A zero rate is allowed. Then
{forward_lean (ns := TauCeti.Probability)}`nnrealExpMeasure 0 = 0`, the renewal measure is
$`\delta_0`, and both sides vanish once $`\delta_0` is removed.

## Main statements

* {forward}`TauCeti.Probability.renewalMeasure_sub_dirac_nnrealExpMeasure`:
  $`U - \delta_0 = r \cdot \operatorname{nnvolume}`.
* {forward}`TauCeti.Probability.renewalMeasure_nnrealExpMeasure`:
  $`U = \delta_0 + r \cdot \operatorname{nnvolume}`.
* {forward}`TauCeti.Probability.renewalFunction_nnrealExpMeasure`: $`m(t) = r \cdot t`.
* {forward}`TauCeti.Probability.renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure`: the
  convolution of a forcing $`h` against $`U - \delta_0` is
  {forward_lean (ns := TauCeti.Probability)}`fun (r : NNReal) (h : NNReal → ℝ) (t : NNReal) => (r : ℝ) * ∫ x in (0 : ℝ)..t, h x.toNNReal`.
* {forward}`TauCeti.Probability.tendsto_renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure`: the
  exact key renewal limit
  {forward_lean (ns := TauCeti.Probability)}`fun (r : NNReal) (h : NNReal → ℝ) => (r : ℝ) * ∫ x in Set.Ioi (0 : ℝ), h x.toNNReal`,
  with no monotonicity or sign hypothesis on $`h`.

## References

* William Feller, _An Introduction to Probability Theory and Its Applications_, vol. II,
  2nd edition, Wiley, 1971, Chapter XI, §1 and §3.
* V. Tassion, _Applied Stochastic Processes_, ETH Zürich lecture notes (2025), Chapters 5 and 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

/-- *The renewal measure of exponential increments without its initial atom.* For the exponential
law of rate {lean}`r` on $`\mathbb{R}\ge0`, $`F * U = U - \delta_0` is {lean}`r` times Lebesgue
measure on the half-line. This includes the zero rate, where $`F = 0`. -/
theorem conv_renewalMeasure_nnrealExpMeasure (r : ℝ≥0) :
    nnrealExpMeasure r ∗ (nnrealExpMeasure r).renewalMeasure = (r : ℝ≥0∞) • nnvolume := by
  rcases eq_zero_or_pos r with rfl | hr
  · simp [nnrealExpMeasure_def]
  have := isProbabilityMeasure_nnrealExpMeasure (NNReal.coe_pos.mpr hr)
  -- Realize the increments on the canonical product space and compute the arrival intensity.
  let P := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure r
  have hT (n : ℕ) : Measurable fun ω : ℕ → ℝ≥0 ↦ ω n := measurable_pi_apply n
  have hindep : iIndepFun (fun n (ω : ℕ → ℝ≥0) ↦ ω n) P := iIndepFun_eval_infinitePi _
  have hlaw (n : ℕ) : HasLaw (fun ω : ℕ → ℝ≥0 ↦ ω n) (nnrealExpMeasure r) P :=
    ⟨(hT n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have h := bind_renewalArrivalMeasure hT hindep fun n ↦ (hlaw n).identDistrib (hlaw 0)
  rw [(hlaw 0).map_eq] at h
  rw [← h, bind_renewalArrivalMeasure_of_expMeasure hT hindep
    fun n ↦ hasLaw_nnrealExpMeasure_iff.mp (hlaw n)]

/-- *The renewal measure of exponential increments, minus the artificial arrival.* For the
exponential law of rate {lean}`r`, $`U - \delta_0` is {lean}`r` times Lebesgue measure on the
half-line. -/
theorem renewalMeasure_sub_dirac_nnrealExpMeasure (r : ℝ≥0) :
    (nnrealExpMeasure r).renewalMeasure - Measure.dirac 0 = (r : ℝ≥0∞) • nnvolume := by
  rw [Measure.renewalMeasure_sub_dirac, conv_renewalMeasure_nnrealExpMeasure]

/-- *The renewal measure of exponential increments.* For the exponential law of rate {lean}`r`,
the renewal measure is the artificial point mass at zero plus {lean}`r` times Lebesgue measure on
the half-line. -/
@[simp]
theorem renewalMeasure_nnrealExpMeasure (r : ℝ≥0) :
    (nnrealExpMeasure r).renewalMeasure = Measure.dirac 0 + (r : ℝ≥0∞) • nnvolume := by
  rw [Measure.renewalMeasure_eq_dirac_add_conv, conv_renewalMeasure_nnrealExpMeasure]

/-- *The renewal function of exponential increments.* For the exponential law of rate {lean}`r`,
the renewal function is $`m(t) = r \cdot t`. -/
@[simp]
theorem renewalFunction_nnrealExpMeasure (r t : ℝ≥0) :
    (nnrealExpMeasure r).renewalFunction t = r * t := by
  rw [Measure.renewalFunction_def, conv_renewalMeasure_nnrealExpMeasure, smul_apply,
    nnvolume_Iic, smul_eq_mul]

/-- For the exponential law of rate {lean}`r`, convolving a forcing function {lean}`h` with
$`U - \delta_0` gives $`r \int_0^t h`. The identity holds for every {lean}`h`, with no measurability
or integrability hypothesis. -/
theorem renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure (r : ℝ≥0) (h : ℝ≥0 → ℝ)
    (t : ℝ≥0) :
    renewalConv h ((nnrealExpMeasure r).renewalMeasure - Measure.dirac 0) t =
      r * ∫ x in (0 : ℝ)..t, h x.toNNReal := by
  rw [renewalMeasure_sub_dirac_nnrealExpMeasure, renewalConv_smul_nnvolume, ENNReal.coe_toReal]

/-- *The key renewal limit for exponential increments.* For the exponential law of rate {lean}`r`,
the convolution of {lean}`h` with $`U - \delta_0` converges to $`r \int_0^\infty h` whenever
{lean}`h` is integrable on the half-line. Unlike the general key renewal theorem, neither
monotonicity nor a sign of {lean}`h` is needed, because $`U - \delta_0` is exactly {lean}`r` times
Lebesgue measure. -/
theorem tendsto_renewalConv_renewalMeasure_sub_dirac_nnrealExpMeasure (r : ℝ≥0)
    {h : ℝ≥0 → ℝ} (hint : IntegrableOn (fun x : ℝ ↦ h x.toNNReal) (Ioi 0)) :
    Tendsto (renewalConv h ((nnrealExpMeasure r).renewalMeasure - Measure.dirac 0)) atTop
      (𝓝 (r * ∫ x in Ioi (0 : ℝ), h x.toNNReal)) := by
  rw [renewalMeasure_sub_dirac_nnrealExpMeasure, ← ENNReal.coe_toReal r]
  exact tendsto_renewalConv_smul_nnvolume _ hint

end TauCeti.Probability
