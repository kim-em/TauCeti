/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.Pi
import TauCeti.Probability.Distributions.Gaussian.Transforms
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums and sample means of real Gaussian laws

Iterating Mathlib's {name}`ProbabilityTheory.gaussianReal_conv_gaussianReal`, the $`n`-fold
convolution power of {forward_lean (ns := ProbabilityTheory.iIndepFun)}`gaussianReal m v` is
$`\operatorname{gaussianReal}(n \cdot m, n \cdot v)`: this is the law of a sum of $`n` independent
random variables with common law
{forward_lean (ns := ProbabilityTheory.iIndepFun)}`gaussianReal m v`. Rescaling, their sample mean
has law {forward_lean (ns := ProbabilityTheory.iIndepFun)}`gaussianReal m (v / n)`. More generally,
a linear combination $`\sum_{i \in s} a(i) \cdot X(i)` of independent variables
$`X i \sim N(\mu i, v i)` is Gaussian with mean $`\sum_{i \in s} a(i) \cdot \mu(i)` and variance
$`\sum_{i \in s} v(i) \cdot a(i)^2`.

## Main results

* {forward}`TauCeti.Probability.gaussianReal_convolutionPower`: the convolution powers of a real
  Gaussian law.
* {forward}`ProbabilityTheory.iIndepFun.hasLaw_finset_sum_div_card_gaussianReal`: the law of the
  sample mean of independent random variables with a common real Gaussian law.
* {forward}`ProbabilityTheory.iIndepFun.hasLaw_sum_mul_gaussianReal`: the law of a linear
  combination of independent real Gaussian variables.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- The {lean}`n`-fold convolution power of {lean}`gaussianReal m v` is
{lean}`gaussianReal (n * m) (n * v)`. -/
@[simp]
theorem gaussianReal_convolutionPower (m : ℝ) (v : ℝ≥0) (n : ℕ) :
    (gaussianReal m v).convolutionPower n = gaussianReal (n * m) (n * v) := by
  induction n with
  | zero => simp [gaussianReal_zero_var]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, gaussianReal_conv_gaussianReal]
    congr 1 <;> push_cast <;> ring

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

/-- The mean $`\left(\sum_{i \in s} X(i)\right) / \#s` of independent random variables with common
law {lean}`gaussianReal m v`, over a nonempty finite set {lean}`s`, has law
{lean}`gaussianReal m (v / s.card)`. Only the variables indexed by {lean}`s` need be independent and
Gaussian. -/
theorem hasLaw_finset_sum_div_card_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {s : Finset ι} (hind : iIndepFun (s.restrict X) P) {m : ℝ}
    {v : ℝ≥0} (hX : ∀ i ∈ s, HasLaw (X i) (gaussianReal m v) P) (hs : s.Nonempty) :
    HasLaw (fun ω => (∑ i ∈ s, X i ω) / s.card) (gaussianReal m ((s.card : ℝ≥0)⁻¹ * v)) P := by
  have hsum := hind.hasLaw_sum_convolutionPower fun i => hX i i.property
  rw [Fintype.card_coe, gaussianReal_convolutionPower] at hsum
  have hmean := gaussianReal_div_const hsum s.card
  simp only [Finset.sum_apply, Finset.restrict_def] at hmean
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
  convert hmean using 2 with ω
  · rw [← Finset.sum_coe_sort s]
  · field_simp
  · ext
    simp only [NNReal.coe_div, NNReal.coe_mk, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
    field_simp

/-- *Linear combinations of independent real Gaussians.* If the variables indexed by {lean}`s` are
independent with laws $`\operatorname{gaussianReal}(\mu(i), v(i))`, then
$`\sum_{i \in s} a(i) \cdot X(i)` has law
{lean}`gaussianReal (∑ i ∈ s, a i * μ i) (∑ i ∈ s, v i * ‖a i‖₊ ^ 2)`. -/
theorem hasLaw_sum_mul_gaussianReal {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {s : Finset ι} {μ : ι → ℝ} {v : ι → ℝ≥0} (hInd : iIndepFun (s.restrict X) P)
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (μ i) (v i)) P) (a : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i ∈ s, a i * X i ω)
      (gaussianReal (∑ i ∈ s, a i * μ i) (∑ i ∈ s, v i * ‖a i‖₊ ^ 2)) P := by
  convert hInd.hasLaw_sum_mul hLaw a using 1
  -- Write both parameters as sums over the subtype of `s`, as in the product law.
  rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s]
  exact (map_dotProduct_pi_gaussianReal (fun i : s ↦ a i) (fun i : s ↦ μ i) fun i : s ↦ v i).symm

end ProbabilityTheory.iIndepFun
