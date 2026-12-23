/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The converse slicing inequality for functions of bounded variation

Let $`E` be a finite-dimensional real inner product space with its volume, $`\Omega \subseteq E`
open, and $`e` a unit vector. For $`y` in the orthogonal hyperplane
$`(\mathbb{R} \bullet e)^{\perp}`, the line through $`y` in direction $`e` meets $`\Omega` in the
open set of parameters $`\{t \mid y + t \cdot e \in \Omega\}`. For a function $`u` locally
integrable on $`\Omega`, the one-dimensional variations of its restrictions
$`t \mapsto u (y + t \cdot e)` to these open sets control the variation of $`u` along $`e`: for a
scalar test function $`\psi` on $`\Omega` with $`|\psi| \le 1`,

$`\int_\Omega \partial_e \psi \cdot u \le \int_{(\mathbb{R} \bullet e)^{\perp}} |D(u(y + {\cdot}\, e))|(\{t \mid y + t \cdot e \in \Omega\})\, dy`

({forward}`TauCeti.ofReal_integral_lineDerivOp_mul_le_lintegral_totalVariationOn_line`). Expanding
the divergence of a test vector field in an orthonormal basis $`b` and applying this in each
direction $`b(i)` gives

$`|Du|(\Omega) \le \sum_i \int_{(\mathbb{R} \bullet b(i))^{\perp}} |D(u(y + {\cdot}\, b(i)))|(\{t \mid y + t \cdot b(i) \in \Omega\})\, dy`

({forward}`TauCeti.totalVariationOn_le_sum_lintegral_totalVariationOn_line`), and for a set $`s`

$`P(s; \Omega) \le \sum_i \int_{(\mathbb{R} \bullet b(i))^{\perp}} P(\{t \mid y + t \cdot b(i) \in s\}; \{t \mid y + t \cdot b(i) \in \Omega\})\, dy`

({forward}`TauCeti.perimeter_le_sum_lintegral_perimeter_lineSection`). These are extended-valued
inequalities with no finiteness hypothesis. In particular, if the perimeters of the line sections of
$`s` in the coordinate directions have finite integrals, then $`s` has finite perimeter in $`\Omega`
({forward}`TauCeti.perimeter_lt_top_of_lintegral_perimeter_lineSection_lt_top`). This is the
converse of the slicing inequality
{name (scope := "TauCeti.Analysis.BoundedVariation.Slicing.Basic")}`TauCeti.lintegral_perimeter_lineSection_le`,
and is the step of the proof of Federer's criterion for finite perimeter that passes from line
sections to the ambient set.

The proof restricts the test function $`\psi` to each line, giving a test function
({name}`TestFunction.lineTestFunction`) on the open set of parameters whose derivative is
$`\partial_e \psi` along the line, and splits the integral over $`\Omega` along the lines by
Fubini's theorem in orthogonal line coordinates.

## Main results

* {forward}`TauCeti.ofReal_integral_lineDerivOp_mul_le_lintegral_totalVariationOn_line`: the pairing
  of $`u` with the derivative $`\partial_e \psi` of a test function is controlled by the variations
  on lines.
* {forward}`TauCeti.totalVariationOn_le_sum_lintegral_totalVariationOn_line`: the total variation on
  $`\Omega` is at most the sum over an orthonormal basis of the integrated variations on lines.
* {forward}`TauCeti.perimeter_le_sum_lintegral_perimeter_lineSection` and
  {forward}`TauCeti.perimeter_lt_top_of_lintegral_perimeter_lineSection_lt_top`: the same for the
  perimeter of a set and the perimeters of its line sections.

## References

* H. Federer, _Geometric Measure Theory_, 4.5.11 (the criterion for finite perimeter by
  slicing).
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.11 (slicing of functions of bounded variation).
* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, §5.11 (the
  criterion for finite perimeter).
-/

public section

open MeasureTheory Set TopologicalSpace TestFunction LineDeriv
open scoped ENNReal Distributions RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

namespace TauCeti

/-- *Variation along a direction is controlled by the variations on lines.* Let {lean}`u` be locally
integrable on {lean}`Ω`, {lean}`e` a unit vector and {lean}`ψ` a scalar test function on {lean}`Ω`
with $`|\psi| \le 1`. Then the pairing of {lean}`u` with the derivative $`\partial_e \psi` is at
most the integral, over the orthogonal hyperplane {lean}`(ℝ ∙ e)ᗮ`, of the variations of the
restrictions $`t \mapsto u (y + t \cdot e)` on the open sets $`\{t \mid y + t \cdot e \in \Omega\}`.
-/
theorem ofReal_integral_lineDerivOp_mul_le_lintegral_totalVariationOn_line {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω) (e : E) (he : ‖e‖ = 1) (ψ : 𝓓(Ω, ℝ))
    (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ENNReal.ofReal (∫ x, ∂_{e} ψ x * u x) ≤
      ∫⁻ y : (ℝ ∙ e)ᗮ, totalVariationOn volume
        (Opens.comap ⟨fun t : ℝ => (y : E) + t • e, by fun_prop⟩ Ω)
        (fun t : ℝ => u ((y : E) + t • e)) := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hL := measurePreserving_orthogonalLineEquiv e he
  have hLe := (orthogonalLineEquiv e he).toHomeomorph.measurableEmbedding
  have hg : Integrable (fun x => ∂_{e} ψ x * u x) := by
    simpa using TestFunction.integrable_smul (∂_{e} ψ) hu
  -- Fubini's theorem in orthogonal line coordinates.
  have hsplit : ∫ x, ∂_{e} ψ x * u x = ∫ y : (ℝ ∙ e)ᗮ, ∫ t : ℝ,
      divergenceCLM (lineTestFunction ψ (y : E) e he0) t * u ((y : E) + t • e) := by
    rw [← hL.integral_comp hLe]
    have := integral_prod _ (hL.integrable_comp_of_integrable hg)
    simp only [Function.comp_def] at this
    rw [this]
    simp only [orthogonalLineEquiv_apply, divergenceCLM_lineTestFunction]
  rw [hsplit]
  refine MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans (lintegral_mono fun y => ?_)
  refine ofReal_integral_le_totalVariationOn _ fun t => ?_
  rw [lineTestFunction_apply]
  exact hψ _

/-- *The converse slicing inequality.* For {lean}`u` locally integrable on {lean}`Ω` and an
orthonormal basis {lean}`b` of {lean}`E`, the total variation of {lean}`u` on {lean}`Ω` is at most
the sum over $`i` of the integrals, over the hyperplanes $`(\mathbb{R} \bullet b(i))^{\perp}`, of
the variations of the restrictions $`t \mapsto u(y + t \cdot b(i))` on the open sets
$`\{t \mid y + t \cdot b(i) \in \Omega\}`:

$`|Du|(\Omega) \le \sum_i \int_{(\mathbb{R} \bullet b(i))^{\perp}} |D(u(y + {\cdot}\, b(i)))|(\{t \mid y + t \cdot b(i) \in \Omega\})\, dy`.
-/
theorem totalVariationOn_le_sum_lintegral_totalVariationOn_line {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω) :
    totalVariationOn volume Ω u ≤ ∑ i, ∫⁻ y : (ℝ ∙ b i)ᗮ, totalVariationOn volume
      (Opens.comap ⟨fun t : ℝ => (y : E) + t • b i, by fun_prop⟩ Ω)
      (fun t : ℝ => u ((y : E) + t • b i)) := by
  refine totalVariationOn_le_iff.mpr fun φ hφ => ?_
  -- The coordinates `⟪b i, φ⟫` of `φ`, as scalar test functions bounded by one.
  set ψ : ι → 𝓓(Ω, ℝ) := fun i => postcompCLM (innerSL ℝ (b i)) φ
  have hψ (i : ι) (x : E) : ψ i x = ⟪b i, φ x⟫ := by simp [ψ]
  have hψle (i : ι) (x : E) : ‖ψ i x‖ ≤ 1 := by
    rw [hψ, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by simpa using hφ x)
  have hdiv (x : E) : divergenceCLM φ x = ∑ i, ∂_{b i} (ψ i) x := by
    rw [divergenceCLM_apply_eq_sum b.toBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lineDerivOp_apply]
    congr 1
    ext y
    simp [hψ, OrthonormalBasis.repr_apply_apply]
  have hint (i : ι) : Integrable (fun x => ∂_{b i} (ψ i) x * u x) := by
    simpa using TestFunction.integrable_smul (∂_{b i} (ψ i)) hu
  have hsum : ∫ x, divergenceCLM φ x * u x = ∑ i, ∫ x, ∂_{b i} (ψ i) x * u x := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    simp [hdiv, Finset.sum_mul]
  rw [hsum]
  refine (Finset.le_sum_of_subadditive ENNReal.ofReal ENNReal.ofReal_zero.le
    (fun _ _ => ENNReal.ofReal_add_le) _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact ofReal_integral_lineDerivOp_mul_le_lintegral_totalVariationOn_line hu (b i)
    (b.orthonormal.1 i) (ψ i) (hψle i)

/-- *The converse slicing inequality for perimeter.* For an open set {lean}`Ω`, a set {lean}`s`
null-measurable in {lean}`Ω` and an orthonormal basis {lean}`b` of {lean}`E`, the perimeter of
{lean}`s` in {lean}`Ω` is at most the sum over $`i` of the integrals, over the hyperplanes
$`(\mathbb{R} \bullet b(i))^{\perp}`, of the perimeters of the line sections
$`\{t \mid y + t \cdot b(i) \in s\}` in the open sets $`\{t \mid y + t \cdot b(i) \in \Omega\}`. No
finiteness of the volume or of any perimeter is assumed. -/
theorem perimeter_le_sum_lintegral_perimeter_lineSection {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {s : Set E}
    (hs : NullMeasurableSet s (volume.restrict Ω)) :
    perimeter volume Ω s ≤ ∑ i, ∫⁻ y : (ℝ ∙ b i)ᗮ, perimeter volume
      (Opens.comap ⟨fun t : ℝ => (y : E) + t • b i, by fun_prop⟩ Ω)
      {t : ℝ | (y : E) + t • b i ∈ s} := by
  simp_rw [perimeter_def, ← indicator_one_line]
  exact totalVariationOn_le_sum_lintegral_totalVariationOn_line b
    (locallyIntegrableOn_indicator_const hs 1)

/-- *Finite perimeter from the line sections.* If the perimeters of the line sections of a set
{lean}`s`, null-measurable in {lean}`Ω`, along the directions of an orthonormal basis, in the open
sets of parameters of the lines lying in {lean}`Ω`, have finite integrals over the orthogonal
hyperplanes, then {lean}`s` has finite perimeter in {lean}`Ω`. -/
theorem perimeter_lt_top_of_lintegral_perimeter_lineSection_lt_top {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {s : Set E} (hs : NullMeasurableSet s (volume.restrict Ω))
    (h : ∀ i, ∫⁻ y : (ℝ ∙ b i)ᗮ, perimeter volume
      (Opens.comap ⟨fun t : ℝ => (y : E) + t • b i, by fun_prop⟩ Ω)
      {t : ℝ | (y : E) + t • b i ∈ s} < ∞) :
    perimeter volume Ω s < ∞ :=
  (perimeter_le_sum_lintegral_perimeter_lineSection b hs).trans_lt
    (ENNReal.sum_lt_top.mpr fun i _ => h i)

end TauCeti
