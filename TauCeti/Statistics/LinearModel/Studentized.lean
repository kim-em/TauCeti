/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Projection
public import TauCeti.Probability.Distributions.NoncentralT.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The studentized functional of a Gaussian linear model and the $`t` law

Let $`Z` be a standard Gaussian vector in a finite-dimensional real inner product space $`F`, let
$`\sigma \ne 0`, and let $`Y = \mu + \sigma Z`. For a subspace $`M` of dimension $`\nu \ge 1`
orthogonal to the mean $`\mu`, a nonzero vector $`a` orthogonal to $`M` and a real $`t_0`, the
studentized functional
$`(\langle a, Y\rangle - t_0) / (\lVert a\rVert \sqrt{\lVert P_M Y\rVert^2 / \nu})` has the
noncentral $`t` law with $`\nu` degrees of freedom and noncentrality
$`(\langle a, \mu\rangle - t_0) / (|\sigma| \lVert a\rVert)`. For $`t_0 = \langle a, \mu\rangle` it
is Student's law. Only $`|\sigma|` enters the noncentrality, not the sign of $`\sigma`.

In a linear model the mean lies in a subspace $`L` of dimension $`p < n = \dim F`, and the
denominator comes from the residual space $`M = L^\perp` of dimension $`n - p`. With
$`\operatorname{RSS} = \lVert Y - P_L Y\rVert^2`, $`s = \sqrt{\operatorname{RSS} / (n - p)}` and a
vector $`a` with $`P_L a \ne 0`, the statistic
$`(\langle a, P_L Y\rangle - t_0) / (\lVert P_L a\rVert s)` studentizes the least-squares estimator
$`\langle a, P_L Y\rangle` of $`\langle a, \mu\rangle`; it has the noncentral $`t` law with $`n - p`
degrees of freedom and noncentrality
$`(\langle a, \mu\rangle - t_0) / (|\sigma| \lVert P_L a\rVert)`. Consequently, for every real $`q`,
the random interval with endpoints $`\langle a, P_L Y\rangle \pm q \lVert P_L a\rVert s` contains
$`\langle a, \mu\rangle` with probability exactly the mass that Student's law with $`n - p` degrees
of freedom gives to $`[-q, q]`: this is the exact $`t` confidence interval for a linear functional
of the mean.

## Main results

* {forward}`ProbabilityTheory.HasLaw.noncentralT_studentized`: the noncentral $`t` law of the
  studentized functional, and {forward}`ProbabilityTheory.HasLaw.studentT_studentized` its central
  case.
* {forward}`ProbabilityTheory.HasLaw.measureReal_inner_mem_Icc_studentized`: the coverage
  probability of the interval
  $`\langle a, Y\rangle \pm q \lVert a\rVert \sqrt{\lVert P_M Y\rVert^2 / \nu}` for
  $`\langle a, \mu\rangle`.
* {forward}`ProbabilityTheory.HasLaw.noncentralT_studentized_starProjection`,
  {forward}`ProbabilityTheory.HasLaw.measureReal_inner_mem_Icc_starProjection`: the same two
  statements for the least-squares estimator $`\langle a, P_L Y\rangle` in a linear model,
  studentized by the residual sum of squares.

## References

* D. Chua, _Part IB Statistics_, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  §§3.5–3.6.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

open TauCeti.Probability

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → F} {σ : ℝ}

/-! ### The studentized functional -/

section Studentized

variable {M : Submodule ℝ F} {μ a : F}

/-- *The studentized functional.* Let {lean}`Z` be standard Gaussian, $`\sigma \ne 0`, and let
{lean}`M` be a subspace of dimension $`\nu \ge 1`. For a mean {lean}`μ` and a nonzero vector
{lean}`a`, both orthogonal to {lean}`M`, and a real {lean}`t₀`, the statistic
$`(\langle a, \mu + \sigma Z\rangle - t_0) / (\lVert a\rVert \sqrt{\lVert P_M (\mu + \sigma Z)\rVert^2 / \nu})`
has the noncentral $`t` law with $`\nu` degrees of freedom and noncentrality
$`(\langle a, \mu\rangle - t_0) / (|\sigma| \lVert a\rVert)`. -/
theorem HasLaw.noncentralT_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0) (t₀ : ℝ) :
    HasLaw (fun ω ↦ (⟪a, μ + σ • Z ω⟫ - t₀) /
        (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))
      (noncentralTMeasure (finrank ℝ M) ((⟪a, μ⟫ - t₀) / (|σ| * ‖a‖))) P := by
  have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha₀
  have hσ' : |σ| ≠ 0 := abs_ne_zero.2 hσ
  -- The unit vector along `a`, turned by the sign of `σ`: `⟪Z, u⟫` is standard normal.
  set u : F := (σ / (|σ| * ‖a‖)) • a with hu
  have hu₁ : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_abs, abs_norm]
    field_simp
  have hW : HasLaw (fun ω ↦ ⟪Z ω, u⟫) (gaussianReal 0 1) P :=
    (HasLaw.mk (by fun_prop) (map_inner_stdGaussian_of_norm_eq_one hu₁)).fun_comp hZ
  have hV := hZ.norm_sq_orthogonalProjectionOnto_stdGaussian M
  -- `⟪Z, u⟫` only sees the projection of `Z` onto `Mᗮ`, which is independent of its projection
  -- onto `M`.
  have hind : IndepFun (fun ω ↦ ⟪Z ω, u⟫)
      (fun ω ↦ ‖M.orthogonalProjectionOnto (Z ω)‖ ^ 2) P := by
    have h := (hZ.indepFun_orthogonalProjectionOnto_stdGaussian M.isOrtho_orthogonal_left).comp
      (φ := fun y : Mᗮ ↦ ⟪(y : F), u⟫) (ψ := fun y : M ↦ ‖y‖ ^ 2) (by fun_prop) (by fun_prop)
    convert h using 2 with ω
    · rw [Function.comp_apply, ← Submodule.starProjection_apply,
        Submodule.inner_starProjection_left_eq_right,
        Mᗮ.starProjection_eq_self_iff.2 (Mᗮ.smul_mem _ ha)]
    · rfl
  refine (hasLaw_noncentralT_of_gaussian_chiSquared (by exact_mod_cast hM) hind hW hV).congr
    (.of_forall fun ω ↦ ?_)
  -- Since `μ ⊥ M`, the denominator is `|σ| ‖a‖ √(‖P_M Z‖² / ν)`.
  have hden : ‖M.starProjection (μ + σ • Z ω)‖ = |σ| * ‖M.orthogonalProjectionOnto (Z ω)‖ := by
    simp [M.starProjection_apply_eq_zero_iff.2 hμ, norm_smul]
  have hsqrt : √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M) =
      |σ| * √(‖M.orthogonalProjectionOnto (Z ω)‖ ^ 2 / finrank ℝ M) := by
    rw [hden, mul_pow, mul_div_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg σ)]
  simp only [hsqrt, hu, inner_add_right, inner_smul_right, real_inner_comm]
  field_simp
  ring

/-- *The studentized functional, central case.* Under the hypotheses of
{name}`ProbabilityTheory.HasLaw.noncentralT_studentized`, the statistic
$`(\langle a, \mu + \sigma Z\rangle - \langle a, \mu\rangle) / (\lVert a\rVert \sqrt{\lVert P_M (\mu + \sigma Z)\rVert^2 / \nu})`
has Student's law with $`\nu` degrees of freedom. -/
theorem HasLaw.studentT_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ (⟪a, μ + σ • Z ω⟫ - ⟪a, μ⟫) /
        (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))
      (studentTMeasure (finrank ℝ M)) P := by
  simpa [noncentralTMeasure_zero_noncentrality] using
    hZ.noncentralT_studentized hM hμ ha ha₀ hσ ⟪a, μ⟫

/-- *The $`t` confidence interval.* Under the hypotheses of
{name}`ProbabilityTheory.HasLaw.noncentralT_studentized`, for every real {lean}`q` the random
interval with endpoints
$`\langle a, \mu + \sigma Z\rangle \pm q \lVert a\rVert \sqrt{\lVert P_M (\mu + \sigma Z)\rVert^2 / \nu}`
contains {lean}`⟪a, μ⟫` with probability the mass that Student's law with $`\nu` degrees of freedom
gives to $`[-q, q]`. -/
theorem HasLaw.measureReal_inner_mem_Icc_studentized (hZ : HasLaw Z (stdGaussian F) P)
    (hM : 0 < finrank ℝ M) (hμ : μ ∈ Mᗮ) (ha : a ∈ Mᗮ) (ha₀ : a ≠ 0) (hσ : σ ≠ 0) (q : ℝ) :
    P.real {ω | ⟪a, μ⟫ ∈ Icc
        (⟪a, μ + σ • Z ω⟫ - q * (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))
        (⟪a, μ + σ • Z ω⟫ + q * (‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M)))} =
      (studentTMeasure (finrank ℝ M)).real (Icc (-q) q) := by
  have hT := hZ.studentT_studentized hM hμ ha ha₀ hσ
  -- Almost surely the denominator is positive, since `‖P_M Y‖² / σ²` has a chi-squared law
  -- with `ν ≥ 1` degrees of freedom, which has no atom at `0`.
  have hpos : ∀ᵐ ω ∂P,
      0 < ‖a‖ * √(‖M.starProjection (μ + σ • Z ω)‖ ^ 2 / finrank ℝ M) := by
    have hV := hZ.norm_sq_starProjection_add_smul_stdGaussian_div_sq M μ hσ
    rw [M.starProjection_apply_eq_zero_iff.2 hμ, nnNorm_zero, zero_div, zero_pow two_ne_zero,
      noncentralChiSquaredMeasure_zero_noncentrality] at hV
    filter_upwards [hV.ae_pos_chiSquaredMeasure (by exact_mod_cast hM)] with ω hω
    have hω' : 0 < ‖M.starProjection (μ + σ • Z ω)‖ ^ 2 :=
      (div_pos_iff_of_pos_right (by positivity)).1 hω
    exact mul_pos (norm_pos_iff.2 ha₀) (Real.sqrt_pos.2 (div_pos hω' (by exact_mod_cast hM)))
  have h := hT.measureReal_eq (p := (· ∈ Icc (-q) q)) measurableSet_Icc
  rw [ofPred_mem_eq] at h
  rw [← h]
  refine measureReal_congr (hpos.mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, mem_Icc, le_div_iff₀ hω, div_le_iff₀ hω]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

end Studentized

/-! ### The least-squares estimator of a functional of the mean -/

section LinearModel

variable {L : Submodule ℝ F} {μ a : F}

/-- *The studentized least-squares estimator.* Let {lean}`Z` be standard Gaussian and
$`\sigma \ne 0`, let the mean {lean}`μ` lie in a subspace {lean}`L` of dimension $`p < n = \dim F`,
and put $`Y = \mu + \sigma Z` and $`\operatorname{RSS} = \lVert Y - P_L Y\rVert^2`. For a vector
{lean}`a` with $`P_L a \ne 0` and a real {lean}`t₀`, the statistic
$`(\langle a, P_L Y\rangle - t_0) / (\lVert P_L a\rVert \sqrt{\operatorname{RSS} / (n - p)})` has
the noncentral $`t` law with $`n - p` degrees of freedom and noncentrality
$`(\langle a, \mu\rangle - t_0) / (|\sigma| \lVert P_L a\rVert)`. -/
theorem HasLaw.noncentralT_studentized_starProjection (hZ : HasLaw Z (stdGaussian F) P)
    (hp : finrank ℝ L < finrank ℝ F) (hμ : μ ∈ L) (ha : L.starProjection a ≠ 0) (hσ : σ ≠ 0)
    (t₀ : ℝ) :
    HasLaw (fun ω ↦ (⟪a, L.starProjection (μ + σ • Z ω)⟫ - t₀) /
        (‖L.starProjection a‖ *
          √(‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L))))
      (noncentralTMeasure (finrank ℝ F - finrank ℝ L)
        ((⟪a, μ⟫ - t₀) / (|σ| * ‖L.starProjection a‖))) P := by
  have hdim : finrank ℝ Lᗮ = finrank ℝ F - finrank ℝ L :=
    Submodule.finrank_add_finrank_orthogonal' (Nat.add_sub_of_le hp.le)
  have h := hZ.noncentralT_studentized (M := Lᗮ) (hdim ▸ Nat.sub_pos_of_lt hp)
    (L.le_orthogonal_orthogonal hμ) (L.le_orthogonal_orthogonal (L.starProjection_apply_mem a))
    ha hσ t₀
  rw [hdim, Nat.cast_sub hp.le] at h
  simp_rw [Submodule.inner_starProjection_left_eq_right, L.starProjection_eq_self_iff.2 hμ,
    Submodule.starProjection_orthogonal_val] at h
  exact h

/-- *The $`t` confidence interval for a functional of the mean.* Under the hypotheses of
{name}`ProbabilityTheory.HasLaw.noncentralT_studentized_starProjection`, for every real {lean}`q`
the random interval with endpoints
$`\langle a, P_L Y\rangle \pm q \lVert P_L a\rVert \sqrt{\operatorname{RSS} / (n - p)}` contains
{lean}`⟪a, μ⟫` with probability the mass that Student's law with $`n - p` degrees of freedom gives
to $`[-q, q]`.
-/
theorem HasLaw.measureReal_inner_mem_Icc_starProjection (hZ : HasLaw Z (stdGaussian F) P)
    (hp : finrank ℝ L < finrank ℝ F) (hμ : μ ∈ L) (ha : L.starProjection a ≠ 0) (hσ : σ ≠ 0)
    (q : ℝ) :
    P.real {ω | ⟪a, μ⟫ ∈ Icc
        (⟪a, L.starProjection (μ + σ • Z ω)⟫ - q * (‖L.starProjection a‖ *
          √(‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 / (finrank ℝ F - finrank ℝ L))))
        (⟪a, L.starProjection (μ + σ • Z ω)⟫ + q * (‖L.starProjection a‖ *
          √(‖μ + σ • Z ω - L.starProjection (μ + σ • Z ω)‖ ^ 2 /
            (finrank ℝ F - finrank ℝ L))))} =
      (studentTMeasure (finrank ℝ F - finrank ℝ L)).real (Icc (-q) q) := by
  have hdim : finrank ℝ Lᗮ = finrank ℝ F - finrank ℝ L :=
    Submodule.finrank_add_finrank_orthogonal' (Nat.add_sub_of_le hp.le)
  have h := hZ.measureReal_inner_mem_Icc_studentized (M := Lᗮ) (hdim ▸ Nat.sub_pos_of_lt hp)
    (L.le_orthogonal_orthogonal hμ) (L.le_orthogonal_orthogonal (L.starProjection_apply_mem a))
    ha hσ q
  rw [hdim, Nat.cast_sub hp.le] at h
  simp_rw [Submodule.inner_starProjection_left_eq_right, L.starProjection_eq_self_iff.2 hμ,
    Submodule.starProjection_orthogonal_val] at h
  exact h

end LinearModel

end ProbabilityTheory
