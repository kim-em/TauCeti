/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Measure
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.Decomposition.RNDeriv
import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import TauCeti.MeasureTheory.Measure.WithDensity
import scripts.DocRoles

set_option doc.verso true

/-!
# The generalized mean curvature and boundary measure of a varifold

Let $`E` be a finite-dimensional real inner product space, $`W \subseteq E` open and $`V` a
$`k`-varifold on $`W` with locally bounded first variation. Write $`\|V\|` for its weight read on
$`W`, the measure {name}`Euclidean.weight` of $`V` pulled back to $`W` along the inclusion by
{name}`MeasureTheory.Measure.comap`, and $`\|\delta V\|`, $`\eta` for the total variation measure
and the polar vector field of the first variation ({name}`Euclidean.firstVariationMeasure`,
{name}`Euclidean.firstVariationVector`). The Lebesgue decomposition of $`\|\delta V\|` with respect
to $`\|V\|` splits it into an absolutely continuous part, with density $`D_{\|V\|}\|\delta V\|`, and
a singular part. This gives

* the *generalized boundary measure* $`\sigma_V` ({forward}`Euclidean.generalizedBoundaryMeasure`),
  the singular part of $`\|\delta V\|`: a Radon measure, singular to $`\|V\|`, on which
  $`|\eta| = 1` almost everywhere;
* the *generalized mean curvature* $`H_V = -(D_{\|V\|}\|\delta V\|)\, \eta`
  ({forward}`Euclidean.generalizedMeanCurvature`), a strongly measurable field, locally
  $`\|V\|`-integrable;

and the *Riesz decomposition of the first variation*

$`\delta V(X) = -\int \langle H_V, X \rangle \, d\|V\| + \int \langle \eta, X \rangle \, d\sigma_V`,

for compactly supported continuous $`X` through the extension {name}`Euclidean.firstVariationExt`,
and for $`C^1` fields $`X` directly
({forward}`Euclidean.firstVariation_eq_neg_integral_add_integral`), together with
$`\|\delta V\| = |H_V| \, \|V\| + \sigma_V`
({forward}`Euclidean.firstVariationMeasure_eq_withDensity_add`). On a $`\|V\|`-null set carrying
$`\sigma_V`, the field $`\eta` is the generalized outward co-normal. The three objects are unique:
any $`H`, $`\sigma` and $`\eta'` with the same properties satisfy $`\sigma = \sigma_V`, $`H = H_V`
at $`\|V\|`-almost every point and $`\eta' = \eta` at $`\sigma`-almost every point. They generalize
the mean curvature vector (with the trace convention, $`k` times the averaged one), the boundary
area measure and the outward unit co-normal of a smooth submanifold with boundary.

## Main results

* {forward}`Euclidean.firstVariationExt_eq_neg_integral_add_integral`,
  {forward}`Euclidean.firstVariation_eq_neg_integral_add_integral`: the Riesz decomposition.
* {forward}`Euclidean.firstVariationMeasure_eq_withDensity_add`:
  $`\|\delta V\| = |H_V| \, \|V\| + \sigma_V`, and so
  $`\|\delta V\|(U) = \int_U |H_V| \, d\|V\| + \sigma_V(U)` on open sets
  ({forward}`Euclidean.firstVariationMass_eq_setLIntegral_add`).
* {forward}`Euclidean.eq_generalizedBoundaryMeasure`,
  {forward}`Euclidean.ae_eq_generalizedMeanCurvature`,
  {forward}`Euclidean.ae_eq_firstVariationVector_of_eq_neg_integral_add_integral`: uniqueness.
* {forward (full := Euclidean.isStationary_iff_generalizedMeanCurvature_ae_eq_zero_and_generalizedBoundaryMeasure_eq_zero)}`isStationary_iff_generalizedMeanCurvature_ae_eq_zero_and_generalizedBoundaryMeasure_eq_zero`
  (in the namespace Euclidean): $`V` is stationary if and only if $`H_V = 0` almost everywhere and
  $`\sigma_V = 0`.
* {forward}`Euclidean.forall_enorm_firstVariation_le_iff`: $`|H_V| \le \Lambda` almost everywhere
  and $`\sigma_V = 0` if and only if $`|\delta V(X)| \le \Lambda \int |X| \, d\|V\|` for every $`X`.

## References

* W. K. Allard, _On the first variation of a varifold_, Ann. of Math. 95 (1972), Section 4.
* L. Simon, _Lectures on Geometric Measure Theory_, §39.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter Distribution TestFunction
open scoped Distributions Topology NNReal ENNReal RealInnerProductSpace

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E}
  {V : Measure (W × grassmannian ℝ E k)} {U : Set E}

/-! ### The generalized boundary measure and mean curvature -/

/-- The total variation measure of the first variation has a Lebesgue decomposition with respect
to the weight read on {lean}`W`. -/
instance haveLebesgueDecomposition_firstVariationMeasure_comap_weight :
    (firstVariationMeasure V).HaveLebesgueDecomposition ((weight V).comap ((↑) : W → E)) := by
  by_cases hV : IsFiniteMeasureOnCompacts V
  · infer_instance
  · rw [(isStationary_of_not_isFiniteMeasureOnCompacts hV).firstVariationMeasure_eq_zero]
    infer_instance

/-- The *generalized boundary measure* $`\sigma_V` of a varifold {lean}`V` on an open set {lean}`W`
of a Euclidean space: the singular part of the total variation measure $`\|\delta V\|` with respect
to the weight $`\|V\|`, read on {lean}`W`. It is singular to $`\|V\|`
({forward}`Euclidean.mutuallySingular_generalizedBoundaryMeasure`), and the polar vector field of
$`\delta V` has norm one at $`\sigma_V`-almost every point, where it is the generalized outward
co-normal (Simon, _Lectures on Geometric Measure Theory_, 39.4). -/
def generalizedBoundaryMeasure (V : Measure (W × grassmannian ℝ E k)) : Measure W :=
  (firstVariationMeasure V).singularPart ((weight V).comap (↑))

/-- Unfolding lemma for {name}`Euclidean.generalizedBoundaryMeasure`. -/
theorem generalizedBoundaryMeasure_def (V : Measure (W × grassmannian ℝ E k)) :
    generalizedBoundaryMeasure V = (firstVariationMeasure V).singularPart ((weight V).comap (↑)) :=
  (rfl)

/-- The *generalized mean curvature* $`H_V` of a varifold {lean}`V` on an open set {lean}`W` of a
Euclidean space: the vector field $`-(D_{\|V\|}\|\delta V\|)\, \eta`, where $`D_{\|V\|}\|\delta V\|`
is the Radon–Nikodym derivative of the total variation measure $`\|\delta V\|` with respect to the
weight $`\|V\|`, read on {lean}`W`, and $`\eta` is the polar vector field of $`\delta V`. If
{lean}`V` has locally bounded first variation, then
$`\delta V(X) = -\int \langle H_V, X \rangle \, d\|V\| + \int \langle \eta, X \rangle \, d\sigma_V`
({forward}`Euclidean.firstVariation_eq_neg_integral_add_integral`; Simon, _Lectures on Geometric
Measure Theory_, 39.4). -/
def generalizedMeanCurvature (V : Measure (W × grassmannian ℝ E k)) : W → E :=
  fun x ↦ -((firstVariationMeasure V).rnDeriv ((weight V).comap (↑)) x).toReal •
    firstVariationVector V x

/-- Unfolding lemma for {name}`Euclidean.generalizedMeanCurvature`. -/
theorem generalizedMeanCurvature_apply (V : Measure (W × grassmannian ℝ E k)) (x : W) :
    generalizedMeanCurvature V x =
      -((firstVariationMeasure V).rnDeriv ((weight V).comap (↑)) x).toReal •
        firstVariationVector V x :=
  (rfl)

/-- The generalized boundary measure is singular to the weight. -/
theorem mutuallySingular_generalizedBoundaryMeasure :
    generalizedBoundaryMeasure V ⟂ₘ (weight V).comap (↑) :=
  Measure.mutuallySingular_singularPart _ _

/-- The generalized boundary measure is at most the total variation measure:
$`\sigma_V \le \|\delta V\|`. -/
theorem generalizedBoundaryMeasure_le : generalizedBoundaryMeasure V ≤ firstVariationMeasure V :=
  Measure.singularPart_le _ _

/-- The generalized boundary measure is a Radon measure. -/
instance : IsFiniteMeasureOnCompacts (generalizedBoundaryMeasure V) :=
  isFiniteMeasureOnCompacts_of_le _ generalizedBoundaryMeasure_le

/-- The polar vector field of $`\delta V` has norm one at $`\sigma_V`-almost every point. -/
theorem ae_norm_firstVariationVector_eq_one_generalizedBoundaryMeasure :
    ∀ᵐ x ∂generalizedBoundaryMeasure V, ‖firstVariationVector V x‖ = 1 :=
  Measure.absolutelyContinuous_of_le generalizedBoundaryMeasure_le
    ae_norm_firstVariationVector_eq_one

/-- The generalized mean curvature is strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_generalizedMeanCurvature :
    StronglyMeasurable (generalizedMeanCurvature V) :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal.neg.stronglyMeasurable).smul
    stronglyMeasurable_firstVariationVector

/-- *The norm of the generalized mean curvature is the density of $`\|\delta V\|`.* At
$`\|V\|`-almost every point, $`|H_V| = D_{\|V\|}\|\delta V\|`. -/
theorem ae_enorm_generalizedMeanCurvature_eq_rnDeriv :
    ∀ᵐ x ∂(weight V).comap (↑), ‖generalizedMeanCurvature V x‖ₑ =
      (firstVariationMeasure V).rnDeriv ((weight V).comap (↑)) x := by
  filter_upwards [Measure.ae_enorm_toReal_rnDeriv_smul_eq_rnDeriv
    ae_norm_firstVariationVector_eq_one] with x hx
  rwa [generalizedMeanCurvature_apply, neg_smul, eNorm_neg]

/-- *The total variation measure splits as $`\|\delta V\| = |H_V| \, \|V\| + \sigma_V`.* -/
theorem firstVariationMeasure_eq_withDensity_add :
    firstVariationMeasure V = ((weight V).comap (↑)).withDensity
      (fun x ↦ ‖generalizedMeanCurvature V x‖ₑ) + generalizedBoundaryMeasure V := by
  simpa only [generalizedMeanCurvature_apply, generalizedBoundaryMeasure_def, neg_smul,
    eNorm_neg] using (Measure.withDensity_enorm_toReal_rnDeriv_smul_add_singularPart
      ae_norm_firstVariationVector_eq_one).symm

/-- The absolutely continuous part $`|H_V| \|V\|` of $`\|\delta V\|` is at most $`\|\delta V\|`. -/
theorem withDensity_generalizedMeanCurvature_le :
    ((weight V).comap (↑)).withDensity (fun x ↦ ‖generalizedMeanCurvature V x‖ₑ) ≤
      firstVariationMeasure V := by
  conv_rhs => rw [firstVariationMeasure_eq_withDensity_add]
  exact Measure.le_add_right le_rfl

/-- The generalized mean curvature is locally integrable for the weight. -/
theorem locallyIntegrable_generalizedMeanCurvature :
    LocallyIntegrable (generalizedMeanCurvature V) ((weight V).comap (↑)) := by
  refine (locallyIntegrable_iff (μ := (weight V).comap ((↑) : W → E))).2 fun K hK ↦
    ⟨stronglyMeasurable_generalizedMeanCurvature.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← withDensity_apply _ hK.measurableSet]
  exact (withDensity_generalizedMeanCurvature_le K).trans_lt hK.measure_lt_top

/-- *The total first variation on open sets.* If {lean}`V` has locally bounded first variation, then
$`\|\delta V\|(U) = \int_U |H_V| \, d\|V\| + \sigma_V(U)` for every open {lean}`U`. -/
theorem firstVariationMass_eq_setLIntegral_add (hV : HasLocallyBoundedFirstVariation V)
    (hU : IsOpen U) :
    firstVariationMass V U =
      ∫⁻ x in (↑) ⁻¹' U, ‖generalizedMeanCurvature V x‖ₑ ∂(weight V).comap (↑) +
        generalizedBoundaryMeasure V ((↑) ⁻¹' U) := by
  rw [← firstVariationMeasure_preimage_coe hV hU, firstVariationMeasure_eq_withDensity_add,
    add_apply, withDensity_apply _ (hU.preimage continuous_subtypeVal).measurableSet]

/-! ### The Riesz decomposition -/

/-- The integral of $`\langle \eta, f \rangle` against $`\|\delta V\|` splits along the Lebesgue
decomposition. -/
private theorem integral_inner_firstVariationVector_eq {f : W → E}
    (hf : Integrable (fun x ↦ ⟪firstVariationVector V x, f x⟫) (firstVariationMeasure V)) :
    ∫ x, ⟪firstVariationVector V x, f x⟫ ∂firstVariationMeasure V =
      -∫ x, ⟪generalizedMeanCurvature V x, f x⟫ ∂(weight V).comap (↑) +
        ∫ x, ⟪firstVariationVector V x, f x⟫ ∂generalizedBoundaryMeasure V := by
  set μ := (weight V).comap ((↑) : W → E)
  set ν := firstVariationMeasure V
  have hdec : ν = μ.withDensity (ν.rnDeriv μ) + generalizedBoundaryMeasure V :=
    (Measure.rnDeriv_add_singularPart _ _).symm
  rw [hdec] at hf
  rw [hdec, TauCeti.MeasureTheory.integral_withDensity_add
    (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top ν μ) hf, ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp [ν, μ, generalizedMeanCurvature_apply, inner_smul_left]

/-- *The Riesz decomposition of the extended first variation.* For every compactly supported
continuous vector field {lean}`X` on {lean}`W`,
$`\delta V(X) = -\int \langle H_V, X \rangle \, d\|V\| + \int \langle \eta, X \rangle \, d\sigma_V`.
-/
theorem firstVariationExt_eq_neg_integral_add_integral (X : 𝓓^{0}(W, E)) :
    firstVariationExt V X = -∫ x, ⟪generalizedMeanCurvature V x, X x⟫ ∂(weight V).comap (↑) +
      ∫ x, ⟪firstVariationVector V x, X x⟫ ∂generalizedBoundaryMeasure V := by
  rw [firstVariationExt_apply, integral_inner_firstVariationVector_eq]
  simpa only [real_inner_comm] using
    X.integrable_inner_subtype (𝕜 := ℝ) locallyIntegrable_firstVariationVector

/-- *The Riesz decomposition of the first variation.* If {lean}`V` has locally bounded first
variation, then for every $`C^1` vector field {lean}`X` with compact support in {lean}`W`,
$`\delta V(X) = -\int \langle H_V, X \rangle \, d\|V\| + \int \langle \eta, X \rangle \, d\sigma_V`
(Simon, _Lectures on Geometric Measure Theory_, 39.4). -/
theorem firstVariation_eq_neg_integral_add_integral (hV : HasLocallyBoundedFirstVariation V)
    (X : 𝓓^{1}(W, E)) :
    firstVariation V X = -∫ x, ⟪generalizedMeanCurvature V x, X x⟫ ∂(weight V).comap (↑) +
      ∫ x, ⟪firstVariationVector V x, X x⟫ ∂generalizedBoundaryMeasure V := by
  rw [firstVariation_eq_integral_inner hV, integral_inner_firstVariationVector_eq]
  simpa only [real_inner_comm] using
    X.integrable_inner_subtype (𝕜 := ℝ) locallyIntegrable_firstVariationVector

/-! ### Stationary varifolds -/

/-- A stationary varifold has generalized boundary measure $`0`. -/
theorem IsStationary.generalizedBoundaryMeasure_eq_zero (h : IsStationary V) :
    generalizedBoundaryMeasure V = 0 := by
  rw [generalizedBoundaryMeasure_def, h.firstVariationMeasure_eq_zero, Measure.singularPart_zero]

/-- A stationary varifold has generalized mean curvature $`0` at $`\|V\|`-almost every point. -/
theorem IsStationary.generalizedMeanCurvature_ae_eq_zero (h : IsStationary V) :
    generalizedMeanCurvature V =ᵐ[(weight V).comap (↑)] 0 := by
  filter_upwards [Measure.rnDeriv_zero ((weight V).comap ((↑) : W → E))] with x hx
  simp [generalizedMeanCurvature_apply, h.firstVariationMeasure_eq_zero, hx]

/-- Without locally bounded first variation, the generalized boundary measure is $`0` by
convention. -/
@[simp]
theorem generalizedBoundaryMeasure_of_not_hasLocallyBoundedFirstVariation
    (hV : ¬HasLocallyBoundedFirstVariation V) : generalizedBoundaryMeasure V = 0 := by
  rw [generalizedBoundaryMeasure_def,
    firstVariationMeasure_of_not_hasLocallyBoundedFirstVariation hV, Measure.singularPart_zero]

/-- Without locally bounded first variation, the generalized mean curvature is $`0` by
convention. -/
@[simp]
theorem generalizedMeanCurvature_of_not_hasLocallyBoundedFirstVariation
    (hV : ¬HasLocallyBoundedFirstVariation V) : generalizedMeanCurvature V = 0 := by
  ext x
  simp [generalizedMeanCurvature_apply, hV]

/-- *Stationarity through the Riesz decomposition.* A varifold with locally bounded first variation
is stationary if and only if $`H_V = 0` at $`\|V\|`-almost every point and $`\sigma_V = 0`. -/
theorem isStationary_iff_generalizedMeanCurvature_ae_eq_zero_and_generalizedBoundaryMeasure_eq_zero
    (hV : HasLocallyBoundedFirstVariation V) :
    IsStationary V ↔ generalizedMeanCurvature V =ᵐ[(weight V).comap (↑)] 0 ∧
      generalizedBoundaryMeasure V = 0 := by
  refine ⟨fun h ↦ ⟨h.generalizedMeanCurvature_ae_eq_zero, h.generalizedBoundaryMeasure_eq_zero⟩,
    fun ⟨hH, hσ⟩ ↦ ?_⟩
  rw [← firstVariationMeasure_eq_zero_iff hV, firstVariationMeasure_eq_withDensity_add, hσ,
    add_zero, withDensity_eq_zero_iff
      stronglyMeasurable_generalizedMeanCurvature.measurable.eNorm.aemeasurable]
  filter_upwards [hH] with x hx
  simp [hx]

/-! ### Bounded generalized mean curvature -/

/-- *Bounded generalized mean curvature.* Let {lean}`V` have locally bounded first variation and
$`\Lambda \ge 0`. Then $`|\delta V(X)| \le \Lambda \int |X| \, d\|V\|` for every $`C^1` vector field
$`X` with compact support in {lean}`W` if and only if $`|H_V| \le \Lambda` at $`\|V\|`-almost every
point and $`\sigma_V = 0`. -/
theorem forall_enorm_firstVariation_le_iff (hV : HasLocallyBoundedFirstVariation V) (Λ : ℝ≥0) :
    (∀ X : 𝓓^{1}(W, E), ‖firstVariation V X‖ₑ ≤ Λ * ∫⁻ x : W, ‖X x‖ₑ ∂(weight V).comap (↑)) ↔
      (∀ᵐ x ∂(weight V).comap (↑), ‖generalizedMeanCurvature V x‖ ≤ Λ) ∧
        generalizedBoundaryMeasure V = 0 := by
  by_cases hVc : IsFiniteMeasureOnCompacts V
  swap
  · have h := isStationary_of_not_isFiniteMeasureOnCompacts hVc
    simp only [firstVariation_of_not_isFiniteMeasureOnCompacts hVc,
      h.generalizedBoundaryMeasure_eq_zero, zero_apply, eNorm_zero, zero_le,
      implies_true, and_true, true_iff]
    filter_upwards [h.generalizedMeanCurvature_ae_eq_zero] with x hx
    simp [hx]
  refine ⟨fun h ↦ ?_, fun ⟨hH, hσ⟩ X ↦ ?_⟩
  · have hle := firstVariationMeasure_le_smul h
    refine ⟨?_, Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ?_
      mutuallySingular_generalizedBoundaryMeasure⟩
    · filter_upwards [Measure.rnDeriv_le_of_le_smul (μ := firstVariationMeasure V) (c := Λ)
        (by rwa [ENNReal.smul_def] at hle), ae_enorm_generalizedMeanCurvature_eq_rnDeriv]
        with x hx hH
      rwa [← hH, eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at hx
    · exact (Measure.absolutelyContinuous_of_le (generalizedBoundaryMeasure_le.trans hle)).trans
        (Measure.AbsolutelyContinuous.rfl.smul_left _)
  · rw [firstVariation_eq_neg_integral_add_integral hV, hσ, integral_zero_measure, add_zero,
      eNorm_neg, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hH] with x hx
    grw [eNorm_inner_le_eNorm, eNorm_le_coe.2 (by exact_mod_cast hx)]

/-! ### Uniqueness of the decomposition -/

section Uniqueness

variable {H : W → E} {σ : Measure W} {η' : W → E}

/-- A decomposition
$`\delta V(X) = -\int \langle H, X \rangle \, d\|V\| + \int \langle \eta', X \rangle \, d\sigma`
with {lean}`σ` concentrated on a $`\|V\|`-null set $`Z^c` represents $`\delta V` against
$`|H| \|V\| + \sigma` by the unit field that is $`-H/|H|` on {lean}`Z` and {lean}`η'` off {lean}`Z`.
Uniqueness of the Riesz representation identifies the measure with $`\|\delta V\|` and the field
with the polar vector field. -/
private theorem firstVariationMeasure_eq_and_ae_eq_of_eq [IsFiniteMeasureOnCompacts σ]
    {Z : Set W} [DecidablePred (· ∈ Z)] (hσZ : σ Z = 0) (hμZ : (weight V).comap (↑) Zᶜ = 0)
    (hH : LocallyIntegrable H ((weight V).comap (↑))) (hηm : AEStronglyMeasurable η' σ)
    (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1)
    (h : ∀ X : 𝓓^{1}(W, E), firstVariation V X =
      -∫ x, ⟪H x, X x⟫ ∂(weight V).comap (↑) + ∫ x, ⟪η' x, X x⟫ ∂σ) :
    firstVariationMeasure V = ((weight V).comap (↑)).withDensity (fun x ↦ ‖H x‖ₑ) + σ ∧
      ∀ᵐ x ∂firstVariationMeasure V,
        Z.piecewise (fun x ↦ -(‖H x‖⁻¹ • H x)) η' x = firstVariationVector V x := by
  set μ := (weight V).comap ((↑) : W → E)
  set ζ := Z.piecewise (fun x ↦ -(‖H x‖⁻¹ • H x)) η'
  set ρ := μ.withDensity (fun x ↦ ‖H x‖ₑ) + σ
  have hζσ : ζ =ᵐ[σ] η' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hσZ] with x hx
    exact piecewise_eq_of_notMem _ _ _ hx
  have hζμ : ∀ᵐ x ∂μ, ζ x = -(‖H x‖⁻¹ • H x) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμZ] with x hx
    exact piecewise_eq_of_mem _ _ _ (not_not.1 hx)
  have hf : AEMeasurable (fun x ↦ ‖H x‖ₑ) μ := hH.aestronglyMeasurable.eNorm
  have : IsFiniteMeasureOnCompacts (μ.withDensity fun x ↦ ‖H x‖ₑ) := ⟨fun K hK ↦ by
    rw [withDensity_apply _ hK.measurableSet]
    exact (hH.integrableOn_isCompact hK).2⟩
  have hζm : AEStronglyMeasurable ζ ρ :=
    (((hH.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul
      hH.aestronglyMeasurable).neg.congr
      (hζμ.mono fun x hx ↦ hx.symm)).mono_ac (withDensity_absolutelyContinuous _ _)).add_measure
      (hηm.congr hζσ.symm)
  have hζ1 : ∀ᵐ x ∂ρ, ‖ζ x‖ = 1 := by
    rw [ae_add_measure_iff]
    refine ⟨(ae_withDensity_iff' hf).2 ?_, ?_⟩
    · filter_upwards [hζμ] with x hx hx0
      rw [hx, norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa using hx0)]
    · filter_upwards [hζσ, hη1] with x hx hx1
      rw [hx, hx1]
  have hζi : LocallyIntegrable ζ ρ :=
    (memLp_top_of_bound hζm 1 (hζ1.mono fun x hx ↦ hx.le)).locallyIntegrable le_top
  have hrep (X : 𝓓^{1}(W, E)) : firstVariation V X = ∫ x, ⟪ζ x, X x⟫ ∂ρ := by
    have hi : Integrable (fun x ↦ ⟪ζ x, X x⟫) ρ := by
      simpa only [real_inner_comm] using X.integrable_inner_subtype hζi
    rw [h X, TauCeti.MeasureTheory.integral_withDensity_add hf
      (ae_of_all _ fun _ ↦ eNorm_lt_top) hi, ← integral_neg]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hζμ] with x hx
      rcases eq_or_ne (H x) 0 with h0 | h0
      · simp [hx, h0]
      · simp [hx, inner_smul_left, h0]
    · exact integral_congr_ae (hζσ.mono fun x hx ↦ by simp only [hx])
  have hνρ : firstVariationMeasure V = ρ :=
    (firstVariationMeasure_def V).trans (massMeasure_eq_of_apply_eq_integral_inner hζm hζ1 hrep)
  exact ⟨hνρ, ae_eq_firstVariationVector (hνρ ▸ hζi) fun X ↦ hνρ ▸ hrep X⟩

variable [IsFiniteMeasureOnCompacts σ] (hσ : σ ⟂ₘ (weight V).comap (↑))
  (hH : LocallyIntegrable H ((weight V).comap (↑))) (hηm : AEStronglyMeasurable η' σ)
  (hη1 : ∀ᵐ x ∂σ, ‖η' x‖ = 1)
  (h : ∀ X : 𝓓^{1}(W, E), firstVariation V X =
    -∫ x, ⟪H x, X x⟫ ∂(weight V).comap (↑) + ∫ x, ⟪η' x, X x⟫ ∂σ)
include hσ hH hηm hη1 h

/-- *Uniqueness of the generalized boundary measure.* If
$`\delta V(X) = -\int \langle H, X \rangle \, d\|V\| + \int \langle \eta', X \rangle \, d\sigma` for
every $`C^1` field $`X`, with {lean}`H` locally $`\|V\|`-integrable, {lean}`σ` a Radon measure
singular to $`\|V\|` and {lean}`η'` a {lean}`σ`-measurable field of norm one {lean}`σ`-almost
everywhere, then $`\sigma = \sigma_V`. -/
theorem eq_generalizedBoundaryMeasure : σ = generalizedBoundaryMeasure V := by
  classical
  have hf : AEMeasurable (fun x ↦ ‖H x‖ₑ) ((weight V).comap (↑)) :=
    hH.aestronglyMeasurable.eNorm
  refine Measure.eq_singularPart hf.measurable_mk hσ ?_
  rw [← withDensity_congr_ae hf.ae_eq_mk, add_comm]
  exact (firstVariationMeasure_eq_and_ae_eq_of_eq hσ.measure_nullSet hσ.measure_compl_nullSet hH
    hηm hη1 h).1

/-- *Uniqueness of the generalized mean curvature.* Under the hypotheses of
{name}`Euclidean.eq_generalizedBoundaryMeasure`, $`H = H_V` at $`\|V\|`-almost every point. -/
theorem ae_eq_generalizedMeanCurvature :
    H =ᵐ[(weight V).comap (↑)] generalizedMeanCurvature V := by
  classical
  obtain ⟨hν, hζ⟩ := firstVariationMeasure_eq_and_ae_eq_of_eq hσ.measure_nullSet
    hσ.measure_compl_nullSet hH hηm hη1 h
  have hf : AEMeasurable (fun x ↦ ‖H x‖ₑ) ((weight V).comap (↑)) :=
    hH.aestronglyMeasurable.eNorm
  -- `|H|` is the density of `‖δV‖`, and the unit field `-H/|H|` is `η` where `H ≠ 0`.
  have : SigmaFinite (((weight V).comap (↑)).withDensity fun x ↦ ‖H x‖ₑ) :=
    Measure.sigmaFinite_of_le _ ((Measure.le_add_right le_rfl).trans_eq hν.symm)
  have hr := (withDensity_eq_iff_of_sigmaFinite_withDensity hf
    (Measure.measurable_rnDeriv _ _).aemeasurable).1
      (Measure.eq_withDensity_rnDeriv₀ hf hσ (hν.trans (add_comm _ _)))
  have hζ' := (ae_withDensity_iff' hf).1
    (Measure.absolutelyContinuous_of_le (hν ▸ Measure.le_add_right le_rfl) hζ)
  filter_upwards [hr, hζ', measure_eq_zero_iff_ae_notMem.1 hσ.measure_compl_nullSet]
    with x hr hζ hZ
  rw [generalizedMeanCurvature_apply, ← hr, toReal_eNorm]
  rcases eq_or_ne (H x) 0 with h0 | h0
  · simp [h0]
  · rw [← hζ (by simpa using h0), piecewise_eq_of_mem _ _ _ (not_not.1 hZ)]
    simp [smul_smul, h0]

/-- *Uniqueness of the generalized co-normal.* Under the hypotheses of
{name}`Euclidean.eq_generalizedBoundaryMeasure`, {lean}`η'` is the polar vector field of $`\delta V`
at {lean}`σ`-almost every point. -/
theorem ae_eq_firstVariationVector_of_eq_neg_integral_add_integral :
    η' =ᵐ[σ] firstVariationVector V := by
  classical
  obtain ⟨hν, hζ⟩ := firstVariationMeasure_eq_and_ae_eq_of_eq hσ.measure_nullSet
    hσ.measure_compl_nullSet hH hηm hη1 h
  filter_upwards [Measure.absolutelyContinuous_of_le (hν ▸ Measure.le_add_left le_rfl) hζ,
    measure_eq_zero_iff_ae_notMem.1 hσ.measure_nullSet] with x hζ hZ
  rwa [piecewise_eq_of_notMem _ _ _ hZ] at hζ

end Uniqueness

end Euclidean
