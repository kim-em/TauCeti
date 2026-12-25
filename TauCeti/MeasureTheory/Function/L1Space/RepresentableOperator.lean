/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Sigma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.ConvexDetection
import TauCeti.MeasureTheory.Integral.Bochner.RelativelyCompact
import scripts.DocRoles

set_option doc.verso true

/-!
# Operators on scalar $`L^1` represented by essentially bounded densities

An essentially bounded density $`g \in L^\infty(\mu; X)` defines the bounded operator
$`T_g : L^1(\mu) \to X`, $`T_g \varphi = \int \varphi \cdot g \, d\mu`, on scalar $`L^1`. This is
Mathlib's integral pairing {name}`ContinuousLinearMap.lpPairing` of the scalar multiplication
$`(c, x) \mapsto c \cdot x`, so the map $`g \mapsto T_g` is a contraction
$`L^\infty(\mu; X) \to \mathcal{L}(L^1(\mu), X)`. On an indicator, $`T_g 𝟙_A = \int_A g`.

The map is isometric whenever the measure is semifinite, and for an arbitrary measure on the
support-restricted space $`L^\infty_\sigma(\mu; X)` ({name}`TauCeti.linftySigma`). For the lower
bound, testing $`T_g` on indicators bounds every set average of $`g` over a set of finite positive
measure by $`\|T_g\|`, and set averages detect the closed ball of that radius
({name}`TauCeti.ae_mem_of_set_averages_of_zero_mem`). Hence the density representing an operator is
unique as a class. Without semifiniteness the map need not be injective: on a single point of
infinite measure, scalar $`L^1` is zero while $`L^\infty` is not.

If the density $`g` is moreover integrable, for instance on a finite measure space, the images
$`T_g 𝟙_A = \int_A g` of the indicators of measurable sets of finite measure form a relatively
compact set, because the set integrals of an integrable function do
({name}`MeasureTheory.Integrable.isCompact_closure_range_setIntegral`). Without integrability this
fails: for counting measure on $`\mathbb{N}` and a constant density $`x \ne 0`,
$`T_g 𝟙_A = |A| \cdot x` is unbounded over finite sets $`A`.

## Main declarations

* {forward}`TauCeti.representableOperatorMap`: the contraction $`g \mapsto T_g`.
* {forward}`TauCeti.representableOperatorMap_apply`: $`T_g \varphi = \int \varphi \cdot g \, d\mu`.
* {forward}`TauCeti.representableOperatorMap_indicatorConstLp`: $`T_g (c 𝟙_A) = c \cdot \int_A g`.
* {forward}`TauCeti.norm_setIntegral_le_norm_representableOperatorMap_mul`:
  $`\|\int_A g\| \le \|T_g\| \mu(A)`.
* {forward}`TauCeti.isCompact_closure_representableOperatorMap_indicatorConstLp`: for an integrable
  density, the images of indicators of measurable sets of finite measure form a relatively compact
  set.
* {forward}`ContinuousLinearMap.representableOperatorMap_compLp`: a bounded operator $`L` on the
  target satisfies $`T_{L \circ g} = L \circ T_g`.
* {forward}`TauCeti.norm_representableOperatorMap`: $`\|T_g\| = \|g\|_{\infty}` for a semifinite
  measure, and {forward}`TauCeti.representableOperatorMap_injective`.
* {forward}`TauCeti.representableOperatorEquivOfSurjective`: for a semifinite measure, a surjective
  map $`g \mapsto T_g` is a linear isometric equivalence
  $`L^\infty(\mu; X) \simeq_{\ell i} \mathcal{L}(L^1(\mu), X)`, whose inverse sends an operator to
  its representing density.
* {forward}`TauCeti.norm_representableOperatorMap_of_mem_linftySigma`: $`\|T_g\| = \|g\|_{\infty}`
  for $`g \in L^\infty_\sigma` and an arbitrary measure, and
  {forward}`TauCeti.representableOperatorMap_injOn_linftySigma`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Definition 1.3.15 and Theorem 1.3.16.
* J. Diestel and J. J. Uhl, Jr., _Vector Measures_, Chapter III, §1.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {S 𝕜 X Y : Type*} [MeasurableSpace S] {μ : Measure S} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [SMulCommClass ℝ 𝕜 X]
  [CompleteSpace X]

namespace TauCeti

variable (𝕜) in
/-- The operator on scalar $`L^1(\mu)` represented by an essentially bounded density
$`g \in L^\infty(\mu; X)` sends $`\varphi` to $`\int \varphi \cdot g \, d\mu`. As a map of $`g` it
is the integral pairing {name}`ContinuousLinearMap.lpPairing` of the scalar multiplication
$`(c, x) \mapsto c \cdot x`. -/
noncomputable def representableOperatorMap : Lp X ∞ μ →L[𝕜] Lp 𝕜 1 μ →L[𝕜] X :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip.lpPairing μ ∞ 1

/-- The operator represented by {lean}`g` sends {lean}`φ` to $`\int \varphi \cdot g \, d\mu`. -/
theorem representableOperatorMap_apply (g : Lp X ∞ μ) (φ : Lp 𝕜 1 μ) :
    representableOperatorMap 𝕜 g φ = ∫ s, φ s • g s ∂μ := by
  simp [representableOperatorMap, ContinuousLinearMap.lpPairing_eq_integral]

/-- The operator represented by {lean}`g` sends the indicator $`c 𝟙_A` to $`c \cdot \int_A g`. -/
@[simp]
theorem representableOperatorMap_indicatorConstLp (g : Lp X ∞ μ) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) (c : 𝕜) :
    representableOperatorMap 𝕜 g (indicatorConstLp 1 hA hμA c) = c • ∫ s in A, g s ∂μ := by
  rw [representableOperatorMap_apply, ← integral_smul, ← integral_indicator hA]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hμA) (c := c)] with s hs
  by_cases hsA : s ∈ A <;> simp [hs, hsA]

/-- The operator represented by {lean}`g` has norm at most $`\|g\|_{\infty}`. -/
theorem norm_representableOperatorMap_le (g : Lp X ∞ μ) :
    ‖representableOperatorMap 𝕜 g‖ ≤ ‖g‖ := by
  have hB : ‖(ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hT : ‖(representableOperatorMap 𝕜 : Lp X ∞ μ →L[𝕜] Lp 𝕜 1 μ →L[𝕜] X)‖ ≤ 1 := by
    rw [representableOperatorMap]
    exact (ContinuousLinearMap.norm_lpPairing_le _).trans hB
  simpa using ContinuousLinearMap.le_of_opNorm_le _ hT g

/-- Testing the operator represented by {lean}`g` on the indicator of a set {lean}`A` of finite
measure bounds the set integral: $`\|\int_A g\| \le \|T_g\| \mu(A)`. -/
theorem norm_setIntegral_le_norm_representableOperatorMap_mul (g : Lp X ∞ μ) {A : Set S}
    (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    ‖∫ s in A, g s ∂μ‖ ≤ ‖representableOperatorMap 𝕜 g‖ * μ.real A := by
  simpa [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top] using
    (representableOperatorMap 𝕜 g).le_opNorm (indicatorConstLp 1 hA hμA (1 : 𝕜))

variable (𝕜) in
/-- *Relative compactness of the indicator images of a representable operator.* If the density
{lean}`g` is integrable, for instance on a finite measure space, the images $`T_g 𝟙_A = \int_A g` of
the indicators of measurable sets $`A` of finite measure form a relatively compact set. -/
theorem isCompact_closure_representableOperatorMap_indicatorConstLp (g : Lp X ∞ μ)
    (hg : Integrable g μ) :
    IsCompact (closure {x | ∃ (A : Set S) (hA : MeasurableSet A) (hμA : μ A ≠ ∞),
      representableOperatorMap 𝕜 g (indicatorConstLp 1 hA hμA (1 : 𝕜)) = x}) := by
  refine hg.isCompact_closure_range_setIntegral.of_isClosed_subset isClosed_closure
    (closure_mono ?_)
  rintro - ⟨A, hA, hμA, rfl⟩
  exact ⟨A, by simp⟩

/-- The operator represented by {lean}`g` has norm $`\|T_g\| = \|g\|_{\infty}` if {lean}`g` vanishes
almost everywhere off a measurable set {lean}`t` on which {lean}`μ` is semifinite: every measurable
subset of {lean}`t` of positive measure contains a measurable subset of finite positive measure. -/
theorem norm_representableOperatorMap_of_ae_notMem_eq_zero (g : Lp X ∞ μ) {t : Set S}
    (ht : MeasurableSet t) (hgt : ∀ᵐ s ∂μ, s ∉ t → g s = 0)
    (hμ : ∀ u ⊆ t, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞) :
    ‖representableOperatorMap 𝕜 g‖ = ‖g‖ := by
  set T := representableOperatorMap 𝕜 g
  refine le_antisymm (norm_representableOperatorMap_le g) ?_
  have hg' := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hgg' := (Lp.aestronglyMeasurable g).ae_eq_mk
  set g' := (Lp.aestronglyMeasurable g).mk g
  set B := t ∩ {s | ‖T‖ < ‖g' s‖}
  have hB : MeasurableSet B := ht.inter (measurableSet_lt measurable_const hg'.norm.measurable)
  -- It suffices that the set where `‖g'‖` exceeds `‖T‖` is null.
  suffices hB0 : μ B = 0 by
    refine Lp.norm_le_of_ae_bound_top (norm_nonneg _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB0, hgt, hgg'] with s hsB hst hs
    by_cases hs_t : s ∈ t
    · rw [hs]
      exact not_lt.1 fun h ↦ hsB ⟨hs_t, h⟩
    · rw [hst hs_t, norm_zero]
      exact norm_nonneg _
  by_contra hB0
  obtain ⟨v, hvB, hv, hv0, hvt⟩ := hμ B inter_subset_left hB hB0
  -- On `v`, the set averages of `g` lie in the closed ball of radius `‖T‖`, hence so does `g`.
  have : IsFiniteMeasure (μ.restrict v) := isFiniteMeasure_restrict.2 hvt.ne
  have hgv : ∀ᵐ s ∂μ.restrict v, g s ∈ Metric.closedBall 0 ‖T‖ := by
    refine ae_mem_of_set_averages_of_zero_mem (((Lp.memLp g).restrict v).integrable le_top)
      (convex_closedBall 0 _) Metric.isClosed_closedBall
      (Metric.mem_closedBall_self (norm_nonneg _)) fun A hA hA0 _ ↦ ?_
    rw [Measure.restrict_apply hA] at hA0
    have hfin : μ (A ∩ v) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt hvt).ne
    have hpos : 0 < μ.real (A ∩ v) := ENNReal.toReal_pos hA0 hfin
    rw [mem_closedBall_zero_iff, setAverage_eq]
    simp only [measureReal_restrict_apply hA, Measure.restrict_restrict hA, norm_smul,
      norm_inv, Real.norm_of_nonneg hpos.le]
    rw [inv_mul_le_iff₀ hpos, mul_comm]
    exact norm_setIntegral_le_norm_representableOperatorMap_mul g (hA.inter hv) hfin
  have hfalse : ∀ᵐ _ ∂μ.restrict v, False := by
    filter_upwards [hgv, ae_restrict_of_ae hgg', ae_restrict_mem hv] with s hs hgs hsv
    rw [mem_closedBall_zero_iff, hgs] at hs
    exact (hvB hsv).2.not_ge hs
  exact hv0 (by simpa using hfalse)

/-- *Representing densities are isometric for a semifinite measure*: $`\|T_g\| = \|g\|_{\infty}`
when every measurable set of positive measure contains a measurable subset of finite positive
measure. -/
theorem norm_representableOperatorMap
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (g : Lp X ∞ μ) : ‖representableOperatorMap 𝕜 g‖ = ‖g‖ :=
  norm_representableOperatorMap_of_ae_notMem_eq_zero g MeasurableSet.univ
    (Filter.Eventually.of_forall fun _ hs ↦ (hs (mem_univ _)).elim) fun u _ hu ↦ hμ u hu

/-- For a semifinite measure, the density representing an operator on $`L^1` is unique. -/
theorem representableOperatorMap_injective
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞) :
    Function.Injective (representableOperatorMap 𝕜 (X := X) (μ := μ)) := by
  refine (injective_iff_map_eq_zero _).2 fun g hg ↦ norm_eq_zero.1 ?_
  rw [← norm_representableOperatorMap (𝕜 := 𝕜) hμ g, hg, norm_zero]

variable (𝕜) in
/-- *Operators on $`L^1` represented by essentially bounded densities.* For a semifinite measure
{lean}`μ`, if every bounded operator on scalar $`L^1(\mu)` is represented by a density in
$`L^\infty(\mu; X)`, then $`g \mapsto T_g`, $`T_g \varphi = \int \varphi \cdot g \, d\mu`, is a
linear isometric equivalence between $`L^\infty(\mu; X)` and the bounded operators on scalar
$`L^1(\mu)`. Its inverse sends an operator to its unique representing density
({forward}`TauCeti.apply_eq_integral_smul_representableOperatorEquivOfSurjective_symm`). For a
σ-finite measure, surjectivity holds exactly under the Radon–Nikodým property
({name (scope := "TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.L1Operator")}`TauCeti.representableOperatorMap_surjective_iff`).
The construction follows
{name (scope := "TauCeti.MeasureTheory.Function.Lp.Atom")}`TauCeti.bochnerDualEquivOfAtoms`, which
bundles the integral pairing in the same way. -/
noncomputable def representableOperatorEquivOfSurjective
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (h : Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ))) :
    Lp X ∞ μ ≃ₗᵢ[𝕜] (Lp 𝕜 1 μ →L[𝕜] X) :=
  LinearIsometryEquiv.ofSurjective
    ⟨(representableOperatorMap 𝕜).toLinearMap, fun g ↦ by
      rw [ContinuousLinearMap.coe_coe]
      exact norm_representableOperatorMap hμ g⟩
    (by rwa [LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe])

@[simp]
theorem representableOperatorEquivOfSurjective_apply
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (h : Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ))) (g : Lp X ∞ μ) :
    representableOperatorEquivOfSurjective 𝕜 hμ h g = representableOperatorMap 𝕜 g := by
  rw [representableOperatorEquivOfSurjective, LinearIsometryEquiv.coe_ofSurjective,
    LinearIsometry.coe_mk, ContinuousLinearMap.coe_coe]

/-- The density {lean}`(representableOperatorEquivOfSurjective 𝕜 hμ h).symm T` represents {lean}`T`.
-/
@[simp]
theorem representableOperatorMap_representableOperatorEquivOfSurjective_symm
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (h : Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ)))
    (T : Lp 𝕜 1 μ →L[𝕜] X) :
    representableOperatorMap 𝕜 ((representableOperatorEquivOfSurjective 𝕜 hμ h).symm T) = T := by
  rw [← representableOperatorEquivOfSurjective_apply hμ h, LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of {name}`TauCeti.representableOperatorEquivOfSurjective` recovers the density
representing $`T_g`. -/
@[simp]
theorem representableOperatorEquivOfSurjective_symm_representableOperatorMap
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (h : Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ))) (g : Lp X ∞ μ) :
    (representableOperatorEquivOfSurjective 𝕜 hμ h).symm (representableOperatorMap 𝕜 g) = g := by
  rw [← representableOperatorEquivOfSurjective_apply hμ h, LinearIsometryEquiv.symm_apply_apply]

/-- The inverse of {name}`TauCeti.representableOperatorEquivOfSurjective` sends an operator
{lean}`T` on scalar $`L^1(\mu)` to a density representing it:
$`T \varphi = \int \varphi \cdot g \, d\mu` with $`g` given by
{lean}`(representableOperatorEquivOfSurjective 𝕜 hμ h).symm T`. -/
theorem apply_eq_integral_smul_representableOperatorEquivOfSurjective_symm
    (hμ : ∀ u, MeasurableSet u → μ u ≠ 0 → ∃ v ⊆ u, MeasurableSet v ∧ μ v ≠ 0 ∧ μ v < ∞)
    (h : Function.Surjective (representableOperatorMap 𝕜 (X := X) (μ := μ)))
    (T : Lp 𝕜 1 μ →L[𝕜] X) (φ : Lp 𝕜 1 μ) :
    T φ = ∫ s, φ s • (representableOperatorEquivOfSurjective 𝕜 hμ h).symm T s ∂μ := by
  rw [← representableOperatorMap_apply,
    representableOperatorMap_representableOperatorEquivOfSurjective_symm]

/-- *Representing densities in $`L^\infty_\sigma` are isometric* for an arbitrary measure:
$`\|T_g\| = \|g\|_{\infty}` for every {lean}`g` in the support-restricted space
$`L^\infty_\sigma(\mu; X)`. -/
theorem norm_representableOperatorMap_of_mem_linftySigma {g : Lp X ∞ μ}
    (hg : g ∈ linftySigma 𝕜 X μ) : ‖representableOperatorMap 𝕜 g‖ = ‖g‖ := by
  obtain ⟨t, ht, hgt, hσ⟩ := (mem_linftySigma_iff.1 hg).exists_set_sigmaFinite
  refine norm_representableOperatorMap_of_ae_notMem_eq_zero g ht
    ((ae_restrict_iff' ht.compl).1 hgt) fun u hut hu hu0 ↦ ?_
  obtain ⟨v, hv, hvu, hv0, hvt⟩ := Measure.exists_subset_measure_lt_top (μ := μ.restrict t) hu
    (pos_iff_ne_zero.2 (by rwa [Measure.restrict_eq_self μ hut]))
  rw [Measure.restrict_eq_self μ (hvu.trans hut)] at hv0 hvt
  exact ⟨v, hvu, hv, hv0.ne', hvt⟩

/-- For an arbitrary measure, the density in $`L^\infty_\sigma(\mu; X)` representing an operator on
$`L^1` is unique. -/
theorem representableOperatorMap_injOn_linftySigma :
    InjOn (representableOperatorMap 𝕜 (X := X) (μ := μ)) (linftySigma 𝕜 X μ) := by
  intro g hg h hh hgh
  rw [← sub_eq_zero, ← norm_eq_zero,
    ← norm_representableOperatorMap_of_mem_linftySigma (sub_mem hg hh), map_sub, hgh, sub_self,
    norm_zero]

end TauCeti

/-- A bounded operator {lean}`L` on the target acts on representing densities as it acts on the
represented operators: $`T_{L \circ g} = L \circ T_g`. -/
theorem ContinuousLinearMap.representableOperatorMap_compLp [NormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] [NormedSpace ℝ Y] [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y]
    (L : X →L[𝕜] Y) (g : Lp X ∞ μ) :
    TauCeti.representableOperatorMap 𝕜 (L.compLp g) =
      L ∘L TauCeti.representableOperatorMap 𝕜 g := by
  ext φ
  have hint : Integrable (fun s ↦ φ s • g s) μ := memLp_one_iff_integrable.1 <|
    (ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] X →L[𝕜] X).memLp_of_bilin 1 (Lp.memLp φ)
      (Lp.memLp g)
  have hL := integral_comp_comm_of_addMonoidHomClass L hint
  rw [ContinuousLinearMap.comp_apply, TauCeti.representableOperatorMap_apply,
    TauCeti.representableOperatorMap_apply, ← hL]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_compLp g] with s hs
  simp [hs]
