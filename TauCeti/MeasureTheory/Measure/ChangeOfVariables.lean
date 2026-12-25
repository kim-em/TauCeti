/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Subtype
import scripts.DocRoles

set_option doc.verso true

/-!
# Densities of pushforwards under an injective change of variables

Let $`\rho` and $`\sigma` be measures on $`X` and $`Y`, $`S` a measurable set in $`X`,
$`T : X \to Y` a map and $`J : X \to \mathbb{R}\ge0\infty` a _Jacobian_ for $`T` on $`S`, in the
sense of the change of variables identity

  $`\operatorname{withDensity}(\sigma, g)(T(s)) = \int^{-}_{x \in s} J(x) \cdot g(T(x)) \, d\rho`

for every measurable $`s \subseteq S` and every $`g`. Beyond measurability of $`T` (only almost
everywhere with respect to $`\mu` restricted to $`S`, except for the integral formula), nothing else
about $`T` is assumed: the identity is the abstract output of a change of variables formula such as
Mathlib's
{name (scope := "Mathlib.MeasureTheory.Function.Jacobian")}`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`
(where $`X = Y` and $`\rho = \sigma`), and this file derives the consequences for pushforwards of
measures $`\mu` restricted to $`S`.

* If $`J` is almost everywhere measurable and almost nowhere zero on $`S`, then $`T` pushes
  $`\mu \ll \rho` restricted to $`S` to a measure absolutely continuous with respect to $`\sigma`.
* If $`T` is injective on $`S`, maps measurable subsets of $`S` to measurable sets, and pushes
  $`\mu` restricted to $`S` to a measure $`T_+ (\mu|S) \ll \sigma` with a Lebesgue decomposition
  with respect to $`\sigma` (as when $`\mu` is s-finite and $`\sigma` σ-finite), then the Jacobian
  equation holds as an identity of measures:
  $`\mu|S = \operatorname{withDensity}\left(\rho, \operatorname{indicator}\left(S, x \mapsto J(x) \cdot \frac{d(T_+ (\mu|S))}{d\sigma}(T(x))\right)\right)`.
  When $`\rho` is σ-finite, $`\mu` has a Lebesgue decomposition with respect to $`\rho` and this
  density is almost everywhere measurable, it follows that
  $`\frac{d\mu}{d\rho}(x) = J(x) \cdot \frac{d(T_+ (\mu|S))}{d\sigma}(T(x))` for $`\rho`-almost
  every $`x \in S`; the identity says nothing about $`J` on $`\rho`-null sets.
* If moreover $`T` is measurable, $`\rho` and $`\sigma` are σ-finite, $`\mu` has a Lebesgue
  decomposition with respect to $`\rho`, and $`J` is almost everywhere measurable on $`S` (it is
  then almost everywhere finite there), integrals of a function $`\Phi` with $`\Phi 0 = 0` of the
  density of the pushforward are integrals over $`S`:
  $`\int \Phi\left(\frac{d(T_+ (\mu|S))}{d\sigma}\right) d\sigma = \int_S J(x) \cdot \Phi\left(\frac{d\mu}{d\rho}(x) / J(x)\right) d\rho`.
* If $`T` is measurable on $`S` and each measurable $`s \subseteq S` has image of $`\sigma`-measure
  $`\int^{-}_{x \in s} J(x) \, d\rho`, then $`T` pushes $`\rho` restricted to $`S` with density $`J`
  forward to $`\sigma` restricted to $`T '' S`. When moreover $`T` restricts to a measurable
  embedding of $`S` and $`J` is almost everywhere measurable and finite on $`S`, lower integrals,
  integrability and Bochner integrals over $`T '' S` against $`\sigma` are computed on $`S` against
  $`\rho` weighted by $`J`, for arbitrary integrands.

## Main statements

* {forward}`MeasureTheory.Measure.map_restrict_absolutelyContinuous_of_withDensity_image_eq`: the
  pushforward of an absolutely continuous measure is absolutely continuous;
* {forward}`MeasureTheory.Measure.restrict_eq_withDensity_indicator_rnDeriv_map_restrict`: the
  Jacobian equation, as an identity of measures;
* {forward}`MeasureTheory.Measure.lintegral_comp_rnDeriv_map_restrict`: integrals of functions of
  the density of the pushforward, as integrals over the source;
* {forward}`MeasureTheory.Measure.map_withDensity_eq_restrict_image`: the pushforward of the
  weighted source measure, from the measures of images of measurable subsets;
* {forward}`MeasureTheory.Measure.map_domRestrict_comap_withDensity`: the same pushforward, written
  with the subtype pullback of the weighted measure and the restriction of the map;
* {forward}`MeasureTheory.setLIntegral_image_eq_of_map_withDensity`,
  {forward}`MeasureTheory.integrableOn_image_iff_of_map_withDensity`,
  {forward}`MeasureTheory.setIntegral_image_eq_of_map_withDensity`: lower integrals, integrability
  and Bochner integrals over the image, as weighted quantities on the source.
-/

public section

namespace MeasureTheory.Measure

open Set
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ρ : Measure X) (σ : Measure Y)

/-- Let $`T : X \to Y` be a map and {lean}`J` a function, almost everywhere measurable and almost
everywhere nonzero on a measurable set {lean}`S`, such that
$`\operatorname{withDensity}(\sigma, g)(T(s)) = \int^{-}_{x \in s} J(x) \cdot g(T(x)) \, d\rho` for
every measurable $`s \subseteq S` and every $`g`. Then {lean}`T`, if almost everywhere measurable
for {lean}`μ` restricted to {lean}`S`, pushes $`\mu \ll \rho` restricted to {lean}`S` to a measure
absolutely continuous with respect to {lean}`σ`. -/
theorem map_restrict_absolutelyContinuous_of_withDensity_image_eq {T : X → Y} {S : Set X}
    {μ : Measure X} (hT : AEMeasurable T (μ.restrict S)) (hSm : MeasurableSet S) {J : X → ℝ≥0∞}
    (hJm : AEMeasurable J (ρ.restrict S)) (hJ : ∀ᵐ x ∂ρ.restrict S, J x ≠ 0)
    (hcov : ∀ s, MeasurableSet s → s ⊆ S → ∀ g : Y → ℝ≥0∞,
      σ.withDensity g (T '' s) = ∫⁻ x in s, J x * g (T x) ∂ρ)
    (hμ : μ ≪ ρ) :
    (μ.restrict S).map T ≪ σ := by
  -- `T` agrees with its measurable modification `T'` off the measurable set `N`, null for `μ|S`.
  set T' := hT.mk T
  set N := toMeasurable (μ.restrict S) {x | T x ≠ T' x}
  have hN : μ (N ∩ S) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact ae_iff.1 hT.ae_eq_mk
  refine AbsolutelyContinuous.mk fun A hA hσA => ?_
  set s := (T' ⁻¹' A ∩ S) \ N
  have hs : MeasurableSet s :=
    ((hT.measurable_mk hA).inter hSm).diff (measurableSet_toMeasurable _ _)
  have hsS : s ⊆ S := sdiff_subset.trans inter_subset_right
  -- `T = T'` maps `s` into the null set `A`, so `J` integrates to `0` over `s`, which is
  -- therefore null.
  have hint : ∫⁻ x in s, J x ∂ρ = 0 := by
    have hTs : T '' s ⊆ A := by
      rintro _ ⟨x, hx, rfl⟩
      rw [not_not.1 fun h => hx.2 (subset_toMeasurable _ _ h)]
      exact hx.1.1
    have himage := hcov s hs hsS 1
    rw [withDensity_one, measure_mono_null hTs hσA] at himage
    simpa using himage.symm
  have hρs : ρ s = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [(setLIntegral_eq_zero_iff' hs (hJm.mono_set hsS)).1 hint,
      (ae_restrict_iff' hSm).1 hJ] with x hx₀ hxJ hxs
    exact hxJ (hsS hxs) (hx₀ hxs)
  -- The pushforward charges `A` with the mass of `T' ⁻¹' A ∩ S ⊆ s ∪ (N ∩ S)`, a `μ`-null set.
  rw [map_congr hT.ae_eq_mk, map_apply hT.measurable_mk hA, restrict_apply (hT.measurable_mk hA)]
  exact measure_mono_null (fun x hx => (em (x ∈ N)).symm.imp (fun h => ⟨hx, h⟩) (⟨·, hx.2⟩))
    (measure_union_null (hμ hρs) hN)

/-- Under the change of variables of
{name}`map_restrict_absolutelyContinuous_of_withDensity_image_eq`, with {lean}`T` injective on
{lean}`S` and sending measurable subsets of {lean}`S` to measurable sets, if {lean}`T` pushes
{lean}`μ` restricted to {lean}`S` to a measure $`T_+ (\mu|S) \ll \sigma` with a Lebesgue
decomposition with respect to {lean}`σ`, then {lean}`μ` restricted to {lean}`S` is {lean}`ρ` with
density $`J(x) \cdot \frac{d(T_+ (\mu|S))}{d\sigma}(T(x))` on {lean}`S` (and $`0` off {lean}`S`), as
an identity of measures. -/
theorem restrict_eq_withDensity_indicator_rnDeriv_map_restrict {T : X → Y} {S : Set X}
    {μ : Measure X} [HaveLebesgueDecomposition ((μ.restrict S).map T) σ]
    (hT : AEMeasurable T (μ.restrict S)) (hSm : MeasurableSet S)
    (hinj : InjOn T S) (himage : ∀ s, MeasurableSet s → s ⊆ S → MeasurableSet (T '' s))
    {J : X → ℝ≥0∞}
    (hcov : ∀ s, MeasurableSet s → s ⊆ S → ∀ g : Y → ℝ≥0∞,
      σ.withDensity g (T '' s) = ∫⁻ x in s, J x * g (T x) ∂ρ)
    (hac : (μ.restrict S).map T ≪ σ) :
    μ.restrict S =
      ρ.withDensity (S.indicator fun x => J x * ((μ.restrict S).map T).rnDeriv σ (T x)) := by
  set ν := (μ.restrict S).map T
  have hν : σ.withDensity (ν.rnDeriv σ) = ν := withDensity_rnDeriv_eq _ _ hac
  ext s hs
  have hsS : MeasurableSet (s ∩ S) := hs.inter hSm
  have hTs := himage _ hsS inter_subset_right
  calc μ.restrict S s = ν (T '' (s ∩ S)) := by
        rw [restrict_apply hs, map_apply_of_aemeasurable hT hTs, restrict_apply' hSm,
          hinj.preimage_image_inter inter_subset_right]
    _ = σ.withDensity (ν.rnDeriv σ) (T '' (s ∩ S)) := by rw [hν]
    _ = ∫⁻ x in s ∩ S, J x * ν.rnDeriv σ (T x) ∂ρ := hcov _ hsS inter_subset_right _
    _ = _ := by rw [withDensity_apply _ hs, setLIntegral_indicator hSm, inter_comm S s]

/-- Under the hypotheses of {name}`restrict_eq_withDensity_indicator_rnDeriv_map_restrict`, with
{lean}`T` measurable, {lean}`ρ` and {lean}`σ` σ-finite, {lean}`μ` with a Lebesgue decomposition with
respect to {lean}`ρ`, and {lean}`J` almost everywhere measurable on {lean}`S`, integrals of a
function {lean}`Φ` with {lean}`Φ 0 = 0` of the density of $`T_+ (\mu|S)` are integrals over
{lean}`S`:
$`\int \Phi\left(\frac{d(T_+ (\mu|S))}{d\sigma}\right) d\sigma = \int_S J(x) \cdot \Phi\left(\frac{d\mu}{d\rho}(x) / J(x)\right) d\rho`.
-/
theorem lintegral_comp_rnDeriv_map_restrict [SigmaFinite ρ] [SigmaFinite σ] {T : X → Y}
    (hT : Measurable T) {S : Set X} (hSm : MeasurableSet S) (hinj : InjOn T S)
    (himage : ∀ s, MeasurableSet s → s ⊆ S → MeasurableSet (T '' s)) {J : X → ℝ≥0∞}
    (hJm : AEMeasurable J (ρ.restrict S))
    (hcov : ∀ s, MeasurableSet s → s ⊆ S → ∀ g : Y → ℝ≥0∞,
      σ.withDensity g (T '' s) = ∫⁻ x in s, J x * g (T x) ∂ρ)
    {μ : Measure X} [HaveLebesgueDecomposition μ ρ]
    [HaveLebesgueDecomposition ((μ.restrict S).map T) σ] (hac : (μ.restrict S).map T ≪ σ)
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ : Φ 0 = 0) :
    ∫⁻ y, Φ (((μ.restrict S).map T).rnDeriv σ y) ∂σ =
      ∫⁻ x in S, J x * Φ (μ.rnDeriv ρ x / J x) ∂ρ := by
  set ν := (μ.restrict S).map T
  set g := ν.rnDeriv σ
  have hν : σ.withDensity g = ν := withDensity_rnDeriv_eq _ _ hac
  have hTS := himage S hSm subset_rfl
  -- `J` is finite almost everywhere on `S`: over the part of `S` that `T` maps into a spanning set
  -- of `σ`, it integrates to the finite measure of the image.
  have hJ : ∀ᵐ x ∂ρ.restrict S, J x ≠ ∞ := by
    have hn (n : ℕ) : ∀ᵐ x ∂ρ, x ∈ T ⁻¹' spanningSets σ n ∩ S → J x ≠ ∞ := by
      have hsn := (hT (measurableSet_spanningSets σ n)).inter hSm
      have hint := hcov _ hsn inter_subset_right 1
      simp only [withDensity_one, Pi.one_apply, mul_one] at hint
      rw [← ae_restrict_iff' hsn]
      refine (ae_lt_top' (hJm.mono_set inter_subset_right) ?_).mono fun x hx => hx.ne
      rw [← hint]
      exact ((measure_mono ((image_mono inter_subset_left).trans
        (image_preimage_subset T _))).trans_lt (measure_spanningSets_lt_top σ n)).ne
    filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hn), ae_restrict_mem hSm] with x hx hxS
    exact hx _ ⟨mem_spanningSetsIndex σ (T x), hxS⟩
  -- `ν` is carried by `T '' S`, so `g` vanishes almost everywhere off it.
  have hg0 : ∀ᵐ y ∂σ, y ∈ (T '' S)ᶜ → g y = 0 := by
    have hνc : ν (T '' S)ᶜ = 0 := by
      rw [map_apply hT hTS.compl, restrict_apply (hT hTS.compl)]
      exact measure_mono_null (fun x hx => (hx.1 (mem_image_of_mem T hx.2)).elim) measure_empty
    rw [← setLIntegral_eq_zero_iff hTS.compl (measurable_rnDeriv ν σ), ← withDensity_apply _
      hTS.compl, hν, hνc]
  -- The Jacobian equation `dμ/dρ (x) = J x * g (T x)`, for `ρ`-a.e. `x ∈ S`, gives
  -- `g (T x) = dμ/dρ (x) / J x` wherever `J x` is nonzero and finite; where `J x = 0`, both sides
  -- below vanish.
  have hJac : ∀ᵐ x ∂ρ.restrict S, J x * Φ (g (T x)) = J x * Φ (μ.rnDeriv ρ x / J x) := by
    have h₁ := rnDeriv_restrict μ ρ hSm
    rw [restrict_eq_withDensity_indicator_rnDeriv_map_restrict ρ σ hT.aemeasurable hSm hinj
      himage hcov hac]
      at h₁
    have hφ : AEMeasurable (S.indicator fun x => J x * g (T x)) ρ :=
      (aemeasurable_indicator_iff hSm).2 (hJm.mul ((measurable_rnDeriv ν σ).comp hT).aemeasurable)
    filter_upwards [ae_restrict_of_ae (h₁.symm.trans (rnDeriv_withDensity₀ ρ hφ)), hJ,
      ae_restrict_mem hSm] with x hx hxJ hxS
    rw [indicator_of_mem hxS, indicator_of_mem hxS] at hx
    rcases eq_or_ne (J x) 0 with h0 | h0
    · simp [h0]
    · rw [← (ENNReal.eq_div_iff h0 hxJ).2 hx.symm]
  calc ∫⁻ y, Φ (g y) ∂σ = ∫⁻ y, (T '' S).indicator (fun y => Φ (g y)) y ∂σ := by
        refine lintegral_congr_ae (hg0.mono fun y hy => ?_)
        by_cases hyS : y ∈ T '' S
        · rw [indicator_of_mem hyS]
        · simp [indicator_of_notMem hyS, hy hyS, hΦ]
    _ = ∫⁻ x in S, J x * Φ (g (T x)) ∂ρ := by
        rw [lintegral_indicator hTS, ← withDensity_apply' _ (T '' S)]
        exact hcov S hSm subset_rfl _
    _ = _ := lintegral_congr_ae hJac

/-- If {lean}`T` is measurable on a measurable set {lean}`S` and every measurable $`s \subseteq S`
has image of {lean}`σ`-measure $`\int^{-}_{x \in s} J(x) \, d\rho`, then {lean}`T` pushes {lean}`ρ`
restricted to {lean}`S` with density {lean}`J` forward to {lean}`σ` restricted to $`T '' S`. -/
theorem map_withDensity_eq_restrict_image {T : X → Y} {S : Set X} {J : X → ℝ≥0∞}
    (hSm : MeasurableSet S) (hT : Measurable (S.domRestrict T))
    (hcov : ∀ s, MeasurableSet s → s ⊆ S → σ (T '' s) = ∫⁻ x in s, J x ∂ρ) :
    ((ρ.restrict S).withDensity J).map T = σ.restrict (T '' S) := by
  have hTa : AEMeasurable T ((ρ.restrict S).withDensity J) :=
    ((aemeasurable_restrict_iff_comap_subtype hSm).2 hT.aemeasurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  ext A hA
  have hpre : MeasurableSet (T ⁻¹' A ∩ S) := by
    have hTA := hT hA
    rw [Set.domRestrict_eq, Set.preimage_comp] at hTA
    rw [inter_comm, ← Subtype.image_preimage_coe]
    exact hSm.subtype_image hTA
  rw [map_apply_of_aemeasurable hTa hA, ← restrict_withDensity hSm, restrict_apply' hSm,
    withDensity_apply _ hpre, restrict_apply hA, ← image_preimage_inter]
  exact (hcov _ hpre inter_subset_right).symm

end MeasureTheory.Measure

namespace MeasureTheory

open Set
open scoped ENNReal

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {ρ : Measure X} {σ : Measure Y} {T : X → Y} {S : Set X} {J : X → ℝ≥0∞}

/-- For a map {lean}`T` measurable on a measurable set {lean}`S`, pushing the subtype pullback of
{lean}`ρ` with density {lean}`J` forward along {lean}`S.domRestrict T` is pushing {lean}`ρ`
restricted to {lean}`S` with density {lean}`J` forward along {lean}`T`. -/
theorem Measure.map_domRestrict_comap_withDensity (J : X → ℝ≥0∞) (hSm : MeasurableSet S)
    (hT : Measurable (S.domRestrict T)) :
    ((ρ.withDensity J).comap ((↑) : S → X)).map (S.domRestrict T) =
      ((ρ.restrict S).withDensity J).map T := by
  rw [Measure.map_domRestrict_comap_subtypeVal _ hSm
    ((aemeasurable_restrict_iff_comap_subtype hSm).2 hT.aemeasurable), restrict_withDensity hSm]

/-- If {lean}`T` restricts to a measurable embedding of a measurable set {lean}`S` and pushes
{lean}`ρ` restricted to {lean}`S` with an almost everywhere measurable and finite density {lean}`J`
forward to {lean}`σ` restricted to $`T '' S`, then lower integrals over $`T '' S` against {lean}`σ`
are integrals over {lean}`S` against {lean}`ρ` weighted by {lean}`J`. The integrand need not be
measurable. -/
theorem setLIntegral_image_eq_of_map_withDensity (hSm : MeasurableSet S)
    (hT : MeasurableEmbedding (S.domRestrict T)) (hJ : AEMeasurable J (ρ.restrict S))
    (hJ_lt : ∀ᵐ x ∂ρ.restrict S, J x < ∞)
    (hmap : ((ρ.restrict S).withDensity J).map T = σ.restrict (T '' S)) (g : Y → ℝ≥0∞) :
    ∫⁻ y in T '' S, g y ∂σ = ∫⁻ x in S, J x * g (T x) ∂ρ := by
  rw [← hmap, ← Measure.map_domRestrict_comap_withDensity J hSm hT.measurable, hT.lintegral_map]
  simp only [Set.domRestrict_apply]
  exact (lintegral_subtype_comap hSm fun x ↦ g (T x)).trans
    (setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ ρ hJ _ hSm hJ_lt)

/-- Under the hypotheses of {name}`setLIntegral_image_eq_of_map_withDensity`, a function is
integrable on $`T '' S` against {lean}`σ` if and only if its pullback weighted by {lean}`J` is
integrable on {lean}`S` against {lean}`ρ`. -/
theorem integrableOn_image_iff_of_map_withDensity (hSm : MeasurableSet S)
    (hT : MeasurableEmbedding (S.domRestrict T)) (hJ : AEMeasurable J (ρ.restrict S))
    (hJ_lt : ∀ᵐ x ∂ρ.restrict S, J x < ∞)
    (hmap : ((ρ.restrict S).withDensity J).map T = σ.restrict (T '' S)) (g : Y → G) :
    IntegrableOn g (T '' S) σ ↔ IntegrableOn (fun x ↦ (J x).toReal • g (T x)) S ρ := by
  have hsub : Integrable (g ∘ S.domRestrict T) ((ρ.withDensity J).comap (↑)) ↔
      IntegrableOn (fun x ↦ g (T x)) S (ρ.withDensity J) := by
    rw [Set.domRestrict_eq, ← Function.comp_assoc]
    exact (integrableOn_iff_comap_subtypeVal hSm).symm
  rw [IntegrableOn, ← hmap, ← Measure.map_domRestrict_comap_withDensity J hSm hT.measurable,
    hT.integrable_map_iff, hsub, IntegrableOn, restrict_withDensity hSm]
  exact integrable_withDensity_iff_integrable_smul₀' hJ hJ_lt

/-- Under the hypotheses of {name}`setLIntegral_image_eq_of_map_withDensity`, Bochner integrals over
$`T '' S` against {lean}`σ` are integrals over {lean}`S` against {lean}`ρ` weighted by {lean}`J`.
The integrand need not be measurable or integrable. -/
theorem setIntegral_image_eq_of_map_withDensity (hSm : MeasurableSet S)
    (hT : MeasurableEmbedding (S.domRestrict T)) (hJ : AEMeasurable J (ρ.restrict S))
    (hJ_lt : ∀ᵐ x ∂ρ.restrict S, J x < ∞)
    (hmap : ((ρ.restrict S).withDensity J).map T = σ.restrict (T '' S)) (g : Y → G) :
    ∫ y in T '' S, g y ∂σ = ∫ x in S, (J x).toReal • g (T x) ∂ρ := by
  rw [← hmap, ← Measure.map_domRestrict_comap_withDensity J hSm hT.measurable, hT.integral_map]
  simp only [Set.domRestrict_apply]
  exact (integral_subtype_comap hSm fun x ↦ g (T x)).trans
    (setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hJ hJ_lt _ hSm)

end MeasureTheory
