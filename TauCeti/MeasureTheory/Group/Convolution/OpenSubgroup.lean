/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Group.Convolution.UCB
public import TauCeti.MeasureTheory.Group.OpenSubgroup.Translation
import scripts.DocRoles

set_option doc.verso true

/-!
# Open-subgroup and coset reduction for group convolutions

On a locally compact group $`G` that is not assumed σ-finite, any $`L^1` convolution kernel $`h` (or
any countable family of $`L^p` functions for $`p < \infty`) vanishes almost everywhere outside a
single σ-compact open subgroup $`H` of type {name}`OpenSubgroup` $`G`
({name}`MeasureTheory.Lp.exists_openSubgroup_isSigmaCompact_mem_range_extendByZeroComapₗᵢ`). On
$`H`, the pullback Haar measure $`\operatorname{comap}_{\uparrow}(\mu)` (along the coercion
$`H \to G`) _is_ σ-finite and inner regular ({name}`IsSigmaCompact.sigmaFinite_comap`,
{name}`OpenSubgroup.innerRegular_comap_of_isSigmaCompact`), so σ-finite tools such as Tonelli/Fubini
apply on $`H`.

This file reduces pointwise and operator convolutions on $`(G, \mu)` to
$`(H, \operatorname{comap}_{\uparrow}(\mu))`, both on $`H` itself and on arbitrary right cosets
$`H \cdot g`, and proves that the resulting calculations agree with ambient convolutions and do not
depend on the open subgroup chosen:

* *Pointwise convolution integrals:* When $`h =_{\text{a.e.}[\mu|_{H^c}]} 0` on a measurable
  subgroup $`H`, the ambient convolution integral $`\int h(y) \cdot f(y^{-1} x) \, d\mu(y)` equals
  the subgroup integral over $`(H, \operatorname{comap}_{\uparrow}(\mu))`, reduces on each right
  coset $`x = u \cdot g` ($`u : H`) to subgroup convolution with $`v \mapsto f(v g)`, and is
  independent of the subgroup $`H` containing the support of $`h`.
* *Operator convolution {name (full := MeasureTheory.Lp.convolutionL)}`Lp.convolutionL`:* When the
  kernel comes from $`H` via
  {name (full := MeasureTheory.Lp.extendByZeroComapₗᵢ)}`Lp.extendByZeroComapₗᵢ`, restricting
  $`h \star_G f` to $`H` gives $`h_0 \star_H (f|_H)` for any $`f \in L^p(G, \mu)` (and on any right
  coset $`H \cdot g` via
  {name (full := MeasureTheory.Lp.rightTranslation_convolutionL)}`Lp.rightTranslation_convolutionL`);
  when $`f` also comes from $`H`, zero extension commutes with
  {name (full := MeasureTheory.Lp.convolutionL)}`Lp.convolutionL`, and the result is independent of
  $`H`.
* *$`L^1`–$`L^\infty` smoothing
  {name (full := MeasureTheory.Lp.convolutionUCB)}`Lp.convolutionUCB`:* Combining
  {name (full := MeasureTheory.Lp.convolutionUCB_rightTranslation_apply)}`Lp.convolutionUCB_rightTranslation_apply`
  with open-subgroup restriction, for a kernel
  $`h_0 \in L^1(H, \operatorname{comap}_{\uparrow}(\mu))` extended by zero to $`G`,
  $`(h \star_G \varphi)((u : G) \cdot g)` equals the subgroup $`\operatorname{UCB}(H)` convolution
  $`(h_0 \star_H (R_g \varphi)|_H)(u)` at every $`u : H` and $`g : G`, agreeing with the ambient
  convolution and independent of the open subgroup containing the support of $`h`.

## Main statements

* {forward}`MeasureTheory.integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero`,
  {forward}`MeasureTheory.integral_convolution_mul_right_eq_comap_of_ae_restrict_compl_eq_zero`,
  {forward}`MeasureTheory.integral_convolution_comap_eq_of_ae_restrict_compl_eq_zero`: ambient
  agreement, right-coset reduction, and subgroup independence for pointwise convolution integrals.
* {forward}`MeasureTheory.Lp.restrictComapCLM_convolutionL_extendByZeroComapₗᵢ`,
  {forward}`MeasureTheory.Lp.extendByZeroComapₗᵢ_convolutionL`,
  {forward}`MeasureTheory.Lp.convolutionL_restrictComapCLM_eq_of_ae_restrict_compl_eq_zero`,
  {forward}`MeasureTheory.Lp.restrictComapCLM_rightTranslation_convolutionL_extendByZeroComapₗᵢ`:
  open-subgroup and right-coset reduction and subgroup independence for
  {name (full := MeasureTheory.Lp.convolutionL)}`Lp.convolutionL`.
* {forward}`MeasureTheory.Lp.convolutionUCB_extendByZeroComapₗᵢ_coe`,
  {forward}`MeasureTheory.Lp.convolutionUCB_extendByZeroComapₗᵢ_mul_right`,
  {forward}`MeasureTheory.Lp.convolutionUCB_restrictComapCLM_eq_of_ae_restrict_compl_eq_zero`:
  open-subgroup and right-coset reduction and subgroup independence for
  {name (full := MeasureTheory.Lp.convolutionUCB)}`Lp.convolutionUCB`.

## References

* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC Press (2016), §§2.4–2.5.
* B. Bekka, P. de la Harpe, and A. Valette, _Kazhdan's Property (T)_, Cambridge University Press
  (2008), proof of Theorem G.3.1.
-/

public section

noncomputable section

open Set
open scoped BoundedContinuousFunction ENNReal

/-! ### Pointwise convolution integrals on measurable subgroups -/

namespace MeasureTheory

section PointwiseConvolution

variable {G 𝕜 E : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  [Zero 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [SMulWithZero 𝕜 E]

/-- *Ambient agreement for pointwise convolution integrals.* If {lean}`h` vanishes almost everywhere
outside a measurable set or subgroup {lean}`H`, the convolution integral
{lean}`∫ y, h y • f (y⁻¹ * x) ∂μ` equals the integral over
$`(H, \operatorname{comap}_{\uparrow}(\mu))`. -/
theorem integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero {S : Type*} [SetLike S G]
    {H : S} (hH : MeasurableSet (H : Set G)) {h : G → 𝕜} (hh : h =ᵐ[μ.restrict (H : Set G)ᶜ] 0)
    (f : G → E) (x : G) :
    ∫ y, h y • f (y⁻¹ * x) ∂μ =
      ∫ y : H, h y • f ((y : G)⁻¹ * x) ∂(μ.comap ((↑) : H → G)) := by
  refine integral_eq_subtype_comap_of_ae_eq_zero hH ?_
  filter_upwards [hh] with y hy
  simp [hy]

/-- *Right-coset reduction for pointwise convolution integrals.* When {lean}`h` vanishes almost
everywhere outside a measurable subgroup {lean}`H`, evaluating
$`\int h(y) \cdot f(y^{-1} x) \, d\mu(y)` on a right coset $`x = u \cdot g` ($`u : H`) reduces to
subgroup convolution on {lean}`H` against $`v \mapsto f(v g)`. -/
theorem integral_convolution_mul_right_eq_comap_of_ae_restrict_compl_eq_zero {S : Type*}
    [SetLike S G] [SubgroupClass S G] {H : S} (hH : MeasurableSet (H : Set G)) {h : G → 𝕜}
    (hh : h =ᵐ[μ.restrict (H : Set G)ᶜ] 0) (f : G → E) (u : H) (g : G) :
    ∫ y, h y • f (y⁻¹ * ((u : G) * g)) ∂μ =
      ∫ y : H, h y • f ((↑(y⁻¹ * u) : G) * g) ∂(μ.comap ((↑) : H → G)) := by
  rw [integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero hH hh]
  congr 1 with y
  simp [MulMemClass.coe_mul, mul_assoc]

/-- *Subgroup independence for pointwise convolution integrals.* If {lean}`h` vanishes almost
everywhere outside each of {lean}`H₁` and {lean}`H₂`, the subtype convolution integrals over
{lean}`H₁` and over {lean}`H₂` agree at every $`x : G`. -/
theorem integral_convolution_comap_eq_of_ae_restrict_compl_eq_zero {S₁ S₂ : Type*}
    [SetLike S₁ G] [SetLike S₂ G] {H₁ : S₁} {H₂ : S₂}
    (hH₁ : MeasurableSet (H₁ : Set G)) (hH₂ : MeasurableSet (H₂ : Set G)) {h : G → 𝕜}
    (hh₁ : h =ᵐ[μ.restrict (H₁ : Set G)ᶜ] 0) (hh₂ : h =ᵐ[μ.restrict (H₂ : Set G)ᶜ] 0)
    (f : G → E) (x : G) :
    ∫ y : H₁, h y • f ((y : G)⁻¹ * x) ∂(μ.comap ((↑) : H₁ → G)) =
      ∫ y : H₂, h y • f ((y : G)⁻¹ * x) ∂(μ.comap ((↑) : H₂ → G)) :=
  (integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero hH₁ hh₁ f x).symm.trans
    (integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero hH₂ hh₂ f x)

end PointwiseConvolution

end MeasureTheory

/-! ### Open-subgroup and coset reduction for
{name (full := MeasureTheory.Lp.convolutionL)}`Lp.convolutionL` -/

namespace MeasureTheory.Lp

section ConvolutionL

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsMulLeftInvariant]
  [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ∞}
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- *Open-subgroup reduction of {name}`Lp.convolutionL` for arbitrary $`f \in L^p(G, \mu)`.* When
the $`L^1` kernel comes from an open subgroup {lean}`H` via {name}`extendByZeroComapₗᵢ`, restricting
$`h \star_G f` to {lean}`H` agrees with convolving {lean}`h₀` with $`f|_H` on
$`(H, \operatorname{comap}_{\uparrow}(\mu))`. -/
theorem restrictComapCLM_convolutionL_extendByZeroComapₗᵢ [CompleteSpace E] (H : OpenSubgroup G)
    (h₀ : Lp 𝕜 1 (μ.comap ((↑) : H → G))) (f : Lp E p μ) :
    restrictComapCLM 𝕜 μ p H.isOpen.measurableSet
        (convolutionL μ p hp (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀) f) =
      convolutionL (μ.comap ((↑) : H → G)) p hp h₀
        (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet f) := by
  have hH : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  set h : Lp 𝕜 1 μ := extendByZeroComapₗᵢ 𝕜 μ hH h₀
  have hscal : ⇑(restrictComapCLM ℝ μ p hH) = ⇑(restrictComapCLM (E := E) 𝕜 μ p hH) :=
    funext (restrictComapCLM_eq_of_scalars 𝕜 hH)
  have hcomm := (restrictComapCLM (E := E) ℝ μ p hH).integral_comp_comm
    (integrable_smul_leftTranslation hp (L1.integrable_coeFn h) f)
  rw [hscal] at hcomm
  rw [convolutionL_apply, ← hcomm, convolutionL_apply]
  have hoff : (fun y ↦ restrictComapCLM 𝕜 μ p hH (h y • leftTranslation μ p 𝕜 y f)) =ᵐ[
      μ.restrict (H : Set G)ᶜ] 0 := by
    filter_upwards [coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := 𝕜) hH h₀] with y hy
    simp [h, hy]
  rw [integral_eq_subtype_comap_of_ae_eq_zero hH hoff]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := 𝕜) hH h₀] with u hu
  simp only [Function.comp_apply] at hu
  rw [map_smul, hu, restrictComapCLM_leftTranslation]

/-- *Extension by zero commutes with {name}`Lp.convolutionL` on an open subgroup.* -/
theorem extendByZeroComapₗᵢ_convolutionL [CompleteSpace E] (H : OpenSubgroup G)
    (h₀ : Lp 𝕜 1 (μ.comap ((↑) : H → G))) (f₀ : Lp E p (μ.comap ((↑) : H → G))) :
    extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet
        (convolutionL (μ.comap ((↑) : H → G)) p hp h₀ f₀) =
      convolutionL μ p hp (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀)
        (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet f₀) := by
  have hH : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  set h : Lp 𝕜 1 μ := extendByZeroComapₗᵢ 𝕜 μ hH h₀
  set f : Lp E p μ := extendByZeroComapₗᵢ 𝕜 μ hH f₀
  have hscal : ⇑(extendByZeroComapₗᵢ ℝ μ hH).toContinuousLinearMap =
      ⇑(extendByZeroComapₗᵢ (E := E) (p := p) 𝕜 μ hH) :=
    funext (extendByZeroComapₗᵢ_eq_of_scalars 𝕜 hH)
  have hcomm :=
    (extendByZeroComapₗᵢ (E := E) (p := p) ℝ μ hH).toContinuousLinearMap.integral_comp_comm
      (integrable_smul_leftTranslation hp (L1.integrable_coeFn h₀) f₀)
  rw [hscal] at hcomm
  rw [convolutionL_apply, ← hcomm, convolutionL_apply]
  have hoff : (fun y ↦ h y • leftTranslation μ p 𝕜 y f) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
    filter_upwards [coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := 𝕜) hH h₀] with y hy
    simp [h, hy]
  rw [integral_eq_subtype_comap_of_ae_eq_zero hH hoff]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := 𝕜) hH h₀] with u hu
  simp only [Function.comp_apply] at hu
  rw [map_smul, hu, leftTranslation_extendByZeroComapₗᵢ]

/-- *Subgroup independence of {name}`Lp.convolutionL`.* If $`h \in L^1(G, \mu)` and
$`f \in L^p(G, \mu)` vanish almost everywhere outside each of two open subgroups {lean}`H₁` and
{lean}`H₂`, the zero extensions of their subgroup convolutions on {lean}`H₁` and on {lean}`H₂` agree
(and both equal $`h \star_G f`). -/
theorem convolutionL_restrictComapCLM_eq_of_ae_restrict_compl_eq_zero [CompleteSpace E]
    {H₁ H₂ : OpenSubgroup G} {h : Lp 𝕜 1 μ} {f : Lp E p μ}
    (hh₁ : (h : G → 𝕜) =ᵐ[μ.restrict (H₁ : Set G)ᶜ] 0)
    (hh₂ : (h : G → 𝕜) =ᵐ[μ.restrict (H₂ : Set G)ᶜ] 0)
    (hf₁ : (f : G → E) =ᵐ[μ.restrict (H₁ : Set G)ᶜ] 0)
    (hf₂ : (f : G → E) =ᵐ[μ.restrict (H₂ : Set G)ᶜ] 0) :
    extendByZeroComapₗᵢ 𝕜 μ H₁.isOpen.measurableSet
        (convolutionL (μ.comap ((↑) : H₁ → G)) p hp
          (restrictComapCLM 𝕜 μ 1 H₁.isOpen.measurableSet h)
          (restrictComapCLM 𝕜 μ p H₁.isOpen.measurableSet f)) =
      extendByZeroComapₗᵢ 𝕜 μ H₂.isOpen.measurableSet
        (convolutionL (μ.comap ((↑) : H₂ → G)) p hp
          (restrictComapCLM 𝕜 μ 1 H₂.isOpen.measurableSet h)
          (restrictComapCLM 𝕜 μ p H₂.isOpen.measurableSet f)) := by
  rw [extendByZeroComapₗᵢ_convolutionL, extendByZeroComapₗᵢ_convolutionL,
    extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero _ hh₁,
    extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero _ hf₁,
    extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero _ hh₂,
    extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero _ hf₂]

end ConvolutionL

section RightTranslationConvolutionL

variable {G E 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.Regular] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : p ≠ ∞}
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- *Right-coset reduction of {name}`Lp.convolutionL`.* For a kernel supported in an open subgroup
{lean}`H` and any $`f \in L^p(G, \mu)` and $`g : G`, restricting $`R_g(h \star_G f)` to {lean}`H`
equals $`h_0 \star_H ((R_g f)|_H)`. -/
theorem restrictComapCLM_rightTranslation_convolutionL_extendByZeroComapₗᵢ [CompleteSpace E]
    (H : OpenSubgroup G) (g : G) (h₀ : Lp 𝕜 1 (μ.comap ((↑) : H → G))) (f : Lp E p μ) :
    restrictComapCLM 𝕜 μ p H.isOpen.measurableSet
        (rightTranslation μ p 𝕜 g
          (convolutionL μ p hp (extendByZeroComapₗᵢ 𝕜 μ H.isOpen.measurableSet h₀) f)) =
      convolutionL (μ.comap ((↑) : H → G)) p hp h₀
        (restrictComapCLM 𝕜 μ p H.isOpen.measurableSet (rightTranslation μ p 𝕜 g f)) := by
  rw [rightTranslation_convolutionL, restrictComapCLM_convolutionL_extendByZeroComapₗᵢ]

end RightTranslationConvolutionL

/-! ### Open-subgroup and coset reduction for {name}`Lp.convolutionUCB` -/

section ConvolutionUCB

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [μ.IsHaarMeasure] [μ.Regular]

/-- *Open-subgroup reduction of {name}`Lp.convolutionUCB` on {lean}`H`.* When
$`h_0 \in L^1(H, \operatorname{comap}_{\uparrow}(\mu))` is extended by zero to {lean}`G`, evaluating
$`h \star_G \varphi` at $`(u : G)` for $`u : H` equals evaluating the subgroup
$`\operatorname{UCB}(H)` convolution $`h_0 \star_H (\varphi|_H)` at {lean}`u`. -/
theorem convolutionUCB_extendByZeroComapₗᵢ_coe (H : OpenSubgroup G)
    (h₀ : Lp ℝ 1 (μ.comap ((↑) : H → G))) (φ : Lp ℝ ∞ μ) (u : H) :
    (convolutionUCB (extendByZeroComapₗᵢ ℝ μ H.isOpen.measurableSet h₀) φ : G →ᵇ ℝ) (u : G) =
      (convolutionUCB h₀ (restrictComapCLM ℝ μ ∞ H.isOpen.measurableSet φ) : H →ᵇ ℝ) u := by
  have hH : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  rw [convolutionUCB_apply, convolutionUCB_apply]
  have hred := integral_convolution_eq_comap_of_ae_restrict_compl_eq_zero (𝕜 := ℝ) (E := ℝ) hH
    (coeFn_extendByZeroComapₗᵢ_restrict_compl (𝕜 := ℝ) hH h₀) (⇑φ) (u : G)
  simp only [smul_eq_mul] at hred
  refine hred.trans (integral_congr_ae ?_)
  filter_upwards [coeFn_extendByZeroComapₗᵢ_comp_subtype (𝕜 := ℝ) hH h₀,
    (Measure.quasiMeasurePreserving_inv_mul_of_regular (μ.comap ((↑) : H → G)) u).ae
      (coeFn_restrictComapCLM (𝕜 := ℝ) hH φ)] with y hy hφy
  simp only [Function.comp_apply] at hy hφy
  rw [hy, hφy, MulMemClass.coe_mul, InvMemClass.coe_inv]

/-- *Right-coset reduction of {name}`Lp.convolutionUCB`.* For
$`h_0 \in L^1(H, \operatorname{comap}_{\uparrow}(\mu))` extended by zero to {lean}`G`, any
$`\varphi \in L^\infty(G, \mu)`, $`u : H`, and $`g : G`, evaluating $`h \star_G \varphi` on the
right coset $`H \cdot g` at $`(u : G) \cdot g` equals evaluating the subgroup
$`\operatorname{UCB}(H)` convolution $`h_0 \star_H ((R_g \varphi)|_H)` at {lean}`u`. -/
theorem convolutionUCB_extendByZeroComapₗᵢ_mul_right (H : OpenSubgroup G)
    (h₀ : Lp ℝ 1 (μ.comap ((↑) : H → G))) (φ : Lp ℝ ∞ μ) (u : H) (g : G) :
    (convolutionUCB (extendByZeroComapₗᵢ ℝ μ H.isOpen.measurableSet h₀) φ : G →ᵇ ℝ)
        ((u : G) * g) =
      (convolutionUCB h₀
        (restrictComapCLM ℝ μ ∞ H.isOpen.measurableSet (rightTranslation μ ∞ ℝ g φ)) :
        H →ᵇ ℝ) u := by
  rw [← convolutionUCB_rightTranslation_apply, convolutionUCB_extendByZeroComapₗᵢ_coe]

/-- *Ambient agreement for {name}`Lp.convolutionUCB` via subgroup right-coset slices.* If
$`h \in L^1(G, \mu)` vanishes almost everywhere outside an open subgroup {lean}`H`, then at every
$`x : G` the ambient convolution $`(h \star_G \varphi)(x)` equals
$`(h|_H \star_H (R_x \varphi)|_H)(1)`. -/
theorem convolutionUCB_restrictComapCLM_one_eq_of_ae_restrict_compl_eq_zero
    {H : OpenSubgroup G} {h : Lp ℝ 1 μ} (hh : (h : G → ℝ) =ᵐ[μ.restrict (H : Set G)ᶜ] 0)
    (φ : Lp ℝ ∞ μ) (x : G) :
    (convolutionUCB (μ := μ.comap ((↑) : H → G))
        (restrictComapCLM ℝ μ 1 H.isOpen.measurableSet h)
        (restrictComapCLM ℝ μ ∞ H.isOpen.measurableSet (rightTranslation μ ∞ ℝ x φ)) :
        H →ᵇ ℝ) 1 =
      (convolutionUCB h φ : G →ᵇ ℝ) x := by
  have h1 := convolutionUCB_extendByZeroComapₗᵢ_mul_right H
    (restrictComapCLM ℝ μ 1 H.isOpen.measurableSet h) φ 1 x
  rw [extendByZeroComapₗᵢ_restrictComapCLM_of_ae_restrict_compl_eq_zero H.isOpen.measurableSet hh,
    OneMemClass.coe_one, one_mul] at h1
  exact h1.symm

/-- *Subgroup independence for {name}`Lp.convolutionUCB`.* If $`h \in L^1(G, \mu)` vanishes almost
everywhere outside each of two open subgroups {lean}`H₁` and {lean}`H₂`, the subgroup right-coset
formulas on {lean}`H₁` and on {lean}`H₂` agree at every $`x : G`. -/
theorem convolutionUCB_restrictComapCLM_eq_of_ae_restrict_compl_eq_zero
    {H₁ H₂ : OpenSubgroup G} {h : Lp ℝ 1 μ}
    (hh₁ : (h : G → ℝ) =ᵐ[μ.restrict (H₁ : Set G)ᶜ] 0)
    (hh₂ : (h : G → ℝ) =ᵐ[μ.restrict (H₂ : Set G)ᶜ] 0)
    (φ : Lp ℝ ∞ μ) (x : G) :
    (convolutionUCB (μ := μ.comap ((↑) : H₁ → G))
        (restrictComapCLM ℝ μ 1 H₁.isOpen.measurableSet h)
        (restrictComapCLM ℝ μ ∞ H₁.isOpen.measurableSet (rightTranslation μ ∞ ℝ x φ)) :
        H₁ →ᵇ ℝ) 1 =
      (convolutionUCB (μ := μ.comap ((↑) : H₂ → G))
        (restrictComapCLM ℝ μ 1 H₂.isOpen.measurableSet h)
        (restrictComapCLM ℝ μ ∞ H₂.isOpen.measurableSet (rightTranslation μ ∞ ℝ x φ)) :
        H₂ →ᵇ ℝ) 1 :=
  (convolutionUCB_restrictComapCLM_one_eq_of_ae_restrict_compl_eq_zero hh₁ φ x).trans
    (convolutionUCB_restrictComapCLM_one_eq_of_ae_restrict_compl_eq_zero hh₂ φ x).symm

end ConvolutionUCB

end MeasureTheory.Lp
