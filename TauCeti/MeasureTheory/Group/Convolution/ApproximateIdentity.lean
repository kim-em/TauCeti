/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.RCLike
import TauCeti.MeasureTheory.Integral.PeakFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Approximate identities for $`L^1` convolution on a locally compact group

Let $`\mu` be a regular left Haar measure on a locally compact group $`G`, and let
$`h \star f = \int h(y) \bullet L_y f \, d\mu(y)` be the convolution
{name}`MeasureTheory.Lp.convolutionL` of an $`L^1` kernel with an $`L^p` function. A *kernel
concentrating at the identity* is a family $`k(i)` of nonnegative $`L^1` functions of integral one
such that for every neighbourhood $`U` of $`1`, eventually every $`k(i)` vanishes almost everywhere
outside $`U`. Such kernels exist: the $`L^1` classes of the nonnegative compactly supported
continuous functions of integral one supported in $`U`, given by
{name}`TauCeti.exists_nonneg_tsupport_subset_integral_eq_one`.

Convolving with such kernels on the left approximates the identity on $`L^p` for $`p < \infty`:
$`k \star u = \int k(y) \bullet L_y u \, d\mu(y)`, and $`L_y u` tends to $`u` as $`y \to 1` by
strong continuity of left translation, so the peak-function estimates
{name}`TauCeti.norm_integral_smul_sub_le` and {name}`TauCeti.tendsto_integral_smul_of_tendsto`
apply. Convolving on the right approximates the identity on $`L^1(G, \mu; \mathbb{k})` over any
{name}`RCLike` scalar field $`\mathbb{k}`. Since convolution is not commutative, this is not a
formal consequence of the left-hand statement. Instead, by
{name}`MeasureTheory.Lp.convolutionL_eq_integral_smul_rightTranslation_inv` (derived from
{name}`MeasureTheory.Lp.modularInversion_convolutionL` and the modular inversion formula), right
convolution is the average of weighted right translates
$`h \star k = \int k(z) \bullet R_{z^{-1}} h \, d\mu(z)`. Strong continuity of right translation
({name}`MeasureTheory.Lp.tendsto_rightTranslation_inv`) then lets the same peak-function estimates
apply directly. Neither σ-finiteness of $`\mu` nor any countability of $`G` is assumed.

## Main results

* {forward}`MeasureTheory.Lp.norm_convolutionL_sub_le_left_of_integral_eq_one`,
  {forward}`MeasureTheory.Lp.exists_mem_nhds_one_forall_norm_convolutionL_sub_le_left`: quantitative
  left approximate-identity estimates on $`L^p` ($`1 \le p < \infty`) over any {name}`RCLike` scalar
  field.
* {forward}`MeasureTheory.Lp.tendsto_convolutionL_left_of_norm_le`,
  {forward}`MeasureTheory.Lp.tendsto_convolutionL_left`: $`k(i) \star u \to u` in $`L^p` for kernels
  concentrating at the identity ($`1 \le p < \infty`), over any {name}`RCLike` scalar field and for
  nonnegative real kernels.
* {forward}`MeasureTheory.Lp.norm_convolutionL_sub_le_right_of_integral_eq_one`,
  {forward}`MeasureTheory.Lp.exists_mem_nhds_one_forall_norm_convolutionL_sub_le_right`:
  quantitative right approximate-identity estimates on $`L^1`.
* {forward}`MeasureTheory.Lp.tendsto_convolutionL_right_of_norm_le`,
  {forward}`MeasureTheory.Lp.tendsto_convolutionL_ofRealCLM_compLp_right`,
  {forward}`MeasureTheory.Lp.tendsto_convolutionL_right`: $`h \star k(i) \to h` in $`L^1` for such
  kernels, over any {name}`RCLike` scalar field and for nonnegative real kernels.

## References

* G. B. Folland, _A Course in Abstract Harmonic Analysis_, 2nd ed., CRC Press (2016), §2.5.
* B. Bekka, P. de la Harpe, A. Valette, _Kazhdan's Property (T)_, proof of Theorem G.3.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Topology TauCeti
open scoped ENNReal

namespace MeasureTheory.Lp

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [NormedAddCommGroup E] [NormedSpace ℝ E]

section LeftInvariant

variable [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
  [CompleteSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass ℝ 𝕜 E]

/-- Over an {name}`RCLike` scalar field, if $`k \in L^1(G, \mu; \mathbb{k})` has integral one and
vanishes outside {lean}`S`, and every left translate $`L_y u` with $`y \in S` lies within {lean}`ε`
of {lean}`u`, then $`\|k \star u - u\|_p \le \varepsilon \cdot \|k\|_1`. -/
theorem norm_convolutionL_sub_le_left_of_integral_eq_one {hp : p ≠ ∞} {k : Lp 𝕜 1 μ}
    (hk1 : ∫ y, k y ∂μ = 1) {S : Set G} (hkS : ∀ᵐ y ∂μ, y ∉ S → k y = 0) {u : Lp E p μ}
    {ε : ℝ} (hu : ∀ y ∈ S, ‖leftTranslation μ p 𝕜 y u - u‖ ≤ ε) :
    ‖convolutionL μ p hp k u - u‖ ≤ ε * ‖k‖ := by
  rw [convolutionL_apply]
  exact norm_integral_smul_sub_le hk1 hkS
    (integrable_smul_leftTranslation hp (L1.integrable_coeFn k) u).aestronglyMeasurable
    (ae_of_all _ hu)

/-- *Left approximate identity*, quantitatively. Over an {name}`RCLike` scalar field, for
$`u \in L^p(G, \mu; E)` ($`1 \le p < \infty`), $`C : \mathbb{R}`, and $`\varepsilon > 0`, there is a
neighbourhood $`U` of $`1` such that $`\|k \star u - u\|_p \le \varepsilon` for every
$`k \in L^1(G, \mu; \mathbb{k})` with $`\|k\|_1 \le C` and $`\int k = 1` vanishing almost everywhere
outside $`U`. -/
theorem exists_mem_nhds_one_forall_norm_convolutionL_sub_le_left (hp : p ≠ ∞) (u : Lp E p μ)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ k : Lp 𝕜 1 μ, ‖k‖ ≤ C → ∫ y, k y ∂μ = 1 →
      (∀ᵐ y ∂μ, y ∉ U → k y = 0) → ‖convolutionL μ p hp k u - u‖ ≤ ε := by
  obtain ⟨U, hU, hbound⟩ := exists_mem_nhds_forall_norm_integral_smul_sub_lt (μ := μ) (𝕜 := 𝕜)
    (tendsto_leftTranslation_apply_nhds_one (𝕜 := 𝕜) hp u) C hε
  refine ⟨U, hU, fun k hkC hk₁ hkU => ?_⟩
  rw [convolutionL_apply]
  exact (hbound k hkC hk₁ hkU
    (integrable_smul_leftTranslation hp (L1.integrable_coeFn k) u).aestronglyMeasurable).le

/-- *Left approximate identity* over an {name}`RCLike` scalar field. Convolution on the left with a
norm-bounded net of $`L^1` kernels of integral one concentrating at the identity converges strongly
to the identity on $`L^p`, for $`1 \le p < \infty`. -/
theorem tendsto_convolutionL_left_of_norm_le {hp : p ≠ ∞} {ι : Type*} {l : Filter ι}
    {k : ι → Lp 𝕜 1 μ} {C : ℝ} (hk1 : ∀ᶠ i in l, ∫ y, k i y ∂μ = 1)
    (hkC : ∀ᶠ i in l, ‖k i‖ ≤ C)
    (hkl : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ y ∂μ, y ∉ U → k i y = 0) (u : Lp E p μ) :
    Tendsto (fun i => convolutionL μ p hp (k i) u) l (𝓝 u) := by
  simp_rw [convolutionL_apply]
  exact tendsto_integral_smul_of_tendsto hk1 hkC hkl
    (.of_forall fun i =>
      (integrable_smul_leftTranslation hp (L1.integrable_coeFn (k i)) u).aestronglyMeasurable)
    (tendsto_leftTranslation_apply_nhds_one (𝕜 := 𝕜) hp u)

end RCLike

/-- *Left approximate identity.* Convolution on the left with nonnegative kernels of integral
one which concentrate at the identity converges strongly to the identity on $`L^p`, for
$`1 \le p < \infty`. -/
theorem tendsto_convolutionL_left {hp : p ≠ ∞} {ι : Type*} {l : Filter ι} {k : ι → Lp ℝ 1 μ}
    (hk : ∀ i, 0 ≤ k i) (hk1 : ∀ i, ∫ y, k i y ∂μ = 1)
    (hkl : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ y ∂μ, y ∉ U → k i y = 0) (u : Lp E p μ) :
    Tendsto (fun i => convolutionL μ p hp (k i) u) l (𝓝 u) :=
  tendsto_convolutionL_left_of_norm_le (C := 1) (.of_forall hk1)
    (.of_forall fun i => ((L1.norm_eq_integral_of_nonneg (hk i)).trans (hk1 i)).le) hkl u

end LeftInvariant

section ModularInversion

variable [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.Regular]

/-- Over an {name}`RCLike` scalar field, if $`k \in L^1(G, \mu; \mathbb{k})` has integral one and
vanishes almost everywhere outside {lean}`U`, then $`\|h \star k - h\|_1 \le C \cdot \|k\|_1` for
any bound {lean}`C` on $`\|R_{z^{-1}} h - h\|_1` over $`z \in U`. -/
theorem norm_convolutionL_sub_le_right_of_integral_eq_one {𝕜 : Type*} [RCLike 𝕜]
    {h k : Lp 𝕜 1 μ} (hk1 : ∫ z, k z ∂μ = 1) {U : Set G}
    (hkU : ∀ᵐ z ∂μ, z ∉ U → k z = 0) {C : ℝ}
    (hC : ∀ z ∈ U, ‖rightTranslation μ 1 𝕜 z⁻¹ h - h‖ ≤ C) :
    ‖convolutionL μ 1 ENNReal.one_ne_top h k - h‖ ≤ C * ‖k‖ := by
  rw [convolutionL_eq_integral_smul_rightTranslation_inv]
  exact norm_integral_smul_sub_le hk1 hkU
    (integrable_smul_rightTranslation_inv ENNReal.one_ne_top
      (L1.integrable_coeFn k) h).aestronglyMeasurable
    (ae_of_all _ hC)

/-- *Right approximate identity*, quantitatively. Over an {name}`RCLike` scalar field, for
$`h \in L^1(G, \mu; \mathbb{k})`, $`C : \mathbb{R}`, and $`\varepsilon > 0`, there is a
neighbourhood $`U` of $`1` such that $`\|h \star k - h\|_1 \le \varepsilon` for every
$`k \in L^1(G, \mu; \mathbb{k})` with $`\|k\|_1 \le C` and $`\int k = 1` vanishing almost everywhere
outside $`U`. -/
theorem exists_mem_nhds_one_forall_norm_convolutionL_sub_le_right {𝕜 : Type*} [RCLike 𝕜]
    (h : Lp 𝕜 1 μ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ k : Lp 𝕜 1 μ, ‖k‖ ≤ C → ∫ z, k z ∂μ = 1 →
      (∀ᵐ z ∂μ, z ∉ U → k z = 0) → ‖convolutionL μ 1 ENNReal.one_ne_top h k - h‖ ≤ ε := by
  obtain ⟨U, hU, hbound⟩ := exists_mem_nhds_forall_norm_integral_smul_sub_lt (μ := μ) (𝕜 := 𝕜)
    (tendsto_rightTranslation_inv (𝕜 := 𝕜) ENNReal.one_ne_top h) C hε
  refine ⟨U, hU, fun k hkC hk₁ hkU => ?_⟩
  rw [convolutionL_eq_integral_smul_rightTranslation_inv]
  exact (hbound k hkC hk₁ hkU
    (integrable_smul_rightTranslation_inv ENNReal.one_ne_top
      (L1.integrable_coeFn k) h).aestronglyMeasurable).le

/-- *Right approximate identity* over an {name}`RCLike` scalar field. Convolution on the right with
a norm-bounded net of $`L^1` kernels of integral one concentrating at the identity converges
strongly to the identity on $`L^1(G, \mu; \mathbb{k})`. -/
theorem tendsto_convolutionL_right_of_norm_le {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} {l : Filter ι}
    {k : ι → Lp 𝕜 1 μ} {C : ℝ} (hk1 : ∀ᶠ i in l, ∫ y, k i y ∂μ = 1)
    (hkC : ∀ᶠ i in l, ‖k i‖ ≤ C)
    (hkl : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ y ∂μ, y ∉ U → k i y = 0) (h : Lp 𝕜 1 μ) :
    Tendsto (fun i => convolutionL μ 1 ENNReal.one_ne_top h (k i)) l (𝓝 h) := by
  simp_rw [convolutionL_eq_integral_smul_rightTranslation_inv]
  exact tendsto_integral_smul_of_tendsto hk1 hkC hkl
    (.of_forall fun i =>
      (integrable_smul_rightTranslation_inv ENNReal.one_ne_top
        (L1.integrable_coeFn (k i)) h).aestronglyMeasurable)
    (tendsto_rightTranslation_inv ENNReal.one_ne_top h)

/-- *Right approximate identity over an {name}`RCLike` field.* Convolution on the right with
nonnegative real kernels of integral one which concentrate at the identity converges strongly to the
identity on $`L^1(G, \mu; \mathbb{k})`. -/
theorem tendsto_convolutionL_ofRealCLM_compLp_right {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    {l : Filter ι} {k : ι → Lp ℝ 1 μ} (hk : ∀ i, 0 ≤ k i) (hk1 : ∀ i, ∫ y, k i y ∂μ = 1)
    (hkl : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ y ∂μ, y ∉ U → k i y = 0) (h : Lp 𝕜 1 μ) :
    Tendsto (fun i =>
      convolutionL μ 1 ENNReal.one_ne_top h ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).compLp (k i)))
      l (𝓝 h) := by
  refine tendsto_convolutionL_right_of_norm_le (C := 1) (.of_forall fun i => ?_)
    (.of_forall fun i => ?_) (fun U hU => ?_) h
  · rw [ContinuousLinearMap.integral_compLp]
    simp_rw [RCLike.ofRealCLM_apply]
    rw [integral_ofReal, hk1, RCLike.ofReal_one]
  · rw [Lp.norm_ofRealCLM_compLp, L1.norm_eq_integral_of_nonneg (hk i), hk1]
  · filter_upwards [hkl U hU] with i hi
    filter_upwards [(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).coeFn_compLp (k i), hi] with x hx₁ hx₂ hxU
    rw [hx₁, RCLike.ofRealCLM_apply, hx₂ hxU, RCLike.ofReal_zero]

/-- *Right approximate identity.* Convolution on the right with nonnegative kernels of integral
one which concentrate at the identity converges strongly to the identity on real $`L^1`. -/
theorem tendsto_convolutionL_right {ι : Type*} {l : Filter ι} {k : ι → Lp ℝ 1 μ}
    (hk : ∀ i, 0 ≤ k i) (hk1 : ∀ i, ∫ y, k i y ∂μ = 1)
    (hkl : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ᵐ y ∂μ, y ∉ U → k i y = 0) (h : Lp ℝ 1 μ) :
    Tendsto (fun i => convolutionL μ 1 ENNReal.one_ne_top h (k i)) l (𝓝 h) :=
  tendsto_convolutionL_right_of_norm_le (C := 1) (.of_forall hk1)
    (.of_forall fun i => ((L1.norm_eq_integral_of_nonneg (hk i)).trans (hk1 i)).le) hkl h

end ModularInversion

end MeasureTheory.Lp
