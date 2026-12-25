/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import TauCeti.MeasureTheory.Measure.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals over closed rectangles in the plane

Over a closed rectangle $`[a_1, b_1] \times [a_2, b_2]` in $`\mathbb{R} \times \mathbb{R}`, the
fundamental theorem of calculus in one coordinate computes the integral of a partial derivative from
the values on two opposite sides; in particular, a partial derivative of a function which takes the
same values on the two opposite sides of the rectangle integrates to zero. Together with the
vanishing of a continuous nonnegative function with zero integral, this is how energy identities on
a fundamental domain of a doubly (twisted) periodic map are used.

## Main declarations

* {forward}`TauCeti.setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_fst`,
  {forward}`TauCeti.setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_snd`: the integral of a
  partial derivative is the integral of the difference of the values on the two opposite sides.
* {forward}`TauCeti.setIntegral_rect_eq_zero_of_hasDerivAt_fst`,
  {forward}`TauCeti.setIntegral_rect_eq_zero_of_hasDerivAt_snd`: a partial derivative of a function
  with equal values on the two opposite sides integrates to zero over the rectangle.
* {forward}`TauCeti.eqOn_zero_of_setIntegral_rect_eq_zero`: a function continuous and nonnegative on
  a nondegenerate rectangle, with zero integral over it, vanishes on it.
* {forward}`Continuous.integrableOn_Icc_prod_Icc`: a continuous function is integrable over every
  closed rectangle.
* {forward}`TauCeti.setIntegral_Icc_prod_comp_fst`: a function of the first coordinate integrates
  over $`[a_1, b_1] \times [a_2, b_2]` to $`b_2 - a_2` times its integral over $`[a_1, b_1]`.
* {forward}`TauCeti.setIntegral_Icc_prod_eq_of_forall_fst_notMem_eq_zero`: a function vanishing
  outside the strip $`[a_1, b_1] \times I` has the same integral over every wider strip
  $`[c, d] \times I`.
* {forward}`TauCeti.setIntegral_Icc_add_prod_eq`: the integral over a translated strip
  $`[c + L, d + L] \times I` is the integral of the translate $`z \mapsto f (z + (L, 0))` over
  $`[c, d] \times I`.
* {forward}`TauCeti.preimage_prodMap_neg_id_Icc`: the reflection $`(s, t) \mapsto (-s, t)` of a
  rectangle.
* {forward}`TauCeti.setIntegral_preimage_prodMap_neg_id`: the reflection $`(s, t) \mapsto (-s, t)`
  preserves integrals over arbitrary sets.
* {forward}`TauCeti.setIntegral_Icc_neg_prod_eq`: the integral over a reflected strip
  $`[-d, -c] \times I` is the integral of the reflection $`z \mapsto f(-z_1, z_2)` over
  $`[c, d] \times I`.
* {forward}`TauCeti.setIntegral_Icc_mul_prod_Icc_mul_eq`: the integral over a dilated rectangle
  $`[p a_1, p b_1] \times [q a_2, q b_2]` is $`p q` times the integral of the dilation
  $`z \mapsto f(p z_1, q z_2)` over $`[a_1, b_1] \times [a_2, b_2]`.
* {forward}`TauCeti.setIntegral_Icc_prod_le_of_comp_add_le`: comparison of the integrals of $`f` and
  $`M` over a translated strip $`[c + L, d + L] \times I` and the original one, when
  $`f (z + (L, 0)) \le M z`.
* {forward}`TauCeti.integrableOn_setIntegral_slice`,
  {forward}`TauCeti.setIntegral_setIntegral_slice_eq_setIntegral_rect`: Fubini's theorem over the
  vertical slices $`\{r\} \times t` of a product set $`s \times t`, in particular of a rectangle.
* {forward}`TauCeti.exists_mem_Icc_mul_setIntegral_slice_le_setIntegral_rect`: some vertical segment
  carries at most the average integral.
* {forward}`TauCeti.setIntegral_rect_le_mul_of_forall_setIntegral_le`: an inequality between the
  integrals over the vertical segments $`\{s\} \times [a_2, b_2]` integrates to the same inequality
  over the rectangle.
* {forward}`TauCeti.setIntegral_rect_le_mul_of_forall_setIntegral_le_symm`: the same for the
  horizontal segments $`[a_1, b_1] \times \{t\}`.
* {forward}`TauCeti.neg_mul_setIntegral_le_setIntegral_deriv_mul`: for a monotone $`C^1` profile
  $`\beta` and $`-B(t) \le f`, the lower bound
  $`-(\beta(b_1) - \beta(a_1)) \int B \le \iint \beta'(s) f`.
* {forward}`TauCeti.setLIntegral_univ_prod_Icc_add_one_eq`,
  {forward}`TauCeti.setLIntegral_univ_prod_Icc_add_one_eq_of_periodic`,
  {forward}`TauCeti.setLIntegral_univ_prod_Icc_neg_one_two_le`,
  {forward}`TauCeti.eLpNorm_restrict_univ_prod_Icc_neg_one_two_le`: for a function of period one in
  the second coordinate, integrals over the horizontal strips $`\mathbb{R} \times [c, c + 1]` agree,
  and those over $`\mathbb{R} \times [-1, 2]` are controlled by those over the fundamental strip
  $`\mathbb{R} \times [0, 1]`.
* {forward}`TauCeti.eq_zero_of_forall_setIntegral_rect_norm_sq_eq_zero`: a continuous function of
  period one in the second coordinate whose $`L^2` norm vanishes on every rectangle
  $`[-R, R] \times [0, 1]` is zero.

Translation invariance of Lebesgue measure on $`\mathbb{R} \times \mathbb{R}` comes from
{name}`TauCeti.isAddHaarMeasure_volume_prod`.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a₁ b₁ a₂ b₂ : ℝ}

/-- *The fundamental theorem of calculus in the first coordinate.* The integral of a continuous
partial derivative $`\varphi = \partial_1 \Phi` over the rectangle $`[a_1, b_1] \times [a_2, b_2]`
is the integral over $`[a_2, b_2]` of the difference of the values of {lean}`Φ` on the two vertical
sides. -/
theorem setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_fst {Φ φ : ℝ × ℝ → E}
    (hφ : Continuous φ) (hΦ : ∀ s t, HasDerivAt (fun s ↦ Φ (s, t)) (φ (s, t)) s)
    (hab : a₁ ≤ b₁) :
    ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, φ z = ∫ t in Icc a₂ b₂, (Φ (b₁, t) - Φ (a₁, t)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hint : Integrable φ ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hΦ s t)
      ((hφ.comp (Continuous.prodMk_left t)).intervalIntegrable _ _)]

/-- A derivative in the first coordinate of a function with equal values on the vertical sides
$`\{a_1\} \times \mathbb{R}` and $`\{b_1\} \times \mathbb{R}` integrates to zero over the rectangle
$`[a_1, b_1] \times [a_2, b_2]`. -/
theorem setIntegral_rect_eq_zero_of_hasDerivAt_fst {Φ φ : ℝ × ℝ → E}
    (hφ : Continuous φ) (hΦ : ∀ s t, HasDerivAt (fun s ↦ Φ (s, t)) (φ (s, t)) s)
    (hper : ∀ t, Φ (b₁, t) = Φ (a₁, t)) : ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, φ z = 0 := by
  rcases lt_or_ge b₁ a₁ with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  rw [setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_fst hφ hΦ hab]
  simp [hper]

/-- *The fundamental theorem of calculus in the second coordinate.* The integral of a continuous
partial derivative $`\varphi = \partial_2 \Phi` over the rectangle $`[a_1, b_1] \times [a_2, b_2]`
is the integral over $`[a_1, b_1]` of the difference of the values of {lean}`Φ` on the two
horizontal sides. -/
theorem setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_snd {Φ φ : ℝ × ℝ → E}
    (hφ : Continuous φ) (hΦ : ∀ s t, HasDerivAt (fun t ↦ Φ (s, t)) (φ (s, t)) t)
    (hab : a₂ ≤ b₂) :
    ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, φ z = ∫ s in Icc a₁ b₁, (Φ (s, b₂) - Φ (s, a₂)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hint : Integrable φ ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hφ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ s t)
      ((hφ.comp (Continuous.prodMk_right s)).intervalIntegrable _ _)]

/-- A derivative in the second coordinate of a function with equal values on the horizontal sides
$`\mathbb{R} \times \{a_2\}` and $`\mathbb{R} \times \{b_2\}` integrates to zero over the rectangle
$`[a_1, b_1] \times [a_2, b_2]`. -/
theorem setIntegral_rect_eq_zero_of_hasDerivAt_snd {Φ φ : ℝ × ℝ → E}
    (hφ : Continuous φ) (hΦ : ∀ s t, HasDerivAt (fun t ↦ Φ (s, t)) (φ (s, t)) t)
    (hper : ∀ s, Φ (s, b₂) = Φ (s, a₂)) : ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, φ z = 0 := by
  rcases lt_or_ge b₂ a₂ with hab | hab
  · simp [Icc_eq_empty_of_lt hab]
  rw [setIntegral_rect_eq_setIntegral_sub_of_hasDerivAt_snd hφ hΦ hab]
  simp [hper]

/-- A function continuous and nonnegative on a nondegenerate rectangle
$`[a_1, b_1] \times [a_2, b_2]`, with zero integral over it, vanishes on it. -/
theorem eqOn_zero_of_setIntegral_rect_eq_zero {f : ℝ × ℝ → ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂)
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) (hf0 : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, 0 ≤ f z)
    (hint : ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f z = 0) : EqOn f 0 (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  have hR : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) hf0)
    (hf.integrableOn_compact hR)).1 hint
  have hsub : Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ ⊆ Icc a₁ b₁ ×ˢ Icc a₂ b₂ :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU : EqOn f 0 (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hae)
      (isOpen_Ioo.prod isOpen_Ioo) (hf.mono hsub) continuousOn_const
  exact hU.of_subset_closure hf continuousOn_const hsub (by
    rw [closure_prod_eq, closure_Ioo h₁.ne, closure_Ioo h₂.ne])

omit [NormedSpace ℝ E] in
/-- A continuous function is integrable over every closed rectangle $`[a_1, b_1] \times [a_2, b_2]`.
-/
theorem _root_.Continuous.integrableOn_Icc_prod_Icc {f : ℝ × ℝ → E} (hf : Continuous f) :
    IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
  hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- A function of the first coordinate integrates over the rectangle $`[a_1, b_1] \times [a_2, b_2]`
to $`b_2 - a_2` times its integral over $`[a_1, b_1]`. -/
theorem setIntegral_Icc_prod_comp_fst (f : ℝ → E) (h₂ : a₂ ≤ b₂) :
    ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f z.1 = (b₂ - a₂) • ∫ s in Icc a₁ b₁, f s := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst]
  simp [h₂]

/-- *Enlarging a strip.* If {lean}`f` vanishes at every point whose first coordinate lies outside
$`[a_1, b_1]`, then its integrals over a wider strip
$`[c, d] \times I \supseteq [a_1, b_1] \times I` and over $`[a_1, b_1] \times I` agree. -/
theorem setIntegral_Icc_prod_eq_of_forall_fst_notMem_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure (ℝ × X)} {f : ℝ × X → E} {c d : ℝ} {I : Set X} (hI : MeasurableSet I)
    (hc : c ≤ a₁) (hd : b₁ ≤ d) (hf : ∀ z : ℝ × X, z.1 ∉ Icc a₁ b₁ → f z = 0) :
    ∫ z in Icc c d ×ˢ I, f z ∂μ = ∫ z in Icc a₁ b₁ ×ˢ I, f z ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Icc.prod hI)
    (prod_mono (Icc_subset_Icc hc hd) subset_rfl) fun z hz ↦ hf z fun h ↦ hz.2 ⟨h, hz.1.2⟩

/-- The translate by $`(L, 0)` of a point lies in the strip $`[c + L, d + L] \times I` exactly when
the point lies in $`[c, d] \times I`. -/
theorem preimage_add_fst_Icc_prod (c d L : ℝ) (I : Set ℝ) :
    (· + (L, 0) : ℝ × ℝ → ℝ × ℝ) ⁻¹' (Icc (c + L) (d + L) ×ˢ I) = Icc c d ×ˢ I := by
  ext z
  simp only [mem_preimage, mem_prod, mem_Icc, Prod.fst_add, Prod.snd_add, add_zero]
  constructor <;> rintro ⟨⟨h, h'⟩, h''⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h''⟩

/-- *Integrals over a translated strip.* The integral of {lean}`f` over the strip
$`[c + L, d + L] \times I` is the integral of its translate $`z \mapsto f (z + (L, 0))` over the
strip $`[c, d] \times I`. -/
theorem setIntegral_Icc_add_prod_eq (f : ℝ × ℝ → E) (c d L : ℝ) (I : Set ℝ) :
    ∫ z in Icc (c + L) (d + L) ×ˢ I, f z = ∫ z in Icc c d ×ˢ I, f (z + (L, 0)) := by
  rw [← (measurePreserving_add_right volume (L, 0)).setIntegral_preimage_emb
    (measurableEmbedding_addRight _) f, preimage_add_fst_Icc_prod]

/-- The reflection $`(s, t) \mapsto (-s, t)` of a point lies in the strip $`[-d, -c] \times I`
exactly when the point lies in $`[c, d] \times I`. -/
private theorem preimage_neg_fst_Icc_prod (c d : ℝ) (I : Set ℝ) :
    Prod.map Neg.neg id ⁻¹' (Icc (-d) (-c) ×ˢ I) = Icc c d ×ˢ I := by
  ext z
  simp only [mem_preimage, mem_prod, mem_Icc, Prod.map_fst, Prod.map_snd, id_eq]
  constructor <;> rintro ⟨⟨h, h'⟩, h''⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h''⟩

/-- The reflection $`(s, t) \mapsto (-s, t)` carries the rectangle with corners {lean}`(-b.1, a.2)`
and {lean}`(-a.1, b.2)` onto the rectangle with corners {lean}`a` and {lean}`b`. -/
theorem preimage_prodMap_neg_id_Icc (a b : ℝ × ℝ) :
    Prod.map Neg.neg id ⁻¹' Icc a b = Icc (-b.1, a.2) (-a.1, b.2) := by
  ext z
  simp only [mem_preimage, mem_Icc, Prod.le_def, Prod.map_fst, Prod.map_snd, id_eq]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> exact ⟨⟨by linarith, h₂⟩, by linarith, h₄⟩

/-- *Integrals under the reflection.* The reflection $`(s, t) \mapsto (-s, t)` preserves integrals:
the integral of {lean}`f` over a set {lean}`K` is the integral of {lean}`f` composed with the
reflection over the preimage of {lean}`K`. -/
theorem setIntegral_preimage_prodMap_neg_id (f : ℝ × ℝ → E) (K : Set (ℝ × ℝ)) :
    ∫ z in Prod.map Neg.neg id ⁻¹' K, f (Prod.map Neg.neg id z) = ∫ z in K, f z := by
  rw [← LinearIsometryEquiv.coe_negFst ℝ]
  exact (LinearIsometryEquiv.measurePreserving_negFst volume volume).setIntegral_preimage_emb
    (LinearIsometryEquiv.negFst ℝ ℝ ℝ).toHomeomorph.measurableEmbedding f K

/-- *Integrals over a reflected strip.* The integral of {lean}`f` over the strip
$`[-d, -c] \times I` is the integral of its reflection $`z \mapsto f(-z_1, z_2)` over the strip
$`[c, d] \times I`. -/
theorem setIntegral_Icc_neg_prod_eq (f : ℝ × ℝ → E) (c d : ℝ) (I : Set ℝ) :
    ∫ z in Icc (-d) (-c) ×ˢ I, f z = ∫ z in Icc c d ×ˢ I, f (-z.1, z.2) := by
  rw [← setIntegral_preimage_prodMap_neg_id f, preimage_neg_fst_Icc_prod]
  simp [Prod.map]

/-- *Integrals over a dilated rectangle.* For $`p, q > 0`, the integral of {lean}`f` over the
rectangle $`[p a_1, p b_1] \times [q a_2, q b_2]` is $`p q` times the integral of its dilation
$`z \mapsto f(p z_1, q z_2)` over the rectangle $`[a_1, b_1] \times [a_2, b_2]`. -/
theorem setIntegral_Icc_mul_prod_Icc_mul_eq (f : ℝ × ℝ → E) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) :
    ∫ z in Icc (p * a₁) (p * b₁) ×ˢ Icc (q * a₂) (q * b₂), f z =
      (p * q) • ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f (p * z.1, q * z.2) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (p • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (q • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : (L : ℝ × ℝ → ℝ × ℝ) = Prod.map (p * ·) (q * ·) := (rfl)
  have himage : L '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂) = Icc (p * a₁) (p * b₁) ×ˢ Icc (q * a₂) (q * b₂) := by
    rw [hL, prodMap_image_prod, image_mul_left_Icc' hp, image_mul_left_Icc' hq]
  have hinj : InjOn L (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := fun z _ w _ hzw ↦ by
    rw [hL] at hzw
    exact Prod.ext (mul_left_cancel₀ hp.ne' (congrArg Prod.fst hzw))
      (mul_left_cancel₀ hq.ne' (congrArg Prod.snd hzw))
  have hdet : |L.det| = p * q := by
    rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
    simp [L, abs_of_pos (mul_pos hp hq)]
  rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_Icc.prod measurableSet_Icc) (fun z _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj f,
    hdet, integral_smul, hL]
  simp only [Prod.map]

/-- *Comparison of integrals over a translated strip.* If {lean}`f` at the translate $`z + (L, 0)`
is pointwise bounded by $`M(z)` on the strip $`[c, d] \times I`, with {lean}`M` integrable on that
strip and {lean}`f` integrable on the translated strip $`[c + L, d + L] \times I`, then the integral
of {lean}`f` over the translated strip is at most the integral of {lean}`M` over the original one.
-/
theorem setIntegral_Icc_prod_le_of_comp_add_le {f M : ℝ × ℝ → ℝ} {c d L : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hfi : IntegrableOn f (Icc (c + L) (d + L) ×ˢ I))
    (hMi : IntegrableOn M (Icc c d ×ˢ I))
    (hfM : ∀ z ∈ Icc c d ×ˢ I, f (z + (L, 0)) ≤ M z) :
    ∫ z in Icc (c + L) (d + L) ×ˢ I, f z ≤ ∫ z in Icc c d ×ˢ I, M z := by
  rw [setIntegral_Icc_add_prod_eq]
  rw [← (measurePreserving_add_right volume (L, 0)).integrableOn_comp_preimage
    (measurableEmbedding_addRight _), preimage_add_fst_Icc_prod] at hfi
  exact setIntegral_mono_on hfi hMi (measurableSet_Icc.prod hI) hfM

/-- *Fubini on a product set: the slices are integrable.* If {lean}`f` is integrable over the
product $`s \times t` of two subsets of $`\mathbb{R}`, then its integrals over the vertical slices
$`\{r\} \times t` are integrable in $`r` over {lean}`s`. -/
theorem integrableOn_setIntegral_slice {f : ℝ × ℝ → E} {s t : Set ℝ}
    (hf : IntegrableOn f (s ×ˢ t)) :
    IntegrableOn (fun r ↦ ∫ τ in t, f (r, τ)) s := by
  have h : Integrable f ((volume.restrict s).prod (volume.restrict t)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hf
  exact h.integral_prod_left

/-- *Fubini on a product set.* If {lean}`f` is integrable over the product $`s \times t` of two
subsets of $`\mathbb{R}`, then the integral over {lean}`s` of its integrals over the vertical slices
$`\{r\} \times t` is its integral over $`s \times t`. -/
theorem setIntegral_setIntegral_slice_eq_setIntegral_rect {f : ℝ × ℝ → E} {s t : Set ℝ}
    (hf : IntegrableOn f (s ×ˢ t)) :
    ∫ r in s, ∫ τ in t, f (r, τ) = ∫ z in s ×ˢ t, f z := by
  rw [Measure.volume_eq_prod] at hf ⊢
  exact (setIntegral_prod f hf).symm

/-- *A slice of at most average integral.* If {lean}`f` is integrable over the rectangle
$`[a_1, b_1] \times [a_2, b_2]` with $`a_1 < b_1`, then some vertical segment
$`\{s\} \times [a_2, b_2]` with $`s \in [a_1, b_1]` carries at most the average:
$`(b_1 - a_1) \int_{[a_2, b_2]} f(s, t) dt \le \int_{[a_1, b_1] \times [a_2, b_2]} f`. -/
theorem exists_mem_Icc_mul_setIntegral_slice_le_setIntegral_rect {f : ℝ × ℝ → ℝ} (h₁ : a₁ < b₁)
    (hf : IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    ∃ s ∈ Icc a₁ b₁, (b₁ - a₁) * ∫ t in Icc a₂ b₂, f (s, t) ≤
      ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f z := by
  obtain ⟨s, hs, hle⟩ :=
    exists_le_setAverage (by simpa using h₁) (by simp) (integrableOn_setIntegral_slice hf)
  rw [setAverage_eq, Real.volume_real_Icc_of_le h₁.le, smul_eq_mul,
    setIntegral_setIntegral_slice_eq_setIntegral_rect hf] at hle
  exact ⟨s, hs, (le_inv_mul_iff₀ (sub_pos.2 h₁)).1 hle⟩

/-- *Integrating a slicewise inequality.* If {lean}`f` and {lean}`g` are integrable over the
rectangle $`[a_1, b_1] \times [a_2, b_2]` and, for every $`s \in [a_1, b_1]`, the integral of
$`f (s, \cdot)` over $`[a_2, b_2]` is at most {lean}`c` times that of $`g (s, \cdot)`, then the
integral of {lean}`f` over the rectangle is at most {lean}`c` times that of {lean}`g`. -/
theorem setIntegral_rect_le_mul_of_forall_setIntegral_le {f g : ℝ × ℝ → ℝ} {c : ℝ}
    (hf : IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) (hg : IntegrableOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (h : ∀ s ∈ Icc a₁ b₁, ∫ t in Icc a₂ b₂, f (s, t) ≤ c * ∫ t in Icc a₂ b₂, g (s, t)) :
    ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f z ≤ c * ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, g z := by
  rw [← setIntegral_setIntegral_slice_eq_setIntegral_rect hf,
    ← setIntegral_setIntegral_slice_eq_setIntegral_rect hg, ← integral_const_mul]
  exact setIntegral_mono_on (integrableOn_setIntegral_slice hf)
    ((integrableOn_setIntegral_slice hg).const_mul c) measurableSet_Icc h

/-- *Integrating a slicewise inequality, horizontal slices.* If {lean}`f` and {lean}`g` are
integrable over the rectangle $`[a_1, b_1] \times [a_2, b_2]` and, for every $`t \in [a_2, b_2]`,
the integral of $`f (\cdot, t)` over $`[a_1, b_1]` is at most {lean}`c` times that of
$`g (\cdot, t)`, then the integral of {lean}`f` over the rectangle is at most {lean}`c` times that
of {lean}`g`. -/
theorem setIntegral_rect_le_mul_of_forall_setIntegral_le_symm {f g : ℝ × ℝ → ℝ} {c : ℝ}
    (hf : IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) (hg : IntegrableOn g (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (h : ∀ t ∈ Icc a₂ b₂, ∫ s in Icc a₁ b₁, f (s, t) ≤ c * ∫ s in Icc a₁ b₁, g (s, t)) :
    ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f z ≤ c * ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, g z := by
  -- Fubini, integrating first over the horizontal segments and then in `t`.
  have hprod {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
      Integrable k ((volume.restrict (Icc a₁ b₁)).prod (volume.restrict (Icc a₂ b₂))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hk
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (hprod hf),
    integral_prod_symm _ (hprod hg), ← integral_const_mul]
  exact setIntegral_mono_on (hprod hf).integral_prod_right
    ((hprod hg).integral_prod_right.const_mul c) measurableSet_Icc h

/-- *The integrated curvature bound of a monotone profile.* Let {lean}`β` be a monotone $`C^1`
profile and {lean}`f` a function continuous on $`[a_1, b_1] \times [a_2, b_2]` with $`-B(t) \le f`
there, for a function {lean}`B` integrable on $`[a_2, b_2]`. Then
$`-(\beta(b_1) - \beta(a_1)) \int B \le \iint \beta'(s) f(s, t)`. Applied to
$`f = (H_1 - H_0)(t, u)` with $`H_0 - H_1 \le B`, this bounds the curvature term
$`-\iint \partial_s H` of a linear homotopy $`H = H_0 + \beta(s) (H_1 - H_0)` along a map $`u`. -/
theorem neg_mul_setIntegral_le_setIntegral_deriv_mul {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hβm : Monotone β) (hab : a₁ ≤ b₁) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) {B : ℝ → ℝ} (hB : IntegrableOn B (Icc a₂ b₂))
    (hfB : ∀ z ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, -B z.2 ≤ f z) :
    -((β b₁ - β a₁) * ∫ t in Icc a₂ b₂, B t) ≤
      ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, deriv β z.1 * f z := by
  have hβ' : Continuous (deriv β) := hβ.continuous_deriv le_rfl
  have hfi : IntegrableOn (fun z : ℝ × ℝ ↦ deriv β z.1 * f z) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    ((hβ'.comp continuous_fst).continuousOn.mul hf).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hgi : IntegrableOn (fun z : ℝ × ℝ ↦ deriv β z.1 * B z.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
    rw [IntegrableOn, hvol, ← Measure.prod_restrict]
    exact hβ'.continuousOn.integrableOn_Icc.mul_prod hB
  have hle : ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, -(deriv β z.1 * B z.2) ≤
      ∫ z in Icc a₁ b₁ ×ˢ Icc a₂ b₂, deriv β z.1 * f z :=
    setIntegral_mono_on hgi.neg hfi (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦ by
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (hfB z hz) hβm.deriv_nonneg
  have hftc : ∫ s in Icc a₁ b₁, deriv β s = β b₁ - β a₁ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hβ.differentiable one_ne_zero x)
        (hβ'.intervalIntegrable _ _)]
  rwa [integral_neg, hvol, setIntegral_prod_mul (deriv β) B, ← hvol, hftc] at hle

/-! ### Periodicity in the second coordinate -/

/-- For a function invariant under translation by $`(0, k)`, the integrals over the strips
$`\mathbb{R} \times [k, k + 1]` and $`\mathbb{R} \times [0, 1]` agree. -/
theorem setLIntegral_univ_prod_Icc_add_one_eq {g : ℝ × ℝ → ℝ≥0∞} (k : ℝ)
    (hg : ∀ z, g (z + ((0 : ℝ), k)) = g z) :
    ∫⁻ z in univ ×ˢ Icc k (k + 1), g z = ∫⁻ z in univ ×ˢ Icc 0 1, g z := by
  have hφ := measurePreserving_add_right (volume : Measure (ℝ × ℝ)) ((0 : ℝ), k)
  have hpre : (· + ((0 : ℝ), k)) ⁻¹' (univ ×ˢ Icc k (k + 1)) = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨s, t⟩
    simp only [mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_univ, mem_Icc, true_and]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [← hφ.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) g, hpre]
  simp only [hg]

/-- For a measurable function of period one in $`t`, the integrals over the strips
$`\mathbb{R} \times [c, c + 1]` and $`\mathbb{R} \times [0, 1]` agree, for every real {lean}`c`. -/
theorem setLIntegral_univ_prod_Icc_add_one_eq_of_periodic {g : ℝ × ℝ → ℝ≥0∞} (hgm : Measurable g)
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) (c : ℝ) :
    ∫⁻ z in univ ×ˢ Icc c (c + 1), g z = ∫⁻ z in univ ×ˢ Icc 0 1, g z := by
  -- By Tonelli, both integrals are integrals over `s` of the integrals of the `1`-periodic slices
  -- `t ↦ g (s, t)` over a period, which are their integrals over the circle `ℝ ⧸ ℤ`.
  have hgp (s : ℝ) : Function.Periodic (fun t ↦ g (s, t)) 1 := hg s
  have key (a : ℝ) : ∫⁻ z in univ ×ˢ Icc a (a + 1), g z =
      ∫⁻ s, ∫⁻ x : UnitAddCircle, (hgp s).lift x := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hgm.aemeasurable]
    refine lintegral_congr fun s ↦ ?_
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, ← UnitAddCircle.lintegral_preimage a]
    simp only [Function.Periodic.lift_coe]
  rw [key c]
  simpa using (key 0).symm

/-- For a function of period one in $`t`, the integral over $`\mathbb{R} \times [-1, 2]` is at most
three times the integral over the strip $`\mathbb{R} \times [0, 1]`. -/
theorem setLIntegral_univ_prod_Icc_neg_one_two_le {g : ℝ × ℝ → ℝ≥0∞}
    (hg : ∀ s t, g (s, t + 1) = g (s, t)) :
    ∫⁻ z in univ ×ˢ Icc (-1) 2, g z ≤ 3 * ∫⁻ z in univ ×ˢ Icc 0 1, g z := by
  have h₁ : ∀ z, g (z + ((0 : ℝ), (1 : ℝ))) = g z := fun ⟨s, t⟩ ↦ by simpa using hg s t
  have hm₁ : ∀ z, g (z + ((0 : ℝ), (-1 : ℝ))) = g z := fun ⟨s, t⟩ ↦ by
    simpa [sub_eq_add_neg] using (hg s (t - 1)).symm
  have hU : (univ : Set ℝ) ×ˢ Icc (-1 : ℝ) 2 ⊆ ((univ : Set ℝ) ×ˢ Icc (-1) (-1 + 1)) ∪
      ((univ : Set ℝ) ×ˢ Icc 0 1) ∪ ((univ : Set ℝ) ×ˢ Icc 1 (1 + 1)) := by
    rintro ⟨s, t⟩ ⟨-, ht₁, ht₂⟩
    simp only [mem_union, mem_prod, mem_univ, mem_Icc, true_and]
    by_cases h0 : t ≤ 0
    · exact Or.inl (Or.inl ⟨ht₁, by linarith⟩)
    · by_cases h1 : t ≤ 1
      · exact Or.inl (Or.inr ⟨by linarith, h1⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
  calc ∫⁻ z in univ ×ˢ Icc (-1) 2, g z
      ≤ ∫⁻ z in ((univ : Set ℝ) ×ˢ Icc (-1) (-1 + 1)) ∪ ((univ : Set ℝ) ×ˢ Icc 0 1) ∪
          ((univ : Set ℝ) ×ˢ Icc 1 (1 + 1)), g z :=
        lintegral_mono_set hU
    _ ≤ (∫⁻ z in univ ×ˢ Icc (-1) (-1 + 1), g z) + (∫⁻ z in univ ×ˢ Icc 0 1, g z) +
          ∫⁻ z in univ ×ˢ Icc 1 (1 + 1), g z :=
        (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ = 3 * ∫⁻ z in univ ×ˢ Icc 0 1, g z := by
        rw [setLIntegral_univ_prod_Icc_add_one_eq _ hm₁, setLIntegral_univ_prod_Icc_add_one_eq _ h₁]
        ring

/-- For a function of period one in $`t` and $`1 \le p < \infty`, the $`L^p` norm over
$`\mathbb{R} \times [-1, 2]` is at most three times the $`L^p` norm over the strip
$`\mathbb{R} \times [0, 1]`. -/
theorem eLpNorm_restrict_univ_prod_Icc_neg_one_two_le {F : Type*} [NormedAddCommGroup F]
    {f : ℝ × ℝ → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    (hfm : AEStronglyMeasurable f volume) (hf : ∀ s t, f (s, t + 1) = f (s, t)) :
    eLpNorm f p (volume.restrict (univ ×ˢ Icc (-1) 2)) ≤
      3 * eLpNorm f p (volume.restrict (univ ×ˢ Icc 0 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  have hexp : 0 ≤ 1 / p.toReal := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfm.restrict,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hfm.restrict]
  have h := setLIntegral_univ_prod_Icc_neg_one_two_le (g := fun z ↦ ‖f z‖ₑ ^ p.toReal)
    fun s t ↦ by simp only [hf]
  calc (∫⁻ z in univ ×ˢ Icc (-1) 2, ‖f z‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (3 * ∫⁻ z in univ ×ˢ Icc 0 1, ‖f z‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow h hexp
    _ = 3 ^ (1 / p.toReal) * (∫⁻ z in univ ×ˢ Icc 0 1, ‖f z‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.mul_rpow_of_nonneg _ _ hexp
    _ ≤ 3 * (∫⁻ z in univ ×ˢ Icc 0 1, ‖f z‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
        gcongr
        calc (3 : ℝ≥0∞) ^ (1 / p.toReal) ≤ 3 ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
                ((div_le_one (by linarith)).2 hp1)
          _ = 3 := ENNReal.rpow_one 3

omit [NormedSpace ℝ E] in
/-- A continuous function $`\xi : \mathbb{R} \times \mathbb{R} \to E` of period one in the second
coordinate whose $`L^2` norm vanishes on every rectangle $`[-R, R] \times [0, 1]` is zero. -/
theorem eq_zero_of_forall_setIntegral_rect_norm_sq_eq_zero {ξ : ℝ × ℝ → E} (hξ : Continuous ξ)
    (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (h : ∀ R, 0 < R → ∫ z in Icc (-R) R ×ˢ Icc (0 : ℝ) 1, ‖ξ z‖ ^ 2 = 0) : ξ = 0 := by
  -- Periodicity in `t` moves every point into a rectangle `[-R, R] × [0, 1]`, where `‖ξ‖²`
  -- vanishes.
  funext z
  obtain ⟨s, t⟩ := z
  have hst := (show Function.Periodic (fun t ↦ ξ (s, t)) 1 from fun t ↦ hper s t).sub_int_mul_eq
    (x := t) ⌊t⌋
  rw [mul_one] at hst
  rw [Pi.zero_apply, ← hst, ← norm_eq_zero, ← sq_eq_zero_iff]
  have hR : (0 : ℝ) < |s| + 1 := by positivity
  refine eqOn_zero_of_setIntegral_rect_eq_zero (by linarith) zero_lt_one (by fun_prop)
    (fun z _ ↦ sq_nonneg ‖ξ z‖) (h _ hR) ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [neg_abs_le s]
  · linarith [le_abs_self s]
  · exact sub_nonneg.2 (Int.floor_le t)
  · linarith [Int.lt_floor_add_one t]

end TauCeti

end
