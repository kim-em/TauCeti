/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.GiryMonad

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.Disintegration.Basic
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.RandomMeasure.AeEq
import TauCeti.Probability.RandomMeasure.Intensity
import scripts.DocRoles

set_option doc.verso true

/-!
# Level occupation measures and almost-everywhere uniqueness

A family of measures $`L : \beta \to \operatorname{Measure}(\alpha)` is a family of _level
occupation measures_ of a map $`g : \alpha \to \beta` disintegrating a measure $`\mu` on $`\alpha`
with respect to a base measure $`\nu` on $`\beta`
($`\operatorname{IsLevelOccupation}(g, \mu, \nu, L)`) when:

1. each $`L(a)` is carried by the level set $`\{s \mid g(s) = a\}`, i.e.
   $`L(a)(\{s \mid g(s) \ne a\}) = 0`;
2. for every measurable {forward_lean (ns := TauCeti)}`A : Set α`, the map $`a \mapsto L a A` is
   measurable; and
3. for every measurable {forward_lean (ns := TauCeti)}`A : Set α`,
   $`\mu(A) = \int L(a)(A) \, d\nu(a)`.

This is the measure-theoretic formulation of level occupation measures along a coding function
(Duquesne–Le Gall, _Random Trees, Lévy Processes and Spatial Branching Processes_, Proposition 1.3.3
and (1.25); Duquesne–Le Gall, _Probabilistic and fractal aspects of Lévy trees_, Theorem 4.2 and
(29)), where $`\alpha = [0, 1]`, $`\beta = \mathbb{R}`, $`\mu = c \cdot \operatorname{volume}`, and
$`\nu = \operatorname{volume}`.

## Main definitions

* $`\operatorname{IsLevelOccupation}(g, \mu, \nu, L)`: $`L` is a family of level occupation measures
  of $`g` disintegrating $`\mu` with respect to $`\nu`.

## Main results

* {forward}`TauCeti.isLevelOccupation_iff`: defining restatement of
  {forward (full := TauCeti.IsLevelOccupation)}`IsLevelOccupation`.
* {forward}`TauCeti.IsLevelOccupation.measurable` and {forward}`TauCeti.IsLevelOccupation.eq_bind`:
  $`L` is measurable and $`\mu = \operatorname{bind}(\nu, L)`.
* {forward}`TauCeti.IsLevelOccupation.ae_eq_level`: $`g(s) = a` for $`L(a)`-almost every $`s`.
* {forward}`TauCeti.IsLevelOccupation.lintegral_eq`,
  {forward}`TauCeti.IsLevelOccupation.lintegral_comp_eq_of_aemeasurable`, and
  {forward}`TauCeti.IsLevelOccupation.lintegral_comp_eq`: the occupation / disintegration formulas
  for $`\mathbb{R}\ge0\infty`-valued integrands.
* {forward}`TauCeti.IsLevelOccupation.ae_apply_congr`,
  {forward}`TauCeti.IsLevelOccupation.aemeasurable_apply`, and
  {forward}`TauCeti.IsLevelOccupation.measure_eq_lintegral_of_nullMeasurableSet`: almost-everywhere
  congruence, a.e. measurability, and integration on $`\mu`-null-measurable sets.
* {forward}`TauCeti.IsLevelOccupation.setLIntegral_eq`:
  $`\int_B L(a)(A) \, d\nu(a) = \mu(A \cap g^{-1}(B))`.
* {forward}`TauCeti.IsLevelOccupation.map`: pushing forward $`L` and $`\mu` along a measurable map
  $`p` with $`g = h \circ p` yields level occupation measures of $`h` (on a coded tree,
  $`\ell^a = p_* L^a` and $`m = \int \ell^a \, da`).
* {forward}`TauCeti.IsLevelOccupation.ae_eq_apply_of_ne_top` and
  {forward}`TauCeti.IsLevelOccupation.ae_eq_apply`: almost-everywhere uniqueness on a single
  $`\mu`-null-measurable set.
* {forward}`TauCeti.IsLevelOccupation.ae_eq`: when $`\alpha` is countably generated, $`\mu` is
  σ-finite, and $`g` is $`\mu`-a.e. measurable, any two families of level occupation measures agree
  $`\nu`-almost everywhere (no σ-finiteness assumption on $`\nu` is needed).

## References

* T. Duquesne and J.-F. Le Gall, _Random Trees, Lévy Processes and Spatial Branching Processes_,
  Astérisque 281 (2002), Proposition 1.3.3 and (1.25).
* T. Duquesne and J.-F. Le Gall, _Probabilistic and fractal aspects of Lévy trees_,
  Probab. Theory Related Fields 131 (2005), 553–603, Theorem 4.2 and (29).
-/

public section

open MeasureTheory MeasurableSpace Set
open scoped ENNReal

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- A family {lean}`L : β → Measure α` of level occupation measures of $`g : \alpha \to \beta`
disintegrating {lean}`μ` with respect to {lean}`ν`: each $`L(a)` is carried by
$`\{s \mid g(s) = a\}`, $`a \mapsto L a A` is measurable for every measurable $`A`, and
$`\mu(A) = \int L(a)(A) \, d\nu(a)`. -/
structure IsLevelOccupation (g : α → β) (μ : Measure α) (ν : Measure β)
    (L : β → Measure α) : Prop where
  /-- Each {lean}`L a` gives zero measure to the complement of the level set {lean}`{s | g s = a}`.
-/
  measure_ne_eq_zero : ∀ a : β, L a {s | g s ≠ a} = 0
  /-- Evaluation at every measurable set is measurable in the level parameter. -/
  measurable_apply : ∀ A : Set α, MeasurableSet A → Measurable fun a ↦ L a A
  /-- Integrating $`L(a)(A)` over {lean}`ν` recovers {lean}`μ A` for every measurable set {lean}`A`.
-/
  measure_eq_lintegral : ∀ A : Set α, MeasurableSet A → μ A = ∫⁻ a, L a A ∂ν

/-- Defining restatement of {name}`IsLevelOccupation`. -/
theorem isLevelOccupation_iff {g : α → β} {μ : Measure α} {ν : Measure β} {L : β → Measure α} :
    IsLevelOccupation g μ ν L ↔
      (∀ a : β, L a {s | g s ≠ a} = 0) ∧
      ∀ A : Set α, MeasurableSet A →
        Measurable (fun a ↦ L a A) ∧ μ A = ∫⁻ a, L a A ∂ν :=
  ⟨fun h ↦ ⟨h.measure_ne_eq_zero, fun A hA ↦
      ⟨h.measurable_apply A hA, h.measure_eq_lintegral A hA⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun A hA ↦ (h2 A hA).1, fun A hA ↦ (h2 A hA).2⟩⟩

namespace IsLevelOccupation

variable {g : α → β} {μ : Measure α} {ν : Measure β} {L L' : β → Measure α}

/-- A family of level occupation measures is measurable into {lean}`Measure α`. -/
theorem measurable (hL : IsLevelOccupation g μ ν L) : Measurable L :=
  Measure.measurable_of_measurable_coe L hL.measurable_apply

/-- The disintegrated measure {lean}`μ` is the Giry monad bind {lean}`ν.bind L`. -/
theorem eq_bind (hL : IsLevelOccupation g μ ν L) : μ = ν.bind L :=
  Measure.ext fun A hA ↦ by
    rw [Measure.bind_apply hA hL.measurable.aemeasurable, hL.measure_eq_lintegral A hA]

/-- The occupation formula for {lean}`μ`-a.e. measurable $`\mathbb{R}\ge0\infty`-valued functions:
integrating {lean}`f` against {lean}`μ` is the {lean}`ν`-integral of its level integrals against
$`L(a)`. -/
theorem lintegral_eq (hL : IsLevelOccupation g μ ν L) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ s, f s ∂μ = ∫⁻ a, ∫⁻ s, f s ∂L a ∂ν := by
  rw [hL.eq_bind]
  exact Measure.lintegral_bind hL.measurable.aemeasurable (hL.eq_bind ▸ hf)

/-- Each level occupation measure {lean}`L a` is carried by the level set {lean}`{s | g s = a}`:
$`g(s) = a` for {lean}`L a`-almost every $`s`. -/
theorem ae_eq_level (hL : IsLevelOccupation g μ ν L) (a : β) : ∀ᵐ s ∂L a, g s = a :=
  ae_iff.2 (hL.measure_ne_eq_zero a)

/-- Disintegration formula for $`F : \beta \times \alpha \to \mathbb{R}\ge0\infty` whose restriction
{lean}`fun s ↦ F (g s, s)` is {lean}`μ`-a.e. measurable: because each $`L(a)` is carried by
$`\{s \mid g(s) = a\}`, {lean}`∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν`. -/
theorem lintegral_comp_eq_of_aemeasurable (hL : IsLevelOccupation g μ ν L)
    {F : β × α → ℝ≥0∞} (hF : AEMeasurable (fun s ↦ F (g s, s)) μ) :
    ∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν := by
  rw [hL.lintegral_eq hF]
  refine lintegral_congr fun a ↦ lintegral_congr_ae ?_
  filter_upwards [hL.ae_eq_level a] with s hs
  rw [hs]

/-- Disintegration formula for joint measurable functions
$`F : \beta \times \alpha \to \mathbb{R}\ge0\infty`: because each $`L(a)` is carried by
$`\{s \mid g(s) = a\}`, {lean}`∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν`. -/
theorem lintegral_comp_eq (hL : IsLevelOccupation g μ ν L) (hg : AEMeasurable g μ)
    {F : β × α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν :=
  hL.lintegral_comp_eq_of_aemeasurable
    (hF.comp_aemeasurable (hg.prodMk measurable_id.aemeasurable))

/-- If {lean}`A =ᵐ[μ] A'`, then $`L(a)(A) = L(a)(A')` for {lean}`ν`-almost every $`a`. -/
theorem ae_apply_congr (hL : IsLevelOccupation g μ ν L) {A A' : Set α} (hAA' : A =ᵐ[μ] A') :
    ∀ᵐ a ∂ν, L a A = L a A' := by
  filter_upwards [Measure.ae_ae_of_ae_bind hL.measurable.aemeasurable
    (hL.eq_bind ▸ hAA')] with a ha
  exact measure_congr ha

/-- For every {lean}`μ`-null-measurable set {lean}`A`, $`a \mapsto L a A` is {lean}`ν`-a.e.
measurable. -/
theorem aemeasurable_apply (hL : IsLevelOccupation g μ ν L) {A : Set α}
    (hA : NullMeasurableSet A μ) :
    AEMeasurable (fun a ↦ L a A) ν := by
  obtain ⟨A', hA', hAA'⟩ := hA
  exact (hL.measurable_apply A' hA').aemeasurable.congr (hL.ae_apply_congr hAA'.symm)

/-- Integrating $`L(a)(A)` over {lean}`ν` recovers {lean}`μ A` for every {lean}`μ`-null-measurable
set {lean}`A`. -/
theorem measure_eq_lintegral_of_nullMeasurableSet (hL : IsLevelOccupation g μ ν L) {A : Set α}
    (hA : NullMeasurableSet A μ) :
    μ A = ∫⁻ a, L a A ∂ν :=
  hL.eq_bind ▸ Measure.bind_apply₀ (hL.eq_bind ▸ hA) hL.measurable.aemeasurable

private lemma setLIntegral_eq_of_measurableSet (hL : IsLevelOccupation g μ ν L)
    (hg : AEMeasurable g μ) {A : Set α} (hA : MeasurableSet A) {B : Set β} (hB : MeasurableSet B) :
    ∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B) := by
  calc
    ∫⁻ a in B, L a A ∂ν
        = ∫⁻ a in B, ∫⁻ s, A.indicator 1 s ∂L a ∂ν := by simp_rw [lintegral_indicator_one hA]
    _ = ∫⁻ s in g ⁻¹' B, A.indicator 1 s ∂μ :=
        (TauCeti.setLIntegral_preimage_eq_of_disintegration
          (fun _ hF ↦ hL.lintegral_comp_eq hg hF) hB (hg.nullMeasurableSet_preimage hB)
          (measurable_one.indicator hA)).symm
    _ = μ (A ∩ g ⁻¹' B) := by rw [lintegral_indicator_one hA, Measure.restrict_apply hA]

/-- Integrating $`L(a)(A)` over a measurable set {lean}`B` of levels gives {lean}`μ (A ∩ g ⁻¹' B)`.
-/
theorem setLIntegral_eq (hL : IsLevelOccupation g μ ν L) (hg : AEMeasurable g μ)
    {A : Set α} (hA : NullMeasurableSet A μ) {B : Set β} (hB : MeasurableSet B) :
    ∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B) := by
  obtain ⟨A', hA', hAA'⟩ := hA
  calc
    ∫⁻ a in B, L a A ∂ν = ∫⁻ a in B, L a A' ∂ν :=
        lintegral_congr_ae (ae_restrict_of_ae (hL.ae_apply_congr hAA'))
    _ = μ (A' ∩ g ⁻¹' B) := hL.setLIntegral_eq_of_measurableSet hg hA' hB
    _ = μ (A ∩ g ⁻¹' B) := measure_congr (hAA'.symm.inter Filter.EventuallyEqSet.rfl)

/-- If {lean}`μ A ≠ ⊤`, then $`L a A < \top` for {lean}`ν`-almost every $`a`. -/
theorem ae_lt_top (hL : IsLevelOccupation g μ ν L) {A : Set α} (hμA : μ A ≠ ⊤) :
    ∀ᵐ a ∂ν, L a A < ⊤ := by
  have h := Measure.ae_forall_measure_lt_top_of_bind (ι := Unit) (s := fun _ ↦ A)
    hL.measurable.aemeasurable (fun _ ↦ hL.eq_bind ▸ hμA.lt_top)
  filter_upwards [h] with a ha
  exact ha ()

/-- If {lean}`μ` is a finite measure, then $`L(a)` is a finite measure for {lean}`ν`-almost every
$`a`. -/
theorem ae_isFiniteMeasure (hL : IsLevelOccupation g μ ν L) [IsFiniteMeasure μ] :
    ∀ᵐ a ∂ν, IsFiniteMeasure (L a) := by
  filter_upwards [hL.ae_lt_top (measure_ne_top μ univ)] with a ha
  exact ⟨ha⟩

/-- Pushing forward a level occupation family along a measurable map $`p : \alpha \to \gamma` such
that $`g = h \circ p` and each level-set complement $`\{y \mid h(y) \ne a\}` is measurable yields a
level occupation family for {lean}`h` disintegrating {lean}`μ.map p`. -/
theorem map (hL : IsLevelOccupation g μ ν L) {p : α → γ} (hp : Measurable p)
    {h : γ → β} (hcomp : ∀ s, h (p s) = g s) (hlevel : ∀ a : β, MeasurableSet {y | h y ≠ a}) :
    IsLevelOccupation h (μ.map p) ν (fun a ↦ (L a).map p) where
  measure_ne_eq_zero a := by
    rw [Measure.map_apply hp (hlevel a)]
    simpa only [preimage_ofPred_eq, hcomp] using hL.measure_ne_eq_zero a
  measurable_apply B hB := by
    simpa only [Measure.map_apply hp hB] using hL.measurable_apply (p ⁻¹' B) (hp hB)
  measure_eq_lintegral B hB := by
    simp only [Measure.map_apply hp hB]
    exact hL.measure_eq_lintegral (p ⁻¹' B) (hp hB)

/-- Scaling a level occupation family by $`c : \mathbb{R}\ge0\infty` scales the disintegrated
measure by {lean}`c`. -/
theorem smul (hL : IsLevelOccupation g μ ν L) (c : ℝ≥0∞) :
    IsLevelOccupation g (c • μ) ν (fun a ↦ c • L a) where
  measure_ne_eq_zero a := by
    simp [hL.measure_ne_eq_zero a]
  measurable_apply A hA := by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
      (hL.measurable_apply A hA).const_mul c
  measure_eq_lintegral A hA := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hL.measure_eq_lintegral A hA, lintegral_const_mul c (hL.measurable_apply A hA)]

/-- On any {lean}`μ`-null-measurable set {lean}`A` with {lean}`μ A ≠ ⊤`, two level occupation
families of a {lean}`μ`-a.e. measurable map {lean}`g` agree {lean}`ν`-almost everywhere (with no
σ-finiteness assumption on {lean}`ν`). -/
theorem ae_eq_apply_of_ne_top (hL : IsLevelOccupation g μ ν L) (hL' : IsLevelOccupation g μ ν L')
    (hg : AEMeasurable g μ) {A : Set α} (hA : NullMeasurableSet A μ) (hμA : μ A ≠ ⊤) :
    ∀ᵐ a ∂ν, L a A = L' a A := by
  refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq
    (hL.aemeasurable_apply hA) (hL'.aemeasurable_apply hA)
    (hL.measure_eq_lintegral_of_nullMeasurableSet hA ▸ hμA)
    (hL'.measure_eq_lintegral_of_nullMeasurableSet hA ▸ hμA) fun B hB _ ↦ ?_
  rw [hL.setLIntegral_eq hg hA hB, hL'.setLIntegral_eq hg hA hB]

/-- When {lean}`ν` is σ-finite, two level occupation families of a {lean}`μ`-a.e. measurable map
{lean}`g` agree {lean}`ν`-almost everywhere on every {lean}`μ`-null-measurable set {lean}`A`,
without assuming {lean}`μ A ≠ ⊤`. -/
theorem ae_eq_apply [SigmaFinite ν] (hL : IsLevelOccupation g μ ν L)
    (hL' : IsLevelOccupation g μ ν L') (hg : AEMeasurable g μ) {A : Set α}
    (hA : NullMeasurableSet A μ) :
    ∀ᵐ a ∂ν, L a A = L' a A := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hL.aemeasurable_apply hA) (hL'.aemeasurable_apply hA) fun B hB _ ↦ ?_
  rw [hL.setLIntegral_eq hg hA hB, hL'.setLIntegral_eq hg hA hB]

/-- *Uniqueness at almost every level*: when {lean}`α` is countably generated, {lean}`μ` is
σ-finite, and {lean}`g` is {lean}`μ`-a.e. measurable, any two families of level occupation measures
of {lean}`g` disintegrating {lean}`μ` with respect to {lean}`ν` agree {lean}`ν`-almost everywhere.
No σ-finiteness assumption on {lean}`ν` is needed. -/
theorem ae_eq [CountablyGenerated α] [SigmaFinite μ] (hL : IsLevelOccupation g μ ν L)
    (hL' : IsLevelOccupation g μ ν L') (hg : AEMeasurable g μ) :
    ∀ᵐ a ∂ν, L a = L' a := by
  have : SigmaFinite (Measure.intensity ν L) := by
    rw [Measure.intensity_def, ← hL.eq_bind]; infer_instance
  obtain ⟨C, hCm, hCd, hCcov, hCfin, hCae⟩ :=
    Measure.exists_partition_intensity_ne_top (P := ν) hL.measurable.aemeasurable
  refine Measure.ae_eq_of_forall_ae_eq_of_cover hCm hCcov (ae_all_iff.mp hCae) fun A hA ↦ ?_
  have hae_part : ∀ᵐ a ∂ν, ∀ n, L a (A ∩ C n) = L' a (A ∩ C n) := by
    rw [ae_all_iff]
    intro n
    refine hL.ae_eq_apply_of_ne_top hL' hg (hA.inter (hCm n)).nullMeasurableSet ?_
    have hμC : μ (C n) ≠ ⊤ := by rw [hL.eq_bind, ← Measure.intensity_def]; exact hCfin n
    exact ne_top_of_le_ne_top hμC (measure_mono inter_subset_right)
  filter_upwards [hae_part] with a ha
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ C n) :=
    fun i j hij ↦ (hCd hij).mono inter_subset_right inter_subset_right
  have hunion : ⋃ n, A ∩ C n = A := by rw [← inter_iUnion, hCcov, inter_univ]
  rw [← hunion, measure_iUnion hdisj fun n ↦ hA.inter (hCm n),
    measure_iUnion hdisj fun n ↦ hA.inter (hCm n)]
  exact tsum_congr ha

end IsLevelOccupation

end TauCeti
