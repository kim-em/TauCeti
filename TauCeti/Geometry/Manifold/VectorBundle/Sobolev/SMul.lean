/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a smooth function on Sobolev sections

Let $`M` be a smooth manifold without boundary modelled on a finite-dimensional real inner product
space $`E`, let $`V \to M` be a real vector bundle with finite-dimensional model fibre $`F`, and let
$`A` be a finite bundle atlas. For a smooth function $`\varphi : M \to \mathbb{R}`, multiplication
by $`\varphi` is a continuous linear endomorphism of the Sobolev space $`W^{k,p}(V)` of
{name}`TauCeti.SobolevSection`, for every order $`k` and every $`1 \le p \le \infty`
({forward}`TauCeti.SobolevSection.contMDiffSMulL`).

The construction is carried out for general chart data $`C` of type {name}`TauCeti.SectionChartData`
$`E\ F\ S` ({forward}`TauCeti.SectionChartData.contDiffOnSMulL`): if the closure of the image of
chart $`i` is compact and contained in a set $`U i` of unique differentiability on which $`\psi i`
is smooth, each component of a tuple in chart $`i` is multiplied by $`\psi i` using
{name}`TauCeti.Wkp.contDiffOnSMulL`, and the product tuple consists of the components of a section
as soon as multiplying the readings of sections by $`\psi` gives the readings of a section. The same
construction serves bases with boundary.

For a finite bundle atlas, $`\varphi` is read in chart $`i` as
$`\varphi \circ (\operatorname{chart} i)^{-1}`, which is smooth on the chart target. This open set
contains the compact closure of the chart image $`\operatorname{image}_A(i)`. Since the bundle
charts are fibrewise linear, multiplying the components of a section $`s` gives the components of
the section $`x \mapsto \varphi x \cdot s x`
({forward}`TauCeti.SobolevSection.chartValueL_contMDiffSMulL_ae_coord`).

## Main definitions

* {forward}`TauCeti.SectionChartData.contDiffOnSMulL`: chartwise multiplication by smooth functions
  on the Sobolev sections of chart data.
* {forward}`TauCeti.SobolevSection.contMDiffSMulL`: multiplication by a smooth function as a
  continuous $`\mathbb{R}`-linear map $`W^{k,p}(V) \to W^{k,p}(V)`.

## Main results

* {forward}`TauCeti.SectionChartData.contDiffOnSMulL_apply`,
  {forward}`TauCeti.SectionChartData.eq_contDiffOnSMulL_iff`,
  {forward}`TauCeti.SectionChartData.chartValueL_contDiffOnSMulL_ae`: the components and chart data
  of a chartwise product, and its characterization by its components.
* {forward}`TauCeti.SectionChartData.contDiffOnSMulL_const`,
  {forward}`TauCeti.SectionChartData.contDiffOnSMulL_add`,
  {forward}`TauCeti.SectionChartData.contDiffOnSMulL_mul`,
  {forward}`TauCeti.SectionChartData.lowerOrderL_contDiffOnSMulL`: constants, additivity and
  multiplicativity in the multiplier, and compatibility with lowering the order.
* {forward}`TauCeti.SectionChartData.contDiffOnSMulL_finsetSum`,
  {forward}`TauCeti.SectionChartData.sum_contDiffOnSMulL_eq_self_of_sum_eq_one`: additivity over
  finite sums of multipliers; multipliers summing to $`1` decompose every Sobolev section.
* {forward}`TauCeti.SobolevSection.contMDiffSMulL_apply`: in chart $`i`, each component of
  $`\varphi \cdot w` is the corresponding component of $`w` multiplied by
  $`\varphi \circ (\operatorname{chart} i)^{-1}` using {name}`TauCeti.Wkp.contDiffOnSMulL`.
* {forward}`TauCeti.SobolevSection.value_contMDiffSMulL_ae`,
  {forward}`TauCeti.SobolevSection.chartValueL_contMDiffSMulL_ae`: the components and the chart data
  of $`\varphi \cdot w` are those of $`w` multiplied by $`\varphi` read in the chart.
* {forward}`TauCeti.SobolevSection.eq_contMDiffSMulL_iff`: $`\varphi \cdot w` is characterized by
  its components.
* {forward}`TauCeti.SobolevSection.chartValueL_contMDiffSMulL_ae_coord`: if $`w` consists of the
  components of a section $`s`, then $`\varphi \cdot w` consists of the components of
  $`x \mapsto \varphi x \cdot s x`.
* {forward}`TauCeti.SobolevSection.contMDiffSMulL_const`,
  {forward}`TauCeti.SobolevSection.contMDiffSMulL_add`,
  {forward}`TauCeti.SobolevSection.contMDiffSMulL_mul`: multiplication by constants, additivity and
  multiplicativity in the multiplier.
* {forward}`TauCeti.SobolevSection.contMDiffSMulL_contMDiffSMulL_of_eqOn`: a multiplier equal to
  $`1` on the support of $`\varphi` fixes $`\varphi \cdot w`.
* {forward}`TauCeti.SobolevSection.contMDiffSMulL_finsetSum`,
  {forward}`TauCeti.SobolevSection.sum_contMDiffSMulL_eq_self_of_sum_eq_one`: additivity over finite
  sums of multipliers; multipliers summing to $`1`, such as a smooth partition of unity, decompose
  $`w`.
* {forward}`TauCeti.SobolevSection.lowerOrderL_contMDiffSMulL`: multiplication commutes with the
  inclusion $`W^{k+1,p}(V) \to W^{k,p}(V)`.
* {forward}`TauCeti.SobolevSection.contMDiffSMulL_ofContMDiffSection`: multiplying the Sobolev
  section of a $`C^k` section $`s` by $`\varphi` gives the Sobolev section of
  $`x \mapsto \varphi x \cdot s x`.

## References

* R. S. Palais, _Foundations of Global Non-linear Analysis_, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SectionChartData

section SMul

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {S : Type*} [AddCommGroup S] [Module ℝ S] (C : SectionChartData E F S)
  (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) {U : Fin C.n → Set E}
  (hU : ∀ i, UniqueDiffOn ℝ (U i)) (hK : ∀ i, IsCompact (closure (C.image i : Set E)))
  (hKU : ∀ i, closure (C.image i : Set E) ⊆ U i) {ψ φ : Fin C.n → E → ℝ}
  (hψ : ∀ i, ContDiffOn ℝ ∞ (ψ i) (U i))
  (hsec : ∀ s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = ψ i y • C.coord i s y)

include hsec in
/-- *Chartwise smooth multiplication on the Sobolev sections.* Let the closure of the image of chart
$`i` be compact and contained in a set $`U i` of unique differentiability, on which $`\psi i` is
smooth, and suppose that multiplying the readings of every section by {lean}`ψ` gives the readings
of a section. Then multiplying each chart-$`i` component by $`\psi i` using
{name}`TauCeti.Wkp.contDiffOnSMulL` is a continuous linear endomorphism of the Sobolev sections. -/
def contDiffOnSMulL : C.sobolevSections μ p k →L[ℝ] C.sobolevSections μ p k :=
  ((SobolevData.mapL fun i ↦ Wkp.contDiffOnSMulL (hU i) (hK i) (hKU i) k (hψ i)).comp
    (C.sobolevSections μ p k).subtypeL).codRestrict (C.sobolevSections μ p k) fun w ↦ by
      obtain ⟨s, hs⟩ := (C.mem_sobolevSections_iff μ p k).1 w.property
      obtain ⟨t, ht⟩ := hsec s
      refine (C.mem_sobolevSections_iff μ p k).2 ⟨t, fun i ↦ ?_⟩
      refine (C.chartValueL_ae_eq_smul μ p k (ψ := ψ i) (w := (w : C.SobolevData μ p k))
        fun j ↦ ?_).trans ?_
      · rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, SobolevData.mapL_apply]
        exact Wkp.value_contDiffOnSMulL_ae _ _ _ k _ _
      · filter_upwards [hs i, ae_restrict_mem (C.image i).isOpen.measurableSet] with y hsy hy
        rw [hsy, ht i y hy]

/-- Each chart-{lean}`i` component of $`\psi \cdot w` is the corresponding component of {lean}`w`
multiplied by {lean}`ψ i` using {name}`TauCeti.Wkp.contDiffOnSMulL`. -/
@[simp]
theorem contDiffOnSMulL_apply (w : C.sobolevSections μ p k) (i : Fin C.n)
    (j : Fin (finrank ℝ F)) :
    (C.contDiffOnSMulL μ p k hU hK hKU hψ hsec w : C.SobolevData μ p k) i j =
      Wkp.contDiffOnSMulL (hU i) (hK i) (hKU i) k (hψ i) ((w : C.SobolevData μ p k) i j) := by
  rw [contDiffOnSMulL, ContinuousLinearMap.coe_codRestrict_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, SobolevData.mapL_apply]

/-- The chart-{lean}`i` components of $`\psi \cdot w` are those of {lean}`w` multiplied by
{lean}`ψ i`, almost everywhere on the image of the chart. -/
theorem value_contDiffOnSMulL_ae (w : C.sobolevSections μ p k) (i : Fin C.n)
    (j : Fin (finrank ℝ F)) :
    (Wkp.value k ((C.contDiffOnSMulL μ p k hU hK hKU hψ hsec w : C.SobolevData μ p k) i j) :
      E → ℝ) =ᵐ[μ.restrict (C.image i)]
        fun y ↦ ψ i y * Wkp.value k ((w : C.SobolevData μ p k) i j) y := by
  rw [contDiffOnSMulL_apply]
  exact Wkp.value_contDiffOnSMulL_ae _ _ _ k _ _

/-- *Characterization.* An element of the Sobolev sections equals $`\psi \cdot w` exactly when each
of its chart-$`i` components is the corresponding component of {lean}`w` multiplied by $`\psi i`,
almost everywhere on the image of the chart. -/
theorem eq_contDiffOnSMulL_iff {w w' : C.sobolevSections μ p k} :
    w' = C.contDiffOnSMulL μ p k hU hK hKU hψ hsec w ↔ ∀ i j,
      (Wkp.value k ((w' : C.SobolevData μ p k) i j) : E → ℝ) =ᵐ[μ.restrict (C.image i)]
        fun y ↦ ψ i y * Wkp.value k ((w : C.SobolevData μ p k) i j) y :=
  ⟨fun h ↦ h ▸ C.value_contDiffOnSMulL_ae μ p k hU hK hKU hψ hsec w, fun h ↦
    Subtype.ext <| funext fun i ↦ funext fun j ↦ by
      rw [contDiffOnSMulL_apply]
      exact (Wkp.eq_contDiffOnSMulL_iff _ _ _ k _).2 (h i j)⟩

/-- The chart data in chart {lean}`i` of $`\psi \cdot w` are those of {lean}`w` multiplied by
{lean}`ψ i`, almost everywhere on the image of the chart. -/
theorem chartValueL_contDiffOnSMulL_ae (w : C.sobolevSections μ p k) (i : Fin C.n) :
    C.chartValueL μ p k i (C.contDiffOnSMulL μ p k hU hK hKU hψ hsec w)
      =ᵐ[μ.restrict (C.image i)] fun y ↦ ψ i y • C.chartValueL μ p k i w y :=
  C.chartValueL_ae_eq_smul μ p k (C.value_contDiffOnSMulL_ae μ p k hU hK hKU hψ hsec w i)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] in
/-- Multiplying the readings of a section by a constant gives the readings of a section. -/
theorem exists_coord_eq_const_smul (c : ℝ) (s : S) :
    ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = c • C.coord i s y :=
  ⟨c • s, fun i y hy ↦ C.coord_smul i c s y hy⟩

include hsec in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] in
/-- If multiplying the readings of sections by {lean}`ψ` and by {lean}`φ` gives the readings of
sections, then so does multiplying them by $`\psi + \varphi`. -/
theorem exists_coord_eq_add_smul
    (hsecφ : ∀ s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = φ i y • C.coord i s y) (s : S) :
    ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = (ψ i y + φ i y) • C.coord i s y := by
  obtain ⟨t₁, ht₁⟩ := hsec s
  obtain ⟨t₂, ht₂⟩ := hsecφ s
  exact ⟨t₁ + t₂, fun i y hy ↦ by rw [C.coord_add i t₁ t₂ y hy, ht₁ i y hy, ht₂ i y hy, add_smul]⟩

include hsec in
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] in
/-- If multiplying the readings of sections by {lean}`ψ` and by {lean}`φ` gives the readings of
sections, then so does multiplying them by $`\psi \cdot \varphi`. -/
theorem exists_coord_eq_mul_smul
    (hsecφ : ∀ s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = φ i y • C.coord i s y) (s : S) :
    ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = (ψ i y * φ i y) • C.coord i s y := by
  obtain ⟨t₁, ht₁⟩ := hsecφ s
  obtain ⟨t₂, ht₂⟩ := hsec t₁
  exact ⟨t₂, fun i y hy ↦ by rw [ht₂ i y hy, ht₁ i y hy, mul_smul]⟩

/-- Multiplication by a constant is scalar multiplication. -/
@[simp]
theorem contDiffOnSMulL_const (c : ℝ) :
    C.contDiffOnSMulL μ p k hU hK hKU (ψ := fun _ _ ↦ c) (fun _ ↦ contDiffOn_const)
      (C.exists_coord_eq_const_smul c) = c • ContinuousLinearMap.id ℝ _ := by
  ext1 w
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  rw [contDiffOnSMulL_apply, smul_apply, ContinuousLinearMap.id_apply,
    Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply]
  exact Wkp.contDiffOnSMulL_const _ _ _ k c _

/-- Chartwise smooth multiplication is additive in the multiplier:
$`(\psi + \varphi) \cdot w = \psi \cdot w + \varphi \cdot w`. -/
theorem contDiffOnSMulL_add (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (U i))
    (hsecφ : ∀ s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = φ i y • C.coord i s y) :
    C.contDiffOnSMulL μ p k hU hK hKU (fun i ↦ (hψ i).add (hφ i))
      (C.exists_coord_eq_add_smul hsec hsecφ) =
      C.contDiffOnSMulL μ p k hU hK hKU hψ hsec + C.contDiffOnSMulL μ p k hU hK hKU hφ hsecφ := by
  ext1 w
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  rw [contDiffOnSMulL_apply, add_apply, Submodule.coe_add, Pi.add_apply,
    Pi.add_apply, contDiffOnSMulL_apply, contDiffOnSMulL_apply]
  exact DFunLike.congr_fun (Wkp.contDiffOnSMulL_add (mu := μ) (p := p) _ _ _ k _ _) _

/-- Chartwise smooth multiplication is multiplicative in the multiplier:
$`(\psi \varphi) \cdot w = \psi \cdot (\varphi \cdot w)`. -/
theorem contDiffOnSMulL_mul (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (U i))
    (hsecφ : ∀ s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = φ i y • C.coord i s y) :
    C.contDiffOnSMulL μ p k hU hK hKU (fun i ↦ (hψ i).mul (hφ i))
      (C.exists_coord_eq_mul_smul hsec hsecφ) =
      (C.contDiffOnSMulL μ p k hU hK hKU hψ hsec).comp
        (C.contDiffOnSMulL μ p k hU hK hKU hφ hsecφ) := by
  ext1 w
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  rw [contDiffOnSMulL_apply, ContinuousLinearMap.comp_apply, contDiffOnSMulL_apply,
    contDiffOnSMulL_apply]
  exact DFunLike.congr_fun (Wkp.contDiffOnSMulL_mul (mu := μ) (p := p) _ _ _ k _ _) _

/-- Chartwise smooth multiplication depends only on the multiplier, not on the proofs that it is
smooth and acts on sections. -/
theorem contDiffOnSMulL_congr {ψ' : Fin C.n → E → ℝ} (hψ' : ∀ i, ContDiffOn ℝ ∞ (ψ' i) (U i))
    (hsec' : ∀ s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = ψ' i y • C.coord i s y)
    (h : ψ = ψ') :
    C.contDiffOnSMulL μ p k hU hK hKU hψ hsec = C.contDiffOnSMulL μ p k hU hK hKU hψ' hsec' := by
  subst h
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] in
/-- If multiplying the readings of sections by each of finitely many multipliers gives the
readings of sections, then so does multiplying them by their sum. -/
theorem exists_coord_eq_sum_smul {ι : Type*} (I : Finset ι) {ψs : ι → Fin C.n → E → ℝ}
    (hsecs : ∀ a s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = ψs a i y • C.coord i s y)
    (s : S) : ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = (∑ a ∈ I, ψs a i y) • C.coord i s y := by
  induction I using Finset.cons_induction with
  | empty => exact ⟨0, fun i y hy ↦ by rw [C.coord_zero i hy, Finset.sum_empty, zero_smul]⟩
  | cons a I _ ih =>
    obtain ⟨t₁, ht₁⟩ := hsecs a s
    obtain ⟨t₂, ht₂⟩ := ih
    exact ⟨t₁ + t₂, fun i y hy ↦ by
      rw [C.coord_add i t₁ t₂ y hy, ht₁ i y hy, ht₂ i y hy, Finset.sum_cons, add_smul]⟩

/-- Chartwise smooth multiplication is additive in the multiplier over finite sums. -/
theorem contDiffOnSMulL_finsetSum {ι : Type*} (I : Finset ι) {ψs : ι → Fin C.n → E → ℝ}
    (hψs : ∀ a i, ContDiffOn ℝ ∞ (ψs a i) (U i))
    (hsecs : ∀ a s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = ψs a i y • C.coord i s y) :
    C.contDiffOnSMulL μ p k hU hK hKU (fun i ↦ ContDiffOn.sum fun a _ ↦ hψs a i)
      (C.exists_coord_eq_sum_smul I hsecs) =
      ∑ a ∈ I, C.contDiffOnSMulL μ p k hU hK hKU (hψs a) (hsecs a) := by
  induction I using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, C.contDiffOnSMulL_congr μ p k hU hK hKU _ _ (fun _ ↦ contDiffOn_const)
      (C.exists_coord_eq_const_smul 0) (funext₂ fun _ _ ↦ Finset.sum_empty),
      contDiffOnSMulL_const]
    ext1 w
    rw [smul_apply, zero_smul, zero_apply]
  | cons a I _ ih =>
    rw [Finset.sum_cons, ← ih, ← contDiffOnSMulL_add]
    exact C.contDiffOnSMulL_congr μ p k hU hK hKU _ _ _ _
      (funext₂ fun _ _ ↦ Finset.sum_cons ..)

/-- *Partition of unity.* If finitely many multipliers sum to one, then every Sobolev section is
the sum of its products with them. -/
theorem sum_contDiffOnSMulL_eq_self_of_sum_eq_one {ι : Type*} [Fintype ι]
    {ψs : ι → Fin C.n → E → ℝ} (hψs : ∀ a i, ContDiffOn ℝ ∞ (ψs a i) (U i))
    (hsecs : ∀ a s, ∃ t, ∀ i, ∀ y ∈ C.image i, C.coord i t y = ψs a i y • C.coord i s y)
    (h1 : ∀ i y, ∑ a, ψs a i y = 1) (w : C.sobolevSections μ p k) :
    ∑ a, C.contDiffOnSMulL μ p k hU hK hKU (hψs a) (hsecs a) w = w := by
  have h := congrArg (fun T : C.sobolevSections μ p k →L[ℝ] C.sobolevSections μ p k ↦ T w)
    (C.contDiffOnSMulL_finsetSum μ p k hU hK hKU Finset.univ hψs hsecs)
  simp only [FunLike.coe_sum, Finset.sum_apply] at h
  rw [← h, C.contDiffOnSMulL_congr μ p k hU hK hKU _ _ (fun _ ↦ contDiffOn_const)
      (C.exists_coord_eq_const_smul 1) (funext₂ h1),
    contDiffOnSMulL_const, one_smul, ContinuousLinearMap.id_apply]

/-- Chartwise smooth multiplication commutes with the inclusion of the Sobolev sections of order
$`k + 1` into those of order {lean}`k`. -/
theorem lowerOrderL_contDiffOnSMulL (w : C.sobolevSections μ p (k + 1)) :
    C.lowerOrderL μ p k (C.contDiffOnSMulL μ p (k + 1) hU hK hKU hψ hsec w) =
      C.contDiffOnSMulL μ p k hU hK hKU hψ hsec (C.lowerOrderL μ p k w) := by
  refine Subtype.ext <| funext fun i ↦ funext fun j ↦ ?_
  rw [lowerOrderL_apply, contDiffOnSMulL_apply, contDiffOnSMulL_apply, lowerOrderL_apply]
  exact Wkp.lowerOrder_contDiffOnSMulL _ _ _ k _ _

end SMul

end SectionChartData

open FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ)

namespace SobolevSection

variable {A μ p k} [IsManifold 𝓘(ℝ, E) ∞ M] {φ ψ : M → ℝ}

variable (A μ p k) in
/-- *Smooth multiplication on $`W^{k,p}(V)`.* For a smooth function $`\varphi : M \to \mathbb{R}`,
multiplication by {lean}`φ` is a continuous linear endomorphism of the Sobolev space of sections: in
chart $`i` each component is multiplied by $`\varphi \circ (\operatorname{chart} i)^{-1}`. If $`w`
consists of the components of a section $`s`, then $`\varphi \cdot w` consists of the components of
$`x \mapsto \varphi x \cdot s x`
({forward}`TauCeti.SobolevSection.chartValueL_contMDiffSMulL_ae_coord`). -/
def contMDiffSMulL (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) :
    SobolevSection A μ p k →L[ℝ] SobolevSection A μ p k :=
  A.sectionChartData.contDiffOnSMulL μ p k (fun i ↦ (A.chart i).open_target.uniqueDiffOn)
    A.isCompact_closure_image A.closure_image_subset_target (A.contDiffOn_comp_chart_symm hφ)
    fun s ↦ ⟨fun x ↦ φ x • s x, fun i y hy ↦ by
      rw [A.sectionChartData_coord_of_mem _ hy, A.sectionChartData_coord_of_mem _ hy,
        A.coord_fun_smul i φ s hy]⟩

/-- The components in chart {lean}`i` of $`\varphi \cdot w` are those of {lean}`w` multiplied by
{lean}`φ` read in chart {lean}`i`, using {name}`TauCeti.Wkp.contDiffOnSMulL`. -/
@[simp]
theorem contMDiffSMulL_apply (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (w : SobolevSection A μ p k)
    (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    (contMDiffSMulL A μ p k hφ w : A.sectionChartData.SobolevData μ p k) i j =
      Wkp.contDiffOnSMulL (A.chart i).open_target.uniqueDiffOn (A.isCompact_closure_image i)
        (A.closure_image_subset_target i) k (A.contDiffOn_comp_chart_symm hφ i)
        ((w : A.sectionChartData.SobolevData μ p k) i j) :=
  A.sectionChartData.contDiffOnSMulL_apply μ p k _ _ _ _ _ w i j

/-- The components in chart {lean}`i` of $`\varphi \cdot w` are those of {lean}`w` multiplied by
$`\varphi \circ (\operatorname{chart} i)^{-1}`, almost everywhere on the image of the chart. -/
theorem value_contMDiffSMulL_ae (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ) (w : SobolevSection A μ p k)
    (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    (Wkp.value k
      ((contMDiffSMulL A μ p k hφ w : A.sectionChartData.SobolevData μ p k) i j) : E → ℝ)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ φ ((A.chart i).symm y) *
        Wkp.value k ((w : A.sectionChartData.SobolevData μ p k) i j) y :=
  A.sectionChartData.value_contDiffOnSMulL_ae μ p k _ _ _ _ _ w i j

/-- *Characterization.* An element of $`W^{k,p}(V)` equals $`\varphi \cdot w` exactly when each of
its components in chart $`i` is the corresponding component of {lean}`w` multiplied by
$`\varphi \circ (\operatorname{chart} i)^{-1}`, almost everywhere on the image of the chart. -/
theorem eq_contMDiffSMulL_iff (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {w w' : SobolevSection A μ p k} :
    w' = contMDiffSMulL A μ p k hφ w ↔ ∀ i j,
      (Wkp.value k ((w' : A.sectionChartData.SobolevData μ p k) i j) : E → ℝ)
        =ᵐ[μ.restrict (A.image i)] fun y ↦ φ ((A.chart i).symm y) *
          Wkp.value k ((w : A.sectionChartData.SobolevData μ p k) i j) y :=
  A.sectionChartData.eq_contDiffOnSMulL_iff μ p k _ _ _ _ _

/-- The chart data in chart {lean}`i` of $`\varphi \cdot w` are those of {lean}`w` multiplied by
$`\varphi \circ (\operatorname{chart} i)^{-1}`, almost everywhere on the image of the chart. -/
theorem chartValueL_contMDiffSMulL_ae (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (w : SobolevSection A μ p k) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (contMDiffSMulL A μ p k hφ w) =ᵐ[μ.restrict (A.image i)]
      fun y ↦ φ ((A.chart i).symm y) • A.sectionChartData.chartValueL μ p k i w y :=
  A.sectionChartData.chartValueL_contDiffOnSMulL_ae μ p k _ _ _ _ _ w i

/-- *Sections.* If {lean}`w` consists of the chartwise components of a section {lean}`s`, then
$`\varphi \cdot w` consists of the chartwise components of the section
$`x \mapsto \varphi x \cdot s x`. -/
theorem chartValueL_contMDiffSMulL_ae_coord (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    {w : SobolevSection A μ p k} {s : ∀ x, V x}
    (hs : ∀ i, A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s)
    (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (contMDiffSMulL A μ p k hφ w) =ᵐ[μ.restrict (A.image i)]
      A.coord i fun x ↦ φ x • s x := by
  filter_upwards [chartValueL_contMDiffSMulL_ae hφ w i, hs i,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hsy hy
  rw [h, hsy, A.coord_fun_smul i φ s hy]

/-- Multiplication by a constant function is scalar multiplication. -/
@[simp]
theorem contMDiffSMulL_const (c : ℝ) :
    contMDiffSMulL A μ p k (contMDiff_const (c := c)) = c • ContinuousLinearMap.id ℝ _ :=
  A.sectionChartData.contDiffOnSMulL_const μ p k _ _ _ c

/-- Smooth multiplication is additive in the multiplier:
$`(\varphi + \psi) \cdot w = \varphi \cdot w + \psi \cdot w`. -/
theorem contMDiffSMulL_add (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) :
    contMDiffSMulL A μ p k (hφ.add hψ) = contMDiffSMulL A μ p k hφ + contMDiffSMulL A μ p k hψ :=
  A.sectionChartData.contDiffOnSMulL_add μ p k _ _ _ _ _ _ _

/-- Smooth multiplication depends only on the multiplier, not on the proof of its smoothness. -/
theorem contMDiffSMulL_congr (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) (h : φ = ψ) :
    contMDiffSMulL A μ p k hφ = contMDiffSMulL A μ p k hψ := by
  subst h
  rfl

/-- Smooth multiplication is additive in the multiplier over finite sums. -/
theorem contMDiffSMulL_finsetSum {ι : Type*} (s : Finset ι) {φ : ι → M → ℝ}
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ i)) :
    contMDiffSMulL A μ p k (contMDiff_finsetSum (t := s) fun i _ ↦ hφ i) =
      ∑ i ∈ s, contMDiffSMulL A μ p k (hφ i) :=
  A.sectionChartData.contDiffOnSMulL_finsetSum μ p k _ _ _ s _ _

/-- *Partition of unity.* If smooth functions $`\varphi i`, finitely many, sum to one at every
point, then every element of $`W^{k,p}(V)` is the sum of its products with the $`\varphi i`. -/
theorem sum_contMDiffSMulL_eq_self_of_sum_eq_one {ι : Type*} [Fintype ι] {φ : ι → M → ℝ}
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ i)) (h1 : ∀ x, ∑ i, φ i x = 1)
    (w : SobolevSection A μ p k) :
    ∑ i, contMDiffSMulL A μ p k (hφ i) w = w :=
  A.sectionChartData.sum_contDiffOnSMulL_eq_self_of_sum_eq_one μ p k _ _ _ _ _
    (fun _ _ ↦ h1 _) w

/-- Smooth multiplication is multiplicative in the multiplier:
$`(\varphi \psi) \cdot w = \varphi \cdot (\psi \cdot w)`. -/
theorem contMDiffSMulL_mul (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) :
    contMDiffSMulL A μ p k (hφ.mul hψ) =
      (contMDiffSMulL A μ p k hφ).comp (contMDiffSMulL A μ p k hψ) :=
  A.sectionChartData.contDiffOnSMulL_mul μ p k _ _ _ _ _ _ _

/-- If $`\psi = 1` on the support of {lean}`φ`, then
$`\psi \cdot (\varphi \cdot w) = \varphi \cdot w`. -/
theorem contMDiffSMulL_contMDiffSMulL_of_eqOn (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) (h : EqOn ψ 1 (tsupport φ)) (w : SobolevSection A μ p k) :
    contMDiffSMulL A μ p k hψ (contMDiffSMulL A μ p k hφ w) = contMDiffSMulL A μ p k hφ w := by
  rw [← ContinuousLinearMap.comp_apply, ← contMDiffSMulL_mul]
  refine congrArg (· w) (contMDiffSMulL_congr _ _ (funext fun x ↦ ?_))
  by_cases hx : x ∈ tsupport φ
  · simp [h hx]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Smooth multiplication commutes with the inclusion $`W^{k+1,p}(V) \to W^{k,p}(V)`. -/
theorem lowerOrderL_contMDiffSMulL (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ)
    (w : SobolevSection A μ p (k + 1)) :
    A.sectionChartData.lowerOrderL μ p k (contMDiffSMulL A μ p (k + 1) hφ w) =
      contMDiffSMulL A μ p k hφ (A.sectionChartData.lowerOrderL μ p k w) :=
  A.sectionChartData.lowerOrderL_contDiffOnSMulL μ p k _ _ _ _ _ w

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- Multiplying the Sobolev section of a $`C^k` section {lean}`s` by a smooth function {lean}`χ`
gives the Sobolev section of the $`C^k` section $`x \mapsto \chi x \cdot s x`. -/
@[simp]
theorem contMDiffSMulL_ofContMDiffSection {χ : M → ℝ} (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ χ)
    (s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) :
    contMDiffSMulL A μ p k hχ (ofContMDiffSection A μ p k s) =
      ofContMDiffSection A μ p k
        ⟨fun x ↦ χ x • s x, (hχ.of_le (by exact_mod_cast le_top)).smul_section s.contMDiff⟩ :=
  eq_of_ae_eq_coord
    (chartValueL_contMDiffSMulL_ae_coord hχ (chartValueL_ofContMDiffSection_ae A μ p k s))
    (chartValueL_ofContMDiffSection_ae A μ p k _)

end SobolevSection

end TauCeti
