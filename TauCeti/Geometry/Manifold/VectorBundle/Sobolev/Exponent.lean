/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import scripts.DocRoles

set_option doc.verso true

/-!
# Lowering the integrability exponent of Sobolev sections

Let $`C` be chart data for the sections of a vector bundle with model fibre $`F`, read on open
subsets of a finite-dimensional real inner product space $`E` with Haar measure $`\mu`, and suppose
that every chart image $`C.\operatorname{image}(i)` has finite measure. The scalar inclusions
{name}`TauCeti.Wkp.ofExponentLEL` then apply to every component of an element of the Sobolev
sections of exponent $`q`. Applied componentwise they give the continuous linear inclusion
$`W^{k,q} \to W^{k,p}` of Sobolev sections for $`1 \le p \le q \le \infty`. Its chart data are the
$`L^p` copies of the original chart data, so it keeps the underlying section, is injective, commutes
with forgetting the highest derivative, and sends the Sobolev section of exponent $`q` with given
components to the one of exponent $`p`.

For a finite bundle atlas $`A`, every chart image has compact closure, so it has finite measure
({name}`TauCeti.FiniteBundleAtlas.isFiniteMeasure_restrict_image`), and the inclusion applies to
$`W^{k,q}(V)`, that is {name}`TauCeti.SobolevSection` of $`A`, $`\mu`, $`q`, $`k`. Over a base with
boundary, the instances
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Bordered.Basic")}`TauCeti.FiniteBundleAtlas.isFiniteMeasure_restrict_halfSectionChartData_image`
let it apply to $`\operatorname{BorderedSobolevSection}(A, q, k)` as well.

## Main definitions

* {forward}`TauCeti.SectionChartData.ofExponentLEL`: the continuous inclusion $`W^{k,q} \to W^{k,p}`
  of Sobolev sections.

## Main results

* {forward}`TauCeti.SectionChartData.lowerOrdersL_ofExponentLEL`: order and exponent inclusions
  commute, including an infinite source exponent; the loss-one case uses the explicit
  {name}`TauCeti.SectionChartData.lowerOrdersL_one` rewrite.
* {forward}`TauCeti.SectionChartData.chartValueL_ofExponentLEL`,
  {forward}`TauCeti.SectionChartData.coeFn_chartValueL_ofExponentLEL`: the chart data are their
  $`L^p` copies, the same functions.
* {forward}`TauCeti.SectionChartData.ofExponentLEL_injective`: the inclusion is injective.
* {forward}`TauCeti.SectionChartData.ofExponentLEL_self`,
  {forward}`TauCeti.SectionChartData.ofExponentLEL_ofExponentLEL`: the identity at $`p = q` and
  transitivity.
* {forward}`TauCeti.SectionChartData.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow`: the norms are
  logarithmically convex in $`1 / p`, as for the scalar Sobolev spaces.
* {forward}`TauCeti.SectionChartData.ofExponentLEL_ofComponents`,
  {forward}`TauCeti.SobolevSection.ofExponentLEL_ofContMDiffSection`: compatibility with the Sobolev
  sections with given components, in particular those of $`C^k` sections.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace SectionChartData

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [AddCommGroup S] [Module ℝ S]
  (C : SectionChartData E F S) (μ : Measure E) [μ.IsAddHaarMeasure]
  [∀ i, IsFiniteMeasure (μ.restrict (C.image i : Set E))]
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (k : ℕ)

variable {C μ k} in
/-- Lowering the exponent of every component of a tuple of Sobolev functions replaces its chart data
by their $`L^p` copies. -/
theorem chartValueL_mapL_ofExponentLEL (hpq : p ≤ q) (w : C.SobolevData μ q k) (i : Fin C.n) :
    C.chartValueL μ p k i (SobolevData.mapL (fun _ ↦ Wkp.ofExponentLEL hpq k) w) =
      Lp.ofExponentLEL ℝ F hpq (C.chartValueL μ q k i w) :=
  Lp.ext <| by
    rw [Lp.coeFn_ofExponentLEL]
    filter_upwards [C.chartValueL_apply_ae μ p k i
        (SobolevData.mapL (fun _ ↦ Wkp.ofExponentLEL hpq k) w),
      C.chartValueL_apply_ae μ q k i w,
      ae_all_iff.2 fun j ↦ Wkp.value_ofExponentLEL_ae hpq k (w i j)] with y hp hq hj
    rw [hp, hq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [SobolevData.mapL_apply, hj j]

/-- *Lowering the exponent.* For $`p \le q`, the continuous inclusion of the Sobolev sections of
exponent {lean}`q` into those of exponent {lean}`p`, applying {name}`TauCeti.Wkp.ofExponentLEL` to
every chartwise component. -/
def ofExponentLEL (hpq : p ≤ q) : C.sobolevSections μ q k →L[ℝ] C.sobolevSections μ p k :=
  ((SobolevData.mapL fun _ ↦ Wkp.ofExponentLEL hpq k).comp
    (C.sobolevSections μ q k).subtypeL).codRestrict (C.sobolevSections μ p k) fun w ↦ by
      obtain ⟨s, hs⟩ := C.exists_section μ q k w
      refine (C.mem_sobolevSections_iff μ p k).2 ⟨s, fun i ↦ ?_⟩
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        chartValueL_mapL_ofExponentLEL, Lp.coeFn_ofExponentLEL]
      exact hs i

variable {C μ k}

/-- The underlying tuple of {lean}`C.ofExponentLEL μ k hpq w` applies
{name}`TauCeti.Wkp.ofExponentLEL` to every component of {lean}`w`. -/
theorem coe_ofExponentLEL (hpq : p ≤ q) (w : C.sobolevSections μ q k) :
    (C.ofExponentLEL μ k hpq w : C.SobolevData μ p k) =
      SobolevData.mapL (fun _ ↦ Wkp.ofExponentLEL hpq k) (w : C.SobolevData μ q k) :=
  (rfl)

/-- The components of {lean}`C.ofExponentLEL μ k hpq w` are the components of {lean}`w` with lowered
exponent. -/
@[simp]
theorem ofExponentLEL_apply (hpq : p ≤ q) (w : C.sobolevSections μ q k) (i : Fin C.n)
    (j : Fin (finrank ℝ F)) :
    (C.ofExponentLEL μ k hpq w : C.SobolevData μ p k) i j =
      Wkp.ofExponentLEL hpq k ((w : C.SobolevData μ q k) i j) := by
  rw [coe_ofExponentLEL, SobolevData.mapL_apply]

/-- The chart data of {lean}`C.ofExponentLEL μ k hpq w` are the $`L^p` copies of those of {lean}`w`.
-/
@[simp]
theorem chartValueL_ofExponentLEL (hpq : p ≤ q) (w : C.sobolevSections μ q k) (i : Fin C.n) :
    C.chartValueL μ p k i (C.ofExponentLEL μ k hpq w) =
      Lp.ofExponentLEL ℝ F hpq (C.chartValueL μ q k i w) := by
  rw [coe_ofExponentLEL, chartValueL_mapL_ofExponentLEL]

/-- The chart data of {lean}`C.ofExponentLEL μ k hpq w` are those of {lean}`w`, as functions. Not
{attr}`@[simp]`: {tactic}`simp` proves it from {name}`chartValueL_ofExponentLEL` and
{name}`Lp.coeFn_ofExponentLEL`. -/
theorem coeFn_chartValueL_ofExponentLEL (hpq : p ≤ q) (w : C.sobolevSections μ q k)
    (i : Fin C.n) :
    ⇑(C.chartValueL μ p k i (C.ofExponentLEL μ k hpq w)) = C.chartValueL μ q k i w := by
  rw [chartValueL_ofExponentLEL, Lp.coeFn_ofExponentLEL]

/-- Lowering the exponent is injective. -/
theorem ofExponentLEL_injective (hpq : p ≤ q) :
    Function.Injective (C.ofExponentLEL μ k hpq) := fun w w' h ↦
  Subtype.ext <| funext fun i ↦ funext fun j ↦
    Wkp.ofExponentLEL_injective hpq k <| by
      rw [← ofExponentLEL_apply, ← ofExponentLEL_apply, h]

/-- Lowering the exponent from {lean}`p` to itself is the identity. -/
@[simp]
theorem ofExponentLEL_self (w : C.sobolevSections μ p k) : C.ofExponentLEL μ k le_rfl w = w :=
  Subtype.ext <| funext fun i ↦ funext fun j ↦ by rw [ofExponentLEL_apply, Wkp.ofExponentLEL_self]

/-- Exponent inclusions compose transitively. -/
@[simp]
theorem ofExponentLEL_ofExponentLEL (hpq : p ≤ q) (hqr : q ≤ r) (w : C.sobolevSections μ r k) :
    C.ofExponentLEL μ k hpq (C.ofExponentLEL μ k hqr w) = C.ofExponentLEL μ k (hpq.trans hqr) w :=
  Subtype.ext <| funext fun i ↦ funext fun j ↦ by
    rw [ofExponentLEL_apply, ofExponentLEL_apply, ofExponentLEL_apply,
      Wkp.ofExponentLEL_ofExponentLEL]

/-- Lowering any number of derivatives commutes with lowering the exponent, including an
infinite source exponent. -/
theorem lowerOrdersL_ofExponentLEL (d : ℕ) (hpq : p ≤ q)
    (w : C.sobolevSections μ q (k + d)) :
    C.lowerOrdersL μ p k d (C.ofExponentLEL μ (k + d) hpq w) =
      C.ofExponentLEL μ k hpq (C.lowerOrdersL μ q k d w) := by
  apply C.chartValuesL_injective μ p k
  funext i
  simp only [chartValuesL_apply, chartValueL_lowerOrdersL, chartValueL_ofExponentLEL]

/-- *Logarithmic convexity of the norms of Sobolev sections.* If $`p, q \le r` and
$`1 / q = (1 - \theta) / p + \theta / r` with $`0 \le \theta \le 1`, then the $`W^{k,q}` norm of a
Sobolev section of exponent {lean}`r` is at most its $`W^{k,p}` norm to the power $`1 - \theta`
times its $`W^{k,r}` norm to the power {lean}`θ`. -/
theorem norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow (hpr : p ≤ r) (hqr : q ≤ r) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * p⁻¹ + ENNReal.ofReal θ * r⁻¹)
    (w : C.sobolevSections μ r k) :
    ‖C.ofExponentLEL μ k hqr w‖ ≤ ‖C.ofExponentLEL μ k hpr w‖ ^ (1 - θ) * ‖w‖ ^ θ := by
  -- The norm is the maximum of the norms of the chartwise components, each of which satisfies
  -- the scalar bound.
  have hle {s : ℝ≥0∞} [Fact (1 ≤ s)] (v : C.sobolevSections μ s k) (i : Fin C.n)
      (j : Fin (finrank ℝ F)) : ‖(v : C.SobolevData μ s k) i j‖ ≤ ‖v‖ := by
    rw [← Submodule.norm_coe v]
    exact (norm_le_pi_norm _ j).trans (norm_le_pi_norm (v : C.SobolevData μ s k) i)
  rw [← Submodule.norm_coe]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_
  rw [ofExponentLEL_apply]
  refine (Wkp.norm_ofExponentLEL_le_norm_rpow_mul_norm_rpow hpr hqr hθ hq k _).trans ?_
  rw [← ofExponentLEL_apply]
  exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hle _ i j) (sub_nonneg.2 hθ.2))
    (Real.rpow_le_rpow (norm_nonneg _) (hle w i j) hθ.1) (by positivity) (by positivity)

variable {T : Type*} [AddCommGroup T] [Module ℝ T] (ι : T →ₗ[ℝ] S)

/-- Lowering the exponent sends the Sobolev section of exponent {lean}`q` with the components of the
readings of {lean}`ι t` to the Sobolev section of exponent {lean}`p` with these components. -/
theorem ofExponentLEL_ofComponents
    (hq : ∀ t i j, ∃ w : Wkp μ (C.image i) q k, (Wkp.value k w : E → ℝ)
      =ᵐ[μ.restrict (C.image i)] fun y ↦ (finBasis ℝ F).coord j (C.coord i (ι t) y))
    (hp : ∀ t i j, ∃ w : Wkp μ (C.image i) p k, (Wkp.value k w : E → ℝ)
      =ᵐ[μ.restrict (C.image i)] fun y ↦ (finBasis ℝ F).coord j (C.coord i (ι t) y))
    (hpq : p ≤ q) (t : T) :
    C.ofExponentLEL μ k hpq (C.ofComponents μ q k ι hq t) = C.ofComponents μ p k ι hp t :=
  eq_of_ae_eq_coord
    (fun i ↦ by
      rw [chartValueL_ofExponentLEL, Lp.coeFn_ofExponentLEL]
      exact C.chartValueL_ofComponents_ae μ q k ι hq t i)
    (C.chartValueL_ofComponents_ae μ p k ι hp t)

end SectionChartData

namespace SobolevSection

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {k : ℕ}
  [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

/-- Lowering the exponent sends the Sobolev section of exponent {lean}`q` of a $`C^k` section to its
Sobolev section of exponent {lean}`p`. -/
@[simp]
theorem ofExponentLEL_ofContMDiffSection (hpq : p ≤ q) (s : Cₛ^k⟮𝓘(ℝ, E); F, V⟯) :
    A.sectionChartData.ofExponentLEL μ k hpq (ofContMDiffSection A μ q k s) =
      ofContMDiffSection A μ p k s :=
  eq_of_ae_eq_coord (s := s)
    (fun i ↦ by
      rw [SectionChartData.chartValueL_ofExponentLEL, Lp.coeFn_ofExponentLEL]
      exact chartValueL_ofContMDiffSection_ae A μ q k s i)
    (fun i ↦ chartValueL_ofContMDiffSection_ae A μ p k s i)

end SobolevSection

end TauCeti
