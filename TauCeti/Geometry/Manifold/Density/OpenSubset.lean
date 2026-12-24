/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Density.Integral
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Integrals of densities over open subsets

An open subset $`U` of a manifold $`M` is a manifold with the same model, whose tangent space at
$`x \in U` is that of $`M`. So a rough density $`\mu` on $`M` restricts to a rough density $`\mu|_U`
on $`U` ({forward}`TauCeti.RoughDensity.restrict`), with the same value at each point. The preferred
charts of $`U` are those of $`M` cut down to $`U`, so the chart coefficients of $`\mu|_U` are those
of $`\mu` as soon as $`\mu` vanishes off $`U` ({forward}`TauCeti.RoughDensity.inChartAt_restrict`).
Consequently, a density whose closed support lies in $`U` has the same integral over $`U` as over
$`M`, and is integrable over one exactly when it is integrable over the other:

$`\int_U \mu|_U = \int_M \mu`

({forward}`TauCeti.RoughDensity.integralDensity_restrict`,
{forward}`TauCeti.RoughDensity.integrableDensity_restrict_iff`). No metric, measure or orientation
is involved. This is the density counterpart of
{name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset")}`TauCeti.integralTopForm_mpullback_subtypeVal`
for top forms, and it lets integration by parts against densities, such as the defining identity of
a density transpose, be localized to open subsets.

## Main definitions

* {forward}`TauCeti.RoughDensity.restrict`: the restriction of a rough density to an open subset.

## Main results

* {forward}`TauCeti.RoughDensity.inChartAt_restrict`: the chart coefficients of $`\mu|_U` are those
  of $`\mu` when $`\mu` vanishes off $`U`.
* {forward}`TauCeti.RoughDensity.integrableDensity_restrict_iff`,
  {forward}`TauCeti.RoughDensity.integralDensity_restrict`: for $`\mu` with closed support in $`U`,
  $`\mu|_U` is integrable exactly when $`\mu` is, and $`\int_U \mu|_U = \int_M \mu`.
* {forward}`TauCeti.RoughDensity.integralDensity_eq_of_forall_eq`: the same for a density on $`U`
  given pointwise as the values of $`\mu`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, second edition, Springer, 2013, Chapter 16
  (densities and their integrals).
-/

public section

noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

namespace TauCeti.RoughDensity

/-- The restriction $`\mu|_U` of a rough density {lean}`μ` on {lean}`M` to an open subset {lean}`U`:
at $`x \in U` it is the density {lean}`μ x` on the tangent space $`T_x U = T_x M`. -/
def restrict (μ : RoughDensity I M m) (U : Opens M) : RoughDensity I U m := fun x ↦ μ x

@[simp]
theorem restrict_apply (μ : RoughDensity I M m) (U : Opens M) (x : U) : μ.restrict U x = μ x :=
  (rfl)

/-- The closed support of $`\mu|_U` is the trace on {lean}`U` of the closed support of {lean}`μ`. -/
theorem tsupport_restrict (μ : RoughDensity I M m) (U : Opens M) :
    _root_.tsupport (α := Density E m) (μ.restrict U) =
      (↑) ⁻¹' _root_.tsupport (α := Density E m) μ := by
  unfold _root_.tsupport
  rw [U.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtypeVal]
  -- `μ|_U` is `μ ∘ (↑)` as a function to `Density E m`, so its support is the preimage.
  rfl

/-- *Chart coefficients of a restriction.* If {lean}`μ` vanishes off the open subset {lean}`U`, then
in the preferred chart of {lean}`U` at {lean}`α` the coefficient of $`\mu|_U` is the coefficient of
{lean}`μ` in the preferred chart of {lean}`M` at {lean}`α`. -/
theorem inChartAt_restrict [IsManifold I 1 M] (μ : RoughDensity I M m) {U : Opens M}
    (hμ : {x | μ x ≠ 0} ⊆ U) (b : Module.Basis (Fin m) ℝ E) (α : U) :
    (μ.restrict U).inChartAt b α = μ.inChartAt b α := by
  funext y
  by_cases hy : y ∈ (extChartAt I α).target
  · rw [inChartAt_of_mem_target _ b α hy,
      inChartAt_of_mem_target _ b (α : M) (U.extChartAt_target_subset α hy), restrict_apply,
      U.mfderivWithin_extChartAt_symm α hy, U.coe_extChartAt_symm_apply α hy]
    -- The two sides differ only in the tangent spaces of `U` and of `M` at the same point, both of
    -- which are the model space `E`.
    rfl
  · rw [inChartAt_of_notMem_target _ b α hy]
    by_cases hyM : y ∈ (extChartAt I (α : M)).target
    · -- A point of the ambient chart target whose inverse image lies in `U` is in the target of
      -- the chart of `U`, so `μ` vanishes at the inverse image of `y`.
      refine (inChartAt_eq_zero_of_apply_eq_zero b (α : M) ?_).symm
      by_contra h
      exact hy (by rw [U.extChartAt_target_eq]; exact ⟨hyM, hμ h⟩)
    · exact (inChartAt_of_notMem_target μ b (α : M) hyM).symm

/-- A density whose closed support lies in {lean}`U` vanishes off {lean}`U`. -/
private theorem setOf_ne_zero_subset {μ : RoughDensity I M m} {U : Opens M}
    (hμ : _root_.tsupport (α := Density E m) μ ⊆ U) : {x | μ x ≠ 0} ⊆ U :=
  (subset_tsupport (α := Density E m) μ).trans hμ

/-- *Integrability over an open subset.* A density whose closed support lies in the open subset
{lean}`U` is integrable over {lean}`U` exactly when it is integrable over {lean}`M`. -/
theorem integrableDensity_restrict_iff [IsManifold I 1 M] {μ : RoughDensity I M m} {U : Opens M}
    (hμ : _root_.tsupport (α := Density E m) μ ⊆ U) :
    IntegrableDensity (μ.restrict U) ↔ IntegrableDensity μ := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hc : IsCompact (_root_.tsupport (α := Density E m) (μ.restrict U)) ↔
      IsCompact (_root_.tsupport (α := Density E m) μ) := by
    rw [tsupport_restrict]
    generalize _root_.tsupport (α := Density E m) μ = K at hμ ⊢
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.2 hμ]
  have hchart := inChartAt_restrict μ (setOf_ne_zero_subset hμ)
  simp only [integrableDensity_iff, hc, hchart]
  refine ⟨fun ⟨hK, hb, hi⟩ ↦ ⟨hK, hb, fun b α ↦ ?_⟩, fun ⟨hK, hb, hi⟩ ↦ ⟨hK, hb, fun b α ↦ hi b α⟩⟩
  -- The charts of `M` at points of `U`, cut down to `U`, cover the support of `μ`.
  refine ((integrableDensity_iff μ).1 (μ.integrableDensity_of_open_cover hK b (fun x : U ↦ x)
    (fun x ↦ (↑) '' (chartAt H x).source)
    (fun x ↦ U.isOpenEmbedding'.isOpenMap _ (chartAt H x).open_source) (fun x ↦ ?_)
    (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hμ hy⟩, ⟨y, hμ hy⟩, mem_chart_source H _, rfl⟩)
    fun x ↦ (hi b x).integrableOn)).2.2 b α
  rintro _ ⟨y, hy, rfl⟩
  simpa only [extChartAt_source] using
    (U.mem_extChartAt_source_iff (I := I) x y).1 (by rwa [extChartAt_source])

/-- *Integration over an open subset.* The integral over {lean}`M` of a density whose closed support
lies in the open subset {lean}`U` is its integral over {lean}`U`: $`\int_U \mu|_U = \int_M \mu`. -/
theorem integralDensity_restrict [IsManifold I 1 M] {μ : RoughDensity I M m} {U : Opens M}
    (hμ : _root_.tsupport (α := Density E m) μ ⊆ U) :
    integralDensity (μ.restrict U) = integralDensity μ := by
  by_cases hi : IntegrableDensity μ
  swap
  · rw [integralDensity_eq_zero_of_not_integrable hi,
      integralDensity_eq_zero_of_not_integrable ((integrableDensity_restrict_iff hμ).not.2 hi)]
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hiU := (integrableDensity_restrict_iff hμ).2 hi
  obtain ⟨b⟩ := hi.nonempty_basis
  -- Compute both integrals on a chart cover of the support of `μ|_U` in `U`, and its image in `M`.
  rw [integralDensity_eq_sum_chooseChartCover hiU b]
  set c := chooseChartCover (I := I) (_root_.tsupport (α := Density E m) (μ.restrict U))
    hiU.isCompact
  have hsub (i : Fin c.n) : (↑) '' c.domain i ⊆ (extChartAt I (c.center i : M)).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (U.mem_extChartAt_source_iff _ y).1 (c.domain_subset i hy)
  rw [integralDensity_eq_sum_disjointed_chart_integrals hi b (fun i ↦ (c.center i : M))
    (fun i ↦ (↑) '' c.domain i)
    (fun i ↦ (U.isOpenEmbedding'.isOpenMap _ (c.isOpen_domain i)).isChartMeasurable) hsub
    (fun y hy ↦ ?_)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inChartAt_restrict μ (setOf_ne_zero_subset hμ)]
    congr 2
    -- The disjointed pieces in `U` are the traces on `U` of the disjointed pieces in `M`.
    set D := disjointed (fun j ↦ ((↑) : U → M) '' c.domain j) i
    have hd : disjointed c.domain i = ((↑) : U → M) ⁻¹' D := by
      simp only [D, disjointed_eq_inter_compl, preimage_inter, preimage_iInter, preimage_compl,
        Subtype.val_injective.preimage_image]
    have hD : D ⊆ range ((↑) : U → M) := by
      rw [Subtype.range_coe]
      exact (disjointed_subset _ i).trans (Subtype.coe_image_subset _ _)
    calc extChartAt I (c.center i) '' disjointed c.domain i
        = (extChartAt I (c.center i : M) ∘ (↑)) '' (((↑) : U → M) ⁻¹' D) := by
          rw [hd]
          exact image_congr fun y _ ↦ U.extChartAt_apply _ y
      _ = extChartAt I (c.center i : M) '' D := by
          rw [image_comp, image_preimage_eq_of_subset hD]
  · have hyU : y ∈ U := setOf_ne_zero_subset hμ hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 (c.covers (subset_tsupport (α := Density E m) _
      (show μ.restrict U ⟨y, hyU⟩ ≠ 0 from hy)))
    exact mem_iUnion.2 ⟨i, ⟨y, hyU⟩, hi, rfl⟩

/-- A density on {lean}`U` that agrees at every point with a density {lean}`μ` on {lean}`M` whose
closed support lies in {lean}`U` has the integral of {lean}`μ`. -/
theorem integralDensity_eq_of_forall_eq [IsManifold I 1 M] {μ : RoughDensity I M m}
    {U : Opens M} (hμ : _root_.tsupport (α := Density E m) μ ⊆ U) {ν : RoughDensity I U m}
    (h : ∀ x, ν x = μ x) : integralDensity ν = integralDensity μ := by
  rw [← integralDensity_restrict hμ]
  exact congrArg integralDensity (funext h)

end TauCeti.RoughDensity
