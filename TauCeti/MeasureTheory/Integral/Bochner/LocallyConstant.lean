/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc
import scripts.DocRoles

set_option doc.verso true

/-!
# Bochner integrals of locally constant functions

A locally constant function $`f : X \to E` taking finitely many values (in particular, any locally
constant function on a compact space) on a measurable space with an {name}`OpensMeasurableSpace`
instance on $`X` is a {name}`MeasureTheory.SimpleFunc` on its open fibres. Consequently:

* For a finite measure $`\mu`, $`f` is Bochner integrable
  ({forward}`IsLocallyConstant.integrable_of_finite_range`,
  {forward}`IsLocallyConstant.integrable`), and when $`E` is complete its integral equals
  $`\sum_{v} \mu(f^{-1}(\{v\})) \cdot v`
  ({forward}`IsLocallyConstant.integral_eq_sum_measureReal_smul_of_finite_range`,
  {forward}`IsLocallyConstant.integral_eq_sum_measureReal_smul`), and more generally for any measure
  $`\mu` when $`f` is integrable with respect to $`\mu`
  ({forward}`IsLocallyConstant.integral_eq_sum_measureReal_smul_of_integrable`).
* Specializing {name}`MeasureTheory.SimpleFunc.integral_apply_eq_sum_measureReal_smul` and
  {name}`MeasureTheory.SimpleFunc.integral_apply_mem` via
  {name (full := MeasureTheory.SimpleFunc.mk)}`SimpleFunc.mk` yields the pointwise sum formula and
  almost-everywhere submodule-membership lemmas for locally constant families
  ({forward}`IsLocallyConstant.integral_apply_eq_sum_measureReal_smul_of_finite_range`,
  {forward}`IsLocallyConstant.integral_apply_mem_of_finite_range`,
  {forward}`IsLocallyConstant.integral_apply_mem`).
* A linear map that is constant on a locally constant family over a compact space with a
  probability measure takes the same value on its pointwise mean
  ({forward}`IsLocallyConstant.map_integral_apply_eq`).
* For an arbitrary measure $`\mu`, the integral of a locally constant function on a compact space
  taking values almost everywhere in an $`R`-submodule lies in that submodule
  ({forward}`IsLocallyConstant.integral_mem`), via
  {name}`MeasureTheory.integral_mem_of_finite_range`.

This supplies the averaging step for locally constant families of Schwartz–Bruhat functions over
compact groups.

## Provenance

Adapted from the source's lemma on integrals of locally constant functions in
[grh/src/Lib/Adelic/Adeles/LocalFactors.lean][LocalFactors] of
[grh-lean](https://github.com/lsernau/grh-lean) (commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from $`\mathbb{C}`-valued functions on a compact Borel space with a
finite measure to normed $`\mathbb{R}`-vector spaces, an {name}`OpensMeasurableSpace` instance on
$`X`, simple functions and finite-range locally constant functions, arbitrary measures for
{forward (full := IsLocallyConstant.integral_mem)}`integral_mem`, almost-everywhere membership
hypotheses, and $`R`-submodules for any {forward_lean}`[SMul ℝ R]` with a scalar tower instance
({name}`IsScalarTower`) for $`\mathbb{R}`, $`R` and $`E`.

[LocalFactors]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/LocalFactors.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open MeasureTheory Set

namespace IsLocallyConstant

/-- The Bochner integral of a locally constant function on a compact space taking values almost
everywhere in an {lean}`R`-submodule {lean}`P` lies in {lean}`P`, for any measure {lean}`μ`. -/
theorem integral_mem {X E R : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [Semiring R] [Module R E] [SMul ℝ R]
    [IsScalarTower ℝ R E] {f : X → E} (hf : IsLocallyConstant f) {P : Submodule R E}
    (hP : ∀ᵐ x ∂μ, f x ∈ P) : ∫ x, f x ∂μ ∈ P :=
  MeasureTheory.integral_mem_of_finite_range hf.range_finite hP

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X}

/-- A locally constant function with finite range is Bochner integrable for any finite measure
when open sets are measurable. -/
theorem integrable_of_finite_range [IsFiniteMeasure μ] {f : X → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) : Integrable f μ :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integrable_of_isFiniteMeasure

/-- A locally constant function on a compact space is Bochner integrable for any finite measure
when open sets are measurable. -/
theorem integrable [CompactSpace X] [IsFiniteMeasure μ] {f : X → E} (hf : IsLocallyConstant f) :
    Integrable f μ :=
  hf.integrable_of_finite_range hf.range_finite

variable [NormedSpace ℝ E]

/-- The Bochner integral of an integrable locally constant function with finite range into a
complete normed $`\mathbb{R}`-vector space is the sum of its values weighted by the real measures of
their fibres, for any measure {lean}`μ`. -/
theorem integral_eq_sum_measureReal_smul_of_integrable [CompleteSpace E] {f : X → E}
    (hf : IsLocallyConstant f) (hfin : (range f).Finite) (hint : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integral_eq_sum hint

/-- The Bochner integral of a locally constant function with finite range into a complete normed
$`\mathbb{R}`-vector space is the sum of its values weighted by the real measures of their fibres,
for any finite measure {lean}`μ`. -/
theorem integral_eq_sum_measureReal_smul_of_finite_range [CompleteSpace E] [IsFiniteMeasure μ]
    {f : X → E} (hf : IsLocallyConstant f) (hfin : (range f).Finite) :
    ∫ x, f x ∂μ = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
  hf.integral_eq_sum_measureReal_smul_of_integrable hfin (hf.integrable_of_finite_range hfin)

/-- The Bochner integral of a locally constant function on a compact space into a complete normed
$`\mathbb{R}`-vector space is the sum of its values weighted by the real measures of their fibres,
for any finite measure {lean}`μ`. -/
theorem integral_eq_sum_measureReal_smul [CompleteSpace E] [CompactSpace X] [IsFiniteMeasure μ]
    {f : X → E} (hf : IsLocallyConstant f) :
    ∫ x, f x ∂μ = ∑ v ∈ hf.range_finite.toFinset, μ.real (f ⁻¹' {v}) • v :=
  hf.integral_eq_sum_measureReal_smul_of_finite_range hf.range_finite

/-- The pointwise Bochner integral of a locally constant family $`f : X \to Z \to E` with finite
range into a complete normed $`\mathbb{R}`-vector space equals the finite sum of the family members
weighted by the real measures of their fibres, for any finite measure {lean}`μ`. -/
theorem integral_apply_eq_sum_measureReal_smul_of_finite_range {Z : Type*} [CompleteSpace E]
    [IsFiniteMeasure μ] {f : X → Z → E} (hf : IsLocallyConstant f) (hfin : (range f).Finite) :
    (fun z ↦ ∫ x, f x z ∂μ) = ∑ v ∈ hfin.toFinset, μ.real (f ⁻¹' {v}) • v :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet)
    hfin).integral_apply_eq_sum_measureReal_smul

/-- The pointwise Bochner integral of a locally constant family $`f : X \to Z \to E` with finite
range taking values almost everywhere in an {lean}`R`-submodule {lean}`P : Submodule R (Z → E)` lies
in {lean}`P`, for any finite measure {lean}`μ` and any {lean}`[SMul ℝ R]` with
{lean}`[IsScalarTower ℝ R E]`. -/
theorem integral_apply_mem_of_finite_range {Z R : Type*} [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    (hfin : (range f).Finite) {P : Submodule R (Z → E)} (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  (SimpleFunc.mk f (fun v ↦ (hf.isOpen_fiber v).measurableSet) hfin).integral_apply_mem hP

/-- The pointwise Bochner integral of a locally constant family $`f : X \to Z \to E` on a compact
space taking values almost everywhere in an {lean}`R`-submodule {lean}`P : Submodule R (Z → E)` lies
in {lean}`P`, for any finite measure {lean}`μ`. -/
theorem integral_apply_mem {Z R : Type*} [CompactSpace X] [IsFiniteMeasure μ] [Semiring R]
    [Module R E] [SMul ℝ R] [IsScalarTower ℝ R E] {f : X → Z → E} (hf : IsLocallyConstant f)
    {P : Submodule R (Z → E)} (hP : ∀ᵐ x ∂μ, f x ∈ P) :
    (fun z ↦ ∫ x, f x z ∂μ) ∈ P :=
  hf.integral_apply_mem_of_finite_range hf.range_finite hP

/-- A linear map that takes the value {lean}`v` on every member of a locally constant family
$`f : X \to Z \to E`, over a compact space with a probability measure, takes the value {lean}`v` on
the pointwise mean {lean}`fun z ↦ ∫ x, f x z ∂μ` of the family. -/
theorem map_integral_apply_eq {Z F : Type*} [CompactSpace X] [IsProbabilityMeasure μ]
    [CompleteSpace E] [AddCommGroup F] [Module ℝ F] {f : X → Z → E} (hf : IsLocallyConstant f)
    (Λ : (Z → E) →ₗ[ℝ] F) {v : F} (hv : ∀ x, Λ (f x) = v) :
    Λ (fun z ↦ ∫ x, f x z ∂μ) = v := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  -- The mean minus `f x₀` is the mean of the family `f x - f x₀` in the kernel of `Λ`.
  have h_diff : (fun z ↦ ∫ x, f x z ∂μ) - f x₀ = fun z ↦ ∫ x, (f x - f x₀) z ∂μ := by
    ext z
    have hint : Integrable (fun x ↦ f x z) μ := (hf.comp (· z)).integrable
    simp [integral_sub hint (integrable_const _)]
  have h_ker : (fun z ↦ ∫ x, f x z ∂μ) - f x₀ ∈ LinearMap.ker Λ :=
    h_diff ▸ (hf.comp (· - f x₀)).integral_apply_mem (.of_forall fun x ↦ by simp [hv])
  rw [← sub_add_cancel (fun z ↦ ∫ x, f x z ∂μ) (f x₀), map_add, LinearMap.mem_ker.1 h_ker,
    zero_add, hv]

end IsLocallyConstant
