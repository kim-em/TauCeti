/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.MeasureTheory.Function.L2Space.MeanZero
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Pullback isometry on $`L^2` and its conditional expectation adjoint

For a measurable map $`m : Y \to X` and an arbitrary measure $`\eta` on $`Y`, composition with $`m`
defines an isometric $`\mathbb{k}`-linear map $`\operatorname{pullbackL2}(\eta, \mathbb{k}, m, hm)`
from $`\operatorname{Lp}(E, 2, \operatorname{map}(m, \eta))` to $`\operatorname{Lp}(E, 2, \eta)`,
the $`L^2` specialization of Mathlib's {name}`MeasureTheory.Lp.compMeasurePreservingₗᵢ`. When $`E`
is a Hilbert space over $`\mathbb{k}`, its adjoint
$`\operatorname{condExpOperator}(\eta, \mathbb{k}, m, hm)`, a continuous $`\mathbb{k}`-linear map
from $`\operatorname{Lp}(E, 2, \eta)` to $`\operatorname{Lp}(E, 2, \operatorname{map}(m, \eta))` is
defined for an arbitrary measure $`\eta` as a surjective contraction that inverts
{forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` on the left; both operators satisfy
identity and composition laws up to the canonical pushforward measure transports
{name}`TauCeti.castLpₗᵢ`.

For arbitrary $`\eta`, {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` preserves
integrals and applying {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` to
$`\operatorname{condExpOperator}(\eta, \mathbb{k}, m, hm, b)` agrees with Mathlib's $`L^2`
conditional expectation {forward_lean (ns := MeasureTheory.Measure)}`condExpL2`. When the trimmed
measure $`\operatorname{trim}(\eta, \operatorname{comap\_le}(hm))` is σ-finite and $`b` is
integrable (in particular, for every $`b` when $`\eta` is a finite measure),
{forward (full := MeasureTheory.Measure.condExpOperator)}`condExpOperator` preserves integrals and
applying {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` to
$`\operatorname{condExpOperator}(\eta, \mathbb{k}, m, hm, b)` yields $`\eta[b | \sigma(m)]` almost
everywhere. On finite measure spaces,
{forward (full := MeasureTheory.Measure.condExpOperator)}`condExpOperator` maps $`L^2_0(\eta)` onto
$`L^2_0(\operatorname{map}(m, \eta))`.

## Main definitions

* {forward}`MeasureTheory.Measure.pullbackL2`: pullback along a measurable map $`m : Y \to X` as an
  $`L^2` isometry (the $`L^2` specialization of {name}`MeasureTheory.Lp.compMeasurePreservingₗᵢ`).
* {forward}`MeasureTheory.Measure.condExpOperator`: Hilbert-space adjoint of
  {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` for an arbitrary measure $`\eta`
  (the conditional expectation operator given $`m`).

## Main results

* {forward}`MeasureTheory.Measure.pullbackL2_apply`,
  {forward}`MeasureTheory.Measure.isometry_pullbackL2`,
  {forward}`MeasureTheory.Measure.norm_pullbackL2`,
  {forward}`MeasureTheory.Measure.inner_pullbackL2`:
  {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` evaluates to
  {name (full := MeasureTheory.Lp.compMeasurePreserving)}`Lp.compMeasurePreserving` and is an $`L^2`
  isometry.
* {forward}`MeasureTheory.Measure.pullbackL2_id`, {forward}`MeasureTheory.Measure.pullbackL2_comp`,
  {forward}`MeasureTheory.Measure.condExpOperator_id`,
  {forward}`MeasureTheory.Measure.condExpOperator_comp`: operator-level identity and composition
  laws via {name}`TauCeti.castLpₗᵢ` for
  {name (full := MeasureTheory.Measure.map_id)}`Measure.map_id` and
  {name (full := MeasureTheory.Measure.map_map)}`Measure.map_map`.
* {forward}`MeasureTheory.Measure.condExpOperator_comp_pullbackL2`,
  {forward}`MeasureTheory.Measure.condExpOperator_surjective`,
  {forward}`MeasureTheory.Measure.norm_condExpOperator_le_one`:
  {forward (full := MeasureTheory.Measure.condExpOperator)}`condExpOperator` is a surjective
  contraction and a left inverse of
  {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2`.
* {forward}`MeasureTheory.Measure.range_pullbackL2`,
  {forward}`MeasureTheory.Measure.pullbackL2_condExpOperator_eq_condExpL2`,
  {forward}`MeasureTheory.Measure.pullbackL2_condExpOperator_ae_eq`,
  {forward}`MeasureTheory.Measure.pullbackL2_condExpOperator_ae_eq_of_isFiniteMeasure`: the range of
  {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` is
  {forward_lean (ns := MeasureTheory.Measure)}`lpMeas`, and applying
  {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` to
  $`\operatorname{condExpOperator}(\eta, \mathbb{k}, m, hm, b)` equals
  {forward_lean (ns := MeasureTheory.Measure)}`condExpL2` for arbitrary $`\eta`, and yields
  $`\eta[b | \sigma(m)]` almost everywhere for integrable $`b` when
  $`\operatorname{trim}(\eta, \operatorname{comap\_le}(hm))` is σ-finite (in particular for finite
  $`\eta`).
* {forward}`MeasureTheory.Measure.integral_pullbackL2`,
  {forward}`MeasureTheory.Measure.integral_condExpOperator`,
  {forward}`MeasureTheory.Measure.integral_condExpOperator_of_isFiniteMeasure`,
  {forward}`MeasureTheory.Measure.map_meanZeroL2_condExpOperator`:
  {forward (full := MeasureTheory.Measure.pullbackL2)}`pullbackL2` preserves integrals for arbitrary
  $`\eta`, {forward (full := MeasureTheory.Measure.condExpOperator)}`condExpOperator` preserves
  integrals for integrable $`b` when $`\operatorname{trim}(\eta, \operatorname{comap\_le}(hm))` is
  σ-finite (in particular for finite $`\eta`), and for finite $`\eta`
  {forward (full := MeasureTheory.Measure.condExpOperator)}`condExpOperator` maps $`L^2_0(\eta)`
  onto $`L^2_0(\operatorname{map}(m, \eta))`.

## References

* A. W. van der Vaart, _Asymptotic Statistics_, Cambridge University Press, 1998, §25.5, p. 375,
  for the score pullback and conditional-expectation adjoint pair on $`L^2`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace MeasureTheory.Measure

section PullbackL2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

section NormedModule

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Composition with a measurable map $`m : Y \to X`, as an isometry
{lean}`Lp E 2 (η.map m) →L[𝕜] Lp E 2 η`: the $`L^2` specialization of Mathlib's
{name}`MeasureTheory.Lp.compMeasurePreservingₗᵢ`. -/
def pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m) :
    Lp E 2 (η.map m) →L[𝕜] Lp E 2 η :=
  (Lp.compMeasurePreservingₗᵢ 𝕜 m (hm.measurePreserving η)).toContinuousLinearMap

theorem pullbackL2_def (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m) :
    pullbackL2 η 𝕜 (E := E) m hm =
      (Lp.compMeasurePreservingₗᵢ 𝕜 m (hm.measurePreserving η)).toContinuousLinearMap :=
  (rfl)

/-- {name}`pullbackL2` evaluates to {name}`MeasureTheory.Lp.compMeasurePreserving`. -/
theorem pullbackL2_apply (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m)
    (g : Lp E 2 (η.map m)) :
    pullbackL2 η 𝕜 m hm g = Lp.compMeasurePreserving m (hm.measurePreserving η) g := by
  rw [pullbackL2_def, LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply]

/-- {name}`pullbackL2` agrees almost everywhere with precomposition by {lean}`m`. -/
theorem coeFn_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m)
    (g : Lp E 2 (η.map m)) : (pullbackL2 η 𝕜 m hm g : Y → E) =ᵐ[η] g ∘ m := by
  rw [pullbackL2_apply]
  exact Lp.coeFn_compMeasurePreserving g (hm.measurePreserving η)

/-- {name}`pullbackL2` is an isometry. -/
theorem isometry_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m) :
    Isometry (pullbackL2 η 𝕜 (E := E) m hm) := by
  rw [pullbackL2_def, LinearIsometry.coe_toContinuousLinearMap]
  exact (Lp.compMeasurePreservingₗᵢ 𝕜 m (hm.measurePreserving η)).isometry

/-- {name}`pullbackL2` preserves $`L^2` norms. -/
@[simp]
theorem norm_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m)
    (g : Lp E 2 (η.map m)) : ‖pullbackL2 η 𝕜 m hm g‖ = ‖g‖ := by
  rw [pullbackL2_apply]
  exact Lp.norm_compMeasurePreserving g (hm.measurePreserving η)

/-- {name}`pullbackL2` maps an indicator function to the indicator of its preimage. -/
theorem pullbackL2_indicatorConstLp (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (m : Y → X) (hm : Measurable m)
    {s : Set X} (hs : MeasurableSet s) (hμs : (η.map m) s ≠ ∞) (c : E) :
    pullbackL2 η 𝕜 m hm (indicatorConstLp 2 hs hμs c) =
      indicatorConstLp 2 (hm hs)
        (by rwa [(hm.measurePreserving η).measure_preimage hs.nullMeasurableSet]) c := by
  rw [pullbackL2_apply]
  exact Lp.indicatorConstLp_compMeasurePreserving hs hμs c (hm.measurePreserving η)

/-- {name}`pullbackL2` sends constant functions to constant functions. -/
@[simp]
theorem pullbackL2_const (η : Measure Y) [IsFiniteMeasure η] (𝕜 : Type*) {E : Type*}
    [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    (m : Y → X) (hm : Measurable m) (c : E) :
    pullbackL2 η 𝕜 m hm (Lp.const 2 (η.map m) c) = Lp.const 2 η c := by
  rw [← indicatorConstLp_univ, ← indicatorConstLp_univ]
  exact pullbackL2_indicatorConstLp η 𝕜 m hm .univ (measure_ne_top _ _) c

/-- Pullback along the identity map is the canonical measure-transport equivalence along
{name}`Measure.map_id`. -/
theorem pullbackL2_id (η : Measure Y) (𝕜 E : Type*) [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] :
    pullbackL2 η 𝕜 (E := E) id measurable_id =
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (E := E) (p := 2) (Measure.map_id (μ := η)) :
        Lp E 2 (η.map id) →L[𝕜] Lp E 2 η) := by
  ext1 g
  rw [pullbackL2_apply, Lp.compMeasurePreserving_castLpₗᵢ_eq 𝕜 (Measure.map_id (μ := η)) id
    (measurable_id.measurePreserving η) (MeasurePreserving.id η) g,
    Lp.compMeasurePreserving_id_apply, LinearIsometryEquiv.coe_coe'']

/-- Pullback along a composite map factors as composition of the two pullbacks after transporting
along {name}`Measure.map_map`. -/
theorem pullbackL2_comp {Z : Type*} [MeasurableSpace Z] (η : Measure Y) (𝕜 E : Type*)
    [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {m₁ : Y → X} (hm₁ : Measurable m₁) {m₂ : X → Z} (hm₂ : Measurable m₂) :
    pullbackL2 η 𝕜 (E := E) (m₂ ∘ m₁) (hm₂.comp hm₁) =
      pullbackL2 η 𝕜 m₁ hm₁ ∘L pullbackL2 (η.map m₁) 𝕜 m₂ hm₂ ∘L
        (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (E := E) (p := 2) (Measure.map_map (μ := η) hm₂ hm₁).symm :
          Lp E 2 (η.map (m₂ ∘ m₁)) →L[𝕜] Lp E 2 ((η.map m₁).map m₂)) := by
  ext1 g
  simp only [ContinuousLinearMap.comp_apply, pullbackL2_apply]
  rw [Lp.compMeasurePreserving_castLpₗᵢ_eq 𝕜 (Measure.map_map (μ := η) hm₂ hm₁).symm (m₂ ∘ m₁)
    ((hm₂.comp hm₁).measurePreserving η)
    ((hm₂.measurePreserving (η.map m₁)).comp (hm₁.measurePreserving η)) g,
    Lp.compMeasurePreserving_comp_apply _ (hm₂.measurePreserving (η.map m₁))
      (hm₁.measurePreserving η), LinearIsometryEquiv.coe_coe'']

/-- {name}`pullbackL2` preserves integrals for arbitrary measures. -/
@[simp]
theorem integral_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [NormedRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [NormedSpace ℝ E]
    (m : Y → X) (hm : Measurable m) (g : Lp E 2 (η.map m)) :
    ∫ y, pullbackL2 η 𝕜 m hm g y ∂η = ∫ x, g x ∂η.map m := by
  rw [integral_congr_ae (coeFn_pullbackL2 η 𝕜 m hm g)]
  exact (integral_map hm.aemeasurable (Lp.aestronglyMeasurable g)).symm

end NormedModule

section InnerProduct

/-- {name}`pullbackL2` preserves $`L^2` inner products. -/
@[simp]
theorem inner_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (m : Y → X) (hm : Measurable m)
    (g₁ g₂ : Lp E 2 (η.map m)) :
    ⟪pullbackL2 η 𝕜 m hm g₁, pullbackL2 η 𝕜 m hm g₂⟫_𝕜 = ⟪g₁, g₂⟫_𝕜 := by
  rw [pullbackL2_def, LinearIsometry.coe_toContinuousLinearMap]
  exact (Lp.compMeasurePreservingₗᵢ 𝕜 m (hm.measurePreserving η)).inner_map_map g₁ g₂

end InnerProduct

end PullbackL2

section CondExpOperator

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The conditional expectation operator {lean}`Lp E 2 η →L[𝕜] Lp E 2 (η.map m)` given {lean}`m`,
defined for an arbitrary measure {lean}`η` as the Hilbert-space adjoint of {name}`pullbackL2`. -/
def condExpOperator (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) :
    Lp E 2 η →L[𝕜] Lp E 2 (η.map m) :=
  ContinuousLinearMap.adjoint (pullbackL2 η 𝕜 m hm)

theorem condExpOperator_def (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) :
    condExpOperator η 𝕜 (E := E) m hm = ContinuousLinearMap.adjoint (pullbackL2 η 𝕜 m hm) :=
  (rfl)

/-- Conditional expectation along the identity map is the canonical measure-transport equivalence
along {lean}`(Measure.map_id).symm`. -/
theorem condExpOperator_id (η : Measure Y) (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    condExpOperator η 𝕜 (E := E) id measurable_id =
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (E := E) (p := 2) (Measure.map_id (μ := η)).symm :
        Lp E 2 η →L[𝕜] Lp E 2 (η.map id)) := by
  rw [condExpOperator_def, pullbackL2_id, LinearIsometryEquiv.adjoint_eq_symm,
    TauCeti.castLpₗᵢ_symm]

/-- Conditional expectation along a composite map factors in the same order as the measurable maps
({lean}`m₁` then {lean}`m₂`, opposite to the pullbacks), transported along {name}`Measure.map_map`.
-/
theorem condExpOperator_comp {Z : Type*} [MeasurableSpace Z] (η : Measure Y) (𝕜 E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {m₁ : Y → X} (hm₁ : Measurable m₁) {m₂ : X → Z} (hm₂ : Measurable m₂) :
    condExpOperator η 𝕜 (E := E) (m₂ ∘ m₁) (hm₂.comp hm₁) =
      (TauCeti.castLpₗᵢ (𝕜 := 𝕜) (E := E) (p := 2) (Measure.map_map (μ := η) hm₂ hm₁) :
          Lp E 2 ((η.map m₁).map m₂) →L[𝕜] Lp E 2 (η.map (m₂ ∘ m₁))) ∘L
        condExpOperator (η.map m₁) 𝕜 m₂ hm₂ ∘L condExpOperator η 𝕜 m₁ hm₁ := by
  simp_rw [condExpOperator_def]
  rw [pullbackL2_comp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, TauCeti.castLpₗᵢ_symm, ContinuousLinearMap.comp_assoc]

/-- Adjoint identity for {name}`condExpOperator` on the right argument of the inner product. -/
theorem inner_condExpOperator_right (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) (g : Lp E 2 (η.map m)) (b : Lp E 2 η) :
    ⟪g, condExpOperator η 𝕜 m hm b⟫_𝕜 = ⟪pullbackL2 η 𝕜 m hm g, b⟫_𝕜 := by
  rw [condExpOperator_def]
  exact ContinuousLinearMap.adjoint_inner_right (pullbackL2 η 𝕜 m hm) g b

/-- Adjoint identity for {name}`condExpOperator` on the left argument of the inner product. -/
theorem inner_condExpOperator_left (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) (b : Lp E 2 η) (g : Lp E 2 (η.map m)) :
    ⟪condExpOperator η 𝕜 m hm b, g⟫_𝕜 = ⟪b, pullbackL2 η 𝕜 m hm g⟫_𝕜 := by
  rw [condExpOperator_def]
  exact ContinuousLinearMap.adjoint_inner_left (pullbackL2 η 𝕜 m hm) g b

/-- {name}`condExpOperator` is a left inverse of {name}`pullbackL2`. -/
@[simp]
theorem condExpOperator_comp_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) :
    condExpOperator η 𝕜 (E := E) m hm ∘L pullbackL2 η 𝕜 m hm = ContinuousLinearMap.id 𝕜 _ := by
  rw [condExpOperator_def, pullbackL2_def, LinearIsometry.adjoint_comp_self,
    ContinuousLinearMap.one_def]

/-- Applying {name}`condExpOperator` after {name}`pullbackL2` recovers the original element of
{lean}`Lp E 2 (η.map m)`. -/
@[simp]
theorem condExpOperator_pullbackL2 (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) (g : Lp E 2 (η.map m)) :
    condExpOperator η 𝕜 m hm (pullbackL2 η 𝕜 m hm g) = g :=
  DFunLike.congr_fun (condExpOperator_comp_pullbackL2 η 𝕜 m hm) g

/-- {name}`condExpOperator` is surjective onto {lean}`Lp E 2 (η.map m)`. -/
theorem condExpOperator_surjective (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) :
    Function.Surjective (condExpOperator η 𝕜 (E := E) m hm) :=
  Function.LeftInverse.surjective (condExpOperator_pullbackL2 η 𝕜 m hm)

/-- {name}`condExpOperator` is a contraction: its operator norm is at most $`1`. -/
theorem norm_condExpOperator_le_one (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) :
    ‖condExpOperator η 𝕜 (E := E) m hm‖ ≤ 1 := by
  rw [condExpOperator_def, LinearIsometryEquiv.norm_map, pullbackL2_def]
  exact LinearIsometry.norm_toContinuousLinearMap_le (𝕜 := 𝕜) (𝕜₂ := 𝕜) _

/-- {name}`condExpOperator` does not increase $`L^2` norms. -/
theorem norm_condExpOperator_apply_le (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) (b : Lp E 2 η) :
    ‖condExpOperator η 𝕜 m hm b‖ ≤ ‖b‖ :=
  (ContinuousLinearMap.le_opNorm _ b).trans
    (mul_le_of_le_one_left (norm_nonneg b) (norm_condExpOperator_le_one η 𝕜 m hm))

/-- The range of {name}`pullbackL2` consists of the $`L^2` functions almost everywhere strongly
measurable with respect to $`\sigma(m)`. -/
theorem range_pullbackL2 (η : Measure Y) (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (m : Y → X) (hm : Measurable m) :
    (pullbackL2 η 𝕜 (E := E) m hm).range =
      lpMeas E 𝕜 (MeasurableSpace.comap m inferInstance) 2 η := by
  ext u
  rw [LinearMap.mem_range, mem_lpMeas_iff_aestronglyMeasurable,
    ← Lp.mem_range_compMeasurePreservingₗᵢ_iff 𝕜 (hm.measurePreserving η), LinearMap.mem_range]
  simp only [pullbackL2_def, ContinuousLinearMap.coe_coe,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.coe_toLinearMap]

/-- Applying {name}`pullbackL2` to {lean}`condExpOperator η 𝕜 m hm b` yields Mathlib's $`L^2`
conditional expectation given $`\sigma(m)`, for an arbitrary measure {lean}`η`. -/
theorem pullbackL2_condExpOperator_eq_condExpL2 (η : Measure Y) (𝕜 : Type*) {E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (m : Y → X) (hm : Measurable m) (b : Lp E 2 η) :
    pullbackL2 η 𝕜 m hm (condExpOperator η 𝕜 m hm b) =
      (condExpL2 E 𝕜 hm.comap_le b : Lp E 2 η) := by
  have : Fact (MeasurableSpace.comap m inferInstance ≤ _) := ⟨hm.comap_le⟩
  have hproj := ContinuousLinearMap.comp_adjoint_eq_starProjection_range
    (isometry_pullbackL2 η 𝕜 (E := E) m hm)
  have hb := congr($hproj b)
  rw [ContinuousLinearMap.comp_apply, ← condExpOperator_def] at hb
  rw [hb, condExpL2, ← Submodule.starProjection_apply]
  simp only [range_pullbackL2]

/-- For an integrable $`L^2` function {lean}`b` and a σ-finite conditioning measure
{lean}`η.trim hm.comap_le`, applying {name}`pullbackL2` to {lean}`condExpOperator η 𝕜 m hm b` yields
the conditional expectation $`\eta[b | \sigma(m)]` almost everywhere. -/
theorem pullbackL2_condExpOperator_ae_eq (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E]
    (m : Y → X) (hm : Measurable m) [SigmaFinite (η.trim hm.comap_le)]
    (b : Lp E 2 η) (hb : Integrable (b : Y → E) η) :
    (pullbackL2 η 𝕜 m hm (condExpOperator η 𝕜 m hm b) : Y → E) =ᵐ[η]
      η[(b : Y → E) | MeasurableSpace.comap m inferInstance] := by
  have h := (Lp.memLp b).condExpL2_ae_eq_condExp' (𝕜 := 𝕜) hm.comap_le hb
  rw [Lp.toLp_coeFn] at h
  rw [pullbackL2_condExpOperator_eq_condExpL2]
  exact h

/-- On a finite measure space, applying {name}`pullbackL2` to {lean}`condExpOperator η 𝕜 m hm b`
yields the conditional expectation $`\eta[b | \sigma(m)]` almost everywhere. -/
theorem pullbackL2_condExpOperator_ae_eq_of_isFiniteMeasure (η : Measure Y) [IsFiniteMeasure η]
    (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [NormedSpace ℝ E] (m : Y → X) (hm : Measurable m) (b : Lp E 2 η) :
    (pullbackL2 η 𝕜 m hm (condExpOperator η 𝕜 m hm b) : Y → E) =ᵐ[η]
      η[(b : Y → E) | MeasurableSpace.comap m inferInstance] :=
  pullbackL2_condExpOperator_ae_eq η 𝕜 m hm b ((Lp.memLp b).integrable one_le_two)

/-- {name}`condExpOperator` preserves integrals of integrable $`L^2` functions when
{lean}`η.trim hm.comap_le` is σ-finite. -/
theorem integral_condExpOperator (η : Measure Y) (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E]
    (m : Y → X) (hm : Measurable m) [SigmaFinite (η.trim hm.comap_le)]
    (b : Lp E 2 η) (hb : Integrable (b : Y → E) η) :
    ∫ x, condExpOperator η 𝕜 m hm b x ∂η.map m = ∫ y, b y ∂η := by
  calc ∫ x, condExpOperator η 𝕜 m hm b x ∂η.map m
      = ∫ y, pullbackL2 η 𝕜 m hm (condExpOperator η 𝕜 m hm b) y ∂η :=
        (integral_pullbackL2 η 𝕜 m hm _).symm
    _ = ∫ y, η[(b : Y → E) | MeasurableSpace.comap m inferInstance] y ∂η :=
        integral_congr_ae (pullbackL2_condExpOperator_ae_eq η 𝕜 m hm b hb)
    _ = ∫ y, b y ∂η := integral_condExp hm.comap_le

/-- {name}`condExpOperator` preserves integrals on a finite measure space. -/
@[simp]
theorem integral_condExpOperator_of_isFiniteMeasure (η : Measure Y) [IsFiniteMeasure η]
    (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [NormedSpace ℝ E] (m : Y → X) (hm : Measurable m) (b : Lp E 2 η) :
    ∫ x, condExpOperator η 𝕜 m hm b x ∂η.map m = ∫ y, b y ∂η :=
  integral_condExpOperator η 𝕜 m hm b ((Lp.memLp b).integrable one_le_two)

/-- {name}`pullbackL2` preserves and reflects membership in {name}`meanZeroL2`. -/
theorem pullbackL2_mem_meanZeroL2_iff (η : Measure Y) [IsFiniteMeasure η] (𝕜 : Type*)
    {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] (m : Y → X) (hm : Measurable m) {g : Lp E 2 (η.map m)} :
    pullbackL2 η 𝕜 m hm g ∈ meanZeroL2 η 𝕜 ↔ g ∈ meanZeroL2 (η.map m) 𝕜 := by
  simp [mem_meanZeroL2_iff]

/-- {name}`condExpOperator` preserves and reflects membership in {name}`meanZeroL2`. -/
theorem condExpOperator_mem_meanZeroL2_iff (η : Measure Y) [IsFiniteMeasure η] (𝕜 : Type*)
    {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedSpace ℝ E] (m : Y → X) (hm : Measurable m) {b : Lp E 2 η} :
    condExpOperator η 𝕜 m hm b ∈ meanZeroL2 (η.map m) 𝕜 ↔ b ∈ meanZeroL2 η 𝕜 := by
  simp [mem_meanZeroL2_iff]

/-- {name}`condExpOperator` maps $`L^2_0(\eta)` onto $`L^2_0(\operatorname{map}(m, \eta))`. -/
theorem map_meanZeroL2_condExpOperator (η : Measure Y) [IsFiniteMeasure η] (𝕜 E : Type*)
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedSpace ℝ E]
    (m : Y → X) (hm : Measurable m) :
    (meanZeroL2 η 𝕜 (E := E)).map
        (condExpOperator η 𝕜 (E := E) m hm : Lp E 2 η →ₗ[𝕜] Lp E 2 (η.map m)) =
      meanZeroL2 (η.map m) 𝕜 := by
  have hcomap : meanZeroL2 η 𝕜 (E := E) =
      (meanZeroL2 (η.map m) 𝕜).comap
        (condExpOperator η 𝕜 (E := E) m hm : Lp E 2 η →ₗ[𝕜] Lp E 2 (η.map m)) := by
    ext b
    exact (condExpOperator_mem_meanZeroL2_iff η 𝕜 m hm).symm
  rw [hcomap]
  exact Submodule.map_comap_eq_of_surjective (condExpOperator_surjective η 𝕜 m hm) _

end CondExpOperator

end MeasureTheory.Measure
