/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise integrals of families of bounded operators

Let $`F(y)`, a continuous $`\Bbbk`-linear map from $`X` to $`Z`, be a family of bounded operators
between Banach spaces such that $`y \mapsto F y x` is integrable for every $`x`. The map
$`x \mapsto \int F(y)(x)\, d\mu(y)` is then a bounded operator
({forward}`ContinuousLinearMap.exists_apply_eq_integral`). No bound on $`\|F y\|` and no
measurability of $`F` in the operator norm is assumed: the map $`x \mapsto (y \mapsto F y x)` into
$`L^1(\mu, Z)` has a closed graph, so it is bounded by the closed graph theorem. This is the strong
(pointwise) integral of $`F`, as opposed to its Bochner integral in the operator norm, which need
not exist (for instance for a family of translation operators).

The operator {forward}`ContinuousLinearMap.pointwiseIntegral`, applied to $`\mu` and $`F`, is
this operator, for any measure $`\mu` on any measurable space. It is characterized by its
values: a bounded operator $`T` with
$`T(x) = \int F(y)(x)\, d\mu(y)` for all $`x` is equal to it
({forward}`ContinuousLinearMap.pointwiseIntegral_eq_of_apply_eq`), and as soon as such a $`T`
exists, $`\operatorname{pointwiseIntegral}(\mu, F)(x) = \int F(y)(x)\, d\mu(y)`
({forward}`ContinuousLinearMap.pointwiseIntegral_apply_of_exists`). Such a $`T` exists when $`X` is
complete and all the integrands are integrable
({forward}`ContinuousLinearMap.pointwiseIntegral_apply`). When instead $`\mu` is finite and every
orbit $`y \mapsto F y x` is integrable and bounded by $`C \|x\|` almost everywhere, such a $`T`
exists without completeness of the domain $`X`, since no closed graph theorem is needed
({forward}`ContinuousLinearMap.pointwiseIntegral_apply_of_bound`), and then the pointwise integral
has norm at most $`C \mu(\operatorname{univ})`
({forward}`ContinuousLinearMap.norm_pointwiseIntegral_le`). A bounded operator commutes with the
pointwise integral ({forward}`ContinuousLinearMap.map_pointwiseIntegral`).

## Provenance

{forward}`ContinuousLinearMap.exists_apply_eq_integral` is adapted from the source's existence lemma
for a continuous linear map given by integrals in grh-lean (https://github.com/lsernau/grh-lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/General/Analysis/HolomorphicIntegrals.lean][HolomorphicIntegrals], where it is stated over
$`\mathbb{C}`. {forward}`ContinuousLinearMap.pointwiseIntegral`,
{forward}`ContinuousLinearMap.pointwiseIntegral_apply` and
{forward}`ContinuousLinearMap.map_pointwiseIntegral` are adapted from the source's integrated
representation operator and the source's lemma on applying a continuous linear map to it in
[src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean][KernelFixes] of the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from grh-lean), where they are stated
for the integral $`\int f(g) \pi(g)\, dg` of a representation against the Haar measure.

[HolomorphicIntegrals]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Analysis/HolomorphicIntegrals.lean
[KernelFixes]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/DiscreteSeries/Rigidity/KernelFixes.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace ContinuousLinearMap

variable {Y X Z 𝕜 : Type*} [MeasurableSpace Y] {μ : Measure Y} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace 𝕜 Z] [SMulCommClass ℝ 𝕜 Z]
  [CompleteSpace Z]

/-- If $`F(y)`, a continuous $`\Bbbk`-linear map from $`X` to $`Z`, is a family of bounded operators
between Banach spaces such that $`y \mapsto F y x` is integrable for every $`x`, then
$`x \mapsto \int F(y)(x)\, d\mu(y)` is a bounded operator. -/
theorem exists_apply_eq_integral {F : Y → X →L[𝕜] Z}
    (h_int : ∀ x : X, Integrable (fun y : Y ↦ F y x) μ) :
    ∃ A : X →L[𝕜] Z, ∀ x : X, A x = ∫ y : Y, F y x ∂μ := by
  -- The linear map `x ↦ (y ↦ F y x)` into `L¹(μ, Z)` has a closed graph.
  let T : X →ₗ[𝕜] Lp Z 1 μ :=
    { toFun x := (h_int x).toL1
      map_add' x x' := by
        simpa only [map_add, Pi.add_def] using Integrable.toL1_add _ _ (h_int x) (h_int x')
      map_smul' c x := by
        simpa only [map_smul, RingHom.id_apply] using Integrable.toL1_smul _ (h_int x) c }
  have h_closed (u : ℕ → X) (x : X) (g : Lp Z 1 μ) (hu : Tendsto u atTop (𝓝 x))
      (hg : Tendsto (T ∘ u) atTop (𝓝 g)) : g = T x := by
    -- Along a subsequence, `F y (u n)` tends to `g y` for almost every `y`, and to `F y x` for
    -- every `y`.
    have h_measure : TendstoInMeasure μ (fun (n : ℕ) (y : Y) ↦ F y (u n)) atTop g :=
      (tendstoInMeasure_of_tendsto_Lp hg).congr_left fun n ↦ (h_int (u n)).coeFn_toL1
    obtain ⟨φ, hφ, h_ae⟩ := h_measure.exists_seq_tendsto_ae'
    have h_limit : (fun y : Y ↦ F y x) =ᵐ[μ] g :=
      h_ae.mono fun y hy ↦ tendsto_nhds_unique ((F y).continuous.seqContinuous (hu.comp hφ)) hy
    exact Lp.ext ((h_int x).coeFn_toL1.trans h_limit).symm
  have hT (x : X) : T x = (h_int x).toL1 := rfl
  refine ⟨L1.integralCLM' 𝕜 ∘L .ofSeqClosedGraph h_closed, fun x ↦ ?_⟩
  rw [comp_apply, coeFn_ofSeqClosedGraph, hT, integral_eq _ (h_int x), L1.integral_eq' 𝕜]

end ContinuousLinearMap

namespace ContinuousLinearMap

section Def

variable {Y X Z 𝕜 : Type*} [MeasurableSpace Y] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedSpace 𝕜 Z]

variable (μ : Measure Y) (F : Y → X →L[𝕜] Z) in
/-- The *pointwise (strong) integral* $`\int F(y)\, d\mu(y)` of a family of bounded operators: when
some bounded operator sends each $`x` to $`\int F(y)(x)\, d\mu(y)`, this is that operator
({forward}`pointwiseIntegral_eq_of_apply_eq`). Such an operator exists when {lean}`X` is complete
and all the integrands are integrable ({forward}`pointwiseIntegral_apply`), when {lean}`μ` is finite
and every integrand $`y \mapsto F y x` is integrable and almost everywhere bounded by $`C \|x\|`
({forward}`pointwiseIntegral_apply_of_bound`), or when {lean}`Z` is not complete
({forward}`pointwiseIntegral_apply_of_not_completeSpace`). Otherwise the value is unspecified. -/
noncomputable def pointwiseIntegral : X →L[𝕜] Z :=
  Function.invFun (fun T : X →L[𝕜] Z ↦ (T : X → Z)) fun x ↦ ∫ y, F y x ∂μ

variable {μ : Measure Y} {F : Y → X →L[𝕜] Z}

/-- If some bounded operator sends each {lean}`x` to $`\int F(y)(x)\, d\mu(y)`, then the pointwise
integral has these values: $`\operatorname{pointwiseIntegral}(\mu, F)(x) = \int F(y)(x)\, d\mu(y)`.
-/
theorem pointwiseIntegral_apply_of_exists
    (h : ∃ T : X →L[𝕜] Z, ∀ x, T x = ∫ y, F y x ∂μ) (x : X) :
    pointwiseIntegral μ F x = ∫ y, F y x ∂μ := by
  obtain ⟨T, hT⟩ := h
  exact congrFun (Function.invFun_eq (f := fun T : X →L[𝕜] Z ↦ (T : X → Z)) ⟨T, funext hT⟩) x

/-- The pointwise integral is characterized by its values: a bounded operator {lean}`T` with
$`T(x) = \int F(y)(x)\, d\mu(y)` for every $`x` is the pointwise integral
{lean}`pointwiseIntegral μ F`. -/
theorem pointwiseIntegral_eq_of_apply_eq {T : X →L[𝕜] Z} (hT : ∀ x, T x = ∫ y, F y x ∂μ) :
    pointwiseIntegral μ F = T :=
  ext fun x ↦ (pointwiseIntegral_apply_of_exists ⟨T, hT⟩ x).trans (hT x).symm

/-- On an incomplete space {lean}`Z` every integral vanishes, so the pointwise integral is $`0` and
$`\operatorname{pointwiseIntegral}(\mu, F)(x) = \int F(y)(x)\, d\mu(y)` for all {lean}`F`. -/
theorem pointwiseIntegral_apply_of_not_completeSpace (hZ : ¬CompleteSpace Z) (x : X) :
    pointwiseIntegral μ F x = ∫ y, F y x ∂μ :=
  pointwiseIntegral_apply_of_exists ⟨0, fun _ ↦ (integral_of_not_completeSpace hZ).symm⟩ x

/-- $`\left(\int F(y)\, d\mu(y)\right)(x) = \int F(y)(x)\, d\mu(y)` on a Banach space {lean}`X` when
every integrand is integrable. -/
theorem pointwiseIntegral_apply [CompleteSpace X] [SMulCommClass ℝ 𝕜 Z]
    (h_int : ∀ x, Integrable (fun y ↦ F y x) μ) (x : X) :
    pointwiseIntegral μ F x = ∫ y, F y x ∂μ := by
  by_cases hZ : CompleteSpace Z
  · exact pointwiseIntegral_apply_of_exists (exists_apply_eq_integral h_int) x
  · exact pointwiseIntegral_apply_of_not_completeSpace hZ x

/-- $`\left(\int F(y)\, d\mu(y)\right)(x) = \int F(y)(x)\, d\mu(y)` for a finite measure {lean}`μ`
when every integrand $`y \mapsto F y x` is integrable and almost everywhere bounded by $`C \|x\|`,
with an exceptional set that may depend on {lean}`x`. The domain {lean}`X` need not be complete: the
uniform bound replaces the closed graph theorem. -/
theorem pointwiseIntegral_apply_of_bound [SMulCommClass ℝ 𝕜 Z] [IsFiniteMeasure μ]
    (h_int : ∀ x, Integrable (fun y ↦ F y x) μ) {C : ℝ≥0}
    (hC : ∀ x, ∀ᵐ y ∂μ, ‖F y x‖ ≤ C * ‖x‖) (x : X) :
    pointwiseIntegral μ F x = ∫ y, F y x ∂μ := by
  let L : X →ₗ[𝕜] Z :=
    { toFun x := ∫ y, F y x ∂μ
      map_add' x x' := by simp only [map_add, integral_add (h_int x) (h_int x')]
      map_smul' c x := by simp only [map_smul, integral_smul, RingHom.id_apply] }
  refine pointwiseIntegral_apply_of_exists
    ⟨L.mkContinuous (C * μ.real Set.univ) fun x ↦ ?_, fun x ↦ rfl⟩ x
  rw [LinearMap.coe_mk, AddHom.coe_mk, mul_right_comm]
  exact norm_integral_le_of_norm_le_const (hC x)

/-- For a finite measure {lean}`μ`, if every integrand $`y \mapsto F y x` is integrable and almost
everywhere bounded by $`C \|x\|`, with an exceptional set that may depend on $`x`, then the
pointwise integral has norm at most $`C \mu(\operatorname{univ})`. The domain {lean}`X` need not be
complete. -/
theorem norm_pointwiseIntegral_le [SMulCommClass ℝ 𝕜 Z] [IsFiniteMeasure μ]
    (h_int : ∀ x, Integrable (fun y ↦ F y x) μ) {C : ℝ≥0}
    (hC : ∀ x, ∀ᵐ y ∂μ, ‖F y x‖ ≤ C * ‖x‖) :
    ‖pointwiseIntegral μ F‖ ≤ C * μ.real Set.univ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    rw [pointwiseIntegral_apply_of_bound h_int hC, mul_right_comm]
    exact norm_integral_le_of_norm_le_const (hC x)

end Def

variable {Y X Z W 𝕜 : Type*} [MeasurableSpace Y] {μ : Measure Y} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace 𝕜 Z] [SMulCommClass ℝ 𝕜 Z]
  [CompleteSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W] [CompleteSpace W]
  {F : Y → X →L[𝕜] Z}

/-- A bounded operator {lean}`T` commutes with the pointwise integral:
$`T\left(\left(\int F(y)\, d\mu(y)\right)(x)\right) = \int T(F(y)(x))\, d\mu(y)` when every
integrand is integrable. -/
theorem map_pointwiseIntegral (h_int : ∀ x, Integrable (fun y ↦ F y x) μ) (T : Z →L[𝕜] W)
    (x : X) : T (pointwiseIntegral μ F x) = ∫ y, T (F y x) ∂μ := by
  rw [pointwiseIntegral_apply h_int]
  exact (T.integral_comp_comm (h_int x)).symm

end ContinuousLinearMap
