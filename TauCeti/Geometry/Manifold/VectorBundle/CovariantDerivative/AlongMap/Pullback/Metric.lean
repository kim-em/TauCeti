/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback.Riemannian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric properties of the pullback connection

Let $`\nabla` be a connection on a Riemannian bundle $`V \to M` and $`f : N \to M` a smooth map. The
pullback bundle $`f\cdot V` carries the pulled-back metric
({name}`Bundle.Pullback.isContMDiffRiemannianBundle`) and the pullback connection $`f^*\nabla`
({name}`CovariantDerivative.pullback`), which differentiates a section along $`f`.

* *Metric compatibility.* Differentiation along $`f` is metric for a metric connection
  ({name}`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_alongMap`), so $`f^*\nabla` is
  metric ({forward}`CovariantDerivative.IsMetricCompatible.pullback`).
* *Phase forms.* On a section $`u \circ f` pulled back from $`V`, the pullback connection is
  $`\nabla u` composed with the differential of $`f`
  ({name}`CovariantDerivative.pullback_apply_comp`). So the phase form
  $`\langle J u, \nabla u \rangle` of $`u` for a field $`J` of endomorphisms pulls back to the phase
  form of $`u \circ f` for $`J \circ f` ({forward}`CovariantDerivative.phaseForm_pullback_comp`).

## Main results

* {forward}`CovariantDerivative.IsMetricCompatible.pullback`: the pullback of a metric connection is
  metric.
* {forward}`CovariantDerivative.phaseForm_pullback_comp`: the phase form of a pulled-back section is
  the pulled-back phase form.
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  {cov : CovariantDerivative I F V}

/-- *The pullback of a metric connection is metric.* -/
theorem IsMetricCompatible.pullback [IsContMDiffRiemannianBundle I ∞ F V] [IsManifold IN ∞ N]
    (hcov : cov.IsMetricCompatible) (f : C^∞⟮IN, N; I, M⟯) :
    (cov.pullback (J := IN) (ContinuousMap.ofClass f)).IsMetricCompatible := by
  rw [isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  simp only [pullback_apply]
  exact hcov.mvfderiv_inner_alongMap (f := ContinuousMap.ofClass f)
    (f.contMDiff.mdifferentiableAt (by simp))
    (TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback _ hσ)
    (TauCeti.Manifold.mdifferentiableAt_sectionCoord_of_mdifferentiableAt_pullback _ hτ) (X x)

/-- *The phase form of a pulled-back section* is the pullback of its phase form: for the pullback
connection on $`f\cdot V` along a map {lean}`f` differentiable at {lean}`y`, the field $`J \circ f`
and a section {lean}`u` of {lean}`V` differentiable at {lean}`f y`,
$`\langle J u, \nabla_v (u \circ f) \rangle = \langle J u, \nabla_{df\, v} u \rangle`. -/
theorem phaseForm_pullback_comp (J : Π x : M, V x →L[ℝ] V x) {u : Π x : M, V x}
    {f : C(N, M)} {y : N} (hf : MDifferentiableAt IN I f y) (hu : MDiffAt (T% u) (f y))
    (v : TangentSpace IN y) :
    (cov.pullback (J := IN) f).phaseForm (fun z ↦ J (f z)) (fun z ↦ u (f z)) y v =
      cov.phaseForm J u (f y) (mfderiv IN I f y v) := by
  have h := pullback_apply_comp cov (J := IN) f hf hu
  -- The fibres of `f*V` are those of `V` by definition, but `rw` cannot see through the pullback
  -- bundle at reducible transparency, so the two defining equations are chained explicitly.
  exact (phaseForm_apply _ _ _ _ _).trans <| (congrArg (inner ℝ (J (f y) (u (f y))))
    (congrArg (fun L : TangentSpace IN y →L[ℝ] V (f y) ↦ L v) h)).trans
      (phaseForm_apply _ _ _ _ _).symm

end CovariantDerivative
