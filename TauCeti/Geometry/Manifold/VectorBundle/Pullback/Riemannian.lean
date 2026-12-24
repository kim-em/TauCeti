/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The pullback of a Riemannian bundle

Let $`V \to B` be a real vector bundle whose fibres carry inner products depending $`C^n` on the
base point ({name}`IsContMDiffRiemannianBundle`), and let $`f : X \to B` be a $`C^n` map. The fibre
of the pullback bundle $`f\cdot V` over $`x` is the fibre $`V(f(x))`, with its inner product, and
these inner products again depend $`C^n` on $`x`: $`f\cdot V` is a $`C^n` Riemannian bundle
({forward}`Bundle.Pullback.isContMDiffRiemannianBundle`). The bundle is taken along the continuous
map {name}`ContinuousMap.ofClass` applied to $`f` underlying $`f`.

A $`C^n` family $`g` of bilinear forms defining the inner products of $`V` pulls back to the family
$`x \mapsto g(f(x))`. In the pulled-back chart at $`x_0` it reads, near $`x_0`, as $`g` does in the
chart of $`V` at $`f x_0` ({name}`ContinuousLinearMap.inCoordinates_pullback_of_mem₂`), so it is
$`C^n` as $`g \circ f` is. This is the argument for the continuous sibling
{name (scope := "TauCeti.Topology.VectorBundle.Riemannian.Pullback")}`Bundle.Pullback.instIsContinuousRiemannianBundle`.

## Main results

* {forward}`Bundle.Pullback.isContMDiffRiemannianBundle`: the pullback of a $`C^n` Riemannian bundle
  along a $`C^n` map is a $`C^n` Riemannian bundle.
-/

public section

open Bundle ContinuousLinearMap Filter
open scoped Manifold

noncomputable section

namespace Bundle.Pullback

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : WithTop ℕ∞}

/-- *The pullback of a $`C^n` Riemannian bundle along a $`C^n` map is a $`C^n` Riemannian
bundle*: the inner products of the fibres $`V(f(x))` of $`f\cdot V` depend $`C^n` on $`x`. -/
instance isContMDiffRiemannianBundle [h : IsContMDiffRiemannianBundle IB n F V]
    (f : C^n⟮IX, X; IB, B⟯) :
    IsContMDiffRiemannianBundle IX n F (ContinuousMap.ofClass f *ᵖ V) := by
  obtain ⟨g, hg, hgi⟩ := h.exists_contMDiff
  refine ⟨⟨fun x ↦ g (f x), fun x₀ ↦ ?_, fun x v w ↦ hgi (f x) v w⟩⟩
  have hc := (hg (f x₀)).comp x₀ (f.contMDiff x₀)
  rw [contMDiffAt_hom_bundle] at hc ⊢
  refine ⟨contMDiffAt_id, hc.2.congr_of_eventuallyEq ?_⟩
  have hmem := (trivializationAt F V (f x₀)).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' (f x₀))
  filter_upwards [f.contMDiff.continuous.continuousAt.preimage_mem_nhds hmem] with x hx
  exact inCoordinates_pullback_of_mem₂ (ContinuousMap.ofClass f) x₀ x (g (f x)) hx hx

end Bundle.Pullback
