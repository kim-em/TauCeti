/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Flow.Related
import scripts.DocRoles

set_option doc.verso true

/-!
# Diffeomorphisms intertwine maximal flows

Let $`\psi : M \to M'` be a $`C^n` diffeomorphism, $`n \ne 0`, carrying a vector field $`X` on $`M`
to a vector field $`Y` on $`M'`: $`d\psi_x(X(x)) = Y(\psi(x))` for every $`x`. Then $`\psi` sends
integral curves of $`X` to integral curves of $`Y`, and its inverse carries $`Y` back to $`X`
({forward}`Diffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`). Hence the maximal interval of
existence of $`Y` through $`\psi x` is that of $`X` through $`x`
({forward}`Diffeomorph.maximalIntegralCurveInterval_apply`), and $`\psi` conjugates the maximal
flows:

$`\psi(\operatorname{flowOf}(X, t, x)) = \operatorname{flowOf}(Y, t, \psi(x))`
({forward}`Diffeomorph.apply_flowOf`).

This holds at every time, inside and outside the flow domain, since outside it both sides take the
junk value of the initial point. The comparison of intervals needs no regularity of the fields;
the identification of the flows uses uniqueness of integral curves of $`Y`, so $`Y` is $`C^1` on a
Hausdorff boundaryless manifold.

## Main results

* {forward}`Diffeomorph.mfderiv_symm_apply_eq_of_mfderiv_apply_eq`: the inverse of a diffeomorphism
  carrying $`X` to $`Y` carries $`Y` to $`X`.
* {forward}`Diffeomorph.isMIntegralCurveOn_comp_iff`: a diffeomorphism carrying $`X` to $`Y`
  identifies integral curves of $`X` and of $`Y` on every parameter set.
* {forward}`Diffeomorph.maximalIntegralCurveInterval_apply`,
  {forward}`Diffeomorph.mem_flowDomain_apply_iff`: related fields have the same maximal intervals of
  existence at corresponding points.
* {forward}`Diffeomorph.apply_flowOf`: a diffeomorphism carrying $`X` to $`Y` conjugates their
  maximal flows.

* {forward}`Diffeomorph.flowOf_mpullback`: pulling back a field conjugates its maximal flow.
* {forward}`VectorField.mpullback_eq_zero_of_eq_zero_off`: pullback along any map preserves
  vanishing off the preimage.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 9.13 (naturality of flows).
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace VectorField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {H' : Type*} [TopologicalSpace H'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {Y : (y : M') → TangentSpace I' y}

/-- If the vector field {lean}`Y` vanishes off {lean}`K`, its pullback by {lean}`f` vanishes off the
preimage {lean}`f ⁻¹' K`. -/
theorem mpullback_eq_zero_of_eq_zero_off {f : M → M'} {K : Set M'}
    (hY : ∀ y ∉ K, Y y = 0) :
    ∀ x ∉ f ⁻¹' K, mpullback I I' f Y x = 0 := by
  intro x hx
  simp only [mpullback_apply, hY _ hx, map_zero]

end VectorField

namespace Diffeomorph

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω} (ψ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0)
  {X : (x : M) → TangentSpace I x} {Y : (y : M') → TangentSpace I' y}

include hn

/-- If a diffeomorphism carries the vector field {lean}`X` to {lean}`Y`, its inverse carries
{lean}`Y` to {lean}`X`. -/
theorem mfderiv_symm_apply_eq_of_mfderiv_apply_eq
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) (y : M') :
    mfderiv I' I ψ.symm y (Y y) = X (ψ.symm y) := by
  obtain ⟨x, rfl⟩ := ψ.toEquiv.surjective y
  rw [coe_toEquiv, ← hXY x, ψ.mfderiv_symm_apply_mfderiv_apply hn, ψ.symm_apply_apply]

/-- *A diffeomorphism conjugates integral curves.* If {lean}`ψ` carries {lean}`X` to {lean}`Y`, then
$`\psi \circ \gamma` is an integral curve of {lean}`Y` on a parameter set {lean}`s` exactly when
{lean}`γ` is an integral curve of {lean}`X` on {lean}`s`. -/
theorem isMIntegralCurveOn_comp_iff
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) {γ : ℝ → M} {s : Set ℝ} :
    IsMIntegralCurveOn (ψ ∘ γ) Y s ↔ IsMIntegralCurveOn γ X s := by
  refine ⟨fun hγ ↦ ?_, fun hγ ↦
    hγ.map_of_mfderiv_eq (fun _ _ ↦ ψ.mdifferentiable hn _) (fun _ _ ↦ hXY _)⟩
  have h := hγ.map_of_mfderiv_eq (fun _ _ ↦ ψ.symm.mdifferentiable hn _)
    (fun _ _ ↦ ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY _)
  simpa only [Function.comp_def, ψ.symm_apply_apply] using h

/-- *Related vector fields have the same maximal intervals.* If a diffeomorphism {lean}`ψ` carries
{lean}`X` to {lean}`Y`, the maximal interval of existence of {lean}`Y` through {lean}`ψ x` is that
of {lean}`X` through {lean}`x`. -/
theorem maximalIntegralCurveInterval_apply
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) (x : M) :
    maximalIntegralCurveInterval Y (ψ x) = maximalIntegralCurveInterval X x := by
  refine Subset.antisymm ?_ ((ψ.mdifferentiable hn).maximalIntegralCurveInterval_subset hXY x)
  have h := (ψ.symm.mdifferentiable hn).maximalIntegralCurveInterval_subset
    (ψ.mfderiv_symm_apply_eq_of_mfderiv_apply_eq hn hXY) (ψ x)
  rwa [ψ.symm_apply_apply] at h

/-- If a diffeomorphism {lean}`ψ` carries {lean}`X` to {lean}`Y`, the flow of {lean}`Y` is defined
at {lean}`(t, ψ x)` exactly when the flow of {lean}`X` is defined at $`(t, x)`. -/
theorem mem_flowDomain_apply_iff
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) {t : ℝ} {x : M} :
    (t, ψ x) ∈ flowDomain Y ↔ (t, x) ∈ flowDomain X := by
  rw [mem_flowDomain, mem_flowDomain, ψ.maximalIntegralCurveInterval_apply hn hXY]

variable [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']

/-- *Naturality of flows.* A diffeomorphism {lean}`ψ` carrying the vector field {lean}`X` to the
$`C^1` vector field {lean}`Y` conjugates their maximal flows:
{lean}`ψ (flowOf X t x) = flowOf Y t (ψ x)`. Outside the flow domain both sides are the junk value
{lean}`ψ x`. -/
theorem apply_flowOf (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (hXY : ∀ x, mfderiv I I' ψ x (X x) = Y (ψ x)) (t : ℝ) (x : M) :
    ψ (flowOf X t x) = flowOf Y t (ψ x) := by
  by_cases ht : (t, x) ∈ flowDomain X
  · exact (ψ.mdifferentiable hn).apply_flowOf hY hXY ht
  · rw [flowOf_of_notMem ht, flowOf_of_notMem]
    simpa only [mem_flowDomain, ψ.maximalIntegralCurveInterval_apply hn hXY] using
      mt mem_flowDomain.mpr ht

/-- The pullback of a $`C^1` field has the conjugate maximal flow, including at times outside
the flow domain. -/
theorem flowOf_mpullback (hY : CMDiff 1 (fun y ↦ (⟨y, Y y⟩ : TangentBundle I' M')))
    (t : ℝ) (x : M) :
    flowOf (VectorField.mpullback I I' ψ Y) t x = ψ.symm (flowOf Y t (ψ x)) :=
  ψ.symm_apply_apply _ |>.symm.trans
    (congrArg ψ.symm (ψ.apply_flowOf hn hY (ψ.mfderiv_apply_mpullback hn Y) t x))

end Diffeomorph
