/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Related
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
public import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity
import scripts.DocRoles

set_option doc.verso true

/-!
# Flows of horizontal lifts and the transport of fibres

Let $`D` be an Ehresmann connection on a map $`f : P \to B` between boundaryless manifolds, and let
$`X^h` be the horizontal lift of a $`C^1` vector field $`X` on $`B`
({name}`TauCeti.IsEhresmannConnection.horizontalLiftField`), assumed $`C^1` as well; this holds for
instance for a $`C^1` connection on a $`C^2` map
({name}`TauCeti.IsEhresmannConnection.contMDiff_horizontalLiftField`). As $`X^h` is $`f`-related to
$`X`, its integral curves project to integral curves of $`X`. If $`f` is *proper*, the converse
holds as far as existence goes: an integral curve of $`X^h` stays, over each compact time interval,
in the preimage of a compact arc of an integral curve of $`X`, which is compact, so by the escape
lemma it lives as long as the integral curve of $`X` below it. This argument applies to any pair of
$`C^1` fields related by a proper map
({name}`MDifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap`). Hence the maximal integral
curves of $`X^h` and of $`X` have the same intervals of existence
({forward}`TauCeti.IsEhresmannConnection.maximalIntegralCurveInterval_horizontalLiftField`), the
flows are intertwined at every time, $`f \circ \varphi^{X^h}_t = \varphi^X_t \circ f`
({forward}`TauCeti.IsEhresmannConnection.apply_flowOf_horizontalLiftField`), and the horizontal lift
of a complete vector field is complete
({forward}`TauCeti.IsEhresmannConnection.isCompleteVectorField_horizontalLiftField`). No compactness
of $`P` and no completeness of the connection is assumed: properness of $`f` replaces both. Without
it the lifts can escape in finite time, as for the first projection of
$`\mathbb{R}^2 \setminus \{0\}` onto $`\mathbb{R}`.

Since the time-$`t` map of the lifted flow covers that of $`X`, it carries the fibre $`f^{-1}(b)`
onto the fibre $`f^{-1}(\varphi^X_t b)`. On a connected base any point $`x` is carried to any other
point $`y` by the time-one flow of a compactly supported smooth vector field (Milnor's homogeneity
lemma, {name}`TauCeti.exists_flowOf_one_eq`). Lifting that field gives, for a proper smooth
submersion $`f` onto a connected base, a diffeomorphism $`\Phi` of $`P` covering a diffeomorphism
$`\psi` of $`B` with $`\psi x = y` ({forward}`Manifold.IsSubmersion.exists_diffeomorph_semiconj`),
so that $`\Phi` carries the fibre $`f^{-1}(x)` onto the fibre $`f^{-1}(y)`
({forward}`Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`). In particular all
fibres of a proper submersion onto a connected base are homeomorphic
({forward}`Manifold.IsSubmersion.nonempty_homeomorph_preimage_singleton`). This is the fibre
comparison in Ehresmann's fibration theorem; its local triviality is not proved here.

## Main results

* {forward}`TauCeti.IsEhresmannConnection.maximalIntegralCurveInterval_horizontalLiftField`: over a
  proper map, a $`C^1` vector field and its $`C^1` horizontal lift have the same maximal intervals
  of existence.
* {forward}`TauCeti.IsEhresmannConnection.apply_flowOf_horizontalLiftField`: the flow of the lift
  covers the flow of the field.
* {forward}`TauCeti.IsEhresmannConnection.isCompleteVectorField_horizontalLiftField`: over a proper
  map, $`C^1` horizontal lifts of complete $`C^1` vector fields are complete.
* {forward}`Manifold.IsSubmersion.exists_diffeomorph_semiconj`: over a connected base, a proper
  smooth submersion has diffeomorphisms of its source covering diffeomorphisms of the base which
  move a given point to any other point.
* {forward}`Manifold.IsSubmersion.exists_diffeomorph_image_preimage_singleton_eq`,
  {forward}`Manifold.IsSubmersion.nonempty_homeomorph_preimage_singleton`: any two fibres of a
  proper smooth submersion onto a connected base are carried onto each other by a diffeomorphism of
  the source, and are homeomorphic.

## References

* C. Ehresmann, _Les connexions infinitésimales dans un espace fibré différentiable_, Colloque de
  topologie (espaces fibrés), Bruxelles (1950), 29–55.
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer
  (1993), Lemma 9.2 and §9.9 (complete connections and Ehresmann's fibration theorem).
* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia
  (1965), §4, Homogeneity Lemma.
-/

public section

open Set Function Manifold
open scoped Manifold ContDiff

namespace TauCeti.IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [IsManifold I 1 P]
  [BoundarylessManifold I P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B] [IsManifold J 1 B]
  [BoundarylessManifold J B]
  {n : ℕ∞ω} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D) {X : Π b : B, TangentSpace J b}

include hD

/-- *Lifted integral curves live as long as the curves below them.* Over a proper map, if {lean}`X`
and its horizontal lift $`X^h` are both $`C^1`, the maximal integral curve of $`X^h` through
{lean}`x` is defined exactly on the maximal interval of the integral curve of {lean}`X` through
{lean}`f x`. -/
theorem maximalIntegralCurveInterval_horizontalLiftField (hfp : IsProperMap f)
    (hX : CMDiff 1 (T% X)) (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (x : P) :
    maximalIntegralCurveInterval (hD.horizontalLiftField X) x =
      maximalIntegralCurveInterval X (f x) :=
  hD.mdifferentiable.maximalIntegralCurveInterval_eq_of_isProperMap hfp hXh hX
    (hD.mfderiv_horizontalLiftField X) x

/-- Over a proper map, if {lean}`X` and its horizontal lift $`X^h` are both $`C^1`, the flow domain
of $`X^h` is the preimage of that of {lean}`X`. -/
theorem flowDomain_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) :
    flowDomain (hD.horizontalLiftField X) = Prod.map id f ⁻¹' flowDomain X :=
  hD.mdifferentiable.flowDomain_eq_preimage_of_isProperMap hfp hXh hX
    (hD.mfderiv_horizontalLiftField X)

/-- *The flow of a horizontal lift covers the flow of the field.* Over a proper map, if {lean}`X`
and its horizontal lift $`X^h` are both $`C^1`, then $`f(\varphi^{X^h}_t(x)) = \varphi^X_t(f(x))` at
every time {lean}`t`, inside and outside the flow domains. -/
theorem apply_flowOf_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (t : ℝ) (x : P) :
    f (flowOf (hD.horizontalLiftField X) t x) = flowOf X t (f x) :=
  hD.mdifferentiable.apply_flowOf_of_isProperMap hfp hXh hX (hD.mfderiv_horizontalLiftField X) t x

/-- *Horizontal lifts of complete vector fields are complete* over a proper map, provided the
field and its lift are $`C^1`. -/
theorem isCompleteVectorField_horizontalLiftField (hfp : IsProperMap f) (hX : CMDiff 1 (T% X))
    (hXh : CMDiff 1 (T% (hD.horizontalLiftField X))) (hXc : IsCompleteVectorField X) :
    IsCompleteVectorField (hD.horizontalLiftField X) :=
  hD.mdifferentiable.isCompleteVectorField_of_isProperMap hfp hXh hX
    (hD.mfderiv_horizontalLiftField X) hXc

end TauCeti.IsEhresmannConnection

namespace Manifold.IsSubmersion

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B] [IsManifold J ∞ B]
  [BoundarylessManifold J B] [PreconnectedSpace B]
  {f : P → B}

/-- *Transport of fibres of a proper submersion.* Let $`f : P \to B` be a proper smooth submersion
onto a connected base. For any two points {lean}`x` and {lean}`y` of {lean}`B`, some diffeomorphism
$`\Phi` of {lean}`P` covers a diffeomorphism $`\psi` of {lean}`B` with $`\psi x = y`, that is
$`f \circ \Phi = \psi \circ f`. -/
theorem exists_diffeomorph_semiconj (hf : IsSubmersion I J ∞ f) (hfp : IsProperMap f)
    (x y : B) :
    ∃ (Φ : P ≃ₘ⟮I, I⟯ P) (ψ : B ≃ₘ⟮J, J⟯ B), Semiconj f Φ ψ ∧ ψ x = y := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨D, hD⟩ := hf.exists_isEhresmannConnection (m := ⊤) (by simp)
  obtain ⟨v, hv, ⟨K, hK, hvK⟩, hxy⟩ := exists_flowOf_one_eq (I := J) x y
  have hv1 : CMDiff 1 (T% v) := hv.of_le (by simp)
  have hvh : CMDiff ∞ (T% (hD.horizontalLiftField v)) :=
    hD.contMDiff_horizontalLiftField hf.contMDiff (by simp) hv
  have hvh1 : CMDiff 1 (T% (hD.horizontalLiftField v)) := hvh.of_le (by simp)
  have hvc : IsCompleteVectorField v := isCompleteVectorField_of_isCompact_of_eq_zero_off hv1 hK hvK
  have hvhc := hD.isCompleteVectorField_horizontalLiftField hfp hv1 hvh1 hvc
  refine ⟨globalFlowDiffeomorph hvhc (n := ⊤) le_top hvh 1,
    globalFlowDiffeomorph hvc (n := ⊤) le_top hv 1, fun p ↦ ?_, ?_⟩
  · simp only [globalFlowDiffeomorph_apply, ← flowOf_eq_globalFlow hvh1 hvhc,
      ← flowOf_eq_globalFlow hv1 hvc]
    exact hD.apply_flowOf_horizontalLiftField hfp hv1 hvh1 1 p
  · rw [globalFlowDiffeomorph_apply, ← flowOf_eq_globalFlow hv1 hvc, hxy]

/-- *Fibres of a proper submersion are carried onto each other.* For a proper smooth submersion
$`f : P \to B` onto a connected base, any fibre $`f^{-1}(x)` is carried onto any other fibre
$`f^{-1}(y)` by a diffeomorphism of {lean}`P`. -/
theorem exists_diffeomorph_image_preimage_singleton_eq (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (x y : B) :
    ∃ Φ : P ≃ₘ⟮I, I⟯ P, Φ '' (f ⁻¹' {x}) = f ⁻¹' {y} := by
  obtain ⟨Φ, ψ, hΦ, hψ⟩ := hf.exists_diffeomorph_semiconj hfp x y
  refine ⟨Φ, Subset.antisymm ?_ fun q hq ↦ ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, hΦ p, mem_singleton_iff.1 hp, hψ, mem_singleton_iff]
  · have h := hΦ (Φ.symm q)
    rw [Φ.apply_symm_apply, mem_singleton_iff.1 hq, ← hψ] at h
    exact mem_singleton_iff.2 (ψ.injective h.symm)

/-- *All fibres of a proper submersion onto a connected base are homeomorphic.* -/
theorem nonempty_homeomorph_preimage_singleton (hf : IsSubmersion I J ∞ f)
    (hfp : IsProperMap f) (x y : B) :
    Nonempty (f ⁻¹' {x} ≃ₜ f ⁻¹' {y}) := by
  obtain ⟨Φ, hΦ⟩ := hf.exists_diffeomorph_image_preimage_singleton_eq hfp x y
  exact ⟨(Φ.toHomeomorph.image _).trans (Homeomorph.setCongr hΦ)⟩

end Manifold.IsSubmersion
