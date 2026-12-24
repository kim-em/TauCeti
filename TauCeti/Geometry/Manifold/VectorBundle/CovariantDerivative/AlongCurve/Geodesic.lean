/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Acceleration
import scripts.DocRoles

set_option doc.verso true

/-!
# Geodesics of a connection

A curve $`\gamma` is a _geodesic_ of a covariant derivative $`\nabla` on the tangent bundle when its
velocity is parallel along it: its covariant acceleration $`D_t \gamma'` vanishes. This file
introduces that predicate for an arbitrary connection $`\operatorname{cov}` on $`TM`, with no
metric, torsion or regularity hypothesis on $`\operatorname{cov}`, and develops the part of its API
that uses only the acceleration.

The predicate is stated _within_ a parameter set $`s`: a geodesic segment on a closed interval and a
geodesic on an open interval or on all of the parameter field are the same notion at different
values of $`s`. The velocity {name}`TauCeti.Manifold.curveVelocityWithin` and the acceleration
{name}`CovariantDerivative.accelerationWithin` are then read within $`s`, and the predicate carries
{name}`UniqueDiffOn` 𝕜 $`s`, under which these derivatives within $`s` are determined by the curve,
and the $`C^2` regularity of $`\gamma` on $`s`, under which the chart reading
$`u'' + \Gamma (u', u')` of the acceleration is one between honest derivatives.

The predicate asserts the equation and nothing else: it is independent of whether solutions exist
or are unique, which depends on the regularity of the connection's Christoffel maps.  Like the
covariant acceleration it is built on, it is stated for a finite-dimensional model space.

The Riemannian geodesics
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic")}`TauCeti.Manifold.IsGeodesicCurveOn`
are the geodesics of the Levi-Civita connection of a Riemannian metric
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic")}`TauCeti.Manifold.isGeodesicCurveOn_iff_isGeodesicOn`),
and a connection compatible with a nondegenerate metric $`g` of any signature keeps
$`g(\gamma', \gamma')` constant along its geodesics
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric")}`CovariantDerivative.IsGeodesicOn.apply_curveVelocityWithin_self_eq`).

## Main definitions and results

* {forward}`CovariantDerivative.IsGeodesicOn`: $`\gamma` is a geodesic of $`\operatorname{cov}` on
  the parameter set $`s`.
* {forward}`CovariantDerivative.isGeodesicOn_iff_chart`: *the geodesic equation in a chart*, the
  second-order equation $`u'' + \Gamma (u', u') = 0` for the curve read in the extended chart at its
  current point.
* {forward}`CovariantDerivative.isGeodesicOn_iff_of_isOpen`: on an open parameter set the equation
  is the unrestricted one; {forward}`CovariantDerivative.isGeodesicOn_univ_iff` is the all-time
  case.
* {forward}`CovariantDerivative.isGeodesicOn_const`: constant curves are geodesics.
* {forward}`CovariantDerivative.IsGeodesicOn.congr`: the predicate depends only on the values of the
  curve on $`s`, and {forward}`CovariantDerivative.IsGeodesicOn.congr_covariantDerivative` only on
  the action of the connection on vector fields differentiable along the curve.
* {forward}`CovariantDerivative.IsGeodesicOn.comp_affine` and
  {forward}`CovariantDerivative.IsGeodesicOn.mono`: geodesics are preserved by affine changes of
  parameter and by restriction.
* {forward}`CovariantDerivative.IsGeodesicOn.alongCurveWithin_smul_curveVelocityWithin`: along a
  geodesic, $`D_t (f \gamma') = f' \gamma'`.

## References

* B. O'Neill, _Semi-Riemannian Geometry with Applications to Relativity_, Academic Press, 1983,
  Ch. 3: geodesics of the Levi-Civita connection of a metric of any signature.
* S. Kobayashi, K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Wiley, 1963, Ch. III:
  geodesics of an affine connection.
* The affine reparametrization argument follows
  [ParallelReparametrization.lean][ParallelReparametrization] in the Apache-2.0
  [frenzymath/Poincare-Conjecture](https://github.com/frenzymath/Poincare-Conjecture) repository,
  revision [24f32e4d600878bfaac6bc2f2f9324175571c321][PoincareConjecture-24f32e4], as adapted for
  Riemannian geodesics in
  {module -checked}`TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization`.

[ParallelReparametrization]: https://github.com/frenzymath/Poincare-Conjecture/blob/24f32e4d600878bfaac6bc2f2f9324175571c321/formalized-sources/LeeRiemannian/LeeLib/Ch04/ParallelReparametrization.lean
[PoincareConjecture-24f32e4]: https://github.com/frenzymath/Poincare-Conjecture/tree/24f32e4d600878bfaac6bc2f2f9324175571c321
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

open TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {γ : 𝕜 → M} {s u : Set 𝕜} {t : 𝕜}

variable (cov γ s) in
/-- *A geodesic of a connection on a parameter set*: a $`C^2` curve whose covariant acceleration
within {lean}`s`, for the connection {lean}`cov` on the tangent bundle, vanishes at every parameter
of {lean}`s`.

The covariant acceleration is {name}`CovariantDerivative.accelerationWithin`, the derivative along
the curve of the velocity {name}`TauCeti.Manifold.curveVelocityWithin`, both taken within {lean}`s`.
-/
structure IsGeodesicOn : Prop where
  /-- The parameter set has unique derivatives. Without this the derivatives within {lean}`s` are
  not determined by the curve, and the geodesic equation does not say what it should. -/
  uniqueDiffOn : UniqueDiffOn 𝕜 s
  /-- A geodesic is $`C^2` on its parameter set, so the two derivatives in its chart equation are
  genuine derivatives within {lean}`s`. -/
  contMDiffOn : ContMDiffOn 𝓘(𝕜, 𝕜) I 2 γ s
  /-- *The geodesic equation*: the covariant acceleration vanishes at every parameter of {lean}`s`.
-/
  accelerationWithin_eq_zero : ∀ r ∈ s, accelerationWithin cov γ s r = 0

/-- A geodesic is differentiable on its parameter set. -/
theorem IsGeodesicOn.mdifferentiableOn (h : cov.IsGeodesicOn γ s) :
    MDifferentiableOn 𝓘(𝕜, 𝕜) I γ s :=
  h.contMDiffOn.mdifferentiableOn (by norm_num)

/-- A geodesic is continuous on its parameter set. -/
theorem IsGeodesicOn.continuousOn (h : cov.IsGeodesicOn γ s) : ContinuousOn γ s :=
  h.contMDiffOn.continuousOn

/-! ### The geodesic equation in a chart -/

/-- *The geodesic equation in a chart.* A $`C^2` curve is a geodesic of {lean}`cov` on a parameter
set with unique derivatives exactly when, at every parameter of that set, the curve read in the
extended chart centred at its _current_ point solves $`u'' + \Gamma (u', u') = 0`, with $`\Gamma`
the Christoffel map of {lean}`cov` in the tangent-bundle trivialization there. -/
theorem isGeodesicOn_iff_chart (hs : UniqueDiffOn 𝕜 s) :
    cov.IsGeodesicOn γ s ↔ ContMDiffOn 𝓘(𝕜, 𝕜) I 2 γ s ∧ ∀ r ∈ s,
      derivWithin (derivWithin (extChartAt I (γ r) ∘ γ) s) s r +
        christoffelMap (Module.finBasis 𝕜 E)
          (cov.isCovariantDerivativeOn
            (s := (trivializationAt E (TangentSpace I) (γ r)).baseSet)) (γ r)
          (derivWithin (extChartAt I (γ r) ∘ γ) s r)
          (derivWithin (extChartAt I (γ r) ∘ γ) s r) = 0 := by
  refine ⟨fun h ↦ ⟨h.contMDiffOn, fun r hr ↦ ?_⟩, fun ⟨hc, hchart⟩ ↦ ⟨hs, hc, fun r hr ↦ ?_⟩⟩
  · exact (accelerationWithin_eq_zero_iff cov γ h.mdifferentiableOn hr).mp
      (h.accelerationWithin_eq_zero r hr)
  · exact (accelerationWithin_eq_zero_iff cov γ (hc.mdifferentiableOn (by norm_num)) hr).mpr
      (hchart r hr)

/-- Being a geodesic on a parameter set depends only on the values of the curve on that set. -/
theorem IsGeodesicOn.congr {γ' : 𝕜 → M} (h : cov.IsGeodesicOn γ s) (hγ : EqOn γ' γ s) :
    cov.IsGeodesicOn γ' s := by
  have hs := h.uniqueDiffOn
  rw [isGeodesicOn_iff_chart hs] at h ⊢
  refine ⟨h.1.congr hγ, fun r hr ↦ ?_⟩
  have hfirst : EqOn (derivWithin (extChartAt I (γ r) ∘ γ') s)
      (derivWithin (extChartAt I (γ r) ∘ γ) s) s := fun u hu ↦
    derivWithin_congr (fun w hw ↦ congrArg _ (hγ hw)) (congrArg _ (hγ hu))
  rw [hγ hr, derivWithin_congr hfirst (hfirst hr), hfirst hr]
  exact h.2 r hr

/-- Two curves agreeing on a parameter set are geodesics there together. -/
theorem isGeodesicOn_congr {γ' : 𝕜 → M} (hγ : EqOn γ' γ s) :
    cov.IsGeodesicOn γ' s ↔ cov.IsGeodesicOn γ s :=
  ⟨fun h ↦ h.congr hγ.symm, fun h ↦ h.congr hγ⟩

/-- Being a geodesic depends on the connection only through its action on vector fields
differentiable at the points of the curve. -/
theorem IsGeodesicOn.congr_covariantDerivative
    {cov' : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (h : cov.IsGeodesicOn γ s)
    (hcov : ∀ r ∈ s, ∀ ⦃Y : Π y : M, TangentSpace I y⦄, MDiffAt (T% Y) (γ r) →
      cov Y (γ r) = cov' Y (γ r)) :
    cov'.IsGeodesicOn γ s where
  uniqueDiffOn := h.uniqueDiffOn
  contMDiffOn := h.contMDiffOn
  accelerationWithin_eq_zero r hr := by
    rw [← accelerationWithin_congr_covariantDerivative (hcov r hr)]
    exact h.accelerationWithin_eq_zero r hr

/-! ### Open parameter sets -/

/-- On an open parameter set, the geodesic equation is the unrestricted one. -/
theorem isGeodesicOn_iff_of_isOpen (hs : IsOpen s) :
    cov.IsGeodesicOn γ s ↔ ContMDiffOn 𝓘(𝕜, 𝕜) I 2 γ s ∧ ∀ r ∈ s, acceleration cov γ r = 0 := by
  refine ⟨fun h ↦ ⟨h.contMDiffOn, fun r hr ↦ ?_⟩,
    fun ⟨hc, hzero⟩ ↦ ⟨hs.uniqueDiffOn, hc, fun r hr ↦ ?_⟩⟩
  · rw [← accelerationWithin_of_mem_nhds cov γ (hs.mem_nhds hr)]
    exact h.accelerationWithin_eq_zero r hr
  · rw [accelerationWithin_of_mem_nhds cov γ (hs.mem_nhds hr)]
    exact hzero r hr

/-- A geodesic on all of the parameter field, spelled out. -/
theorem isGeodesicOn_univ_iff :
    cov.IsGeodesicOn γ univ ↔ ContMDiff 𝓘(𝕜, 𝕜) I 2 γ ∧ ∀ t, acceleration cov γ t = 0 := by
  simp [isGeodesicOn_iff_of_isOpen isOpen_univ, contMDiffOn_univ]

/-! ### Constant curves -/

variable (cov) in
/-- *A constant curve is a geodesic* of every connection, on every parameter set with unique
derivatives. -/
theorem isGeodesicOn_const (hs : UniqueDiffOn 𝕜 s) (x : M) :
    cov.IsGeodesicOn (fun _ : 𝕜 ↦ x) s where
  uniqueDiffOn := hs
  contMDiffOn := contMDiffOn_const
  accelerationWithin_eq_zero r _ := accelerationWithin_const cov x s r

/-! ### Changes of parameter -/

/-- A geodesic remains a geodesic after the affine change of parameter $`t \mapsto a \cdot t + b`,
provided that map carries the new parameter set into the original one. The case $`a = 0` is included
and gives a constant curve. -/
theorem IsGeodesicOn.comp_affine (h : cov.IsGeodesicOn γ s) (a b : 𝕜)
    (hu : UniqueDiffOn 𝕜 u) (hmaps : MapsTo (fun t : 𝕜 ↦ a * t + b) u s) :
    cov.IsGeodesicOn (γ ∘ fun t : 𝕜 ↦ a * t + b) u where
  uniqueDiffOn := hu
  contMDiffOn := h.contMDiffOn.comp (by fun_prop : ContDiffOn 𝕜 2 _ u).contMDiffOn hmaps
  accelerationWithin_eq_zero t ht := by
    have hderiv : EqOn (derivWithin (fun r : 𝕜 ↦ a * r + b) u) (fun _ ↦ a) u := fun r hr ↦
      ((hasDerivAt_const_mul a).add_const b).hasDerivWithinAt.derivWithin (hu r hr)
    -- By the chain rule for the acceleration, the reparametrized acceleration is `a²` times the
    -- original one, since the affine map has vanishing second derivative.
    rw [accelerationWithin_comp_of_contDiffOn cov γ h.uniqueDiffOn h.contMDiffOn hu
        (by fun_prop) hmaps ht,
      derivWithin_congr hderiv (hderiv ht), derivWithin_fun_const,
      h.accelerationWithin_eq_zero _ (hmaps ht)]
    simp

/-- A geodesic remains a geodesic after restriction to a smaller parameter set with unique
derivatives.  The smaller set need not be open or an interval. -/
theorem IsGeodesicOn.mono (h : cov.IsGeodesicOn γ s) (hu : UniqueDiffOn 𝕜 u) (hus : u ⊆ s) :
    cov.IsGeodesicOn γ u := by
  simpa [Function.comp_def] using h.comp_affine 1 0 hu (fun t ht ↦ by simpa using hus ht)

/-! ### Scalar multiples of the velocity -/

/-- Along a geodesic, the covariant derivative of a scalar multiple $`f \gamma'` of the velocity is
$`f' \gamma'`, since the velocity field of a geodesic is parallel. -/
theorem IsGeodesicOn.alongCurveWithin_smul_curveVelocityWithin
    (h : cov.IsGeodesicOn γ s) {f : 𝕜 → 𝕜} (ht : t ∈ s) (hf : DifferentiableWithinAt 𝕜 f s t) :
    alongCurveWithin cov γ (fun r ↦ f r • curveVelocityWithin I γ s r) s t =
      derivWithin f s t • curveVelocityWithin I γ s t := by
  rw [alongCurveWithin_smul _ γ _ f s hf
      (differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn h.contMDiffOn ht
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))),
    ← accelerationWithin_def, h.accelerationWithin_eq_zero t ht, smul_zero, add_zero]

end CovariantDerivative
