/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.LinearizedTransversality
public import TauCeti.Analysis.ODE.TrajectoryOperator.DeterminantLine
import TauCeti.Analysis.Calculus.Morse.RegularLevel
import TauCeti.LinearAlgebra.LinearMap.DomRestrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of the linearized operator along a gradient trajectory

Let $`f` be a $`C^2` function with globally Lipschitz gradient on a finite-dimensional real inner
product space $`E`, $`\varphi` its negative-gradient flow, and $`y` a point on a trajectory running
from a nondegenerate critical point $`p` at $`-\infty` to a nondegenerate critical point $`q` at
$`+\infty`. Along $`s \mapsto \varphi s y` the linearized operator is the trajectory operator

$`D \xi = \xi' + \operatorname{Hess} f(\varphi(s, y)) \xi : W^{1,2}(\mathbb{R}, E) \to L^2(\mathbb{R}, E)`,

whose determinant line $`\det(\ker D) \otimes (\det(\operatorname{coker} D))^*` carries the
orientations of the functional-analytic construction of Morse homology. The finite-dimensional
construction orients the trajectories instead through orientations of the unstable manifold
$`W^u(p)`, the stable manifold $`W^s(q)` and $`E`. This file identifies the two.

The general identification {name}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv` expresses
the determinant line of a trajectory operator through the initial values $`U^-` and $`S^+` of the
solutions of $`v' + A v = 0` decaying in backward and in forward time. For the linearization of the
gradient flow these are the tangent spaces $`T_y W^u(p)` and $`T_y W^s(q)`
({name (full := TauCeti.IsNondegenerateCriticalPoint.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow)}`squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow`
and its forward-time analogue, in the namespace {name}`TauCeti.IsNondegenerateCriticalPoint`), so
that:

* evaluation at time $`0` identifies $`\ker D` with $`T_y W^u(p) \cap T_y W^s(q)`
  ({forward}`TauCeti.kerTrajectoryOperatorHessianOperatorEquiv`);
* $`\det D \simeq \det T_y W^u(p) \otimes \det T_y W^s(q) \otimes (\det E)^*`
  ({forward}`TauCeti.detLineTrajectoryOperatorHessianOperatorEquiv`);
* where $`W^u(p)` and $`W^s(q)` are transverse at $`y`, which makes $`D` onto,
  $`\det(\ker D) \otimes \det E \simeq \det T_y W^u(p) \otimes \det T_y W^s(q)`
  ({forward}`TauCeti.detLineKerTrajectoryOperatorHessianOperatorEquiv`).

The kernel of $`D` contains the infinitesimal translation of the trajectory, whose value at time
$`0` is the velocity $`-\nabla f y`, so $`\ker D` is not yet the tangent space of the space of
unparametrized trajectories. For $`p \ne q` the differential $`df_y` does not vanish on the
velocity, and the short exact sequence

$`0 \to T_y W^u(p) \cap T_y W^s(q) \cap \ker df_y \to T_y W^u(p) \cap T_y W^s(q) \to \mathbb{R} \to 0`

with second map $`df_y` splits off this translation factor:
$`\det (T_y W^u(p) \cap T_y W^s(q) \cap \ker df_y) \otimes \det \mathbb{R} \simeq \det (T_y W^u(p) \cap T_y W^s(q))`
({forward}`TauCeti.detLineUnstableSetInterStableSetLevelEquiv`), which $`\det(\ker D)` is identified
with through {forward}`TauCeti.kerTrajectoryOperatorHessianOperatorEquiv`. Under transversality the
first factor is the tangent space of the level slice $`W^u(p) \cap W^s(q) \cap \{f = f(y)\}`
({name (scope := "TauCeti.Analysis.Calculus.Morse.TrajectorySpace")}`TauCeti.IsNondegenerateCriticalPoint.span_tangentConeAt_unstableSet_inter_stableSet_level`),
which is the space of unparametrized trajectories. The level factor comes first and the factor
$`\mathbb{R}` is read through $`df_y`, so its positive direction is $`\nabla f y`, opposite to the
velocity ({forward}`TauCeti.coe_detLineUnstableSetInterStableSetLevelEquiv_tmul`). This is the order
$`T W^u(p) = T \mathcal{M}(p, q) \oplus \mathbb{R} (-X) \oplus T W^u(q)`, with $`X` the velocity of
the flow, in which
{name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.TrajectoryOrientation")}`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`
orients the spaces of trajectories on manifolds.

## Main definitions

* {forward}`TauCeti.kerTrajectoryOperatorHessianOperatorEquiv`:
  $`\ker D \simeq T_y W^u(p) \cap T_y W^s(q)`.
* {forward}`TauCeti.detLineTrajectoryOperatorHessianOperatorEquiv`:
  $`\det D \simeq \det T_y W^u(p) \otimes \det T_y W^s(q) \otimes (\det E)^*`.
* {forward}`TauCeti.detLineKerTrajectoryOperatorHessianOperatorEquiv`: for transverse $`W^u(p)` and
  $`W^s(q)`, $`\det(\ker D) \otimes \det E \simeq \det T_y W^u(p) \otimes \det T_y W^s(q)`.
* {forward}`TauCeti.detLineUnstableSetInterStableSetLevelEquiv`: for $`p \ne q`,
  $`\det (T_y W^u(p) \cap T_y W^s(q) \cap \ker df_y) \otimes \det \mathbb{R} \simeq \det (T_y W^u(p) \cap T_y W^s(q))`.

## References

* M. Schwarz, _Morse Homology_, Birkhäuser, 1993, Chapter 2 (the linearized operator along a
  gradient trajectory) and Section 3.1 (orientations through determinant lines).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.2 (the translation action and its quotient).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Module TensorProduct
open scoped ENNReal Gradient NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {K : ℝ≥0} {p q y : E}
  {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

/-- *The kernel of the linearized operator is the common tangent space.* Let {lean}`y` lie on a
trajectory of the negative-gradient flow $`\varphi` from a nondegenerate critical point {lean}`p` to
a nondegenerate critical point {lean}`q` of a $`C^2` function with globally Lipschitz gradient.
Evaluation at time $`0` identifies the kernel of
$`\xi \mapsto \xi' + \operatorname{Hess} f(\varphi(s, y)) \xi` on $`W^{1,2}(\mathbb{R}, E)` with the
intersection $`T_y W^u(p) \cap T_y W^s(q)` of the tangent spaces of the unstable set of {lean}`p`
and the stable set of {lean}`q`
({forward}`TauCeti.kerTrajectoryOperatorHessianOperatorEquiv_apply`). -/
def kerTrajectoryOperatorHessianOperatorEquiv (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (negativeGradientFlow f hf s y)) :
    (WeakDerivStep.trajectoryOperator (p := 2) AL).ker ≃ₗ[ℝ]
      ↥(Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y)) :=
  WeakDerivStep.kerTrajectoryOperatorInfEquiv
      (continuous_hessianOperator_negativeGradientFlow hf hfs y) AL hAL ≪≫ₗ
    LinearEquiv.ofEq _ _ (by
      rw [hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu,
        hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys])

/-- {name}`TauCeti.kerTrajectoryOperatorHessianOperatorEquiv` evaluates at time $`0` any continuous
representative of the value of a kernel element. -/
theorem kerTrajectoryOperatorHessianOperatorEquiv_apply (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (negativeGradientFlow f hf s y))
    (u : (WeakDerivStep.trajectoryOperator (p := 2) AL).ker) {v : ℝ → E} (hv : Continuous v)
    (huv : ⇑(WeakDerivStep.prev (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict
        ((⊤ : Opens ℝ) : Set ℝ)))) u.val)
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] v) :
    (kerTrajectoryOperatorHessianOperatorEquiv hp hq hfs hf hyu hys hAL u : E) = v 0 :=
  WeakDerivStep.kerTrajectoryOperatorInfEquiv_apply _ AL hAL u hv huv

/-- *The determinant line of the linearized operator.* Let {lean}`y` lie on a trajectory from a
nondegenerate critical point {lean}`p` to a nondegenerate critical point {lean}`q` of a $`C^2`
function with globally Lipschitz gradient. The determinant line
$`\det(\ker D) \otimes (\det(\operatorname{coker} D))^*` of the linearized operator
$`D \xi = \xi' + \operatorname{Hess} f(\varphi(s, y)) \xi` is identified with
$`\det T_y W^u(p) \otimes \det T_y W^s(q) \otimes (\det E)^*`. This is
{name}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv`, whose spaces of decaying solutions are
the tangent spaces of the unstable set of {lean}`p` and of the stable set of {lean}`q`. -/
def detLineTrajectoryOperatorHessianOperatorEquiv (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (negativeGradientFlow f hf s y)) :
    ((WeakDerivStep.trajectoryOperator (p := 2) AL :
        WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) →ₗ[ℝ]
          Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))).detLine ≃ₗ[ℝ]
      (detLine ℝ ↥(Submodule.span ℝ
          (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y)) ⊗[ℝ]
        detLine ℝ ↥(Submodule.span ℝ
          (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y))) ⊗[ℝ]
        Dual ℝ (detLine ℝ E) :=
  WeakDerivStep.detLineTrajectoryOperatorEquiv
      (continuous_hessianOperator_negativeGradientFlow hf hfs y)
      hp.hasLyapunovForm_hessianOperator hq.hasLyapunovForm_hessianOperator
      (tendsto_hessianOperator_negativeGradientFlow_atBot hfs hf hyu)
      (tendsto_hessianOperator_negativeGradientFlow_atTop hfs hf hys) AL hAL ≪≫ₗ
    LinearEquiv.rTensor _ (TensorProduct.congr
      (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
        (hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu)))
      (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
        (hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys))))

/-- {name}`TauCeti.detLineTrajectoryOperatorHessianOperatorEquiv` applies
{name}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv`, whose value on $`x \otimes \varphi` is
{name}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv_tmul`, and then reads the spaces of
decaying solutions as the tangent spaces $`T_y W^u(p)` and $`T_y W^s(q)`. -/
theorem detLineTrajectoryOperatorHessianOperatorEquiv_tmul (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (negativeGradientFlow f hf s y))
    (x : detLine ℝ (WeakDerivStep.trajectoryOperator (p := 2) AL).ker)
    (φ : Dual ℝ (detLine ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ⧸
      (WeakDerivStep.trajectoryOperator (p := 2) AL).range))) :
    detLineTrajectoryOperatorHessianOperatorEquiv hp hq hfs hf hyu hys hAL (x ⊗ₜ φ) =
      LinearEquiv.rTensor _ (TensorProduct.congr
          (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
            (hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu)))
          (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
            (hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys))))
        (WeakDerivStep.detLineTrajectoryOperatorEquiv
          (continuous_hessianOperator_negativeGradientFlow hf hfs y)
          hp.hasLyapunovForm_hessianOperator hq.hasLyapunovForm_hessianOperator
          (tendsto_hessianOperator_negativeGradientFlow_atBot hfs hf hyu)
          (tendsto_hessianOperator_negativeGradientFlow_atTop hfs hf hys) AL hAL (x ⊗ₜ φ)) :=
  (rfl)

/-- *The determinant line of a transverse linearized operator.* Let {lean}`y` lie on a trajectory
from a nondegenerate critical point {lean}`p` to a nondegenerate critical point {lean}`q` of a
$`C^2` function with globally Lipschitz gradient, at which the unstable set of {lean}`p` and the
stable set of {lean}`q` are transverse, so that the linearized operator $`D` is onto. Then
$`\det(\ker D) \otimes \det E` is identified with $`\det T_y W^u(p) \otimes \det T_y W^s(q)`. This
is {name}`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv`, through the identification of
$`\ker D` with the intersection of the spaces of decaying solutions and the short exact sequence
$`0 \to T_y W^u(p) \cap T_y W^s(q) \to T_y W^u(p) \times T_y W^s(q) \to E \to 0`, whose spaces of
decaying solutions are the tangent spaces of the unstable set of {lean}`p` and of the stable set of
{lean}`q`. -/
def detLineKerTrajectoryOperatorHessianOperatorEquiv (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (negativeGradientFlow f hf s y))
    (htr : Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) = ⊤) :
    detLine ℝ (WeakDerivStep.trajectoryOperator (p := 2) AL).ker ⊗[ℝ] detLine ℝ E ≃ₗ[ℝ]
      detLine ℝ ↥(Submodule.span ℝ
          (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y)) ⊗[ℝ]
        detLine ℝ ↥(Submodule.span ℝ
          (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y)) :=
  WeakDerivStep.detLineKerTrajectoryOperatorEquiv
      (continuous_hessianOperator_negativeGradientFlow hf hfs y) AL hAL (by
        rwa [hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu,
          hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys]) ≪≫ₗ
    TensorProduct.congr
      (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
        (hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu)))
      (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
        (hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys)))

/-- {name}`TauCeti.detLineKerTrajectoryOperatorHessianOperatorEquiv` applies
{name}`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv`, whose value on $`x \otimes z` is
{name}`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv_tmul`, and then reads the spaces of
decaying solutions as the tangent spaces $`T_y W^u(p)` and $`T_y W^s(q)`. -/
theorem detLineKerTrajectoryOperatorHessianOperatorEquiv_tmul
    (hp : IsNondegenerateCriticalPoint f p)
    (hq : IsNondegenerateCriticalPoint f q) (hfs : ContDiff ℝ 2 f) (hf : LipschitzWith K (∇ f))
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (negativeGradientFlow f hf s y))
    (htr : Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊔
      Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) = ⊤)
    (x : detLine ℝ (WeakDerivStep.trajectoryOperator (p := 2) AL).ker) (z : detLine ℝ E) :
    detLineKerTrajectoryOperatorHessianOperatorEquiv hp hq hfs hf hyu hys hAL htr (x ⊗ₜ z) =
      TensorProduct.congr
        (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
          (hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu)))
        (LinearEquiv.detLineCongr (LinearEquiv.ofEq _ _
          (hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys)))
        (WeakDerivStep.detLineKerTrajectoryOperatorEquiv
          (continuous_hessianOperator_negativeGradientFlow hf hfs y) AL hAL (by
            rwa [hp.squareIntegrableSolutionsOn_Iio_hessianOperator_negativeGradientFlow hfs hf hyu,
              hq.squareIntegrableSolutionsOn_Ioi_hessianOperator_negativeGradientFlow hfs hf hys])
          (x ⊗ₜ z)) :=
  (rfl)

/-- At a point {lean}`y` of a nonconstant connecting trajectory, $`df_y` is onto on
$`T_y W^u(p) \cap T_y W^s(q)`: the velocity $`-\nabla f y` lies there and
$`df_y(-\nabla f(y)) = -\|\nabla f(y)\|^2 \ne 0`. -/
private theorem surjective_domRestrict_fderiv (hf : LipschitzWith K (∇ f)) (hpq : p ≠ q)
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q) :
    Function.Surjective ((fderiv ℝ f y : E →ₗ[ℝ] ℝ).domRestrict
      (Submodule.span ℝ (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y))) := by
  have hv := neg_gradient_mem_tangentConeAt_unstableSet_inter_stableSet hf hyu hys
  have hgrad : ∇ f y ≠ 0 := Flow.gradient_ne_zero_of_mem_unstableSet_inter_stableSet
    (fun z ↦ (forall_negativeGradientFlow_eq_self_iff f hf z).2) hpq ⟨hyu, hys⟩
  refine LinearMap.surjective_iff_ne_zero.2 fun h ↦ hgrad ?_
  have h0 := LinearMap.congr_fun h ⟨-∇ f y,
    Submodule.subset_span (tangentConeAt_mono inter_subset_left hv),
    Submodule.subset_span (tangentConeAt_mono inter_subset_right hv)⟩
  simpa [← inner_gradient_left] using h0

/-- *Splitting the translation direction off the common tangent space.* Let {lean}`y` lie on a
trajectory from a nondegenerate critical point {lean}`p` to a different nondegenerate critical point
{lean}`q` of a function with globally Lipschitz gradient. The short exact sequence
$`0 \to T_y W^u(p) \cap T_y W^s(q) \cap \ker df_y \to T_y W^u(p) \cap T_y W^s(q) \to \mathbb{R} \to 0`,
whose second map is $`df_y`, identifies
$`\det (T_y W^u(p) \cap T_y W^s(q) \cap \ker df_y) \otimes \det \mathbb{R}` with
$`\det (T_y W^u(p) \cap T_y W^s(q))` ({name}`TauCeti.detLineShortExactEquiv`). The map $`df_y` is
onto because it does not vanish on the velocity $`-\nabla f y`, which is tangent to
$`W^u(p) \cap W^s(q)`. When $`W^u(p)` and $`W^s(q)` are transverse at {lean}`y`, the first factor is
the tangent space of the level slice $`W^u(p) \cap W^s(q) \cap \{f = f(y)\}`
({name (scope := "TauCeti.Analysis.Calculus.Morse.TrajectorySpace")}`TauCeti.IsNondegenerateCriticalPoint.span_tangentConeAt_unstableSet_inter_stableSet_level`).
-/
def detLineUnstableSetInterStableSetLevelEquiv (hf : LipschitzWith K (∇ f)) (hpq : p ≠ q)
    (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q) :
    detLine ℝ ↥(Submodule.span ℝ
        (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) ⊓
        (fderiv ℝ f y).ker) ⊗[ℝ] detLine ℝ ℝ ≃ₗ[ℝ]
      detLine ℝ ↥(Submodule.span ℝ
        (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y)) :=
  -- The kernel of the restriction of `df_y` is the level part, the range of the inclusion.
  detLineShortExactEquiv (Submodule.inclusion_injective _)
      (LinearMap.exact_inclusion_inf_ker_domRestrict _ (fderiv ℝ f y : E →ₗ[ℝ] ℝ))
      (surjective_domRestrict_fderiv hf hpq hyu hys)

/-- *The value of the translation splitting.* Let {lean}`w` be a vector of
$`T_y W^u(p) \cap T_y W^s(q)` with $`df_y w = 1`, such as $`\|\nabla f(y)\|^{-2} \cdot \nabla f(y)`,
opposite to the velocity. Then {name}`TauCeti.detLineUnstableSetInterStableSetLevelEquiv` sends
$`(u_1 \land \cdots \land u_k) \otimes 1` to $`u_1 \land \cdots \land u_k \land w`: the level factor
first, then the translation direction, read through $`df_y`. -/
theorem coe_detLineUnstableSetInterStableSetLevelEquiv_tmul (hf : LipschitzWith K (∇ f))
    (hpq : p ≠ q) (hyu : y ∈ Flow.unstableSet (negativeGradientFlow f hf) p)
    (hys : y ∈ Flow.stableSet (negativeGradientFlow f hf) q)
    (u : Fin (finrank ℝ ↥(Submodule.span ℝ
        (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) ⊓
        (fderiv ℝ f y).ker)) → ↥(Submodule.span ℝ
        (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y) ⊓
        (fderiv ℝ f y).ker))
    (w : ↥(Submodule.span ℝ
        (tangentConeAt ℝ (Flow.unstableSet (negativeGradientFlow f hf) p) y) ⊓
        Submodule.span ℝ (tangentConeAt ℝ (Flow.stableSet (negativeGradientFlow f hf) q) y)))
    (hw : fderiv ℝ f y w = 1) :
    (detLineUnstableSetInterStableSetLevelEquiv hf hpq hyu hys
        (exteriorPower.ιMulti ℝ _ u ⊗ₜ exteriorPower.ιMulti ℝ _ fun _ ↦ 1) :
        ExteriorAlgebra ℝ _) =
      ExteriorAlgebra.ιMulti ℝ _ (Fin.append (Submodule.inclusion inf_le_left ∘ u)
        fun _ : Fin (finrank ℝ ℝ) ↦ w) := by
  have hg : (fun _ : Fin (finrank ℝ ℝ) ↦ (1 : ℝ)) =
      (fderiv ℝ f y : E →ₗ[ℝ] ℝ).domRestrict _ ∘ fun _ : Fin (finrank ℝ ℝ) ↦ w :=
    funext fun _ ↦ hw.symm
  rw [hg]
  exact coe_detLineShortExactEquiv_tmul _ _ _ u fun _ ↦ w

end TauCeti
