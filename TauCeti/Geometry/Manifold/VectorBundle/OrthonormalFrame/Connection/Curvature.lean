/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection.Associated
import TauCeti.Geometry.Lie.FundamentalVectorField.Orthogonal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The curvature of the connection form of a metric connection

Let $`E \to B` be a smooth Riemannian vector bundle with a metric-compatible $`C^{\infty}` covariant
derivative $`\nabla`, and let $`\omega` be the connection form that $`\nabla` induces on the
orthonormal frame bundle $`\operatorname{Fr}(E)`, with structure group the orthogonal group $`O(V)`
({name}`CovariantDerivative.orthonormalFrameConnectionForm`). Its curvature is
$`F_{\omega} = d\omega + \frac{1}{2} [\omega \wedge \omega]` ({name}`TauCeti.gaugeCurvature`). This
file shows that $`F_{\omega}` is the curvature of $`\nabla`: the curvature operator
$`R^{\nabla}(X, Y) = \nabla_X \nabla_Y - \nabla_Y \nabla_X - \nabla_{[X, Y]}`
({name}`CovariantDerivative.curvatureOperator`) is $`F_{\omega}` acting on $`E` through the frames.

*Transport.* Let $`\Phi_b` identify the fibres of the associated bundle
$`\operatorname{Fr}(E) \times_{O(V)} V` with those of $`E`, $`[\varphi, v] \mapsto \varphi v`. The
covariant derivative $`\nabla^{\omega}` that $`\omega` induces on
$`\operatorname{Fr}(E) \times_{O(V)} V` is $`\nabla` read through $`\Phi`
({name (full := CovariantDerivative.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm)}`covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`,
in the namespace {name}`CovariantDerivative`), and so is its curvature:

$`R^{\nabla^{\omega}}(X, Y)(\Phi^{-1} \tau) = \Phi^{-1}(R^{\nabla}(X, Y) \tau)`

({forward (full := CovariantDerivative.curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm)}`curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`,
and
{forward (full := CovariantDerivative.associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm)}`associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm`
for sections of $`\operatorname{Fr}(E) \times_{O(V)} V`, both in the namespace
{name}`CovariantDerivative`). The curvature at $`x` involves second derivatives, so the identity of
first derivatives is used at every point near $`x`, and the outer covariant derivatives only see
these germs.

*Local frames.* The curvature of an induced connection is the curvature form acting through the
infinitesimal action of the structure group
({name}`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`), and the
Lie algebra of $`O(V)` acts on $`V` by the skew-adjoint endomorphisms attached to it by
{name}`Unitary.lieAlgebraEquiv` ({name}`TauCeti.fundamentalLinearMap_unitary_apply`). So along a
local orthonormal frame $`s`,

$`R^{\nabla}(X, Y) \tau = s((s^* F_{\omega})(X, Y)(s^{-1} \tau))`

({forward}`CovariantDerivative.curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm`):
in the frame, the curvature of $`\nabla` is the curvature form of $`\omega` pulled back along $`s`,
a skew-adjoint endomorphism of $`V`.

For the Levi-Civita connection of a Riemannian manifold, which is metric-compatible, $`\omega` is
the Levi-Civita connection form on the orthonormal frame bundle, and its curvature form is the
Riemann curvature. This is the form in which the Riemann curvature enters the curvature of a spin or
$`\operatorname{Spin}^c` connection on spinors.

## Main results

All in the namespace {name}`CovariantDerivative`:

* {forward (full := CovariantDerivative.curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm)}`curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`:
  the curvature of the connection induced by $`\omega` on $`\operatorname{Fr}(E) \times_{O(V)} V` is
  the curvature of $`\nabla`, read on sections of $`E`.
* {forward (full := CovariantDerivative.associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm)}`associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm`:
  the same, read on sections of $`\operatorname{Fr}(E) \times_{O(V)} V`.
* {forward (full := CovariantDerivative.curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm)}`curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm`:
  in a local orthonormal frame $`s`, the curvature of $`\nabla` is the curvature form of $`\omega`
  pulled back along $`s`.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. I, Interscience, 1963,
  Chapter III, §5 (the curvature of the linear connection determined by a connection in the
  bundle of frames).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer,
  1993, §11.13 and Theorem 11.15 (the curvature of induced connections).
-/

public section

noncomputable section

open Bundle Filter Manifold TauCeti TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace CovariantDerivative

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (Module.finrank ℝ V = Module.finrank ℝ F)]
  (cov : CovariantDerivative IB F E) [ContMDiffCovariantDerivative cov ∞]

section Transport

variable (V) in
/-- *The curvature of the connection form of a metric connection is the curvature of the
connection*, read on sections of {lean}`E`. Let $`\Phi_b` identify the fibres of the bundle
$`\operatorname{Fr}(E) \times_{O(V)} V` associated with the orthonormal frame bundle with those of
{lean}`E`, $`[\varphi, v] \mapsto \varphi v`. For a section {lean}`τ` of {lean}`E` differentiable
near {lean}`x` whose covariant derivatives along {lean}`X` and {lean}`Y` are differentiable at
{lean}`x`, the curvature of the covariant derivative $`\nabla^{\omega}` that the connection form of
$`\nabla` induces on $`\operatorname{Fr}(E) \times_{O(V)} V` satisfies
$`R^{\nabla^{\omega}}(X, Y)(\Phi^{-1} \tau) = \Phi^{-1}(R^{\nabla}(X, Y) \tau)` at {lean}`x`. -/
theorem curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    (hcov : cov.IsMetricCompatible) {X Y : Π y : B, TangentSpace IB y} {τ : ∀ y, E y} {x : B}
    (hτ : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y)
    (hXτ : MDiffAt (T% (fun y ↦ cov τ y (X y))) x)
    (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x) :
    curvatureOperator
        (AssociatedBundle.covariantDerivative (F := V)
          (cov.orthonormalFrameConnectionForm V hcov)) X Y
        (fun y ↦ (associatedLinearIsometryEquiv ℝ F E V y).symm (τ y)) x =
      (associatedLinearIsometryEquiv ℝ F E V x).symm (curvatureOperator cov X Y τ x) := by
  set covω := AssociatedBundle.covariantDerivative (F := V)
    (cov.orthonormalFrameConnectionForm V hcov)
  -- Near `x`, the inner covariant derivatives are those of `∇`, read through `Φ⁻¹`.
  have hinner (Z : Π y : B, TangentSpace IB y) :
      (fun y ↦ covω (fun z ↦ (associatedLinearIsometryEquiv ℝ F E V z).symm (τ z)) y (Z y))
        =ᶠ[𝓝 x] fun y ↦ (associatedLinearIsometryEquiv ℝ F E V y).symm (cov τ y (Z y)) :=
    hτ.mono fun y hy ↦
      cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm V
        hcov hy (Z y)
  -- So the outer covariant derivatives are those of `∇`, read through `Φ⁻¹`.
  have houter (Z W : Π y : B, TangentSpace IB y) (hZ : MDiffAt (T% (fun y ↦ cov τ y (Z y))) x) :
      covω (fun y ↦ covω (fun z ↦ (associatedLinearIsometryEquiv ℝ F E V z).symm (τ z)) y (Z y))
          x (W x) =
        (associatedLinearIsometryEquiv ℝ F E V x).symm
          (cov (fun y ↦ cov τ y (Z y)) x (W x)) := by
    have hd : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
        ((associatedLinearIsometryEquiv ℝ F E V y).symm (cov τ y (Z y)))) x :=
      (mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).1 (by simpa using hZ)
    rw [covω.isCovariantDerivativeOn.congr_of_eventuallyEq
      (hd.congr_of_eventuallyEq ((hinner Z).mono fun y hy ↦ by simp only [hy])) hd univ_mem
      (hinner Z)]
    exact cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
      V hcov hZ (W x)
  rw [curvatureOperator_apply, curvatureOperator_apply, houter Y X hYτ, houter X Y hXτ,
    cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm V
      hcov hτ.self_of_nhds, LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_sub]

/-- *The curvature of the connection form of a metric connection is the curvature of the
connection*, read on sections of the associated bundle. Let $`\Phi_b` identify the fibres of the
bundle $`\operatorname{Fr}(E) \times_{O(V)} V` associated with the orthonormal frame bundle with
those of {lean}`E`, $`[\varphi, v] \mapsto \varphi v`. For a section {lean}`σ` of
$`\operatorname{Fr}(E) \times_{O(V)} V` differentiable near {lean}`x` whose covariant derivatives
along {lean}`X` and {lean}`Y` for the covariant derivative $`\nabla^{\omega}` that the connection
form of $`\nabla` induces are differentiable at {lean}`x`, the curvature of $`\nabla^{\omega}`
satisfies $`\Phi_x(R^{\nabla^{\omega}}(X, Y) \sigma) = R^{\nabla}(X, Y)(\Phi \sigma)` at {lean}`x`.
-/
theorem associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) {X Y : Π y : B, TangentSpace IB y}
    {σ : ∀ y, AssociatedBundle (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) V y} {x : B}
    (hσ : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun z ↦ TotalSpace.mk' V z (σ z)) y)
    (hXσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
      (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ y
        (X y))) x)
    (hYσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
      (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ y
        (Y y))) x) :
    associatedLinearIsometryEquiv ℝ F E V x
        (curvatureOperator
          (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov)) X Y
          σ x) =
      curvatureOperator cov X Y (fun y ↦ associatedLinearIsometryEquiv ℝ F E V y (σ y)) x := by
  -- The covariant derivatives of `Φ σ` near `x` are those of `σ`, read through `Φ`.
  have hτ (Z : Π y : B, TangentSpace IB y)
      (hZσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
        (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ y
          (Z y))) x) :
      MDiffAt (T% (fun y ↦
        cov (fun z ↦ associatedLinearIsometryEquiv ℝ F E V z (σ z)) y (Z y))) x :=
    ((mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).2
      hZσ).congr_of_eventuallyEq <|
      hσ.mono fun y hy ↦ by
        dsimp only
        rw [← cov.associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm
          hcov hy (Z y)]
  have h := cov.curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    V hcov (hσ.mono fun y hy ↦
      (mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).2 hy) (hτ X hXσ)
    (hτ Y hYσ)
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h, LinearIsometryEquiv.apply_symm_apply]

end Transport

/-- The model space of the orthogonal group `unitary (V →L[ℝ] V)`, which is its Lie algebra. -/
local notation "𝔬(" V ")" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (unitarySubgroup (V →L[ℝ] V)ˣ))

/-- *The curvature of a metric connection in a local orthonormal frame is the curvature form of its
connection form.* Let $`\omega` be the connection form of $`\nabla` on the orthonormal frame bundle,
with curvature $`F_{\omega} = d\omega + \frac{1}{2} [\omega \wedge \omega]` computed with the Lie
bracket {lean}`β` of the Lie algebra of the orthogonal group. Let {lean}`s` be a family of
orthonormal frames of {lean}`E`, $`C^2` at {lean}`x` as a section of the frame bundle, and {lean}`τ`
a section of {lean}`E` smooth on an open set $`U \ni x`. For vector fields {lean}`X` and {lean}`Y`
differentiable at {lean}`x`,

$`R^{\nabla}(X, Y) \tau(x) = s(x)((s^* F_{\omega})(X(x), Y(x))(s(x)^{-1}(\tau(x))))`,

where the Lie algebra element $`(s^* F_{\omega})(X(x), Y(x))` acts on {lean}`V` as the skew-adjoint
endomorphism attached to it by {name}`Unitary.lieAlgebraEquiv`. -/
theorem curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) (β : 𝔬(V) →L[ℝ] 𝔬(V) →L[ℝ] 𝔬(V))
    (hβ : ∀ a b : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)),
      β a b = ⁅a, b⁆)
    {s : ∀ y, Fiber ℝ F E V y} {τ : ∀ y, E y} {U : Set B} {X Y : Π y : B, TangentSpace IB y}
    {x : B}
    (hs : ContMDiffAt IB (IB.prod (Unitary.model (V →L[ℝ] V))) 2
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩) x)
    (hU : IsOpen U) (hx : x ∈ U)
    (hτ : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (τ y)) U)
    (hX : MDifferentiableAt IB IB.tangent (fun y ↦ (X y : TangentBundle IB B)) x)
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x) :
    curvatureOperator cov X Y τ x =
      (s x).frame ((Unitary.lieAlgebraEquiv (V →L[ℝ] V)
        (mpullback (F := 𝔬(V)) IB (IB.prod (Unitary.model (V →L[ℝ] V)))
          (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩)
          (gaugeCurvature β (cov.orthonormalFrameConnectionForm V hcov)).val x ![X x, Y x]) :
          V →L[ℝ] V) ((s x).frame.symm (τ x))) := by
  have hτx : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (τ y)) x :=
    hτ.contMDiffAt (hU.mem_nhds hx)
  have hτd : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hτ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  -- The covariant derivative of `τ` is a smooth one-form on `U`, so `∇_X τ` and `∇_Y τ` are
  -- differentiable at `x`.
  have hcovτ := (((cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hU).contMDiff
    (σ := τ) (by simpa using hτ)).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := cov.curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    V hcov hτd (hcovτ.clm_bundle_apply hX) (hcovτ.clm_bundle_apply hY)
  rw [LinearIsometryEquiv.eq_symm_apply] at h
  -- The curvature of the induced connection is read along `s` from that of the connection form;
  -- this needs the action of the orthogonal group on `V` to be `C²`.
  have : ContMDiffSMul (Unitary.model (V →L[ℝ] V)) 𝓘(ℝ, V) (minSmoothness ℝ 2)
      (unitary (V →L[ℝ] V)) V := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  rw [← h, AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk β hβ
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hs
    (hs.frame_symm_apply (hτx.of_le (by simp))) hX hY
    (.of_forall fun y ↦ associatedLinearIsometryEquiv_symm_apply (s y) (τ y)),
    associatedLinearIsometryEquiv_mk]
  -- The Lie algebra of the orthogonal group acts on `V` by skew-adjoint endomorphisms.
  exact congrArg (s x).frame (fundamentalLinearMap_unitary_apply _ _)

end CovariantDerivative
