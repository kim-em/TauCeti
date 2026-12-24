/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.MaurerCartan
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.SpinC
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Gauge
public import TauCeti.Geometry.Manifold.VectorBundle.SpinC.Connection.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Circle-valued gauge transformations of $`\operatorname{Spin}^c` connections

Let $`P` be a smooth principal $`\operatorname{Spin}^c(n)`-bundle over $`B`. A smooth map
$`u : B \to U(1)` acts on $`P` through the central circle $`z \mapsto [1, z]` of
$`\operatorname{Spin}^c(n)`, by the gauge transformation $`p \mapsto p \cdot [1, u(\pi p)]`
({name}`CliffordAlgebra.spinCGroup.centralGauge`, defined in
{module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.SpinC`), a group homomorphism from
the smooth circle-valued maps into the gauge group, compatible with products and inverses.

*Action on connection forms.* The gauge transformation $`\Phi_u` changes a connection form $`A` by
$`\Phi_u^* A = \operatorname{Ad}(u^{-1}) A + u^* \theta`. The adjoint action of a central element is
trivial, and the pullback of the Maurer–Cartan form of $`\operatorname{Spin}^c(n)` along
$`[1, u \circ \pi]` is the logarithmic derivative $`u^{-1} du = i \lambda_u` carried into the
central direction ({name}`CliffordAlgebra.spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle`),
where $`\lambda_u` is {name}`ContMDiffMap.circleLogDeriv` applied to $`u`. In terms of the central
lift $`\tilde{a} = \zeta_{a / 2}` of a real one-form $`a`
({name}`CliffordAlgebra.spinCGroup.realDetLiftForm`), whose action on the determinant line is
multiplication by $`i a`, this reads

$`\Phi_u^* A = A + \pi^* (\text{central lift of } 2 \lambda_u)`

({forward}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_centralGauge`). So the
connection that $`u` transports $`A` to,
$`\Phi_{u^{-1}}^* A = A + \pi^* (\text{central lift of } -2 \lambda_u)`, induces on the determinant
line $`L` the connection $`A_L - 2 u^{-1} du`: the weight-two action of the central circle on $`L`
doubles the logarithmic derivative.

*Covariance.* On a representation on which the central circle acts with weight $`k`, the gauge
transformation acts on sections of the associated bundle by $`\sigma \mapsto u^k \sigma`
({forward}`CliffordAlgebra.spinCGroup.gaugeAction_centralGauge`). By the gauge covariance of induced
covariant derivatives
({name}`TauCeti.AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction`),
$`\nabla_{A - 2 u^{-1} du} (u^k \sigma) = u^k \nabla_A \sigma`
({forward (full := CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul)}`spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul`).
The central circle acts on half-spinors with weight one and on $`L` with weight two, so

$`\nabla_{A - 2 u^{-1} du} (u \psi) = u \nabla_A \psi`

on spinors
({forward}`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul`)
and $`\nabla_{A - 2 u^{-1} du} (u^2 \lambda) = u^2 \nabla_A \lambda` on the determinant line
({forward (full := CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul)}`spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul`),
where the $`\operatorname{Spin}^c` connections are indexed by the connections they induce on $`L`.

*Curvature and pullback.* A gauge transformation changes the curvature of a connection form by the
adjoint action of its values, which is trivial for the central values $`[1, u(\pi p)]`, so
$`F_{\Phi_u^* A} = F_A` ({name}`TauCeti.PrincipalBundle.IsConnectionForm`
{name (full := TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_mpullback_gaugeMap_centralGauge)}`gaugeCurvature_mpullback_gaugeMap_centralGauge`,
in {module}`TauCeti.Geometry.Manifold.FiberBundle.Principal.Gauge.SpinC`). Hence the connection
$`A - 2 u^{-1} du` to which $`u` transports $`A` has the curvature of $`A`,
$`F_{A - 2 u^{-1} du} = F_A` ({name}`TauCeti.PrincipalBundle.IsConnectionForm`
{forward (full := TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv)}`gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv`).
Since the real logarithmic derivative is natural, $`\lambda_{u \circ f} = f^* \lambda_u`
({name}`ContMDiffMap.circleLogDeriv_comp`), this transport is compatible with pullback: along a
smooth map $`F` of total spaces of principal $`\operatorname{Spin}^c(n)`-bundles covering $`f`,
$`F^* (A - 2 u^{-1} du) = F^* A - 2 (u \circ f)^{-1} d(u \circ f)`
({forward (full := CliffordAlgebra.spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv)}`spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv`).
Its compatibility with products and inverses of gauge transformations is
{name}`ContMDiffMap.circleLogDeriv_mul` and {name}`ContMDiffMap.circleLogDeriv_inv`.

## Main results

* {forward}`TauCeti.PrincipalBundle.IsConnectionForm.mpullback_gaugeMap_centralGauge`:
  $`\Phi_u^* A = A + \pi^* (\text{central lift of } 2 \lambda_u)`.
* {forward}`CliffordAlgebra.spinCGroup.gaugeAction_centralGauge`: on a representation on which the
  central circle acts with weight $`k`, the gauge transformation acts by $`u^k`.
* {forward (full := CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul)}`spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul`:
  $`\nabla_{A - 2 u^{-1} du} (u^k \sigma) = u^k \nabla_A \sigma` on a representation of central
  weight $`k`.
* {forward}`Orientation.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul`:
  $`\nabla_{A - 2 u^{-1} du} (u \psi) = u \nabla_A \psi` on spinors.
* {forward (full := CliffordAlgebra.spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul)}`spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul`:
  $`\nabla_{A - 2 u^{-1} du} (u^2 \lambda) = u^2 \nabla_A \lambda` on the determinant line.
* {name}`TauCeti.PrincipalBundle.IsConnectionForm`
  {forward (full := TauCeti.PrincipalBundle.IsConnectionForm.gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv)}`gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv`:
  $`F_{A - 2 u^{-1} du} = F_A`.
* {forward (full := CliffordAlgebra.spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv)}`spinCGroup.mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv`:
  pulling back the translate of $`A` by the central lift of $`c \lambda_u` along a bundle map
  covering $`f` gives the translate of the pullback by the central lift of $`c \lambda_{u \circ f}`.

## References

* C. Okonek and A. Teleman, _Seiberg–Witten invariants and the Van de Ven conjecture_, 1995, p. 4
  (the gauge group $`\operatorname{Map}(X, S^1)` of a $`\operatorname{Spin}^c` structure and its
  action on connections and spinors).
* I. Kolář, P. W. Michor, J. Slovák, _Natural Operations in Differential Geometry_, Springer, 1993,
  §10.14 and §11.8 (the gauge group, and connections induced on associated bundles).
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti TauCeti.CliffordAlgebra CliffordAlgebra
  TauCeti.PrincipalBundle
open scoped Manifold ContDiff

local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos
local notation "I" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

attribute [local instance] finrank_real_complex_fact'

/-! ### The action on connection forms -/

namespace TauCeti.PrincipalBundle.IsConnectionForm

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

/-- *A circle-valued gauge transformation of a $`\operatorname{Spin}^c` connection form.* For a
smooth map $`u : B \to U(1)`, the central gauge transformation
$`\Phi_u : p \mapsto p \cdot [1, u(\pi p)]` pulls a connection form {lean}`A` back to
$`A + \pi^* \tilde{a}`, where {forward_lean}`ã` is the central lift of $`2 \lambda_u`, with
$`u^{-1} du = i \lambda_u`: on the determinant line the induced connection changes by
$`2 u^{-1} du`. -/
theorem mpullback_gaugeMap_centralGauge
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    SmoothForm.mpullback (gaugeMap (spinCGroup.centralGauge n hQ P u :
        ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P →
          spinCGroup (realCliffordForm n 0) hQ))
        (contMDiff_gaugeMap (contMDiff_of_mem_gaugeGroup
          (spinCGroup.centralGauge n hQ P u).property)) A =
      A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((2 : ℝ) • u.circleLogDeriv)) := by
  -- `SmoothBundleForm.ext_eval₁` picks the product-bundle topology on the trivial bundle with
  -- fibre `𝔤 = 𝔰𝔭𝔦𝔫(n) × ℝ`, so extensionality is applied to the underlying rough forms.
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [show w = ![w 0] from (FinVec.etaExpand_eq w).symm]
  set v := w 0
  have hu := contMDiff_of_mem_gaugeGroup (spinCGroup.centralGauge n hQ P u).property
  have h := hA.mpullback_gaugeMap_apply_sub_mpullback_apply hu x v
  -- The central element `[1, u(π x)]` acts trivially on the Lie algebra.
  have hAd := DFunLike.congr_fun (Lie.adjointContinuousLinearMap_eq_id_of_mem_center
    («I» := 𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
    (Subgroup.inv_mem _ (spinCGroup.ofCircle_mem_center _ hQ (u (ManifoldTotalSpace.proj _ P x)))))
    (A.val x ![v])
  have hproj : MDifferentiableAt (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) IB
      (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P) x :=
    (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _ x).mdifferentiableAt (by simp)
  have hofu : MDifferentiableAt IB (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (fun b ↦ spinCGroup.ofCircle _ hQ (u b)) (ManifoldTotalSpace.proj _ P x) :=
    ((spinCGroup.contMDiff_realOfCircle n hQ).comp u.contMDiff _).mdifferentiableAt (by simp)
  -- The pullback of the Maurer–Cartan form along `[1, u ∘ π]` is the central lift of `λ_u`.
  have hθ := (mfderiv_comp_apply x hofu hproj v).symm ▸
    spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle n hQ u _
      (mfderiv (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) IB
        (ManifoldTotalSpace.proj _ P) x v)
  -- The gauge function of `u` is `[1, u ∘ π]`.
  have hcoe : (spinCGroup.centralGauge n hQ P u :
      ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P →
        spinCGroup (realCliffordForm n 0) hQ) =
      (fun b ↦ spinCGroup.ofCircle _ hQ (u b)) ∘ ManifoldTotalSpace.proj _ P :=
    funext (spinCGroup.centralGauge_apply n hQ P u)
  rw [← hcoe, ← spinCGroup.centralGauge_apply n hQ P u x] at hθ
  rw [← spinCGroup.centralGauge_apply n hQ P u x] at hAd
  have hR : (A + SmoothForm.mpullback
      (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
      (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
      (spinCGroup.realDetLiftForm n hQ ((2 : ℝ) • u.circleLogDeriv))).val x ![v] =
      A.val x ![v] + spinCGroup.realCentralLift n hQ (u.circleLogDeriv.val
        (ManifoldTotalSpace.proj _ P x) ![mfderiv (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
          IB (ManifoldTotalSpace.proj _ P) x v]) := by
    simp [spinCGroup.realDetLiftForm_apply, Matrix.cons_fin_one]
  exact (sub_eq_iff_eq_add.mp (h.trans hAd)).trans
    ((congrArg (A.val x ![v] + ·) ((SmoothForm.mpullback_apply_one _ hu _ x v).trans hθ)).trans
      hR.symm)

end TauCeti.PrincipalBundle.IsConnectionForm

/-! ### Gauge invariance of the curvature -/

namespace TauCeti.PrincipalBundle.IsConnectionForm

/-- *The curvature is gauge invariant.* For a smooth map $`u : B \to U(1)` with
$`u^{-1} du = i \lambda_u`, the connection form $`A + \pi^* \tilde{a}` with {forward_lean}`ã` the
central lift of $`-2 \lambda_u`, to which {lean}`u` transports {lean}`A` and which induces on the
determinant line the connection $`A - 2 u^{-1} du`, has the curvature of {lean}`A`:
$`F_{A - 2 u^{-1} du} = F_A`. -/
theorem gaugeCurvature_add_mpullback_proj_realDetLiftForm_circleLogDeriv
    {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
    {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
    [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
    [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
    [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
    [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
    {β : (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
        (realSpinLieModel n × EuclideanSpace ℝ (Fin 1))}
    (hβ : ∀ a b : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))
      (spinCGroup (realCliffordForm n 0) hQ), β a b = ⁅a, b⁆)
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) :
    gaugeCurvature β (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm n hQ ((-2 : ℝ) • u.circleLogDeriv))) =
      gaugeCurvature β A := by
  -- The connection is the pullback of `A` along the central gauge transformation of `u⁻¹`.
  have h := hA.gaugeCurvature_mpullback_gaugeMap_centralGauge hβ u⁻¹
  rwa [hA.mpullback_gaugeMap_centralGauge, ContMDiffMap.circleLogDeriv_inv, smul_neg,
    ← neg_smul] at h

end TauCeti.PrincipalBundle.IsConnectionForm

/-! ### Covariance of the induced connections -/

namespace CliffordAlgebra.spinCGroup

variable {n : ℕ} {hQ : realCliffordForm n 0 ≠ 0}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)]
  [∀ x, TopologicalSpace (P x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P]
  [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
    (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P IB
  (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))] in
/-- *The central gauge transformations act with the weight of a representation.* If the central
circle acts on a complex representation {lean}`V` of $`\operatorname{Spin}^c(n)` with weight
{lean}`k`, $`[1, z] \cdot w = z^k \cdot w`, then the central gauge transformation of
$`u : B \to U(1)` acts on the fibre of $`P \times_{\operatorname{Spin}^c(n)} V` over {lean}`b` by
multiplication by $`u(b)^k`. -/
theorem gaugeAction_centralGauge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℂ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hQ z • w = ((z : ℂ) ^ k) • w)
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) {b : B}
    (w : AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P V b) :
    AssociatedBundle.gaugeAction ℝ V b (centralGauge n hQ P u) w = ((u b : ℂ) ^ k) • w := by
  obtain ⟨p, w, rfl⟩ := AssociatedBundle.exists_mk (G := spinCGroup (realCliffordForm n 0) hQ) w
  rw [AssociatedBundle.gaugeAction_mk, centralGauge_apply, ManifoldTotalSpace.proj_homeomorph, hk,
    AssociatedBundle.mk_smul_scalar]

/-- *Gauge covariance of the induced connections, with central weight {lean}`k`.* Let the central
circle act on a complex representation {lean}`V` of $`\operatorname{Spin}^c(n)` with weight
{lean}`k`, $`[1, z] \cdot w = z^k \cdot w`. For a smooth map $`u : B \to U(1)`, with
$`u^{-1} du = i \lambda_u`, translating a $`\operatorname{Spin}^c` connection form {lean}`A` by the
central lift of $`-2 \lambda_u`, which changes the connection it induces on the determinant line by
$`-2 u^{-1} du`, intertwines multiplication by $`u^k` on sections of
$`P \times_{\operatorname{Spin}^c(n)} V`:
$`\nabla^{A + \pi^* \tilde{a}}_v (u^k \sigma) = u(x)^k \nabla^A_v \sigma` for a section {lean}`σ`
differentiable at {lean}`x`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [DistribMulAction (spinCGroup (realCliffordForm n 0) hQ) V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℝ V]
    [SMulCommClass (spinCGroup (realCliffordForm n 0) hQ) ℂ V]
    [ContinuousSMul (spinCGroup (realCliffordForm n 0) hQ) V]
    [ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, V) 1
      (spinCGroup (realCliffordForm n 0) hQ) V] (k : ℤ)
    (hk : ∀ (z : Circle) (w : V), ofCircle _ hQ z • w = ((z : ℂ) ^ k) • w)
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {σ : ∀ y, AssociatedBundle (spinCGroup (realCliffordForm n 0) hQ) P V y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (realDetLiftForm n hQ ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ ((u y : ℂ) ^ k) • σ y) x v =
      ((u x : ℂ) ^ k) • AssociatedBundle.covariantDerivative A σ x v := by
  have key := AssociatedBundle.covariantDerivative_mpullback_gaugeMap_inv_gaugeAction hA
    (centralGauge n hQ P u) hσ v
  rw [← map_inv, hA.mpullback_gaugeMap_centralGauge, ContMDiffMap.circleLogDeriv_inv, smul_neg,
    ← neg_smul] at key
  simpa only [gaugeAction_centralGauge k hk] using key

/-- *Gauge covariance of the connection on the determinant line.* For a smooth map
$`u : B \to U(1)`, with $`u^{-1} du = i \lambda_u`, translating a $`\operatorname{Spin}^c`
connection form {lean}`A` by the central lift of $`-2 \lambda_u`, which changes the connection it
induces on the determinant line $`L` by $`-2 u^{-1} du`, intertwines multiplication by $`u^2` on
sections of $`L`: $`\nabla^{A + \pi^* \tilde{a}}_v (u^2 \lambda) = u(x)^2 \nabla^A_v \lambda` for a
section $`\lambda` differentiable at {lean}`x`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_sq_smul
    {A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {σ : ∀ y, detLineBundle n hQ P y} {x : B}
    (hσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, DetFiber n hQ))
      (fun y ↦ TotalSpace.mk' (DetFiber n hQ) y (σ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (realDetLiftForm n hQ ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ ((u y : ℂ) ^ 2) • σ y) x v =
      ((u x : ℂ) ^ 2) • AssociatedBundle.covariantDerivative A σ x v := by
  simpa only [zpow_ofNat] using
    covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul 2
      (fun z w ↦ by rw [DetFiber.ofCircle_smul, zpow_ofNat]) hA u hσ v

omit [∀ x, MulAction (spinCGroup (realCliffordForm n 0) hQ)ᵐᵒᵖ (P x)]
  [PrincipalBundle (spinCGroup (realCliffordForm n 0) hQ) P] in
/-- *The transported connections are compatible with pullback.* Let {lean}`F` be a smooth map from
the total space of a principal $`\operatorname{Spin}^c(n)`-bundle {lean}`P'` over {lean}`B'` to that
of {lean}`P`, covering a smooth map $`f : B' \to B`, such as the canonical map from the pullback
bundle {lean}`f *ᵖ P`. For a smooth map $`u : B \to U(1)` with $`u^{-1} du = i \lambda_u` and any
real {lean}`c`, pulling back along {lean}`F` the translate of a connection form {lean}`A` by the
central lift of $`c \lambda_u` gives the translate of $`F^* A` by the central lift of
$`c \lambda_{u \circ f}`. For $`c = -2` this says that the gauge action of {lean}`u` on connections
pulls back to that of $`u \circ f`:
$`F^* (A - 2 u^{-1} du) = F^* A - 2 (u \circ f)^{-1} d(u \circ f)`. -/
theorem mpullback_add_mpullback_proj_realDetLiftForm_smul_circleLogDeriv
    {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB']
    {HB' : Type*} [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
    {B' : Type*} [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']
    {P' : B' → Type*} [TopologicalSpace (TotalSpace (spinCGroup (realCliffordForm n 0) hQ) P')]
    [∀ x, TopologicalSpace (P' x)] [FiberBundle (spinCGroup (realCliffordForm n 0) hQ) P']
    [ContMDiffFiberBundle ∞ (spinCGroup (realCliffordForm n 0) hQ) P' IB'
      (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))]
    (A : SmoothForm (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P)
      (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) 1)
    (u : C^∞⟮IB, B; 𝓡 1, Circle⟯) (c : ℝ) (f : C^∞⟮IB', B'; IB, B⟯)
    {F : ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P' →
      ManifoldTotalSpace (spinCGroup (realCliffordForm n 0) hQ) P}
    (hF : ContMDiff (IB'.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)))
      (IB.prod (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1))) ∞ F)
    (hFf : ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P ∘ F =
      f ∘ ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P') :
    SmoothForm.mpullback F hF (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P)
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (realDetLiftForm n hQ (c • u.circleLogDeriv))) =
      SmoothForm.mpullback F hF A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj (spinCGroup (realCliffordForm n 0) hQ) P')
        (ManifoldTotalSpace.contMDiff_proj ∞ _ P' IB' _)
        (realDetLiftForm n hQ (c • (u.comp f).circleLogDeriv)) := by
  rw [mpullback_add_mpullback_proj_realDetLiftForm A _ f.contMDiff hF hFf, map_smul,
    ContMDiffMap.circleLogDeriv_comp]

end CliffordAlgebra.spinCGroup

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {ε : ℂ}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace SpinC P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle SpinC P] [∀ x, MulAction SpinCᵐᵒᵖ (P x)] [PrincipalBundle SpinC P]
  [ContMDiffFiberBundle ∞ SpinC P IB I]

/-- *Gauge covariance of the $`\operatorname{Spin}^c` connection on spinors.* For a smooth map
$`u : B \to U(1)`, with $`u^{-1} du = i \lambda_u`, translating a connection form {lean}`A` on a
principal $`\operatorname{Spin}^c(4)`-bundle by the central lift of $`-2 \lambda_u`, which changes
the connection on the determinant line by $`-2 u^{-1} du`, intertwines multiplication by {lean}`u`
on sections of the spinor bundle $`W^{\varepsilon}`:
$`\nabla^{A + \pi^* \tilde{a}}_v (u \psi) = u(x) \nabla^A_v \psi` for a section {lean}`ψ`
differentiable at {lean}`x`. In the notation in which $`\operatorname{Spin}^c` connections are
indexed by the connections they induce on the determinant line, this is
$`\nabla_{A - 2 u^{-1} du} (u \psi) = u \nabla_A \psi`. -/
theorem covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_smul
    {A : SmoothForm (IB.prod I) (ManifoldTotalSpace SpinC P)
      (realSpinLieModel 4 × EuclideanSpace ℝ (Fin 1)) 1}
    (hA : IsConnectionForm A) (u : C^∞⟮IB, B; 𝓡 1, Circle⟯)
    {ψ : ∀ y, o.spinorBundle hQ b ρ ε P y} {x : B}
    (hψ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, SpinCHalfSpinor o hQ b ρ ε))
      (fun y ↦ TotalSpace.mk' (SpinCHalfSpinor o hQ b ρ ε) y (ψ y)) x)
    (v : TangentSpace IB x) :
    AssociatedBundle.covariantDerivative (A + SmoothForm.mpullback
        (ManifoldTotalSpace.proj SpinC P) (ManifoldTotalSpace.contMDiff_proj ∞ _ P IB _)
        (spinCGroup.realDetLiftForm 4 hpos ((-2 : ℝ) • u.circleLogDeriv)))
        (fun y ↦ (u y : ℂ) • ψ y) x v =
      (u x : ℂ) • AssociatedBundle.covariantDerivative A ψ x v := by
  simpa only [zpow_one] using
    spinCGroup.covariantDerivative_add_mpullback_proj_realDetLiftForm_circleLogDeriv_zpow_smul 1
      (fun z ψ ↦ by rw [SpinCHalfSpinor.ofCircle_smul, zpow_one]) hA u hψ v

end Orientation
