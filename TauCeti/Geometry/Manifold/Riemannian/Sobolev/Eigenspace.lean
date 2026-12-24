/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ClosedForm.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak eigenfunctions of the Laplacian on a closed manifold

Let $`M` be a closed manifold with a Riemannian metric, its Riemannian volume $`dV` and the Sobolev
space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`) with its Dirichlet form $`D`, which extends
$`\int \langle \nabla u, \nabla v \rangle \, dV` from smooth functions. The *weak $`\mu`-eigenspace*
of the nonnegative Laplacian $`\Delta^+ = -\operatorname{div} \operatorname{grad}` is the closed
subspace

$`\{w \in H^1(M) \mid D(w, v) = \mu \langle w, v \rangle_{L^2} \text{ for every } v \in H^1(M)\}`

({forward}`TauCeti.Manifold.SobolevH1.weakEigenspace`), the kernel of the shifted form
$`D - \mu \langle \cdot, \cdot \rangle_{L^2}` ({name}`ContinuousLinearMap.shiftedForm`). It asks for
no second derivatives, only for the energy form, and testing against smooth functions is enough
({forward (full := TauCeti.Manifold.SobolevH1.mem_weakEigenspace_iff_forall_ofSmooth)}`mem_weakEigenspace_iff_forall_ofSmooth`).
For a $`C^1` metric it is zero unless $`\mu \ge 0`
({forward (full := TauCeti.Manifold.SobolevH1.nonneg_of_mem_weakEigenspace)}`nonneg_of_mem_weakEigenspace`),
since $`D` is nonnegative.

When the metric is smooth, weak eigenfunctions are classical ones. By elliptic regularity a weak
eigenfunction is a smooth function $`u` with $`-\Delta u = \mu u`
({name (full := TauCeti.Manifold.SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_mul_of_dirichletForm_eq_mul)}`exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_mul_of_dirichletForm_eq_mul`),
and conversely a smooth eigenfunction is a weak one by Green's identity
({forward (full := TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_iff)}`ofSmooth_mem_weakEigenspace_iff`).
So the inclusion of the smooth functions restricts to a linear equivalence

{forward}`TauCeti.Manifold.SobolevH1.weakEigenspaceEquiv`
$`\operatorname{eigenspace}(\Delta, -\mu) \simeq_{\ell[\mathbb{R}]} \operatorname{weakEigenspace}(\mu)`

from the $`(-\mu)`-eigenspace of the Laplace–Beltrami operator
$`\Delta = \operatorname{div} \operatorname{grad}` on smooth functions.

## Main results

* {forward}`TauCeti.Manifold.SobolevH1.weakEigenspace`: the weak eigenspaces of $`\Delta^+` in
  $`H^1(M)`, with
  {forward (full := TauCeti.Manifold.SobolevH1.mem_weakEigenspace_iff)}`mem_weakEigenspace_iff`,
  {forward (full := TauCeti.Manifold.SobolevH1.mem_weakEigenspace_iff_shiftedForm)}`mem_weakEigenspace_iff_shiftedForm`
  and
  {forward (full := TauCeti.Manifold.SobolevH1.mem_weakEigenspace_iff_forall_ofSmooth)}`mem_weakEigenspace_iff_forall_ofSmooth`.
* {forward}`TauCeti.Manifold.SobolevH1.nonneg_of_mem_weakEigenspace_of_toLp_ne_zero`,
  {forward}`TauCeti.Manifold.SobolevH1.nonneg_of_mem_weakEigenspace`: weak eigenvalues are
  nonnegative.
* {forward}`TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_iff`: a smooth function is a weak
  eigenfunction exactly when it is a classical one; in particular a smooth eigenfunction of the
  Laplace–Beltrami operator is a weak eigenfunction
  ({forward}`TauCeti.Manifold.SobolevH1.ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq`).
* {forward}`TauCeti.Manifold.SobolevH1.weakEigenspaceEquiv`: for a smooth metric, every weak
  eigenfunction is smooth, and the weak eigenspace is the smooth eigenspace.
-/

public section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

section WeakEigenspace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The shifted form $`D + c \langle \cdot, \cdot \rangle_{L^2}`
({name}`ContinuousLinearMap.shiftedForm`) of the Dirichlet form, evaluated at {lean}`u` and
{lean}`v`. -/
theorem shiftedForm_dirichletForm_apply (c : ℝ) (u v : SobolevH1 I M) :
    toLp.shiftedForm dirichletForm c u v = dirichletForm u v + c * ⟪toLp u, toLp v⟫_ℝ :=
  ContinuousLinearMap.shiftedForm_apply _ _ _ _ _

variable (I M) in
/-- The *weak {lean}`μ`-eigenspace* of the nonnegative Laplacian
$`\Delta^+ = -\operatorname{div} \operatorname{grad}` on $`H^1(M)`: the elements $`w` with
$`D(w, v) = \mu \langle w, v \rangle_{L^2}` for every $`v \in H^1(M)`, where $`D` is the Dirichlet
form ({forward}`TauCeti.Manifold.SobolevH1.mem_weakEigenspace_iff`). It is the kernel of the shifted
form $`D - \mu \langle \cdot, \cdot \rangle_{L^2}` ({name}`ContinuousLinearMap.shiftedForm`). -/
def weakEigenspace (μ : ℝ) : Submodule ℝ (SobolevH1 I M) :=
  ((toLp (I := I) (M := M)).shiftedForm dirichletForm (-μ)).ker

/-- $`w \in H^1(M)` is a weak {lean}`μ`-eigenfunction exactly when the shifted form
$`D(w, v) - \mu \langle w, v \rangle_{L^2}` vanishes for every $`v \in H^1(M)`. -/
theorem mem_weakEigenspace_iff_shiftedForm {μ : ℝ} {w : SobolevH1 I M} :
    w ∈ weakEigenspace I M μ ↔ ∀ v, toLp.shiftedForm dirichletForm (-μ) w v = 0 :=
  LinearMap.mem_ker.trans ContinuousLinearMap.ext_iff

/-- $`w \in H^1(M)` is a weak {lean}`μ`-eigenfunction exactly when
$`D(w, v) = \mu \langle w, v \rangle_{L^2}` for every $`v \in H^1(M)`. -/
theorem mem_weakEigenspace_iff {μ : ℝ} {w : SobolevH1 I M} :
    w ∈ weakEigenspace I M μ ↔ ∀ v, dirichletForm w v = μ * ⟪toLp w, toLp v⟫_ℝ := by
  simp only [mem_weakEigenspace_iff_shiftedForm, shiftedForm_dirichletForm_apply, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero]

/-- The weak eigenspaces are closed. -/
theorem isClosed_weakEigenspace (μ : ℝ) :
    IsClosed (weakEigenspace I M μ : Set (SobolevH1 I M)) :=
  ContinuousLinearMap.isClosed_ker _

/-- It suffices to test the weak eigenvalue equation against smooth functions: $`w \in H^1(M)` is a
weak eigenfunction exactly when $`D(w, \varphi) = \mu \int w \varphi \, dV` for every smooth
$`\varphi`. -/
theorem mem_weakEigenspace_iff_forall_ofSmooth {μ : ℝ} {w : SobolevH1 I M} :
    w ∈ weakEigenspace I M μ ↔ ∀ φ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth φ) = μ * ∫ x, toLp w x * φ x ∂riemannianVolume I M := by
  simp_rw [mem_weakEigenspace_iff, ← inner_toLp_ofSmooth_right]
  refine ⟨fun h φ ↦ h _, fun h v ↦ ?_⟩
  induction v using induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h φ => exact h φ

/-- *Weak eigenvalues are nonnegative.* If $`w \in H^1(M)` has nonzero value in $`L^2(M)` and
satisfies $`D(w, v) = \mu \langle w, v \rangle_{L^2}` for every $`v`, then $`\mu \ge 0`, since
$`\mu \|w\|^2_{L^2} = D(w, w) \ge 0`. -/
theorem nonneg_of_mem_weakEigenspace_of_toLp_ne_zero {μ : ℝ} {w : SobolevH1 I M}
    (hw : w ∈ weakEigenspace I M μ) (hw₀ : toLp w ≠ 0) : 0 ≤ μ := by
  have h := mem_weakEigenspace_iff.1 hw w
  rw [real_inner_self_eq_norm_sq] at h
  have hpos : 0 < ‖toLp w‖ ^ 2 := by positivity
  nlinarith [dirichletForm_self_nonneg w]

end WeakEigenspace

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section C1

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfOne

/-- *Weak eigenvalues are nonnegative.* On a closed manifold with a $`C^1` metric, if a nonzero
$`w \in H^1(M)` satisfies $`D(w, v) = \mu \langle w, v \rangle_{L^2}` for every $`v`, then
$`\mu \ge 0`. -/
theorem nonneg_of_mem_weakEigenspace {μ : ℝ} {w : SobolevH1 I M}
    (hw : w ∈ weakEigenspace I M μ) (hw₀ : w ≠ 0) : 0 ≤ μ :=
  nonneg_of_mem_weakEigenspace_of_toLp_ne_zero hw (toLp_eq_zero_iff.not.2 hw₀)

/-- *Smooth weak eigenfunctions are classical eigenfunctions.* On a closed manifold with a $`C^1`
metric, a smooth function {lean}`u` lies in the weak {lean}`μ`-eigenspace of $`\Delta^+` exactly
when $`-\Delta u = \mu u` everywhere, where $`\Delta = \operatorname{div} \operatorname{grad}`. -/
theorem ofSmooth_mem_weakEigenspace_iff {μ : ℝ} {u : C^∞⟮I, M; ℝ⟯} :
    ofSmooth u ∈ weakEigenspace I M μ ↔ ∀ x, -laplaceBeltrami I u x = μ * u x := by
  have hu (φ : C^∞⟮I, M; ℝ⟯) : ∫ x, toLp (ofSmooth u) x * φ x ∂riemannianVolume I M =
      ∫ x, u x * φ x ∂riemannianVolume I M :=
    integral_congr_ae ((toLp_ofSmooth_ae_eq u).mono fun x hx ↦ congrArg (· * φ x) hx)
  simp_rw [mem_weakEigenspace_iff_forall_ofSmooth, hu, ← integral_const_mul, ← mul_assoc]
  refine ⟨fun h ↦ (eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq
    (continuous_const.mul (map_continuous u)) (toLp_ofSmooth_ae_eq u) h).2, fun h φ ↦ ?_⟩
  -- Green's identity moves `Δ⁺` onto `u`.
  rw [dirichletForm_comm, dirichletForm_ofSmooth_right]
  refine integral_congr_ae ((toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, h]
  ring

end C1

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable (I M) in
/-- *Weak eigenfunctions are smooth.* On a closed manifold with a smooth metric, the inclusion of
the smooth functions into $`H^1(M)` restricts to a linear equivalence from the $`(-\mu)`-eigenspace
of the Laplace–Beltrami operator $`\Delta = \operatorname{div} \operatorname{grad}` on smooth
functions onto the weak {lean}`μ`-eigenspace of $`\Delta^+ = -\Delta`. -/
def weakEigenspaceEquiv (μ : ℝ) :
    End.eigenspace (smoothLaplaceBeltrami I M) (-μ) ≃ₗ[ℝ] weakEigenspace I M μ :=
  LinearEquiv.ofBijective
    (ofSmooth.restrict fun _ hu ↦ ofSmooth_mem_weakEigenspace_iff.2 fun x ↦ by
      rw [mem_eigenspace_smoothLaplaceBeltrami_iff.1 hu x]
      ring)
    ⟨fun _ _ huv ↦ Subtype.ext (ofSmooth_injective (congrArg Subtype.val huv)), fun w ↦ by
      obtain ⟨u, hwu, hu⟩ :=
        exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_mul_of_dirichletForm_eq_mul
          (mem_weakEigenspace_iff_forall_ofSmooth.1 w.property)
      exact ⟨⟨u, mem_eigenspace_smoothLaplaceBeltrami_iff.2 fun x ↦ by linarith [hu x]⟩,
        Subtype.ext hwu.symm⟩⟩

@[simp]
theorem coe_weakEigenspaceEquiv_apply (μ : ℝ)
    (u : End.eigenspace (smoothLaplaceBeltrami I M) (-μ)) :
    (weakEigenspaceEquiv I M μ u : SobolevH1 I M) = ofSmooth (u : C^∞⟮I, M; ℝ⟯) :=
  (rfl)

/-- *Smooth eigenfunctions are weak eigenfunctions.* A smooth function {lean}`u` with
$`\Delta u = -\mu u`, where $`\Delta = \operatorname{div} \operatorname{grad}`, lies in the weak
{lean}`μ`-eigenspace of $`\Delta^+ = -\Delta`. -/
theorem ofSmooth_mem_weakEigenspace_of_smoothLaplaceBeltrami_eq {μ : ℝ} {u : C^∞⟮I, M; ℝ⟯}
    (hu : smoothLaplaceBeltrami I M u = -μ • u) : ofSmooth u ∈ weakEigenspace I M μ := by
  rw [← coe_weakEigenspaceEquiv_apply μ ⟨u, End.mem_eigenspace_iff.2 hu⟩]
  exact Submodule.coe_mem _

/-- *Weak eigenfunctions are smooth.* The smooth eigenfunction corresponding to a weak eigenfunction
{lean}`w` under {name}`weakEigenspaceEquiv` is {lean}`w` itself, viewed in $`H^1(M)`. -/
@[simp]
theorem ofSmooth_weakEigenspaceEquiv_symm_apply (μ : ℝ) (w : weakEigenspace I M μ) :
    ofSmooth ((weakEigenspaceEquiv I M μ).symm w : C^∞⟮I, M; ℝ⟯) = w := by
  rw [← coe_weakEigenspaceEquiv_apply, LinearEquiv.apply_symm_apply]

end Regularity

end TauCeti.Manifold.SobolevH1
