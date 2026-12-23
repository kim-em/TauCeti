/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.ODE.TrajectoryOperator.HalfLine
public import TauCeti.LinearAlgebra.Determinant.InfSup
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of the trajectory operator

Let $`A : \mathbb{R} \to \operatorname{End}(E)` be a continuous family of operators on a
finite-dimensional real inner product space $`E` whose limits $`A\pm` at $`\pm\infty` have Lyapunov
forms, and let

$`D_A u = u' + A u : W^{1,2}(\mathbb{R}, E) \to L^2(\mathbb{R}, E)`

be its trajectory operator. Write $`U^-` for {name}`TauCeti.squareIntegrableSolutionsOn` of $`A` on
$`\operatorname{Iio}(0)` and
$`S^+ = \operatorname{squareIntegrableSolutionsOn}(A, \operatorname{Ioi}(0))` for the initial values
of the solutions of $`v' + A v = 0` that decay in backward and in forward time. For the
linearization of the negative gradient flow along a trajectory from $`p` to $`q` these model the
tangent spaces of the unstable manifold of $`p` and of the stable manifold of $`q`.

This file identifies the determinant line
$`\det(\ker D_A) \otimes (\det(\operatorname{coker} D_A))^*` of $`D_A` with the finite-dimensional
line $`\det U^- \otimes \det S^+ \otimes (\det E)^*`
({forward}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv`). It is assembled from three
identifications:

* the kernel of $`D_A` is $`U^- \sqcap S^+`, by evaluating solutions at time $`0`
  ({forward}`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`);
* the cokernel of $`D_A` is $`E / (U^- \sqcup S^+)`
  ({forward}`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`): the range of $`D_A` is closed, so
  its cokernel is the orthogonal complement of the range, which consists of the square-integrable
  solutions of the adjoint equation $`w' = A^\dagger w`; evaluating these at time $`0` gives the
  orthogonal complement of $`U^- \sqcup S^+`, a copy of $`E / (U^- \sqcup S^+)`. The class of a path
  $`v` orthogonal to the range is sent to the class of $`w(0)`, for the continuous representative
  $`w` of $`v` ({forward}`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv_mk`);
* the exact sequence $`0 \to U^- \sqcap S^+ \to U^- \times S^+ \to E \to E / (U^- \sqcup S^+) \to 0`
  identifies $`\det(U^- \sqcap S^+) \otimes (\det(E / (U^- \sqcup S^+)))^*` with
  $`\det U^- \otimes \det S^+ \otimes (\det E)^*` ({name}`Submodule.detLineInfSupEquiv`).

When $`D_A` is onto, which happens exactly when $`U^- \sqcup S^+ = E`
({name}`TauCeti.WeakDerivStep.surjective_trajectoryOperator_iff_sup_eq_top`), the cokernel vanishes
and the identification reads $`\det(\ker D_A) \otimes \det E \simeq \det U^- \otimes \det S^+`
({forward}`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv`). This identification needs only
the kernel, so it is stated for any finite-dimensional real normed space. In Morse theory it is the
linear algebra relating the orientation of a space of parametrized trajectories carried by the
determinant line of the linearized operator to the orientation of the transverse intersection of the
unstable and stable manifolds given by orientations of the unstable manifold, the stable manifold
and the ambient manifold. The identification of $`U^-` and $`S^+` with the tangent spaces of these
manifolds is not made here.

## Main definitions

* {forward}`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`: $`\ker D_A \simeq U^- \sqcap S^+`.
* {forward}`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`:
  $`L^2(\mathbb{R}, E) / \operatorname{range} D_A \simeq E / (U^- \sqcup S^+)`.
* {forward}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv`:
  $`\det D_A \simeq \det U^- \otimes \det S^+ \otimes (\det E)^*`.
* {forward}`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv`: for transverse $`U^-` and
  $`S^+`, $`\det(\ker D_A) \otimes \det E \simeq \det U^- \otimes \det S^+`.

## References

* M. Schwarz, _Morse Homology_, Birkhäuser, 1993, Chapter 2 (the kernel and cokernel of the
  linearized trajectory operator as spaces of decaying solutions) and Section 3.1 (coherent
  orientations through determinant lines).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Set Filter Module TensorProduct
open scoped ENNReal Topology InnerProductSpace

namespace TauCeti.WeakDerivStep

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ → F →L[ℝ] F}

/-- *The kernel of the trajectory operator is the intersection of the decaying solutions.* For a
continuous family {lean}`A` of operators on a real Banach space {lean}`F`, with $`L^\infty` class
{lean}`AL`, evaluation at time $`0` identifies the kernel of $`D_A u = u' + A u` on
$`W^{1,2}(\mathbb{R}, F)` with the initial values of the solutions of $`v' + A v = 0` that are
square integrable both on $`(-\infty, 0)` and on $`(0, \infty)`. -/
def kerTrajectoryOperatorInfEquiv [CompleteSpace F] (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    (trajectoryOperator (p := 2) AL).ker ≃ₗ[ℝ]
      ↥(squareIntegrableSolutionsOn A (Iio 0) ⊓ squareIntegrableSolutionsOn A (Ioi 0)) :=
  kerTrajectoryOperatorEquiv hA AL hAL ≪≫ₗ
    LinearEquiv.ofEq _ _ (squareIntegrableSolutionsOn_Iio_inf_Ioi hA).symm

/-- {name}`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv` evaluates at time $`0` any
continuous representative of the value of a kernel element. -/
theorem kerTrajectoryOperatorInfEquiv_apply [CompleteSpace F] (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (u : (trajectoryOperator (p := 2) AL).ker) {v : ℝ → F} (hv : Continuous v)
    (huv : ⇑(prev (ContinuousLinearMap.id ℝ (Lp F 2 (volume.restrict
        ((⊤ : Opens ℝ) : Set ℝ)))) u.val)
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] v) :
    (kerTrajectoryOperatorInfEquiv hA AL hAL u : F) = v 0 :=
  kerTrajectoryOperatorEquiv_apply hA AL hAL u hv huv

section FiniteDimensional

variable [FiniteDimensional ℝ F]

/-- *The determinant line of the kernel of a transverse trajectory operator.* Let {lean}`A` be a
continuous family of operators on a finite-dimensional real normed space {lean}`F`, with $`L^\infty`
class {lean}`AL`, and let $`U^-` and $`S^+` be the initial values of the solutions of
$`v' + A v = 0` square integrable on $`(-\infty, 0)` and on $`(0, \infty)`. Suppose that
$`U^- \sqcup S^+ = F`; for limits of {lean}`A` at $`\pm\infty` with Lyapunov forms on an inner
product space this is the condition for $`D_A` to be onto
({name}`TauCeti.WeakDerivStep.surjective_trajectoryOperator_iff_sup_eq_top`). Then
$`\det(\ker D_A) \otimes \det F` is identified with $`\det U^- \otimes \det S^+`, through the
identification of the kernel with $`U^- \sqcap S^+`
({name}`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`) and the short exact sequence
$`0 \to U^- \sqcap S^+ \to U^- \times S^+ \to F \to 0`
({name}`Submodule.detLineInfEquivOfSupEqTop`). -/
def detLineKerTrajectoryOperatorEquiv (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (h : squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0) = ⊤) :
    detLine ℝ (trajectoryOperator (p := 2) AL).ker ⊗[ℝ] detLine ℝ F ≃ₗ[ℝ]
      detLine ℝ (squareIntegrableSolutionsOn A (Iio 0)) ⊗[ℝ]
        detLine ℝ (squareIntegrableSolutionsOn A (Ioi 0)) :=
  haveI := finiteDimensional_ker_trajectoryOperator hA AL hAL
  LinearEquiv.rTensor _ (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL)) ≪≫ₗ
    Submodule.detLineInfEquivOfSupEqTop _ _ h

/-- {name}`TauCeti.WeakDerivStep.detLineKerTrajectoryOperatorEquiv` transports the kernel factor
along the identification of the kernel with $`U^- \sqcap S^+`, and then applies
{name}`Submodule.detLineInfEquivOfSupEqTop`. -/
theorem detLineKerTrajectoryOperatorEquiv_tmul (hA : Continuous A)
    (AL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (h : squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0) = ⊤)
    (x : detLine ℝ (trajectoryOperator (p := 2) AL).ker) (y : detLine ℝ F) :
    detLineKerTrajectoryOperatorEquiv hA AL hAL h (x ⊗ₜ y) =
      Submodule.detLineInfEquivOfSupEqTop _ _ h
        (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL) x ⊗ₜ y) :=
  (rfl)

end FiniteDimensional

end Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : ℝ → E →L[ℝ] E}

section InnerProduct

variable [FiniteDimensional ℝ E]

/-- An $`L^\infty` class $`BL` of the pointwise adjoint of {lean}`AL`, with $`-BL` an $`L^\infty`
class of $`s \mapsto -A(s)^\dagger`. -/
private def adjointClass (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
  (exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint AL hAL).choose

private theorem adjointClass_ae_eq
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ∀ᵐ s ∂volume.restrict ((⊤ : Opens ℝ) : Set ℝ),
      adjointClass AL hAL s = ContinuousLinearMap.adjoint (AL s) :=
  (exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint AL hAL).choose_spec.1

private theorem neg_adjointClass_ae_eq
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ⇑(-adjointClass AL hAL) =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ -ContinuousLinearMap.adjoint (A s) :=
  (exists_ae_eq_adjoint_and_neg_ae_eq_neg_adjoint AL hAL).choose_spec.2

/-- The orthogonal complement of the range of $`D_A` is identified with the orthogonal complement
of $`U^- \sqcup S^+` by evaluating the solutions of the adjoint equation at time $`0`. -/
private def orthogonalRangeEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ↥(trajectoryOperator (p := 2) AL).rangeᗮ ≃ₗ[ℝ]
      ↥(squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0))ᗮ :=
  orthogonalRangeTrajectoryOperatorEquivKer (adjointClass_ae_eq AL hAL) ≪≫ₗ
    kerTrajectoryOperatorEquiv hA.clm_adjoint.neg (-adjointClass AL hAL)
      (neg_adjointClass_ae_eq AL hAL) ≪≫ₗ
    LinearEquiv.ofEq _ _ (squareIntegrableSolutions_neg_adjoint_eq_orthogonal_sup hA hminus hplus
      hbot htop)

/-- {name}`orthogonalRangeEquiv` sends a path orthogonal to the range of $`D_A` to the value at time
$`0` of its continuous representative. -/
private theorem coe_orthogonalRangeEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (v : ↥(trajectoryOperator (p := 2) AL).rangeᗮ) {w : ℝ → E} (hw : Continuous w)
    (hvw : ⇑(v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
      =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w) :
    (orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL v : E) = w 0 := by
  rw [orthogonalRangeEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply]
  refine kerTrajectoryOperatorEquiv_apply hA.clm_adjoint.neg (-adjointClass AL hAL)
    (neg_adjointClass_ae_eq AL hAL)
    (orthogonalRangeTrajectoryOperatorEquivKer (adjointClass_ae_eq AL hAL) v) hw ?_
  rw [prev_orthogonalRangeTrajectoryOperatorEquivKer]
  exact hvw

/-- *The cokernel of the trajectory operator.* Let {lean}`A` be a continuous family of operators on
a finite-dimensional real inner product space {lean}`E` whose limits at $`\pm\infty` have Lyapunov
forms, with $`L^\infty` class {lean}`AL`. The cokernel of $`D_A u = u' + A u` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is identified with $`E / (U^- \sqcup S^+)`, the
failure of the initial values of the solutions of $`v' + A v = 0` square integrable on
$`(-\infty, 0)` and on $`(0, \infty)` to span {lean}`E`. The range of $`D_A` is closed, a class in
the cokernel has a unique representative $`v` orthogonal to the range, and this representative is a
square-integrable solution of the adjoint equation $`w' = A^\dagger w`; the class is sent to the
class of $`w(0)` ({forward}`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv_mk`). -/
def cokerTrajectoryOperatorEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ⧸ (trajectoryOperator (p := 2) AL).range)
      ≃ₗ[ℝ] E ⧸ (squareIntegrableSolutionsOn A (Iio 0) ⊔ squareIntegrableSolutionsOn A (Ioi 0)) :=
  haveI := (isClosed_range_trajectoryOperator_of_hasLyapunovForm hA hminus hplus hbot htop AL
    hAL).completeSpace_coe
  (trajectoryOperator (p := 2) AL).range.quotientEquivOrthogonal.toLinearEquiv ≪≫ₗ
    orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL ≪≫ₗ
    (squareIntegrableSolutionsOn A (Iio 0) ⊔
      squareIntegrableSolutionsOn A (Ioi 0)).quotientEquivOrthogonal.symm.toLinearEquiv

/-- *The value of {name}`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`.* A path {lean}`v`
orthogonal to the range of $`D_A`, with continuous representative {lean}`w`, is a solution of the
adjoint equation $`w' = A^\dagger w`; its class in the cokernel of $`D_A` is sent to the class of
{lean}`w 0` in $`E / (U^- \sqcup S^+)`. Every class has such a representative, since the range is
closed. -/
theorem cokerTrajectoryOperatorEquiv_mk (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    {v : Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hv : v ∈ (trajectoryOperator (p := 2) AL).rangeᗮ) {w : ℝ → E} (hw : Continuous w)
    (hvw : ⇑v =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] w) :
    cokerTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (w 0) := by
  have := (isClosed_range_trajectoryOperator_of_hasLyapunovForm hA hminus hplus hbot htop AL
    hAL).completeSpace_coe
  have h0 := coe_orthogonalRangeEquiv hA hminus hplus hbot htop AL hAL ⟨v, hv⟩ hw hvw
  simp only [cokerTrajectoryOperatorEquiv, LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, Submodule.quotientEquivOrthogonal_mk _ v hv]
  rw [LinearIsometryEquiv.symm_apply_eq,
    Submodule.quotientEquivOrthogonal_mk _ _ (h0 ▸ Subtype.property _)]
  exact Subtype.ext h0

/-- *The determinant line of the trajectory operator.* Let {lean}`A` be a continuous family of
operators on a finite-dimensional real inner product space {lean}`E` whose limits at $`\pm\infty`
have Lyapunov forms, with $`L^\infty` class {lean}`AL`, and let $`U^-` and $`S^+` be the initial
values of the solutions of $`v' + A v = 0` square integrable on $`(-\infty, 0)` and on
$`(0, \infty)`. The determinant line $`\det(\ker D_A) \otimes (\det(\operatorname{coker} D_A))^*` of
$`D_A u = u' + A u` is identified with $`\det U^- \otimes \det S^+ \otimes (\det E)^*`: the kernel
and cokernel of $`D_A` are $`U^- \sqcap S^+` and $`E / (U^- \sqcup S^+)`
({name}`TauCeti.WeakDerivStep.kerTrajectoryOperatorInfEquiv`,
{name}`TauCeti.WeakDerivStep.cokerTrajectoryOperatorEquiv`), and the exact sequence
$`0 \to U^- \sqcap S^+ \to U^- \times S^+ \to E \to E / (U^- \sqcup S^+) \to 0` relates their
determinant lines to those of $`U^-`, $`S^+` and {lean}`E` ({name}`Submodule.detLineInfSupEquiv`).
-/
def detLineTrajectoryOperatorEquiv (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A) :
    ((trajectoryOperator (p := 2) AL :
        WeakDerivStep volume ⊤ 2 (ContinuousLinearMap.id ℝ
          (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))) →ₗ[ℝ]
          Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))).detLine ≃ₗ[ℝ]
      (detLine ℝ (squareIntegrableSolutionsOn A (Iio 0)) ⊗[ℝ]
        detLine ℝ (squareIntegrableSolutionsOn A (Ioi 0))) ⊗[ℝ] Dual ℝ (detLine ℝ E) :=
  TensorProduct.congr (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL))
      (LinearEquiv.detLineCongr
        (cokerTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL)).symm.dualMap ≪≫ₗ
    (Submodule.detLineInfSupEquiv _ _).symm

/-- {name}`TauCeti.WeakDerivStep.detLineTrajectoryOperatorEquiv` transports $`x \otimes \varphi`
along the identifications of the kernel and the cokernel of $`D_A`, and then applies the inverse of
{name}`Submodule.detLineInfSupEquiv`. -/
theorem detLineTrajectoryOperatorEquiv_tmul (hA : Continuous A) {Aminus Aplus : E →L[ℝ] E}
    (hminus : Aminus.HasLyapunovForm) (hplus : Aplus.HasLyapunovForm)
    (hbot : Tendsto A atBot (𝓝 Aminus)) (htop : Tendsto A atTop (𝓝 Aplus))
    (AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] A)
    (x : detLine ℝ (trajectoryOperator (p := 2) AL).ker)
    (φ : Dual ℝ (detLine ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) ⧸
      (trajectoryOperator (p := 2) AL).range))) :
    detLineTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL (x ⊗ₜ φ) =
      (Submodule.detLineInfSupEquiv _ _).symm
        (LinearEquiv.detLineCongr (kerTrajectoryOperatorInfEquiv hA AL hAL) x ⊗ₜ
          (φ ∘ₗ (LinearEquiv.detLineCongr
            (cokerTrajectoryOperatorEquiv hA hminus hplus hbot htop AL hAL)).symm.toLinearMap)) :=
  (rfl)

end InnerProduct

end TauCeti.WeakDerivStep
