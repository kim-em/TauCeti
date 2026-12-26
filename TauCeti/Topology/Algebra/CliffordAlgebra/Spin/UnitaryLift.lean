/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.UnitaryLift
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Basic
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Four
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Neg
import TauCeti.Topology.Algebra.Quaternion.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the $`\operatorname{Spin}^c` lifts of unitary groups

The lift $`\operatorname{spinCUnitary}(b) : U(2) \to \operatorname{Spin}^c(Q)` of
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.UnitaryLift`, for an orthonormal frame $`b` of a
four-dimensional space with $`Q(v) = -\|v\|^2`, is continuous for the topology of $`U(2)` as a set
of matrices and the quotient topology of $`\operatorname{Spin}^c(Q)`
({forward}`OrthonormalBasis.continuous_spinCUnitary`). Continuity is what lets the lift change the
structure group of a principal $`U(2)`-bundle.

The lift is the compact coordinate model {name}`TauCeti.realSpinCUnitary` transported along the
frame comparison {name}`OrthonormalBasis.realSpinCGroupHom`, which is continuous
({name}`OrthonormalBasis.continuous_realSpinCGroupHom`). The compact coordinate model descends from
the continuous homomorphism $`(a, w) \mapsto [(a, w^{-1}), w]` of
$`\operatorname{Sp}(1) \times U(1)` along the surjection $`(a, w) \mapsto w \cdot a` onto $`U(2)`,
which is a quotient map since $`\operatorname{Sp}(1) \times U(1)` is compact and $`U(2)` is
Hausdorff ({forward}`TauCeti.continuous_realSpinCUnitary`).

The lifts {name}`OrthonormalBasis.centralizerSpinCLift`, of type
$`U(V, J_0) \to \operatorname{Spin}^c(Q)`, and {name}`TauCeti.unitarySpinCLift`, of type
$`U(\mathbb{R}^4, J_0) \to \operatorname{Spin}^c(4)`, of the unitary group of an orthogonal complex
structure $`J_0`, along a unitary frame, are continuous as well
({forward}`OrthonormalBasis.continuous_centralizerSpinCLift`,
{forward}`TauCeti.continuous_unitarySpinCLift`).

## Main results

* {forward}`TauCeti.continuous_realSpinCUnitary`: the lift of the compact coordinate model is
  continuous.
* {forward}`OrthonormalBasis.continuous_spinCUnitary`: the lift $`U(2) \to \operatorname{Spin}^c(Q)`
  along a frame is continuous.
* {forward}`OrthonormalBasis.continuous_centralizerSpinCLift` and
  {forward}`TauCeti.continuous_unitarySpinCLift`: the lifts of the unitary group of a complex
  structure are continuous; the latter is bundled as the continuous homomorphism
  {forward}`TauCeti.unitarySpinCLiftContinuousMonoidHom`.
* {forward}`TauCeti.canonicalLineCharacter` and {forward}`TauCeti.inv_det_comp_unitarySpinCLift`:
  the inverse complex determinant $`\det_{\mathbb{C}}^{-1} : U(\mathbb{R}^4, J_0) \to U(1)`, the
  character of the canonical line, as a continuous homomorphism, and the identity
  $`\det^{-1} \circ \sigma = \det_{\mathbb{C}}^{-1}` along the lift
  {forward_lean}`σ = TauCeti.unitarySpinCLift`.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

open scoped Quaternion

open CliffordAlgebra Matrix TauCeti

namespace TauCeti

/-- *The lift $`U(2) \to \operatorname{Spin}^c(4)` of the compact coordinate model is continuous.*
-/
@[fun_prop]
theorem continuous_realSpinCUnitary : Continuous realSpinCUnitary := by
  have hquot : Topology.IsQuotientMap Quaternion.unitaryProdCircleToUnitaryGroup :=
    Topology.IsQuotientMap.of_surjective_continuous
      Quaternion.unitaryProdCircleToUnitaryGroup_surjective
      Quaternion.continuous_unitaryProdCircleToUnitaryGroup
  refine hquot.continuous_iff.mpr ?_
  simp only [Function.comp_def, realSpinCUnitary_unitaryProdCircleToUnitaryGroup]
  exact (spinCGroup.continuous_mk _ _).comp
    ((continuous_realSpinFourEquivQuaternionUnitaryProd_symm.comp (continuous_fst.prodMk
      (Quaternion.continuous_circleToUnitary.comp continuous_snd.inv))).prodMk continuous_snd)

end TauCeti

namespace OrthonormalBasis

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : OrthonormalBasis (Fin 4) ℝ V) {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hQ₀ : Q ≠ 0)

/-- *The $`\operatorname{Spin}^c` lift of $`U(2)` is continuous*, for the topology of $`U(2)` as a
set of matrices and the quotient topology of $`\operatorname{Spin}^c(Q)`. -/
@[fun_prop]
theorem continuous_spinCUnitary : Continuous (b.spinCUnitary hQ hQ₀) := by
  rw [spinCUnitary_eq_comp]
  exact (b.quaternionFrame.continuous_realSpinCGroupHom hQ _ hQ₀).comp continuous_realSpinCUnitary

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (e : OrthonormalBasis (Fin 4) ℝ V) {J₀ : unitary (V →L[ℝ] V)}
  (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
  (h₀ : (J₀ : V →L[ℝ] V) (e 0) = e 1) (h₂ : (J₀ : V →L[ℝ] V) (e 2) = e 3)
  {Q : QuadraticForm ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hQ₀ : Q ≠ 0)

/-- The $`\operatorname{Spin}^c` lift of the unitary group of a complex structure is continuous. -/
@[fun_prop]
theorem continuous_centralizerSpinCLift :
    Continuous (e.centralizerSpinCLift hJ₀ h₀ h₂ hQ hQ₀) := by
  rw [centralizerSpinCLift_eq_comp]
  exact (e.continuous_spinCUnitary hQ hQ₀).comp (e.continuous_centralizerToUnitaryGroup hJ₀ h₀ h₂)

end OrthonormalBasis

namespace TauCeti

variable {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)

/-- The $`\operatorname{Spin}^c` lift of the unitary group of $`\mathbb{R}^4` is continuous. -/
@[fun_prop]
theorem continuous_unitarySpinCLift : Continuous (unitarySpinCLift hJ₀ e h₀ h₂) := by
  rw [unitarySpinCLift_eq_comp hJ₀ e h₀ h₂ negNormSqForm_apply negNormSqForm_ne_zero]
  exact ((EuclideanSpace.basisFun (Fin 4) ℝ).continuous_realSpinCGroupEquiv_symm _ _ _).comp
    (e.continuous_centralizerSpinCLift hJ₀ h₀ h₂ _ _)

/-- The lift {name}`TauCeti.unitarySpinCLift` of
$`U(\mathbb{R}^4, J_0) \subseteq \operatorname{SO}(4)` to $`\operatorname{Spin}^c(4)`, as a
continuous homomorphism. It is exposed so that its underlying homomorphism is
{name}`TauCeti.unitarySpinCLift` by definition, which is what the extension of structure group along
it is stated with. -/
@[expose] noncomputable def unitarySpinCLiftContinuousMonoidHom :
    Subgroup.centralizer {J₀} →ₜ*
      spinCGroup (realCliffordForm 4 0) (nondegenerate_realCliffordForm 4 0).ne_zero :=
  ⟨unitarySpinCLift hJ₀ e h₀ h₂, continuous_unitarySpinCLift hJ₀ e h₀ h₂⟩

@[simp]
theorem unitarySpinCLiftContinuousMonoidHom_apply (g : Subgroup.centralizer {J₀}) :
    unitarySpinCLiftContinuousMonoidHom hJ₀ e h₀ h₂ g = unitarySpinCLift hJ₀ e h₀ h₂ g :=
  (rfl)

/-- The *character of the canonical line*: the inverse complex determinant
$`U(\mathbb{R}^4, J_0) \to U(1)`, $`g \mapsto \det_{\mathbb{C}}(g)^{-1}`, where
$`\det_{\mathbb{C}}(g)` is the determinant of the unitary matrix of $`g` in the frame {lean}`e`
({name}`OrthonormalBasis.centralizerToUnitaryGroup`). The anticanonical line
$`\Lambda^2_{\mathbb{C}}` is associated to the unitary frames by $`\det_{\mathbb{C}}`
({name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Anticanonical")}`TauCeti.OrthonormalFrameBundle.unitaryFrameDetEquiv`),
and the canonical line by its inverse. -/
noncomputable def canonicalLineCharacter : Subgroup.centralizer {J₀} →ₜ* Circle where
  toMonoidHom := (Matrix.UnitaryGroup.detCircle.comp (e.centralizerToUnitaryGroup hJ₀ h₀ h₂))⁻¹
  continuous_toFun :=
    (Matrix.UnitaryGroup.continuous_detCircle.comp
      (e.continuous_centralizerToUnitaryGroup hJ₀ h₀ h₂)).inv

@[simp]
theorem canonicalLineCharacter_apply (g : Subgroup.centralizer {J₀}) :
    canonicalLineCharacter hJ₀ e h₀ h₂ g =
      (Matrix.UnitaryGroup.detCircle (e.centralizerToUnitaryGroup hJ₀ h₀ h₂ g))⁻¹ :=
  (rfl)

/-- The inverse determinant character of $`\operatorname{Spin}^c(4)` restricts along the canonical
lift {forward_lean}`σ = TauCeti.unitarySpinCLift` to the character of the canonical line:
$`(\det \sigma(g))^{-1} = \det_{\mathbb{C}}(g)^{-1}` ({name}`TauCeti.det_unitarySpinCLift`). -/
theorem inv_det_comp_unitarySpinCLift :
    (spinCGroup.det (realCliffordForm 4 0)
        (nondegenerate_realCliffordForm 4 0).ne_zero)⁻¹.comp (unitarySpinCLift hJ₀ e h₀ h₂) =
      (canonicalLineCharacter hJ₀ e h₀ h₂).toMonoidHom := by
  ext g
  simp [det_unitarySpinCLift]

end TauCeti
