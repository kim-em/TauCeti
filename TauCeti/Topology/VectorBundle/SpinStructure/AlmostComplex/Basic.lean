/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitaryLift
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.ComplexStructure
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical $`\operatorname{Spin}^c` structure of a complex structure on a rank-four bundle

Let $`E \to X` be a rank-four real vector bundle with fibre inner products and a continuous
fibrewise orthogonal complex structure $`J`, such as the tangent bundle of an almost Hermitian
four-manifold. Its unitary frames form a lift of the orthonormal frame bundle along the inclusion of
the unitary group $`U(\mathbb{R}^4, J_0)` into $`\operatorname{SO}(4)`
({name}`TauCeti.OrthonormalFrameBundle.unitaryFrameLift`), where $`J_0` is an orthogonal complex
structure on the model $`\mathbb{R}^4`. The canonical $`\operatorname{Spin}^c` structure of $`J`,
{forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`, is the extension of this lift
along a continuous homomorphism $`U(\mathbb{R}^4, J_0) \to \operatorname{Spin}^c(4)` lifting the
inclusion along the rotation homomorphism $`\operatorname{Spin}^c(4) \to \operatorname{SO}(4)`. It
is defined relative to the chosen model complex structure $`J_0` and a chosen unitary frame $`e` of
$`J_0`. It does not depend on $`e`
({forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure_eq_canonicalSpinCStructure`),
because the lift does not ({name}`TauCeti.unitarySpinCLift_eq_unitarySpinCLift`).

Up to equivalence it depends on $`J_0` only through the orientation of its unitary frames. If $`e'`
is a unitary frame of another model $`J_0'` and $`g` is the orthogonal transformation of
$`\mathbb{R}^4` with $`g e_i = e'_i`, then $`J_0' = g J_0 g^{-1}`, the unitary frames $`p` of $`J_0`
correspond to the unitary frames $`p \circ g^{-1}` of $`J_0'`
({name}`TauCeti.OrthonormalFrameBundle.unitaryFrameChange`), and the two lifts of the unitary groups
are conjugate by any $`a \in \operatorname{Spin}^c(4)` with rotation $`g`
({name}`TauCeti.unitarySpinCLift_mul_eq_mul_unitarySpinCLift`). So
$`[p, 1] \mapsto [p \circ g^{-1}, 1] \cdot a` is an equivalence of the two canonical
$`\operatorname{Spin}^c` structures
({forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructureEquiv`). Such an $`a` exists when
$`e` and $`e'` have the same orientation, since $`g` is then a rotation
({forward}`TauCeti.OrthonormalFrameBundle.nonempty_equiv_canonicalSpinCStructure`).

The homomorphism is {name}`TauCeti.unitarySpinCLift`, built in
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.UnitaryLift` and shown continuous in
{module}`TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UnitaryLift`. A unitary frame $`e` of
$`(\mathbb{R}^4, J_0)`, $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, maps $`U(\mathbb{R}^4, J_0)`
homomorphically to $`U(2)` ({name}`OrthonormalBasis.centralizerToUnitaryGroup`), and the lift
$`U(2) \to \operatorname{Spin}^c` of {name}`OrthonormalBasis.spinCUnitary` gives a lift
$`U(\mathbb{R}^4, J_0) \to \operatorname{Spin}^c(Q)` for the form $`Q(v) = -\|v\|^2` of
$`\mathbb{R}^4` with the Euclidean norm ({name}`OrthonormalBasis.centralizerSpinCLift`). The
standard basis compares $`\operatorname{Spin}^c(Q)` with the coordinate group
$`\operatorname{Spin}^c(4)` of the positive-definite form
{forward_lean (ns := TauCeti.OrthonormalFrameBundle)}`realCliffordForm 4 0`
({name}`OrthonormalBasis.realSpinCGroupEquiv`). The rotation of
{forward_lean (ns := TauCeti.OrthonormalFrameBundle)}`unitarySpinCLift g` is $`g`
({name}`TauCeti.toSpecialOrthogonal_unitarySpinCLift_apply`), and its determinant character is the
determinant of the unitary matrix of $`g`, the complex determinant
({name}`TauCeti.det_unitarySpinCLift`). So at the level of structure groups the determinant
character of the canonical $`\operatorname{Spin}^c` structure is the complex determinant. Its
determinant line is identified with the anticanonical line $`\Lambda^2_{\mathbb{C}} (E, J)` as line
bundles in
{module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.AlmostComplex.Anticanonical`.

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure`: the canonical
  $`\operatorname{Spin}^c` structure of a continuous fibrewise orthogonal complex structure on a
  rank-four bundle, relative to a chosen unitary frame $`e` of the model complex structure $`J_0`.

## Main results

* {forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure_eq_canonicalSpinCStructure`: the
  canonical $`\operatorname{Spin}^c` structure does not depend on the unitary frame $`e`.
* {forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructureEquiv`,
  {forward}`TauCeti.OrthonormalFrameBundle.nonempty_equiv_canonicalSpinCStructure`: the canonical
  $`\operatorname{Spin}^c` structures defined with two model complex structures and unitary frames
  of the same orientation are equivalent.
* {forward}`TauCeti.OrthonormalFrameBundle.toFrame_canonicalSpinCStructureInl`,
  {forward}`TauCeti.OrthonormalFrameBundle.frameAt_canonicalSpinCStructureInl`: the frame of the
  point $`[p, 1]` ({forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructureInl`) in the
  canonical $`\operatorname{Spin}^c` structure is the unitary frame $`p`.
* {forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructureInl_smul`,
  {forward}`TauCeti.OrthonormalFrameBundle.division_canonicalSpinCStructureInl` and
  {forward}`TauCeti.OrthonormalFrameBundle.continuous_canonicalSpinCStructureInl`: the point map
  $`[p, 1]` is equivariant along {name}`TauCeti.unitarySpinCLift`, compatible with principal
  division, and continuous.

## References

* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite

namespace TauCeti

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4) (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)

/-- *The canonical $`\operatorname{Spin}^c` structure of a complex structure.* For a rank-four
bundle with a continuous fibrewise orthogonal complex structure {lean}`J`, the
$`\operatorname{Spin}^c` structure induced from the unitary frame bundle {name}`unitaryFrameLift` by
the lift {name}`TauCeti.unitarySpinCLift` of $`U(\mathbb{R}^4, J_0) \subseteq \operatorname{SO}(4)`
to $`\operatorname{Spin}^c(4)`, for a unitary frame {lean}`e` of the model complex structure
{lean}`J₀`. Its principal bundle is $`P \times_\sigma \operatorname{Spin}^c(4)` for the unitary
frames $`P`. The construction takes the model complex structure {lean}`J₀` and the frame {lean}`e`
as data, but does not depend on {lean}`e`
({forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructure_eq_canonicalSpinCStructure`). -/
@[expose] noncomputable def canonicalSpinCStructure : SpinCStructure F E 4 :=
  (unitaryFrameLift hJ hJ₂ hJ₀ hF).extendSpinC (unitarySpinCLift hJ₀ e h₀ h₂)
    (continuous_unitarySpinCLift hJ₀ e h₀ h₂)
    (toSpecialOrthogonal_comp_unitarySpinCLift hJ₀ e h₀ h₂)

/-- *The canonical $`\operatorname{Spin}^c` structure does not depend on the unitary frame.* For two
unitary frames {lean}`e` and {lean}`e'` of the model complex structure {lean}`J₀`, the canonical
$`\operatorname{Spin}^c` structures they define are equal: the lifts
{name}`TauCeti.unitarySpinCLift` of $`U(\mathbb{R}^4, J_0)` along which they are induced are equal
({name}`TauCeti.unitarySpinCLift_eq_unitarySpinCLift`). -/
theorem canonicalSpinCStructure_eq_canonicalSpinCStructure
    (e' : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    (h₀' : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e' 0) = e' 1)
    (h₂' : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e' 2) = e' 3) :
    canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂ =
      canonicalSpinCStructure hJ hJ₂ hJ₀ hF e' h₀' h₂' := by
  simp only [canonicalSpinCStructure, unitarySpinCLift_eq_unitarySpinCLift hJ₀ e h₀ h₂ e' h₀' h₂']

/-- The point $`[p, 1]` of the principal bundle of the canonical $`\operatorname{Spin}^c` structure
over the unitary frame {lean}`p`. -/
@[expose] noncomputable def canonicalSpinCStructureInl {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).P x :=
  PrincipalBundle.Extend.inl (unitarySpinCLift hJ₀ e h₀ h₂)
    (continuous_unitarySpinCLift hJ₀ e h₀ h₂) p

/-- *The frame of $`[p, 1]`* in the canonical $`\operatorname{Spin}^c` structure is the unitary
frame {lean}`p`. -/
@[simp]
theorem toFrame_canonicalSpinCStructureInl (x : X) (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).toFrame
        ⟨x, canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p⟩ =
      ⟨x, p.val.frame⟩ :=
  (unitaryFrameLift hJ hJ₂ hJ₀ hF).toFrame_extendSpinC_inl (unitarySpinCLift hJ₀ e h₀ h₂)
    (continuous_unitarySpinCLift hJ₀ e h₀ h₂)
    (toSpecialOrthogonal_comp_unitarySpinCLift hJ₀ e h₀ h₂) x p

/-- *The frame of {lean}`E x` at $`[p, 1]`* in the canonical $`\operatorname{Spin}^c` structure is
the unitary frame {lean}`p`. -/
@[simp]
theorem frameAt_canonicalSpinCStructureInl {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).frameAt
      (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) = p.val.frame := by
  have h := toFrame_canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ x p
  rw [OrthonormalFrameLift.toFrame_mk] at h
  exact OrthonormalFrameBundle.mk_eq_mk_iff.1 h

/-- The map $`p \mapsto [p, 1]` from the total space of the unitary frame bundle to that of the
principal bundle of the canonical $`\operatorname{Spin}^c` structure is continuous. -/
theorem continuous_canonicalSpinCStructureInl :
    Continuous fun p :
        TotalSpace (Subgroup.centralizer {J₀}) (unitaryFrameLift hJ hJ₂ hJ₀ hF).P ↦
      TotalSpace.mk'
        (spinCGroup (realCliffordForm 4 0) (nondegenerate_realCliffordForm 4 0).ne_zero) p.proj
        (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p.snd) :=
  PrincipalBundle.Extend.continuous_inl (unitaryFrameLift hJ hJ₂ hJ₀ hF).P _
    (continuous_unitarySpinCLift hJ₀ e h₀ h₂)

/-- $`[p \cdot g, 1] = [p, 1] \cdot \sigma(g)` for a unitary transformation {lean}`g` of
$`(\mathbb{R}^4, J_0)`, where $`\sigma` is the lift {name}`TauCeti.unitarySpinCLift`. -/
theorem canonicalSpinCStructureInl_smul {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x)
    (g : Subgroup.centralizer {J₀}) :
    canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ (op g • p) =
      op (unitarySpinCLift hJ₀ e h₀ h₂ g) • canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p :=
  PrincipalBundle.Extend.inl_smul _ (continuous_unitarySpinCLift hJ₀ e h₀ h₂) p g

/-- The principal $`\operatorname{Spin}^c(4)`-division of $`[p, 1]` and $`[q, 1]` is the image under
{name}`TauCeti.unitarySpinCLift` of the principal division of the unitary frames {lean}`p` and
{lean}`q`. -/
@[simp]
theorem division_canonicalSpinCStructureInl {x : X} (p q : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    PrincipalBundle.division
        (spinCGroup (realCliffordForm 4 0) (nondegenerate_realCliffordForm 4 0).ne_zero)
        (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p)
        (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ q) =
      unitarySpinCLift hJ₀ e h₀ h₂
        (PrincipalBundle.division (Subgroup.centralizer {J₀}) p q) :=
  PrincipalBundle.Extend.division_inl _ (continuous_unitarySpinCLift hJ₀ e h₀ h₂) p q

/-! ### Changing the model complex structure -/

section ChangeComplexStructure

variable {J₀' : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀' : ∀ v, (J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e' : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀' : (J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e' 0) = e' 1)
  (h₂' : (J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e' 2) = e' 3)
  {g : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hg : ∀ i, (g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e i) = e' i)

variable {a : spinCGroup (realCliffordForm 4 0) (nondegenerate_realCliffordForm 4 0).ne_zero}
  (ha : (spinCGroup.toSpecialOrthogonal (realCliffordForm 4 0) _ a :
    (Fin (4 + 0) → ℝ) ≃ₗ[ℝ] (Fin (4 + 0) → ℝ)) = euclideanLinearEquivHom ℝ (Fin 4) g)

/-- *The canonical $`\operatorname{Spin}^c` structures of two model complex structures are
equivalent.* Let {lean}`e` be a unitary frame of the model complex structure {lean}`J₀`, {lean}`e'`
one of {lean}`J₀'`, and {lean}`g` the orthogonal transformation of $`\mathbb{R}^4` with
$`g e_i = e'_i`, so that $`J_0' = g J_0 g^{-1}`. For an element {lean}`a` of
$`\operatorname{Spin}^c(4)` whose rotation is {lean}`g`, the canonical $`\operatorname{Spin}^c`
structures of {lean}`J` defined with the models $`(J_0, e)` and $`(J_0', e')` are equivalent by
$`[p, 1] \mapsto [p \circ g^{-1}, 1] \cdot a`
({forward}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructureEquiv_toEquiv_inl`): a unitary
frame $`p` of {lean}`J₀` gives the unitary frame $`p \circ g^{-1}` of {lean}`J₀'`, and {lean}`a`
turns it back into $`p`. Such an {lean}`a` exists exactly when {lean}`g` is a rotation, that is when
{lean}`e` and {lean}`e'` have the same orientation
({forward}`TauCeti.OrthonormalFrameBundle.nonempty_equiv_canonicalSpinCStructure`). -/
noncomputable def canonicalSpinCStructureEquiv :
    (canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀' hF e' h₀' h₂') :=
  (unitaryFrameLift hJ hJ₂ hJ₀ hF).extendSpinCEquivOfEquivariant (unitarySpinCLift hJ₀ e h₀ h₂)
    (continuous_unitarySpinCLift hJ₀ e h₀ h₂)
    (toSpecialOrthogonal_comp_unitarySpinCLift hJ₀ e h₀ h₂)
    _ (fun _ p ↦ op a • canonicalSpinCStructureInl hJ hJ₂ hJ₀' hF e' h₀' h₂'
        (unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg p))
    (fun x p h ↦ by
      -- `h` acts as `g h g⁻¹` on the frames of `J₀'`, and `σ'(g h g⁻¹) a = a σ(h)`.
      rw [unitaryFrameChange_smul, canonicalSpinCStructureInl_smul, smul_smul, smul_smul, ← op_mul,
        ← op_mul, unitarySpinCLift_mul_eq_mul_unitarySpinCLift hJ₀ e h₀ h₂ hJ₀' e' h₀' h₂' hg ha
          (h := h) (h' := ⟨_, e.mul_mul_inv_mem_centralizer hJ₀ h₀ h₂ e' hJ₀' h₀' h₂' hg h⟩)
          (inv_mul_cancel_right _ _)])
    ((continuous_canonicalSpinCStructureInl hJ hJ₂ hJ₀' hF e' h₀' h₂').comp
      (continuous_unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg) |>.totalSpaceMk_smul
        continuous_const)
    (fun x p ↦ by
      -- The frame of `[p ∘ g⁻¹, 1] • a` is `p ∘ g⁻¹ ∘ g = p`.
      rw [OrthonormalFrameLift.toFrame_mk, OrthonormalFrameLift.toFrame_mk,
        OrthonormalFrameBundle.mk_eq_mk_iff, frameAt_unitaryFrameLift]
      refine LinearIsometryEquiv.ext fun w ↦ ?_
      rw [← WithLp.toLp_ofLp (p := 2) w, OrthonormalFrameLift.frameAt_smul,
        frameAt_canonicalSpinCStructureInl, val_unitaryFrameChange, Fiber.frame_smul_apply, unop_op]
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ha, euclideanLinearEquivHom_apply,
        WithLp.toLp_ofLp, Unitary.inv_apply_apply])

/-- The equivalence {name}`canonicalSpinCStructureEquiv` sends $`[p, 1]` to $`[q, 1] \cdot a`, where
{lean}`q` is the unitary frame $`p \circ g^{-1}` of {lean}`J₀'`. -/
theorem canonicalSpinCStructureEquiv_toEquiv_inl {x : X}
    (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) (q : (unitaryFrameLift hJ hJ₂ hJ₀' hF).P x)
    (hq : q.val = op g⁻¹ • p.val) :
    (canonicalSpinCStructureEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg ha).toEquiv x
        (canonicalSpinCStructureInl hJ hJ₂ hJ₀ hF e h₀ h₂ p) =
      op a • canonicalSpinCStructureInl hJ hJ₂ hJ₀' hF e' h₀' h₂' q := by
  obtain rfl : q = unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg p :=
    Subtype.ext (by rw [hq, val_unitaryFrameChange])
  exact OrthonormalFrameLift.extendSpinCEquivOfEquivariant_toEquiv_inl _ _ _ _ _ _ _ _ _ x p

/-- *The canonical $`\operatorname{Spin}^c` structure does not depend on the model complex structure
among models inducing the same orientation.* For unitary frames {lean}`e` of {lean}`J₀` and
{lean}`e'` of {lean}`J₀'` with the same orientation, the canonical $`\operatorname{Spin}^c`
structures of {lean}`J` defined with the models $`(J_0, e)` and $`(J_0', e')` are equivalent
({name}`TauCeti.OrthonormalFrameBundle.canonicalSpinCStructureEquiv`). -/
theorem nonempty_equiv_canonicalSpinCStructure
    (h : e.toBasis.orientation = e'.toBasis.orientation) :
    Nonempty ((canonicalSpinCStructure hJ hJ₂ hJ₀ hF e h₀ h₂).Equiv
      (canonicalSpinCStructure hJ hJ₂ hJ₀' hF e' h₀' h₂')) := by
  -- The orthogonal transformation carrying `e` to `e'` is a rotation, so it lifts to `Spinᶜ(4)`.
  set g := Unitary.linearIsometryEquiv.symm (e.equiv e' (Equiv.refl (Fin 4)))
  have hg (i : Fin 4) : (g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e i) =
      e' i := by
    simp [g]
  have hdet : (g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).det = 1 :=
    (e.det_equiv_refl e').trans (e.det_to_matrix_orthonormalBasis_of_same_orientation e' h)
  obtain ⟨a, ha⟩ := spinCGroup.exists_toSpecialOrthogonal_eq_euclideanLinearEquivHom
    (mem_specialOrthogonalGroup_iff.2 hdet)
  exact ⟨canonicalSpinCStructureEquiv hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg ha⟩

end ChangeComplexStructure

end OrthonormalFrameBundle

end TauCeti
