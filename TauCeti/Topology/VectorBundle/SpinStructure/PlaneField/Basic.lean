/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.AxisRotation
public import TauCeti.Topology.VectorBundle.Orientation.OrientedFrame
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Lift
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.UnitSection
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\operatorname{Spin}^c` structure of an oriented plane field

Let $`E \to X` be an oriented rank-three real vector bundle with fibre inner products, such as the
tangent bundle of an oriented Riemannian three-manifold, and let $`R` be a continuous section of
unit vectors. Its orthogonal complement $`\xi = R^\perp` is a plane field, oriented so that
$`(R, f_1, f_2)` is a positively oriented frame of $`E` whenever $`(f_1, f_2)` is a positively
oriented frame of $`\xi`. This file constructs the canonical $`\operatorname{Spin}^c` structure of
$`\xi`.

*The reduction.* Write $`e_0, e_1, e_2` for the standard basis of $`\mathbb{R}^3`. The positively
oriented orthonormal frames $`\mathbb{R}^3 \simeq E x` sending $`e_0` to $`R(x)` are the frames
$`(R, f_1, f_2)` adapted to the plane field. An orthogonal transformation carries such a frame to
another exactly when it fixes $`e_0` and has determinant one, that is, when it is a rotation about
the first axis ({name}`TauCeti.axisRotationGroup`). These frames are locally trivial with fibre that
group ({forward}`TauCeti.OrthonormalFrameBundle.isLocallyTrivialReduction_planeFieldFrames`): the
frames adapted to $`R` are locally trivial with fibre the stabilizer $`O(2)` of $`e_0`
({name}`TauCeti.OrthonormalFrameBundle.exists_trivialization_sectionFrames`), and the reflection in
the plane orthogonal to $`e_1`, which fixes $`e_0`
({name}`TauCeti.reflection_orthogonal_singleton_mem_stabilizer`) and reverses orientation
({name}`TauCeti.reflection_orthogonal_singleton_notMem_specialOrthogonalGroup`), corrects a local
section into the positively oriented frames
({name}`TauCeti.OrthonormalFrameBundle.isLocallyTrivialReduction_inter_orientedFrames`). So they
reduce the structure group of the oriented frame bundle from $`\operatorname{SO}(3)` to
$`\operatorname{SO}(2)` ({forward}`TauCeti.OrthonormalFrameBundle.planeFieldFrameLift`).

*The $`\operatorname{Spin}^c` structure.* The lift
$`\operatorname{axisSpinCLift} : \operatorname{SO}(2) \to \operatorname{Spin}^c(3)` of the rotations
of the plane $`\langle e_1, e_2\rangle`,
$`\exp(i\theta) \mapsto [\exp(\theta e_2 e_1 / 2), \exp(i\theta / 2)]`, is a continuous homomorphism
lifting the inclusion $`\operatorname{SO}(2) \subseteq \operatorname{SO}(3)`. The
*$`\operatorname{Spin}^c` structure of the plane field*,
{forward}`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`, is the extension of the
reduction along this lift: its principal bundle is
$`P \times_{\operatorname{SO}(2)} \operatorname{Spin}^c(3)` for the adapted frames $`P`, and the
frame of the point $`[p, 1]` over an adapted frame $`p` is $`p` itself
({forward}`TauCeti.OrthonormalFrameBundle.toFrame_planeFieldSpinCStructureInl`), so it sends $`e_0`
to $`R`
({forward}`TauCeti.OrthonormalFrameBundle.frameAt_planeFieldSpinCStructureInl_apply_single_zero`).
The determinant character of the lift is the angle of the rotation
({name}`TauCeti.det_axisSpinCLift`), so the determinant line of this structure is the line bundle
associated to the adapted frames by the rotation of $`\xi`, that is $`\xi` regarded as a complex
line; this identification is
{name (scope := "TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant")}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`,
in {module -checked}`TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant`.

The construction takes a continuous section of unit vectors. A continuous nowhere vanishing section
$`V`, such as a nowhere vanishing vector field on an oriented Riemannian three-manifold, gives one
after normalization: $`V / \|V\|` is continuous
({name}`Continuous.normalize_bundle_of_continuousFiberNorm`) and of unit length, and its plane field
is $`V^\perp`. The *$`\operatorname{Spin}^c` structure of the vector field* $`V`,
{forward}`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure`, is the $`\operatorname{Spin}^c`
structure of this plane field
({forward}`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure_eq`), so its adapted frames send
$`e_0` to $`V / \|V\|`. It depends only on the direction of $`V`: two nowhere vanishing sections
pointing in the same direction at every point, such as $`V` and $`c V` for a positive function $`c`,
have the same $`\operatorname{Spin}^c` structure
({forward}`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure_congr`), and for a section of
unit vectors it is the $`\operatorname{Spin}^c` structure of its plane field
({forward}`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure_eq_planeFieldSpinCStructure`).

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldFrameLift`: the positively oriented frames
  adapted to a unit section of an oriented rank-three bundle, as a lift of the orthonormal frame
  bundle along $`\operatorname{SO}(2) \subseteq \operatorname{SO}(3)`.
* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`: the $`\operatorname{Spin}^c`
  structure induced from it by the lift $`\operatorname{SO}(2) \to \operatorname{Spin}^c(3)`.
* {forward}`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure`: the $`\operatorname{Spin}^c`
  structure of the plane field of a nowhere vanishing section, through its normalization.

## Main results

* {forward}`TauCeti.OrthonormalFrameBundle.isLocallyTrivialReduction_planeFieldFrames`: the adapted
  frames are a locally trivial reduction to $`\operatorname{SO}(2)`.
* {forward}`TauCeti.OrthonormalFrameBundle.toFrame_planeFieldSpinCStructureInl`,
  {forward}`TauCeti.OrthonormalFrameBundle.frameAt_planeFieldSpinCStructureInl_apply_single_zero`:
  the frame of $`[p, 1]` is the adapted frame $`p`, which sends $`e_0` to $`R`.
* {forward}`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure_congr`: the
  $`\operatorname{Spin}^c` structure of a nowhere vanishing section depends only on its direction.
* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructureInl_smul`,
  {forward}`TauCeti.OrthonormalFrameBundle.division_planeFieldSpinCStructureInl`,
  {forward}`TauCeti.OrthonormalFrameBundle.continuous_planeFieldSpinCStructureInl`: the point map
  $`p \mapsto [p, 1]` is equivariant along the lift, compatible with principal division, and
  continuous.

## References

* P. B. Kronheimer and T. S. Mrowka, _Monopoles and contact structures_, Inventiones Mathematicae
  130 (1997), 209–255 (the canonical $`\operatorname{Spin}^c` structure of an oriented plane field).
* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}

/-- The positively oriented frames adapted to {lean}`R` are carried into themselves exactly by the
rotations about the first axis. -/
instance : SMulMemIff axisRotationGroup
    (sectionFrames F R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s o) := by
  rw [axisRotationGroup_def]
  infer_instance

/-- *The frames adapted to an oriented plane field are a locally trivial reduction to
$`\operatorname{SO}(2)`.* For a continuous section {lean}`R` of unit vectors of an oriented
rank-three bundle, the positively oriented orthonormal frames sending $`e_0` to {lean}`R` are
locally trivial with fibre the rotations about the first axis, equivariantly. -/
theorem isLocallyTrivialReduction_planeFieldFrames
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hF : finrank ℝ F = 3) :
    IsLocallyTrivialReduction (proj : OrthonormalFrameBundle ℝ F E ℝ³ → X) axisRotationGroup
      (sectionFrames F R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s o) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  have hS : IsLocallyTrivialReduction (proj : OrthonormalFrameBundle ℝ F E ℝ³ → X)
      (MulAction.stabilizer _ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
      (sectionFrames F R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :=
    isLocallyTrivialReduction_iff.2 fun x ↦ by
      obtain ⟨t, hxt, ht⟩ := exists_trivialization_sectionFrames (v₀ := EuclideanSpace.single 0 1)
        hR hR₁ (by simp) hF x
      exact ⟨t, hxt, fun g p hgp hp ↦ SMulMemIff.smul_eq_mk g p hgp ▸ ht g p hp⟩
  rw [axisRotationGroup_def]
  -- The reflection in the plane orthogonal to `e₁` fixes `e₀` and reverses orientation.
  exact isLocallyTrivialReduction_inter_orientedFrames s o hS
    (reflection_orthogonal_singleton_mem_stabilizer (v := EuclideanSpace.single (1 : Fin 3) 1)
      (by simp))
    (reflection_orthogonal_singleton_notMem_specialOrthogonalGroup (by simp))

variable (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3)

/-- *The frames adapted to an oriented plane field*, as a lift of the orthonormal frame bundle along
$`\operatorname{SO}(2) \subseteq \operatorname{SO}(3)`: for a continuous section {lean}`R` of unit
vectors of an oriented rank-three bundle, the positively oriented frames sending $`e_0` to
{lean}`R`, with structure group the rotations about the first axis. This is the reduction of the
structure group to $`\operatorname{SO}(2)` given by the plane field $`R^\perp`. -/
@[expose] def planeFieldFrameLift :
    OrthonormalFrameLift F E 3 axisRotationGroup
      ((euclideanLinearEquivHom ℝ (Fin 3)).comp axisRotationGroup.subtype) :=
  reductionLift (isLocallyTrivialReduction_planeFieldFrames s o hR hR₁ hF)

@[simp]
theorem planeFieldFrameLift_P :
    (planeFieldFrameLift s o hR hR₁ hF).P =
      ReductionFiber
        (sectionFrames F R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s o) :=
  (rfl)

/-- The frame of a point of the adapted frame bundle is that frame itself. -/
@[simp]
theorem planeFieldFrameLift_toFrame
    (p : TotalSpace axisRotationGroup (ReductionFiber
      (sectionFrames F R (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∩ orientedFrames s o))) :
    (planeFieldFrameLift s o hR hR₁ hF).toFrame p = ⟨p.proj, p.snd.val.frame⟩ :=
  (rfl)

/-- An adapted frame sends $`e_0` to {lean}`R`. -/
@[simp]
theorem planeFieldFrameLift_frame_apply_single_zero {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    p.val.frame (EuclideanSpace.single 0 1) = R x := by
  have h := p.property.1
  rw [mem_sectionFrames_iff] at h
  exact h

/-- An adapted frame is positively oriented: it carries the orientation {lean}`o` of $`\mathbb{R}^3`
to the orientation of the fibre. -/
theorem orientation_map_planeFieldFrameLift_frame {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    Orientation.map (Fin 3) p.val.frame.toLinearEquiv o = s x :=
  mem_orientedFrames_iff.1 p.property.2

/-- *The $`\operatorname{Spin}^c` structure of an oriented plane field.* For a continuous section
{lean}`R` of unit vectors of an oriented rank-three bundle, the $`\operatorname{Spin}^c` structure
induced from the frames adapted to the plane field $`R^\perp`
({name}`TauCeti.OrthonormalFrameBundle.planeFieldFrameLift`) by the lift
$`\operatorname{axisSpinCLift} : \operatorname{SO}(2) \to \operatorname{Spin}^c(3)`. Its principal
bundle is $`P \times_{\operatorname{SO}(2)} \operatorname{Spin}^c(3)` for the adapted frames $`P`,
and the frame of $`[p, 1]` is $`p`. -/
@[expose] noncomputable def planeFieldSpinCStructure : SpinCStructure F E 3 :=
  (planeFieldFrameLift s o hR hR₁ hF).extendSpinC axisSpinCLift continuous_axisSpinCLift
    toSpecialOrthogonal_comp_axisSpinCLift

/-- The $`\operatorname{Spin}^c` structure of a plane field is the $`\operatorname{Spin}^c`
structure induced from the adapted frames by the lift {name}`TauCeti.axisSpinCLift`. -/
theorem planeFieldSpinCStructure_eq :
    planeFieldSpinCStructure s o hR hR₁ hF =
      (planeFieldFrameLift s o hR hR₁ hF).extendSpinC axisSpinCLift continuous_axisSpinCLift
        toSpecialOrthogonal_comp_axisSpinCLift :=
  (rfl)

/-- The principal bundle of the $`\operatorname{Spin}^c` structure of a plane field is
$`P \times_{\operatorname{SO}(2)} \operatorname{Spin}^c(3)` for the adapted frames $`P`. -/
@[simp]
theorem planeFieldSpinCStructure_P :
    (planeFieldSpinCStructure s o hR hR₁ hF).P =
      PrincipalBundle.Extend (planeFieldFrameLift s o hR hR₁ hF).P axisSpinCLift
        continuous_axisSpinCLift :=
  (rfl)

/-- The point $`[p, 1]` of the principal bundle of the $`\operatorname{Spin}^c` structure of a plane
field over the adapted frame {lean}`p`. -/
@[expose] noncomputable def planeFieldSpinCStructureInl {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (planeFieldSpinCStructure s o hR hR₁ hF).P x :=
  PrincipalBundle.Extend.inl axisSpinCLift continuous_axisSpinCLift p

/-- *The frame of $`[p, 1]`* in the $`\operatorname{Spin}^c` structure of a plane field is the
adapted frame {lean}`p`. -/
@[simp]
theorem toFrame_planeFieldSpinCStructureInl (x : X)
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (planeFieldSpinCStructure s o hR hR₁ hF).toFrame
        ⟨x, planeFieldSpinCStructureInl s o hR hR₁ hF p⟩ =
      ⟨x, p.val.frame⟩ :=
  (planeFieldFrameLift s o hR hR₁ hF).toFrame_extendSpinC_inl axisSpinCLift
    continuous_axisSpinCLift toSpecialOrthogonal_comp_axisSpinCLift x p

/-- *The frame of {lean}`E x` at $`[p, 1]`* in the $`\operatorname{Spin}^c` structure of a plane
field is the adapted frame {lean}`p`. -/
@[simp]
theorem frameAt_planeFieldSpinCStructureInl {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (planeFieldSpinCStructure s o hR hR₁ hF).frameAt
      (planeFieldSpinCStructureInl s o hR hR₁ hF p) = p.val.frame := by
  have h := toFrame_planeFieldSpinCStructureInl s o hR hR₁ hF x p
  rw [OrthonormalFrameLift.toFrame_mk] at h
  exact OrthonormalFrameBundle.mk_eq_mk_iff.1 h

/-- The frame of {lean}`E x` at $`[p, 1]` sends $`e_0` to {lean}`R x`. -/
theorem frameAt_planeFieldSpinCStructureInl_apply_single_zero {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    (planeFieldSpinCStructure s o hR hR₁ hF).frameAt
      (planeFieldSpinCStructureInl s o hR hR₁ hF p) (EuclideanSpace.single 0 1) = R x := by
  simp

/-- The map $`p \mapsto [p, 1]` from the total space of the adapted frame bundle to that of the
principal bundle of the $`\operatorname{Spin}^c` structure of the plane field is continuous. -/
theorem continuous_planeFieldSpinCStructureInl :
    Continuous fun p : TotalSpace axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P ↦
      TotalSpace.mk'
        (spinCGroup (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero) p.proj
        (planeFieldSpinCStructureInl s o hR hR₁ hF p.snd) :=
  PrincipalBundle.Extend.continuous_inl (planeFieldFrameLift s o hR hR₁ hF).P _
    continuous_axisSpinCLift

/-- $`[p \cdot g, 1] = [p, 1] \cdot \sigma(g)` for a rotation {lean}`g` about the first axis, where
$`\sigma` is the lift {name}`TauCeti.axisSpinCLift`. -/
theorem planeFieldSpinCStructureInl_smul {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (g : axisRotationGroup) :
    planeFieldSpinCStructureInl s o hR hR₁ hF (op g • p) =
      op (axisSpinCLift g) • planeFieldSpinCStructureInl s o hR hR₁ hF p :=
  PrincipalBundle.Extend.inl_smul _ continuous_axisSpinCLift p g

/-- The principal $`\operatorname{Spin}^c(3)`-division of $`[p, 1]` and $`[q, 1]` is the image under
{name}`TauCeti.axisSpinCLift` of the principal division of the adapted frames {lean}`p` and
{lean}`q`. -/
@[simp]
theorem division_planeFieldSpinCStructureInl {x : X}
    (p q : (planeFieldFrameLift s o hR hR₁ hF).P x) :
    PrincipalBundle.division
        (spinCGroup (realCliffordForm 3 0) (nondegenerate_realCliffordForm 3 0).ne_zero)
        (planeFieldSpinCStructureInl s o hR hR₁ hF p)
        (planeFieldSpinCStructureInl s o hR hR₁ hF q) =
      axisSpinCLift (PrincipalBundle.division axisRotationGroup p q) :=
  PrincipalBundle.Extend.division_inl _ continuous_axisSpinCLift p q

/-- The $`\operatorname{Spin}^c` structure of a plane field depends only on the section of unit
vectors, not on the proofs of its continuity and unit length. -/
theorem planeFieldSpinCStructure_congr {R' : ∀ x, E x}
    (hR' : Continuous fun x ↦ (⟨x, R' x⟩ : TotalSpace F E)) (hR₁' : ∀ x, ‖R' x‖ = 1)
    (h : R = R') :
    planeFieldSpinCStructure s o hR hR₁ hF = planeFieldSpinCStructure s o hR' hR₁' hF := by
  subst h
  rfl

end OrthonormalFrameBundle

/-! ### The plane field of a nowhere vanishing section -/

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R V W : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
  (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0)
  (hF : finrank ℝ F = 3)

include hV hV₀ hF in
/-- *The $`\operatorname{Spin}^c` structure of a nowhere vanishing vector field.* For a continuous
nowhere vanishing section {lean}`V` of an oriented rank-three bundle with a continuous fibre norm,
the $`\operatorname{Spin}^c` structure of the oriented plane field $`V^\perp`
({name}`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`), built from the continuous section
of unit vectors $`V / \|V\|`. -/
noncomputable def vectorFieldSpinCStructure : SpinCStructure F E 3 :=
  planeFieldSpinCStructure s o (R := fun x ↦ NormedSpace.normalize (V x))
    (hV.normalize_bundle_of_continuousFiberNorm hV₀)
    (fun x ↦ NormedSpace.norm_normalize_eq_one_iff.2 (hV₀ x)) hF

/-- The $`\operatorname{Spin}^c` structure of a nowhere vanishing section {lean}`V` is the
$`\operatorname{Spin}^c` structure of the plane field of its normalization $`V / \|V\|`. -/
theorem vectorFieldSpinCStructure_eq :
    vectorFieldSpinCStructure s o hV hV₀ hF =
      planeFieldSpinCStructure s o (R := fun x ↦ NormedSpace.normalize (V x))
        (hV.normalize_bundle_of_continuousFiberNorm hV₀)
        (fun x ↦ NormedSpace.norm_normalize_eq_one_iff.2 (hV₀ x)) hF :=
  (rfl)

/-- For a section of unit vectors, the $`\operatorname{Spin}^c` structure of the vector field is
that of its plane field. -/
theorem vectorFieldSpinCStructure_eq_planeFieldSpinCStructure (hR₀ : ∀ x, R x ≠ 0) :
    vectorFieldSpinCStructure s o hR hR₀ hF = planeFieldSpinCStructure s o hR hR₁ hF :=
  planeFieldSpinCStructure_congr s o _ _ hF hR hR₁
    (funext fun x ↦ NormedSpace.normalize_eq_self_of_norm_eq_one (hR₁ x))

/-- *The $`\operatorname{Spin}^c` structure of a vector field depends only on its direction.* If two
continuous nowhere vanishing sections {lean}`V` and {lean}`W` point in the same direction at every
point, for instance if $`W = c V` for a positive function $`c`, they have the same
$`\operatorname{Spin}^c` structure. -/
theorem vectorFieldSpinCStructure_congr (h : ∀ x, SameRay ℝ (V x) (W x)) :
    vectorFieldSpinCStructure s o hV hV₀ hF = vectorFieldSpinCStructure s o hW hW₀ hF :=
  planeFieldSpinCStructure_congr s o _ _ hF _ _
    (funext fun x ↦ (h x).normalize_eq (hV₀ x) (hW₀ x))

end OrthonormalFrameBundle

end TauCeti
