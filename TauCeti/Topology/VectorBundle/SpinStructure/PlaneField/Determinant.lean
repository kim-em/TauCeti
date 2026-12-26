/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.ExtendDeterminant
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of the $`\operatorname{Spin}^c` structure of an oriented plane field

Let $`E \to X` be an oriented rank-three real vector bundle with fibre inner products and $`R` a
continuous section of unit vectors, with plane field $`\xi = R^{\perp}`. Its
$`\operatorname{Spin}^c` structure $`\mathfrak{s}_{\xi}`
({name}`TauCeti.OrthonormalFrameBundle.planeFieldSpinCStructure`) is the extension of the frames
$`P` adapted to $`R`, the positively oriented frames $`(R, f_1, f_2)`, along the lift
$`\sigma : \operatorname{SO}(2) \to \operatorname{Spin}^c(3)` ({name}`TauCeti.axisSpinCLift`,
bundled as the continuous homomorphism {name}`TauCeti.axisSpinCLiftContinuousMonoidHom`). This file
identifies the determinant line of $`\mathfrak{s}_{\xi}` with the plane field $`\xi`, regarded as a
complex line by the rotation $`f_1 \mapsto f_2`.

*The associated line.* The determinant character of $`\sigma` is the angle of the rotation
({name}`TauCeti.det_axisSpinCLift`), so the determinant line of $`\mathfrak{s}_{\xi}` is the line
$`P \times_{\operatorname{angle}} \mathbb{C}` associated to the adapted frames by the angle
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquiv`, with the action computed
in {forward}`TauCeti.toComplex_smul_axisSpinCLiftContinuousMonoidHom`), and the first Chern class of
$`\mathfrak{s}_{\xi}` is that of this line bundle
({forward}`TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure`).

*The plane field.* An adapted frame $`p` sends the plane $`\langle e_1, e_2\rangle` of
$`\mathbb{R}^3`, read as $`\mathbb{C}` through
$`w \mapsto \operatorname{Re} w e_1 + \operatorname{Im} w e_2` ({name}`TauCeti.axisPlaneInclusion`),
onto the plane $`\xi_x = (\mathbb{R} R(x))^{\perp}`, since it is an isometry sending $`e_0` to
$`R(x)`. Changing the frame by a rotation $`g` about the first axis turns $`\langle e_1, e_2\rangle`
by the angle of $`g` ({name}`TauCeti.axisRotation_axisPlaneInclusion`), which is the character
defining $`P \times_{\operatorname{angle}} \mathbb{C}`. Hence
$`[p, w] \mapsto p(\operatorname{Re}(w) e_1 + \operatorname{Im}(w) e_2)` is a well-defined real
linear isomorphism $`P \times_{\operatorname{angle}} \mathbb{C} \simeq \xi_x` on every fibre
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv`). It sends $`[p, 1]` to $`p e_1` and
$`[p, i]` to $`p e_2` ({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_mk`), so
multiplication by $`i` is the rotation of $`\xi_x` carrying $`p e_1` to $`p e_2`, for every adapted
frame $`p`; with $`(R, p e_1, p e_2)` positively oriented, this is the complex structure of the
oriented plane field. The comparison is continuous on total spaces, with values in the total space
of $`E` ({forward}`TauCeti.OrthonormalFrameBundle.continuous_planeFieldDetEquiv`). Composing the two
identifications, the determinant line of $`\mathfrak{s}_{\xi}` is $`\xi`
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`), by
$`[[p, 1], w] \mapsto p(\operatorname{Re}(w) e_1 + \operatorname{Im}(w) e_2)`.

The plane field $`\xi` is not itself constructed here as a vector bundle; the comparison lands in
its fibres, the subspaces $`(\mathbb{R} R(x))^{\perp}` of $`E(x)`, continuously in the total space
of $`E`.

## Main definitions

* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquiv`: the fibrewise
  identification of the determinant line of the $`\operatorname{Spin}^c` structure of a plane field
  with $`P \times_{\operatorname{angle}} \mathbb{C}`.
* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv`: the isomorphism
  $`P \times_{\operatorname{angle}} \mathbb{C} \simeq \xi_x`,
  $`[p, w] \mapsto p(\operatorname{Re}(w) e_1 + \operatorname{Im}(w) e_2)`.
* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`: the isomorphism of
  the determinant line of the $`\operatorname{Spin}^c` structure of the plane field with $`\xi_x`.

## Main results

* {forward}`TauCeti.toComplex_smul_axisSpinCLiftContinuousMonoidHom`: a rotation about the first
  axis acts on the model of $`P \times_{\operatorname{angle}} \mathbb{C}` by its angle.
* {forward}`TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure`: the first
  Chern class of the $`\operatorname{Spin}^c` structure of the plane field is that of
  $`P \times_{\operatorname{angle}} \mathbb{C}`.
* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_mk`,
  {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane_mk_inl`: the formulas
  $`[p, w] \mapsto p(\operatorname{Re}(w) e_1 + \operatorname{Im}(w) e_2)` and
  $`[[p, 1], w] \mapsto p(\operatorname{Re}(w) e_1 + \operatorname{Im}(w) e_2)`, with the inverse
  {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_symm_apply`.
* {forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_I_smul_mk`: multiplication by $`i` is
  the quarter turn of the plane carrying $`p e_1` to $`p e_2`.
* {forward}`TauCeti.OrthonormalFrameBundle.continuous_planeFieldDetEquiv`,
  {forward}`TauCeti.OrthonormalFrameBundle.continuous_planeFieldDeterminantLineEquivPlane`:
  continuity on total spaces.

## References

* P. B. Kronheimer and T. S. Mrowka, _Monopoles and contact structures_, Inventiones Mathematicae
  130 (1997), 209–255 (the canonical $`\operatorname{Spin}^c` structure of an oriented plane field,
  whose determinant line is the plane field).
* H. B. Lawson, M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989, Appendix D.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module MulOpposite

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- *The determinant character of the plane lift is the angle*: a rotation {lean}`g` about the first
axis acts on the model of $`P \times_{\operatorname{angle}} \mathbb{C}` by multiplication by its
angle. -/
theorem toComplex_smul_axisSpinCLiftContinuousMonoidHom (g : axisRotationGroup)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    SpinCStructure.LiftDeterminantModel.toComplex (g • w) =
      (axisRotationAngle g : ℂ) * SpinCStructure.LiftDeterminantModel.toComplex w := by
  rw [SpinCStructure.LiftDeterminantModel.toComplex_smul, axisSpinCLiftContinuousMonoidHom_apply,
    det_axisSpinCLift]

namespace OrthonormalFrameBundle

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R : ∀ x, E x}
  (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
  (hF : finrank ℝ F = 3)

/-! ### The determinant line as the line associated by the angle -/

/-- *The determinant line of the $`\operatorname{Spin}^c` structure of a plane field*, at a fibre:
it is identified with the line $`P \times_{\operatorname{angle}} \mathbb{C}` associated to the
adapted frames $`P` by the angle, by $`[[p, 1], w] \mapsto [p, w]`
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquiv_mk_inl`). -/
def planeFieldDeterminantLineEquiv (x : X) :
    (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine x ≃L[ℂ]
      AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) x :=
  (planeFieldFrameLift s o hR hR₁ hF).determinantLineExtendSpinCEquiv
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift x

/-- The identification of determinant lines sends $`[[p, 1], w]` to $`[p, w]`. -/
@[simp]
theorem planeFieldDeterminantLineEquiv_mk_inl {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (w : SpinCStructure.DeterminantModel 3) :
    planeFieldDeterminantLineEquiv s o hR hR₁ hF x
        (AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o hR hR₁ hF p) w) =
      AssociatedBundle.mk _ p
        (SpinCStructure.LiftDeterminantModel.ofDeterminantModel
          axisSpinCLiftContinuousMonoidHom w) :=
  (planeFieldFrameLift s o hR hR₁ hF).determinantLineExtendSpinCEquiv_mk_inl
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift p w

/-- The inverse identification of determinant lines sends $`[p, w]` to $`[[p, 1], w]`. -/
@[simp]
theorem planeFieldDeterminantLineEquiv_symm_mk {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    (planeFieldDeterminantLineEquiv s o hR hR₁ hF x).symm (AssociatedBundle.mk _ p w) =
      AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o hR hR₁ hF p)
        ((SpinCStructure.LiftDeterminantModel.ofDeterminantModel
          axisSpinCLiftContinuousMonoidHom).symm w) :=
  (planeFieldFrameLift s o hR hR₁ hF).determinantLineExtendSpinCEquiv_symm_mk
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift p w

/-- *The identification of determinant lines is continuous* on total spaces. -/
theorem continuous_planeFieldDeterminantLineEquiv :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel 3)
        (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine ↦
      TotalSpace.mk' (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)
        v.proj (planeFieldDeterminantLineEquiv s o hR hR₁ hF v.proj v.snd) :=
  (planeFieldFrameLift s o hR hR₁ hF).continuous_determinantLineExtendSpinCEquiv
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift

/-- *The first Chern class of the $`\operatorname{Spin}^c` structure of a plane field* is the first
Chern class of the line bundle $`P \times_{\operatorname{angle}} \mathbb{C}` associated to the
adapted frames by the angle. -/
theorem firstChernClass_planeFieldSpinCStructure :
    (planeFieldSpinCStructure s o hR hR₁ hF).firstChernClass =
      lineFirstChernClass (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)
        (AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
          (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom))
        (SpinCStructure.LiftDeterminantModel.finrank_eq_one _) :=
  (planeFieldFrameLift s o hR hR₁ hF).firstChernClass_extendSpinC
    axisSpinCLiftContinuousMonoidHom toSpecialOrthogonal_comp_axisSpinCLift

/-! ### The line associated by the angle is the plane field -/

variable {s o hR hR₁ hF}

/-- *An adapted frame changes on the plane by the angle*: the image of
$`\operatorname{Re} w e_1 + \operatorname{Im} w e_2` under the frame $`p \cdot g` is the image of
$`\operatorname{Re}(z(w), e_1) + \operatorname{Im}(z(w), e_2)` under {lean}`p`, where $`z` is the
angle of {lean}`g`. -/
theorem frame_smul_axisPlaneInclusion {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (g : axisRotationGroup) (w : ℂ) :
    (op g • p).val.frame (axisPlaneInclusion w) =
      p.val.frame (axisPlaneInclusion (axisRotationAngle g * w)) := by
  rw [← axisRotation_axisPlaneInclusion]
  -- The fibre `P x` is the reduction fibre only up to unfolding `planeFieldFrameLift`
  -- (`planeFieldFrameLift_P`), so `rw` cannot see the subgroup action: `g` acts on adapted frames
  -- as an orthogonal transformation (`ReductionFiber.val_smul`), which precomposes the frame with
  -- `g` (`Fiber.frame_smul_apply`).
  exact (congrArg (·.frame (axisPlaneInclusion w)) (ReductionFiber.val_smul (op g) p)).trans
    (Fiber.frame_smul_apply _ _ _)

/-- *An adapted frame reads orthogonality to {lean}`R x` as orthogonality to $`e_0`*: since the
frame is an isometry sending $`e_0` to {lean}`R x`, a vector {lean}`v` is orthogonal to {lean}`R x`
exactly when $`p^{-1} v` is orthogonal to $`e_0`. -/
theorem planeFieldFrameLift_frame_symm_mem_orthogonal_iff {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (v : E x) :
    p.val.frame.symm v ∈ (ℝ ∙ EuclideanSpace.single (0 : Fin 3) (1 : ℝ))ᗮ ↔ v ∈ (ℝ ∙ R x)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
    Submodule.mem_orthogonal_singleton_iff_inner_right,
    ← planeFieldFrameLift_frame_apply_single_zero s o hR hR₁ hF p,
    LinearIsometryEquiv.inner_map_eq_flip]

/-- *An adapted frame carries the plane $`\langle e_1, e_2\rangle` onto the plane field*: the image
of $`\operatorname{Re} w e_1 + \operatorname{Im} w e_2` under an adapted frame at {lean}`x` is
orthogonal to {lean}`R x`, and every vector orthogonal to {lean}`R x` is such an image. -/
theorem mem_orthogonal_iff_exists_frame_axisPlaneInclusion {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (v : E x) :
    v ∈ (ℝ ∙ R x)ᗮ ↔ ∃ w, p.val.frame (axisPlaneInclusion w) = v := by
  rw [← planeFieldFrameLift_frame_symm_mem_orthogonal_iff p, ← range_axisPlaneInclusion,
    LinearMap.mem_range]
  exact exists_congr fun w ↦ p.val.frame.eq_symm_apply

variable (s o hR hR₁ hF) in
/-- The real linear map $`[p, w] \mapsto p(\operatorname{Re}(w) e_1 + \operatorname{Im}(w) e_2)`
from $`P \times_{\operatorname{angle}} \mathbb{C}` to {lean}`E x`, descended from the frames
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetLinearMap_mk`). -/
private def planeFieldDetLinearMap (x : X) :
    AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) x →ₗ[ℝ] E x :=
  AssociatedBundle.descendLinearMap ℂ axisRotationGroup _ fun p ↦
    p.val.frame.toLinearEquiv.toLinearMap ∘ₗ (axisPlaneInclusion : ℂ →ₗ[ℝ] ℝ³) ∘ₗ
      (SpinCStructure.LiftDeterminantModel.toComplex (σ := axisSpinCLiftContinuousMonoidHom)
        |>.toLinearEquiv.toLinearMap.restrictScalars ℝ)

/-- The comparison sends $`[p, w]` to $`p(\operatorname{Re}(w, e_1) + \operatorname{Im}(w, e_2))`,
in every adapted frame {lean}`p`. -/
private theorem planeFieldDetLinearMap_mk {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    planeFieldDetLinearMap s o hR hR₁ hF x (AssociatedBundle.mk _ p w) =
      p.val.frame (axisPlaneInclusion (SpinCStructure.LiftDeterminantModel.toComplex w)) := by
  refine AssociatedBundle.descendLinearMap_mk (fun q g w ↦ ?_) p w
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe]
  rw [toComplex_smul_axisSpinCLiftContinuousMonoidHom, frame_smul_axisPlaneInclusion]

/-- The comparison is injective: frames and {name}`axisPlaneInclusion` are injective. -/
private theorem planeFieldDetLinearMap_injective (x : X) :
    Function.Injective (planeFieldDetLinearMap s o hR hR₁ hF x) :=
  AssociatedBundle.descendLinearMap_injective fun p ↦ p.val.frame.injective.comp
    (axisPlaneInclusion_injective.comp SpinCStructure.LiftDeterminantModel.toComplex.injective)

/-- The image of the comparison is the plane $`(\mathbb{R} R(x))^{\perp}`. -/
private theorem range_planeFieldDetLinearMap (x : X) :
    LinearMap.range (planeFieldDetLinearMap s o hR hR₁ hF x) = (ℝ ∙ R x)ᗮ := by
  ext v
  let p₀ : (planeFieldFrameLift s o hR hR₁ hF).P x := Classical.arbitrary _
  rw [LinearMap.mem_range, mem_orthogonal_iff_exists_frame_axisPlaneInclusion p₀]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨p, w, rfl⟩ := AssociatedBundle.exists_mk u
    rw [planeFieldDetLinearMap_mk, ← (mem_orthogonal_iff_exists_frame_axisPlaneInclusion p₀ _)]
    exact (mem_orthogonal_iff_exists_frame_axisPlaneInclusion p _).2 ⟨_, rfl⟩
  · rintro ⟨w, rfl⟩
    refine ⟨AssociatedBundle.mk _ p₀ (SpinCStructure.LiftDeterminantModel.toComplex.symm w), ?_⟩
    rw [planeFieldDetLinearMap_mk, LinearIsometryEquiv.apply_symm_apply]

variable (s o hR hR₁ hF) in
/-- *The line $`P \times_{\operatorname{angle}} \mathbb{C}` is the plane field* $`\xi = R^{\perp}`,
at a fibre: the real linear isomorphism onto $`(\mathbb{R} R(x))^{\perp}` sending $`[p, w]` to
$`p(\operatorname{Re}(w, e_1) + \operatorname{Im}(w, e_2))` in every adapted frame $`p`
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDetEquiv_mk`). -/
def planeFieldDetEquiv (x : X) :
    AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) x ≃ₗ[ℝ]
      (ℝ ∙ R x)ᗮ :=
  (LinearEquiv.ofInjective _ (planeFieldDetLinearMap_injective x)).trans
    (LinearEquiv.ofEq _ _ (range_planeFieldDetLinearMap x))

/-- *The plane-field comparison* sends $`[p, w]` to
$`p(\operatorname{Re}(w, e_1) + \operatorname{Im}(w, e_2))`; in particular it sends $`[p, 1]` to
$`p e_1` and $`[p, i]` to $`p e_2`, so multiplication by $`i` is the rotation of the plane carrying
$`p e_1` to $`p e_2`. -/
@[simp]
theorem planeFieldDetEquiv_mk {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    (planeFieldDetEquiv s o hR hR₁ hF x (AssociatedBundle.mk _ p w) : E x) =
      p.val.frame (axisPlaneInclusion (SpinCStructure.LiftDeterminantModel.toComplex w)) := by
  simp [planeFieldDetEquiv, planeFieldDetLinearMap_mk]

/-- *The inverse of the plane-field comparison* reads a vector {lean}`v` of the plane
$`(\mathbb{R} R(x))^{\perp}` in an adapted frame {lean}`p`: it is $`[p, a + b i]`, where $`a` and
$`b` are the $`e_1`- and $`e_2`-coordinates of $`p^{-1} v`. -/
theorem planeFieldDetEquiv_symm_apply {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (v : (ℝ ∙ R x)ᗮ) :
    (planeFieldDetEquiv s o hR hR₁ hF x).symm v =
      AssociatedBundle.mk _ p (SpinCStructure.LiftDeterminantModel.toComplex.symm
        ⟨p.val.frame.symm v 1, p.val.frame.symm v 2⟩) := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  obtain ⟨w, hw⟩ := (mem_orthogonal_iff_exists_frame_axisPlaneInclusion p v).1 v.property
  rw [planeFieldDetEquiv_mk, LinearIsometryEquiv.apply_symm_apply, ← hw,
    LinearIsometryEquiv.symm_apply_apply]
  simp

/-- *Multiplication by $`i` on the line $`P \times_{\operatorname{angle}} \mathbb{C}` is the quarter
turn of the plane field*: for every adapted frame {lean}`p`, if $`[p, w]` goes to
$`p(a e_1 + b e_2)` then $`i [p, w]` goes to $`p(-b e_1 + a e_2)`. -/
theorem planeFieldDetEquiv_I_smul_mk {x : X} (p : (planeFieldFrameLift s o hR hR₁ hF).P x)
    (w : SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom) :
    (planeFieldDetEquiv s o hR hR₁ hF x (Complex.I • AssociatedBundle.mk _ p w) : E x) =
      p.val.frame (axisPlaneInclusion
        (Complex.I * SpinCStructure.LiftDeterminantModel.toComplex w)) := by
  rw [← AssociatedBundle.mk_smul_scalar, planeFieldDetEquiv_mk, LinearIsometryEquiv.map_smul,
    smul_eq_mul]

/-- *The plane-field comparison is continuous* on total spaces, with values in the total space
of {lean}`E`. -/
theorem continuous_planeFieldDetEquiv :
    Continuous fun v : TotalSpace
        (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)
        (AssociatedBundle axisRotationGroup (planeFieldFrameLift s o hR hR₁ hF).P
          (SpinCStructure.LiftDeterminantModel axisSpinCLiftContinuousMonoidHom)) ↦
      TotalSpace.mk' F v.proj (planeFieldDetEquiv s o hR hR₁ hF v.proj v.snd : E v.proj) := by
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk _ _ _).isQuotientMap.continuous_iff.2
    ?_
  have hframe : Continuous fun q : TotalSpace axisRotationGroup
      (planeFieldFrameLift s o hR hR₁ hF).P × ℝ³ ↦
        TotalSpace.mk' F q.1.proj (q.1.snd.val.frame q.2) :=
    continuous_totalSpaceMk_frame_apply.comp
      (((planeFieldFrameLift s o hR hR₁ hF).continuous_toFrame.comp continuous_fst).prodMk
        continuous_snd)
  refine (hframe.comp (continuous_fst.prodMk (axisPlaneInclusion.continuous.comp
    (SpinCStructure.LiftDeterminantModel.toComplex.continuous.comp continuous_snd)))).congr
    fun q ↦ ?_
  simp [planeFieldDetEquiv_mk]

/-! ### The determinant line is the plane field -/

variable (s o hR hR₁ hF) in
/-- *The determinant line of the $`\operatorname{Spin}^c` structure of a plane field is the plane
field* $`\xi = R^{\perp}`, at a fibre: the real linear isomorphism onto $`(\mathbb{R} R(x))^{\perp}`
sending $`[[p, 1], w]` to $`p(\operatorname{Re}(w, e_1) + \operatorname{Im}(w, e_2))` for every
adapted frame $`p`
({forward}`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane_mk_inl`). It is
continuous on total spaces
({forward}`TauCeti.OrthonormalFrameBundle.continuous_planeFieldDeterminantLineEquivPlane`). -/
def planeFieldDeterminantLineEquivPlane (x : X) :
    (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine x ≃ₗ[ℝ] (ℝ ∙ R x)ᗮ :=
  ((planeFieldDeterminantLineEquiv s o hR hR₁ hF x).toLinearEquiv.restrictScalars ℝ).trans
    (planeFieldDetEquiv s o hR hR₁ hF x)

/-- The determinant line comparison sends $`[[p, 1], w]` to
$`p(\operatorname{Re}(w, e_1) + \operatorname{Im}(w, e_2))`. -/
@[simp]
theorem planeFieldDeterminantLineEquivPlane_mk_inl {x : X}
    (p : (planeFieldFrameLift s o hR hR₁ hF).P x) (w : SpinCStructure.DeterminantModel 3) :
    (planeFieldDeterminantLineEquivPlane s o hR hR₁ hF x
        (AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o hR hR₁ hF p) w) : E x) =
      p.val.frame (axisPlaneInclusion (SpinCStructure.DeterminantModel.toComplex w)) := by
  simp [planeFieldDeterminantLineEquivPlane]

/-- *The determinant line comparison is continuous* on total spaces, with values in the total
space of {lean}`E`. -/
theorem continuous_planeFieldDeterminantLineEquivPlane :
    Continuous fun v : TotalSpace (SpinCStructure.DeterminantModel 3)
        (planeFieldSpinCStructure s o hR hR₁ hF).determinantLine ↦
      TotalSpace.mk' F v.proj (planeFieldDeterminantLineEquivPlane s o hR hR₁ hF v.proj v.snd :
        E v.proj) :=
  continuous_planeFieldDetEquiv.comp (continuous_planeFieldDeterminantLineEquiv s o hR hR₁ hF)

end OrthonormalFrameBundle

end TauCeti
