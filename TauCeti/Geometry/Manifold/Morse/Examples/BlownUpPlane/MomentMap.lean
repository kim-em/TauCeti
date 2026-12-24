/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Kahler
public import TauCeti.Geometry.Manifold.Morse.Examples.BlownUpPlane.Morse
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.DiagonalCircle
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# The height of the blown-up plane is the moment map of its circle action

The plane blown up at $`[0 : 1 : 0]` is the incidence surface

$`B = \{([z_0 : z_1 : z_2], [w_0 : w_1]) \mid z_0 w_1 = z_2 w_0\} \subseteq \mathbb{C}P^2 \times \mathbb{C}P^1`

({name}`TauCeti.projectiveBlownUpPlane`), with the Kähler form $`\Omega_{\varepsilon}`, the
restriction of
$`2\pi (\operatorname{pr}_1^* \omega_{FS} + \varepsilon \operatorname{pr}_2^* \omega_{FS})`
({forward_lean}`TauCeti.projectiveBlownUpPlaneKahlerForm ε`). The circle acts on it by

$`t \cdot ([z_0 : z_1 : z_2], [w_0 : w_1]) = ([e^{it} z_0 : z_1 : e^{-it} z_2], [e^{it} w_0 : e^{-it} w_1])`

({name}`TauCeti.projectiveBlownUpPlaneCircleDiffeomorph`). This file shows, for every real
$`\varepsilon`, that this action preserves $`\Omega_{\varepsilon}` and that, with the convention
$`\iota_{X_f} \Omega = df`, the circle-invariant height

$`f = -\frac{|z_0|^2 - |z_2|^2}{|z_0|^2 + |z_1|^2 + |z_2|^2} - \varepsilon \frac{|w_0|^2 - |w_1|^2}{|w_0|^2 + |w_1|^2}`

({forward_lean}`TauCeti.projectiveBlownUpPlaneHeight ε`) is its moment map: the velocity $`X` of the
action at $`t = 0` ({forward}`TauCeti.projectiveBlownUpPlaneCircleVectorField`) satisfies
$`\iota_X \Omega_{\varepsilon} = df`. The factor $`2\pi` and the parametrization $`t \mapsto e^{it}`
of the circle are exactly the normalization under which this holds with no further constant.

On $`\mathbb{C}P^2 \times \mathbb{C}P^1` the action is the product of the diagonal circle actions
with weights $`(1, 0, -1)` and $`(1, -1)`
({forward}`TauCeti.projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction`), whose
velocities are the Hamiltonian vector fields, for $`2\pi \omega_{FS}`, of the two terms of the
height
({name}`TauCeti.ComplexProjectiveSpace.isHamiltonianVectorField_projectiveDiagonalVectorField`). The
product field is therefore the Hamiltonian vector field of the ambient height for the ambient form
$`2\pi (\operatorname{pr}_1^* \omega_{FS} + \varepsilon \operatorname{pr}_2^* \omega_{FS})`. Since
$`B` is invariant, the inclusion of $`B` carries the velocity of the action on $`B` to that product
field ({forward}`TauCeti.mfderiv_subtypeVal_projectiveBlownUpPlaneCircleVectorField`), and both
statements restrict to $`B`.

## Main declarations

* {forward}`TauCeti.mpullback_projectiveBlownUpPlaneCircleDiffeomorph_projectiveBlownUpPlaneKahlerForm`:
  the circle action preserves $`\Omega_{\varepsilon}`.
* {forward}`TauCeti.projectiveBlownUpPlaneCircleVectorField`: the velocity of the circle action.
* {forward}`TauCeti.isHamiltonianVectorField_projectiveBlownUpPlaneCircleVectorField`: it is the
  Hamiltonian vector field of the height, $`\iota_X \Omega_{\varepsilon} = df`.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 7.1 (blowing up, and the Kähler forms of blow-ups) and
  Example 5.2.8 (circle actions on projective spaces).
-/

public section

noncomputable section

open Projectivization
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

open ComplexProjectiveSpace

variable {ε : ℝ}

/-! ### The action on $`\mathbb{C}P^2 \times \mathbb{C}P^1` as a product of diagonal circle actions
-/

/-- The circle action on $`\mathbb{C}P^2 \times \mathbb{C}P^1` is the product of the diagonal circle
actions with weights $`(1, 0, -1)` on $`\mathbb{C}P^2` and $`(1, -1)` on $`\mathbb{C}P^1`. -/
theorem projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction (t : ℝ) :
    projectiveBlownUpPlaneCircleAction t =
      Prod.map (projectiveDiagonalAction ![1, 0, -1] t) (projectiveDiagonalAction ![1, -1] t) := by
  funext ⟨x₁, x₂⟩
  induction x₁ using Projectivization.ind with | h z hz =>
  induction x₂ using Projectivization.ind with | h w hw =>
  rw [projectiveBlownUpPlaneCircleAction_mk, Prod.map_apply, projectiveDiagonalAction_mk,
    projectiveDiagonalAction_mk]
  congr 2 <;> funext i <;> fin_cases i <;> simp

/-- The circle action on $`\mathbb{C}P^2 \times \mathbb{C}P^1` is smooth for the underlying real
manifold structure. -/
theorem contMDiff_projectiveBlownUpPlaneCircleAction_real (t : ℝ) :
    ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) ∞
      (projectiveBlownUpPlaneCircleAction t) := by
  simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
    (contMDiff_projectiveBlownUpPlaneCircleAction t ∞).restrictScalars ℝ

/-- *The circle action preserves the ambient form*
$`2\pi (\operatorname{pr}_1^* \omega_{FS} + \varepsilon \operatorname{pr}_2^* \omega_{FS})` of
$`\mathbb{C}P^2 \times \mathbb{C}P^1`. -/
@[simp]
theorem mpullback_projectiveBlownUpPlaneCircleAction_projectiveBlownUpPlaneAmbientForm (t ε : ℝ) :
    SmoothForm.mpullback (projectiveBlownUpPlaneCircleAction t)
        (contMDiff_projectiveBlownUpPlaneCircleAction_real t)
        (projectiveBlownUpPlaneAmbientForm ε) =
      projectiveBlownUpPlaneAmbientForm ε := by
  have h := SmoothTwoForm.mpullback_prodMap_prod (contMDiff_projectiveDiagonalAction ![1, 0, -1] t)
    (contMDiff_projectiveDiagonalAction ![1, -1] t) (projectivizationFubiniStudyForm 2)
    (ε • projectivizationFubiniStudyForm 1)
  simp only [SmoothForm.mpullback_smul,
    mpullback_projectiveDiagonalAction_projectivizationFubiniStudyForm] at h
  simp only [projectiveBlownUpPlaneAmbientForm_def, SmoothForm.mpullback_smul,
    projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction, h]

/-- *The circle action preserves the Kähler form of the blown-up plane*: each rotation is a
symplectomorphism of $`(B, \Omega_{\varepsilon})`. -/
@[simp]
theorem mpullback_projectiveBlownUpPlaneCircleDiffeomorph_projectiveBlownUpPlaneKahlerForm
    (t ε : ℝ) :
    SmoothForm.mpullback (projectiveBlownUpPlaneCircleDiffeomorph t)
        (projectiveBlownUpPlaneCircleDiffeomorph t).contMDiff (projectiveBlownUpPlaneKahlerForm ε) =
      projectiveBlownUpPlaneKahlerForm ε := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
  rw [projectiveBlownUpPlaneKahlerForm_def, SmoothForm.mpullback_mpullback_of_comp_eq _ hval hval
    (contMDiff_projectiveBlownUpPlaneCircleAction_real t)
      (funext (coe_projectiveBlownUpPlaneCircleDiffeomorph_apply t)),
    mpullback_projectiveBlownUpPlaneCircleAction_projectiveBlownUpPlaneAmbientForm]

/-! ### The velocity of the action and the moment map -/

/-- The *velocity of the circle action* on the blown-up plane: at {lean}`x`, the velocity at
$`t = 0` of the orbit $`t \mapsto t \cdot x`. -/
def projectiveBlownUpPlaneCircleVectorField (x : projectiveBlownUpPlane) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ) x :=
  Manifold.curveVelocity 𝓘(ℝ, ℂ × ℂ) (fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x) 0

theorem projectiveBlownUpPlaneCircleVectorField_def (x : projectiveBlownUpPlane) :
    projectiveBlownUpPlaneCircleVectorField x =
      Manifold.curveVelocity 𝓘(ℝ, ℂ × ℂ) (fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x) 0 :=
  (rfl)

/-- In $`\mathbb{C}P^2 \times \mathbb{C}P^1`, the orbit of a point of the blown-up plane is the pair
of its orbits under the diagonal circle actions with weights $`(1, 0, -1)` and $`(1, -1)`. -/
private theorem subtypeVal_comp_projectiveBlownUpPlaneCircleDiffeomorph_apply
    (x : projectiveBlownUpPlane) :
    Subtype.val ∘ (fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x) =
      fun t ↦ (projectiveDiagonalAction ![1, 0, -1] t (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1,
        projectiveDiagonalAction ![1, -1] t (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2) :=
  funext fun t ↦ by
    rw [Function.comp_apply, coe_projectiveBlownUpPlaneCircleDiffeomorph_apply,
      projectiveBlownUpPlaneCircleAction_eq_prodMap_projectiveDiagonalAction, Prod.map_apply]

/-- The orbits of the circle action on the blown-up plane are smooth curves. -/
theorem contMDiff_projectiveBlownUpPlaneCircleDiffeomorph_apply (x : projectiveBlownUpPlane) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t ↦ projectiveBlownUpPlaneCircleDiffeomorph t x := by
  refine (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff_iff_comp.2 ?_
  rw [subtypeVal_comp_projectiveBlownUpPlaneCircleDiffeomorph_apply]
  exact (contMDiff_projectiveDiagonalAction_apply _ _).prodMk
    (contMDiff_projectiveDiagonalAction_apply _ _)

/-- *The velocity of the action on $`B` is the restriction of the ambient one*: the inclusion of
the blown-up plane carries it to the pair of the velocities of the diagonal circle actions with
weights $`(1, 0, -1)` on $`\mathbb{C}P^2` and $`(1, -1)` on $`\mathbb{C}P^1`. -/
theorem mfderiv_subtypeVal_projectiveBlownUpPlaneCircleVectorField (x : projectiveBlownUpPlane) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) Subtype.val x
        (projectiveBlownUpPlaneCircleVectorField x) =
      Manifold.prodVectorField (projectiveDiagonalVectorField ![1, 0, -1])
        (projectiveDiagonalVectorField ![1, -1]) x := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
  have h₁ := Manifold.curveVelocity_map (f := Subtype.val) ((hval _).mdifferentiableAt (by simp))
    ((contMDiff_projectiveBlownUpPlaneCircleDiffeomorph_apply x 0).mdifferentiableAt (by simp))
  have hx : projectiveBlownUpPlaneCircleDiffeomorph 0 x = x :=
    Subtype.ext (by simp [coe_projectiveBlownUpPlaneCircleDiffeomorph_apply])
  rw [hx] at h₁
  have hγ₂ := (contMDiff_projectiveDiagonalAction_apply ![1, 0, -1]
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).1 0).mdifferentiableAt (by simp)
  have hγ₁ := (contMDiff_projectiveDiagonalAction_apply ![1, -1]
    (x : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ)).2 0).mdifferentiableAt (by simp)
  have h₂ := Manifold.tangentSpaceProdEquiv_curveVelocityWithin_prod (s := Set.univ) (t := 0)
    hγ₂.mdifferentiableWithinAt hγ₁.mdifferentiableWithinAt
  simp only [Manifold.curveVelocityWithin_univ] at h₂
  rw [← projectiveDiagonalVectorField_def, ← projectiveDiagonalVectorField_def] at h₂
  rw [projectiveBlownUpPlaneCircleVectorField_def, ← h₁,
    subtypeVal_comp_projectiveBlownUpPlaneCircleDiffeomorph_apply]
  -- Both sides are pairs; `tangentSpaceProdEquiv` is the identity on them.
  exact (Manifold.tangentSpaceProdEquiv _).injective
    (h₂.trans (((Manifold.tangentSpaceProdEquiv_prodVectorField _ _ _).symm.trans
      (Manifold.tangentSpaceProdEquiv_apply _ _)).trans
        (Manifold.tangentSpaceProdEquiv_apply _ _).symm))

/-- The ambient height
$`-\frac{|z_0|^2 - |z_2|^2}{\sum_j |z_j|^2} - \varepsilon \frac{|w_0|^2 - |w_1|^2}{\sum_j |w_j|^2}`
on $`\mathbb{C}P^2 \times \mathbb{C}P^1` has the pair of the velocities of the diagonal circle
actions as Hamiltonian vector field, for the ambient form
$`2\pi (\operatorname{pr}_1^* \omega_{FS} + \varepsilon \operatorname{pr}_2^* \omega_{FS})`. -/
private theorem isHamiltonianVectorField_projectiveBlownUpPlaneAmbientForm (ε : ℝ) :
    (projectiveBlownUpPlaneAmbientForm ε).IsHamiltonianVectorField
      (fun p ↦ projectiveMomentFunction ℂ ![-1, 0, 1] p.1 +
        ε * projectiveMomentFunction ℂ ![-1, 1] p.2)
      (Manifold.prodVectorField (projectiveDiagonalVectorField ![1, 0, -1])
        (projectiveDiagonalVectorField ![1, -1])) := by
  have hw₂ : (-![1, 0, -1] : Fin 3 → ℝ) = ![-1, 0, 1] := by
    funext i; fin_cases i <;> simp
  have hw₁ : (-![1, -1] : Fin 2 → ℝ) = ![-1, 1] := by
    funext i; fin_cases i <;> simp
  have h₂ := isHamiltonianVectorField_projectiveDiagonalVectorField (n := 2) ![1, 0, -1]
  have h₁ := isHamiltonianVectorField_projectiveDiagonalVectorField (n := 1) ![1, -1]
  rw [hw₂] at h₂
  rw [hw₁] at h₁
  have hform : projectiveBlownUpPlaneAmbientForm ε =
      ((2 * Real.pi) • projectivizationFubiniStudyForm 2).prod
        (ε • ((2 * Real.pi) • projectivizationFubiniStudyForm 1)) := by
    simp only [projectiveBlownUpPlaneAmbientForm_def, SmoothTwoForm.prod_def, smul_add,
      SmoothForm.mpullback_smul, smul_comm ε]
  rw [hform]
  have hM₂ : ContMDiff 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ) ∞ (projectiveMomentFunction ℂ ![-1, 0, 1]) :=
    contMDiff_projectiveMomentFunction _
  have hM₁ : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ) ∞ (ε • projectiveMomentFunction ℂ ![-1, 1]) :=
    (contMDiff_projectiveMomentFunction _).const_smul ε
  -- Rescaling the form on `ℂP¹` by `ε` rescales its Hamiltonian by `ε`.
  exact h₂.prod (h₁.smul_form ε) (hM₂.mdifferentiable (by simp)) (hM₁.mdifferentiable (by simp))

/-- *The height is the moment map of the circle action on the blown-up plane.* For every real
{lean}`ε`, the velocity $`X` of the circle action is the Hamiltonian vector field of the height $`f`
for the Kähler form $`\Omega_{\varepsilon}`: $`\iota_X \Omega_{\varepsilon} = df`. -/
theorem isHamiltonianVectorField_projectiveBlownUpPlaneCircleVectorField (ε : ℝ) :
    (projectiveBlownUpPlaneKahlerForm ε).IsHamiltonianVectorField
      (projectiveBlownUpPlaneHeight ε) projectiveBlownUpPlaneCircleVectorField := by
  have hval := (isSmoothEmbedding_subtypeVal_projectiveBlownUpPlane_real ∞).contMDiff
  have hg : ContMDiff (𝓘(ℝ, Fin 2 → ℂ).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ) ∞
      (fun p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) ↦ projectiveMomentFunction ℂ ![-1, 0, 1] p.1 +
        ε * projectiveMomentFunction ℂ ![-1, 1] p.2) :=
    ((contMDiff_projectiveMomentFunction _).comp contMDiff_fst).add
      (contMDiff_const.mul ((contMDiff_projectiveMomentFunction _).comp contMDiff_snd))
  have hf : projectiveBlownUpPlaneHeight ε =
      (fun p : ℙ ℂ (Fin 3 → ℂ) × ℙ ℂ (Fin 2 → ℂ) ↦ projectiveMomentFunction ℂ ![-1, 0, 1] p.1 +
        ε * projectiveMomentFunction ℂ ![-1, 1] p.2) ∘ Subtype.val :=
    funext projectiveBlownUpPlaneHeight_def
  rw [projectiveBlownUpPlaneKahlerForm_def, hf]
  exact (isHamiltonianVectorField_projectiveBlownUpPlaneAmbientForm ε).mpullback hval
    (fun _ ↦ (hg _).mdifferentiableAt (by simp))
    mfderiv_subtypeVal_projectiveBlownUpPlaneCircleVectorField

end TauCeti
