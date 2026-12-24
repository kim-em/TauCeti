/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
public import TauCeti.Geometry.Manifold.Instances.Unitary.Sphere.Action
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.Submersion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary symmetries of the Fubini–Study form

A unitary matrix $`A \in U(n + 1)` acts on complex projective space $`CP^n` by
$`A \cdot [x] = [A x]` ({name}`TauCeti.ComplexProjectiveSpace.smul_mk`). This file shows that it
acts by symplectomorphisms of the Fubini–Study form $`\omega_{FS}`
({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`).

* *Smoothness.* The action of $`A` on the unit sphere $`S^{2n+1} \subset \mathbb{C}^{n+1}` is the
  restriction of a linear isometry, hence smooth, and the Hopf projection
  $`\operatorname{mk} : S^{2n+1} \to CP^n` is a surjective submersion intertwining the two actions.
  So $`x \mapsto A \cdot x` is smooth on $`CP^n`
  ({forward}`TauCeti.ComplexProjectiveSpace.instContMDiffConstSMulUnitaryGroup`). In the same way,
  the action of the Lie group $`U(n + 1)` on $`S^{2n+1}` is jointly smooth
  ({name}`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`), and $`id \times mk` is a surjective
  submersion, so $`(A, x) \mapsto A \cdot x` is jointly smooth on $`U(n + 1) \times CP^n`
  ({forward}`TauCeti.ComplexProjectiveSpace.instContMDiffSMulUnitaryGroup`).
* *Invariance of $`\omega_{FS}`.* The form $`\omega_{FS}` is determined by its pullback
  $`\pi^{-1} \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to the sphere
  ({name}`TauCeti.ComplexProjectiveSpace.eq_fubiniStudyForm_iff`), and a unitary map preserves
  $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`. Hence
  $`A^* \omega_{FS} = \omega_{FS}`
  ({forward}`TauCeti.ComplexProjectiveSpace.mpullback_smul_fubiniStudyForm`).
* *Areas of sphere classes.* By the naturality of the integral over spheres, the Fubini–Study area
  of a class of $`\pi_2(CP^n, x)` equals that of its image under $`A` in $`\pi_2(CP^n, A \cdot x)`
  ({forward}`TauCeti.ComplexProjectiveSpace.sphereIntegral_fubiniStudyForm_homotopyGroupMap_smul`).
  Since $`U(n + 1)` acts transitively on $`CP^n`, this compares the areas of sphere classes at any
  two base points.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (symplectic reduction, with $`CP^n` as the reduction of
  $`\mathbb{C}^{n+1}` by the diagonal circle).
-/

public section

noncomputable section

open Matrix Metric
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} (A : unitaryGroup (Fin (n + 1)) ℂ)

/-- *Unitary matrices act smoothly on $`CP^n`*: for every unitary $`A \in U(n + 1)`, the map
$`x \mapsto A \cdot x` of $`CP^n` is smooth of every order. -/
instance instContMDiffConstSMulUnitaryGroup {r : ℕ∞ω} :
    ContMDiffConstSMul 𝓘(ℝ, Fin n → ℂ) r (unitaryGroup (Fin (n + 1)) ℂ)
      (ComplexProjectiveSpace n) :=
  ⟨fun A ↦ ((isSubmersion_mk r).contMDiff_comp_iff (mk_surjective n) le_rfl).1 <|
    ((contMDiff_mk r).comp (contMDiff_const_smul (UnitaryGroup.toLinearIsometryEquiv A))).congr
      fun x ↦ smul_mk A x⟩

section LieGroup

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- *The Lie group $`U(n + 1)` acts smoothly on $`CP^n`*: the action $`(A, x) \mapsto A \cdot x` is
jointly smooth for the Lie group structure of $`U(n + 1)`. -/
instance instContMDiffSMulUnitaryGroup {k : ℕ∞ω} [ENat.LEInfty k] :
    ContMDiffSMul (Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) 𝓘(ℝ, Fin n → ℂ) k
      (unitaryGroup (Fin (n + 1)) ℂ) (ComplexProjectiveSpace n) where
  contMDiff_smul := by
    -- `id × mk` is a surjective submersion, through which the action is the projection of the
    -- smooth action on the unit sphere.
    have hq := (Manifold.IsSubmersion.id (I := Unitary.model (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))
      (n := k) (M := unitaryGroup (Fin (n + 1)) ℂ)).prodMap (isSubmersion_mk (n := n) k)
    refine (hq.contMDiff_comp_iff (Prod.map_surjective.2 ⟨Function.surjective_id, mk_surjective n⟩)
      le_rfl).1 (((contMDiff_mk k).comp contMDiff_smul).congr fun p ↦ ?_)
    simp [smul_mk, UnitaryGroup.smul_unitSphere_def]

end LieGroup

/-- *Unitary matrices are symplectomorphisms of $`CP^n`*: the pullback of the Fubini–Study form
along $`x \mapsto A \cdot x` is the Fubini–Study form. -/
@[simp]
theorem mpullback_smul_fubiniStudyForm :
    SmoothForm.mpullback (A • ·) (contMDiff_const_smul A) (fubiniStudyForm n) =
      fubiniStudyForm n := by
  set g := UnitaryGroup.toLinearIsometryEquiv A
  -- `A` lifts along `mk` to the restriction of `g` to the sphere, and `g` preserves
  -- `Im ⟪·, ·⟫_ℂ`.
  rw [eq_fubiniStudyForm_iff, SmoothForm.mpullback_mpullback_of_comp_eq (contMDiff_mk ∞) _
      (contMDiff_const_smul g) (contMDiff_mk ∞) (funext fun x ↦ smul_mk A x),
    mpullback_mk_fubiniStudyForm, SmoothForm.mpullback_smul,
    mpullback_mpullback_coe_sphere_of_im_inner_map_map _
      ((g.toContinuousLinearEquiv : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] _).restrictScalars ℝ)
      (fun u w ↦ by simp) (LinearIsometryEquiv.coe_smul_unitSphere g)]

/-- *Unitary matrices preserve the Fubini–Study areas of sphere classes.* The image under
$`x \mapsto A \cdot x` of a class of $`\pi_2(CP^n, x)`, a class of $`\pi_2(CP^n, y)` for
$`y = A \cdot x`, has the same Fubini–Study area as the class itself. -/
@[simp]
theorem sphereIntegral_fubiniStudyForm_homotopyGroupMap_smul {x y : ComplexProjectiveSpace n}
    (h : A • x = y) (a : π_ 2 (ComplexProjectiveSpace n) x) :
    sphereIntegral (fubiniStudyForm n).val y
        (HomotopyGroup.map ⟨(A • ·), continuous_const_smul A⟩ h a) =
      sphereIntegral (fubiniStudyForm n).val x a := by
  subst h
  have key := sphereIntegral_mpullback (contMDiff_const_smul A)
    (isSmoothForm_fubiniStudyForm n) (mextDeriv_fubiniStudyForm n) a
  rw [← SmoothForm.coe_mpullback (hf := contMDiff_const_smul A),
    mpullback_smul_fubiniStudyForm] at key
  exact key.symm

end TauCeti.ComplexProjectiveSpace
