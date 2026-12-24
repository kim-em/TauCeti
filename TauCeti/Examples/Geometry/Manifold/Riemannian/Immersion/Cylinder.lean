/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Euclidean

import TauCeti.Geometry.Manifold.VectorField.Constant
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the second fundamental form of the unit cylinder

The unit cylinder $`\{x_0^2 + x_1^2 = 1\} \subseteq \mathbb{R}^3` is the image of the map
$`\operatorname{cyl} : \mathbb{R}^2 \to \mathbb{R}^3, (\theta, z) \mapsto (\cos \theta, \sin \theta, z)`,
which preserves inner products of tangent vectors: $`d \operatorname{cyl}(v) = v_0 \tau + v_1 e_2`
with $`\tau = (-\sin \theta, \cos \theta, 0)` and $`e_2` orthonormal. So
{forward (full := TauCeti.CylinderCheck.cyl)}`cyl` is a local isometry from the flat plane onto the
cylinder with its induced metric, and its second fundamental form, shape operator, principal
curvatures and mean curvature vector at $`(\theta, z)` are those of the cylinder at
$`\operatorname{cyl}(\theta, z)`. With the outward unit normal
$`\nu = (\cos \theta, \sin \theta, 0)`, $`e_{\theta} = (1, 0)` and $`e_z = (0, 1)`:

* $`B(v, w) = -v_0 w_0 \nu`, so $`B(e_{\theta}, e_{\theta}) = -\nu` and $`B(e_z, e_z) = 0`
  ({forward}`TauCeti.CylinderCheck.immersionSecondFundamentalFormAt_cyl`,
  {forward}`TauCeti.CylinderCheck.immersionSecondFundamentalFormAt_cyl_eθ`,
  {forward}`TauCeti.CylinderCheck.immersionSecondFundamentalFormAt_cyl_ez`). The two diagonal values
  differ, so the model $`B = -g \nu` of the sphere does not hold for every immersion.
* $`S_{\nu} v = -v_0 e_{\theta}`, so $`S_{\nu} e_{\theta} = -e_{\theta}` and $`S_{\nu} e_z = 0`
  ({forward}`TauCeti.CylinderCheck.immersionShapeOperatorAt_cyl_apply`), and the principal
  curvatures in the outward direction are $`0, -1` in decreasing order, with the eigenvalue $`0`
  counted ({forward}`TauCeti.CylinderCheck.immersionPrincipalCurvatures_cyl`). Their product
  $`\det S_{\nu}`, the Gauss curvature, is $`(-1) \cdot 0 = 0`
  ({forward}`TauCeti.CylinderCheck.det_immersionShapeOperatorAt_cyl`), while the unit sphere gives
  $`(-1) \cdot (-1) = 1`. In the inward direction $`-\nu` they are $`1, 0`
  ({forward}`TauCeti.CylinderCheck.immersionPrincipalCurvatures_cyl_neg`).
* $`tr B = -\nu` and $`H = -\nu / 2`
  ({forward}`TauCeti.CylinderCheck.immersionMeanCurvatureVector_cyl`); $`H` does not involve a
  choice of normal, and reversing {forward (full := TauCeti.CylinderCheck.ν)}`ν` reverses the signs
  of both principal curvatures and of {forward (full := TauCeti.CylinderCheck.ν)}`ν`.

The cylinder is the basic example of a surface whose second fundamental form is not a multiple of
the metric and whose Gauss curvature vanishes although it is curved in $`\mathbb{R}^3`.
-/

public section

noncomputable section

open Bundle Manifold Module Real
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti.CylinderCheck

open TauCeti.Manifold CovariantDerivative

/-- The Euclidean plane, with coordinates `(θ, z)`. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
/-- The coordinate `θ` of the plane. -/
local notation "π₀" => (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
/-- The coordinate `z` of the plane. -/
local notation "π₁" => (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)

/-- The standard basis vectors of $`\mathbb{R}^3`. -/
abbrev e (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

/-- The coordinate vector $`e_{\theta}` of the plane. -/
abbrev eθ : ℝ² := EuclideanSpace.single 0 1

/-- The coordinate vector $`e_z` of the plane. -/
abbrev ez : ℝ² := EuclideanSpace.single 1 1

/-- The parametrization $`(\theta, z) \mapsto (\cos \theta, \sin \theta, z)` of the unit cylinder.
-/
def cyl (y : ℝ²) : ℝ³ := cos (y 0) • e 0 + sin (y 0) • e 1 + y 1 • e 2

/-- The outward unit normal $`(\cos \theta, \sin \theta, 0)` of the cylinder. -/
def ν (y : ℝ²) : ℝ³ := cos (y 0) • e 0 + sin (y 0) • e 1

/-- The unit tangent vector $`(-\sin \theta, \cos \theta, 0)` of the cylinder in the direction of
$`\theta`. -/
def τ (y : ℝ²) : ℝ³ := -sin (y 0) • e 0 + cos (y 0) • e 1

/-- The parametrization, unfolded. -/
theorem cyl_apply (y : ℝ²) : cyl y = cos (y 0) • e 0 + sin (y 0) • e 1 + y 1 • e 2 := (rfl)

/-- The outward normal, unfolded. -/
theorem ν_apply (y : ℝ²) : ν y = cos (y 0) • e 0 + sin (y 0) • e 1 := (rfl)

/-- The unit tangent vector in the direction of $`\theta`, unfolded. -/
theorem τ_apply (y : ℝ²) : τ y = -sin (y 0) • e 0 + cos (y 0) • e 1 := (rfl)

/-- The parametrization lands on the unit cylinder $`\{x_0^2 + x_1^2 = 1\}`. -/
theorem cyl_apply_zero_sq_add_cyl_apply_one_sq (y : ℝ²) : cyl y 0 ^ 2 + cyl y 1 ^ 2 = 1 := by
  simp [cyl]

/-- The derivative of {name}`ν` is $`(\pi_0 \cdot) \cdot \tau`. -/
private theorem hasFDerivAt_ν (y : ℝ²) : HasFDerivAt ν ((π₀).smulRight (τ y)) y := by
  have hfun : ν = fun y ↦ cos (π₀ y) • e 0 + sin (π₀ y) • e 1 := by
    funext y
    simp [ν]
  have hc := ((π₀).hasFDerivAt (x := y)).cos.smul_const (e 0)
  have hs := ((π₀).hasFDerivAt (x := y)).sin.smul_const (e 1)
  rw [hfun]
  refine (hc.add hs).congr_fderiv ?_
  ext1 v
  simp [τ, smul_smul, mul_comm]

/-- The derivative of {name}`τ` is $`-(\pi_0 \cdot) \cdot \nu`. -/
private theorem hasFDerivAt_τ (y : ℝ²) : HasFDerivAt τ ((π₀).smulRight (-ν y)) y := by
  have hfun : τ = fun y ↦ -sin (π₀ y) • e 0 + cos (π₀ y) • e 1 := by
    funext y
    simp [τ]
  have hc := (((π₀).hasFDerivAt (x := y)).sin.neg).smul_const (e 0)
  have hs := ((π₀).hasFDerivAt (x := y)).cos.smul_const (e 1)
  rw [hfun]
  refine (hc.add hs).congr_fderiv ?_
  ext1 v
  simp [ν, smul_smul, mul_comm]
  abel

/-- The derivative of the parametrization is $`w \mapsto w_0 \tau + w_1 e_2`. -/
theorem hasFDerivAt_cyl (y : ℝ²) :
    HasFDerivAt cyl ((π₀).smulRight (τ y) + (π₁).smulRight (e 2)) y := by
  have hfun : cyl = fun y ↦ ν y + π₁ y • e 2 := by
    funext y
    simp [cyl, ν]
  rw [hfun]
  exact (hasFDerivAt_ν y).add ((π₁).hasFDerivAt.smul_const (e 2))

/-- The parametrization is $`C^2`. -/
theorem contDiff_cyl : ContDiff ℝ 2 cyl := by
  have hfun : cyl = fun y ↦ cos (π₀ y) • e 0 + sin (π₀ y) • e 1 + π₁ y • e 2 := by
    funext y
    simp [cyl]
  rw [hfun]
  fun_prop

/-- The differential of the parametrization: $`d \operatorname{cyl}(w) = w_0 \tau + w_1 e_2`. -/
@[simp]
theorem mfderiv_cyl (y w : ℝ²) :
    mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y w = w 0 • τ y + w 1 • e 2 := by
  have h : ((π₀).smulRight (τ y) + (π₁).smulRight (e 2)) w = w 0 • τ y + w 1 • e 2 := by simp
  exact (DFunLike.congr_fun (hasFDerivAt_cyl y).hasMFDerivAt.mfderiv w).trans h

/-- {name}`τ` and {name}`ν` are orthogonal. -/
private theorem inner_τ_ν (y : ℝ²) : ⟪τ y, ν y⟫_ℝ = 0 := by
  simp only [τ, ν, PiLp.inner_apply, Fin.sum_univ_three]
  simp
  ring

/-- {name}`ν` is a unit vector. -/
theorem inner_ν_ν (y : ℝ²) : ⟪ν y, ν y⟫_ℝ = 1 := by
  simp only [ν, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- $`e_2` and {name}`ν` are orthogonal. -/
private theorem inner_e₂_ν (y : ℝ²) : ⟪e 2, ν y⟫_ℝ = 0 := by
  simp only [ν, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- The outward normal {name}`ν` is orthogonal to the image of the differential. -/
private theorem inner_mfderiv_cyl_ν (y u : ℝ²) :
    ⟪(mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y u : ℝ³), ν y⟫_ℝ = 0 := by
  have h : ⟪u 0 • τ y + u 1 • e 2, ν y⟫_ℝ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_τ_ν, inner_e₂_ν,
      mul_zero, mul_zero, add_zero]
  exact (congrArg (fun z : ℝ³ ↦ ⟪z, ν y⟫_ℝ) (mfderiv_cyl y u)).trans h

/-- The outward normal {name}`ν` is normal to the cylinder. -/
theorem ν_mem_orthogonalNormalSpace (y : ℝ²) :
    (ν y : TangentSpace 𝓘(ℝ, ℝ³) (cyl y)) ∈ orthogonalNormalSpace 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y := by
  rw [orthogonalNormalSpace_def]
  refine (Submodule.mem_orthogonal
    (LinearMap.range (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y).toLinearMap) _).2 ?_
  rintro _ ⟨u, rfl⟩
  exact inner_mfderiv_cyl_ν y u

/-- *The second fundamental form of the unit cylinder*: $`B(v, w) = -v_0 w_0 \nu`. -/
@[simp]
theorem immersionSecondFundamentalFormAt_cyl (x v w : ℝ²) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x
      v w = -(v 0 * w 0) • ν x := by
  have hf : ContMDiffAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) 2 cyl x := contDiff_cyl.contMDiff x
  have hc (u : ℝ²) : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ²).tangent
      (fun z ↦ (⟨z, u⟩ : TangentBundle 𝓘(ℝ, ℝ²) ℝ²)) x :=
    ((contMDiff_tangentBundle_mk_const u (n := 1)).mdifferentiable one_ne_zero) x
  have hY : (fun y ↦ (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y w : ℝ³)) =
      fun y ↦ w 0 • τ y + w 1 • e 2 :=
    funext fun y ↦ mfderiv_cyl y w
  have hD : HasFDerivAt (fun y ↦ w 0 • τ y + w 1 • e 2) (w 0 • (π₀).smulRight (-ν x)) x :=
    ((hasFDerivAt_τ x).const_smul (w 0)).add_const _
  have hdY : MDifferentiableAt 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³)
      (fun y ↦ (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y w : ℝ³)) x := by
    rw [hY]
    exact hD.differentiableAt.mdifferentiableAt
  have hval : mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) (fun y ↦ (mfderiv 𝓘(ℝ, ℝ²) 𝓘(ℝ, ℝ³) cyl y w : ℝ³)) x v =
      -(v 0 * w 0) • ν x := by
    have h : (w 0 • (π₀).smulRight (-ν x)) v = -(v 0 * w 0) • ν x := by
      simp
      module
    rw [hY]
    exact (DFunLike.congr_fun hD.hasMFDerivAt.mfderiv v).trans h
  rw [immersionSecondFundamentalFormAt_apply (X := fun _ ↦ v) (Y := fun _ ↦ w) hf (hc v) (hc w),
    immersionSecondFundamentalForm_model_space (I := 𝓘(ℝ, ℝ²)) (X := fun _ ↦ v)
      (Y := fun _ ↦ w) (hf.mdifferentiableAt (by norm_num)) hdY, hval]
  exact (Submodule.starProjection_eq_self_iff).2
    (Submodule.smul_mem _ _ (ν_mem_orthogonalNormalSpace x))

/-- $`B(e_{\theta}, e_{\theta}) = -\nu` on the unit cylinder. -/
theorem immersionSecondFundamentalFormAt_cyl_eθ (x : ℝ²) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x
      eθ eθ = -ν x := by
  have h : (-(eθ 0 * eθ 0) • ν x : ℝ³) = -ν x := by simp
  exact (immersionSecondFundamentalFormAt_cyl x eθ eθ).trans h

/-- $`B(e_z, e_z) = 0` on the unit cylinder. -/
theorem immersionSecondFundamentalFormAt_cyl_ez (x : ℝ²) :
    immersionSecondFundamentalFormAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x
      ez ez = 0 := by
  have h : (-(ez 0 * ez 0) • ν x : ℝ³) = 0 := by simp
  exact (immersionSecondFundamentalFormAt_cyl x ez ez).trans h

/-- The pairing of the shape operator of the cylinder with a tangent vector. -/
private theorem inner_immersionShapeOperatorAt_cyl (x v w : ℝ²) :
    ⟪immersionShapeOperatorAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x (ν x) v,
      w⟫_ℝ = ⟪-(v 0) • eθ, w⟫_ℝ := by
  refine (inner_immersionShapeOperatorAt (ν x) v w).trans
    ((congrArg (fun z ↦ ⟪z, ν x⟫_ℝ) (immersionSecondFundamentalFormAt_cyl x v w)).trans ?_)
  rw [real_inner_smul_left, inner_ν_ν, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp

/-- *The shape operator of the unit cylinder* in the outward direction:
$`S_{\nu} v = -v_0 e_{\theta}`. -/
@[simp]
theorem immersionShapeOperatorAt_cyl_apply (x v : ℝ²) :
    immersionShapeOperatorAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x (ν x) v =
      -(v 0) • eθ := by
  refine ext_inner_right ℝ fun w ↦ inner_immersionShapeOperatorAt_cyl x v w

/-- *The principal curvatures of the unit cylinder* in the outward direction are $`0, -1`, in
decreasing order: the zero eigenvalue is counted. -/
@[simp]
theorem immersionPrincipalCurvatures_cyl (x : ℝ²)
    (ht : (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³).IsTorsionFree) :
    immersionPrincipalCurvatures 𝓘(ℝ, ℝ²) cyl x ht finrank_euclideanSpace_fin (ν x) =
      ![0, -1] := by
  let b : Module.Basis (Fin 2) ℝ ℝ² :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (Equiv.swap 0 1)
  refine immersionPrincipalCurvatures_eq_of_eigenbasis ht finrank_euclideanSpace_fin (ν x) b ?_
    fun i ↦ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have hb0 : b 0 = ez := by
      simp [b, Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
        EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis]
    have hb1 : b 1 = eθ := by
      simp [b, Module.Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right,
        EuclideanSpace.basisFun_apply, OrthonormalBasis.coe_toBasis]
    have h0 : immersionShapeOperatorAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x
        (ν x) (b 0) = (0 : ℝ) • b 0 := by
      have h : (-(ez 0) • eθ : ℝ²) = (0 : ℝ) • ez := by simp
      rw [hb0]
      exact (immersionShapeOperatorAt_cyl_apply x ez).trans h
    have h1 : immersionShapeOperatorAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x
        (ν x) (b 1) = (-1 : ℝ) • b 1 := by
      have h : (-(eθ 0) • eθ : ℝ²) = (-1 : ℝ) • eθ := by simp
      rw [hb1]
      exact (immersionShapeOperatorAt_cyl_apply x eθ).trans h
    fin_cases i
    · exact h0
    · exact h1

/-- In the inward direction $`-\nu` the principal curvatures of the unit cylinder are $`1, 0`. -/
@[simp]
theorem immersionPrincipalCurvatures_cyl_neg (x : ℝ²)
    (ht : (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³).IsTorsionFree) :
    immersionPrincipalCurvatures 𝓘(ℝ, ℝ²) cyl x ht finrank_euclideanSpace_fin (-ν x) =
      ![1, 0] := by
  funext i
  refine (immersionPrincipalCurvatures_neg ht finrank_euclideanSpace_fin (ν x) i).trans ?_
  rw [immersionPrincipalCurvatures_cyl]
  fin_cases i <;> simp

/-- *The Gauss–Kronecker curvature of the unit cylinder is $`0`*: the determinant of $`S_{\nu}` is
the product $`0 \cdot (-1)` of its principal curvatures, whereas the unit sphere gives
$`(-1) \cdot (-1) = 1` ({name}`TauCeti.det_immersionShapeOperatorAt_subtypeVal_sphere_self`). -/
theorem det_immersionShapeOperatorAt_cyl (x : ℝ²) :
    LinearMap.det
      (immersionShapeOperatorAt (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x (ν x)) =
      0 := by
  have ht : (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, ℝ³) (M := ℝ³)).torsion
  rw [det_immersionShapeOperatorAt (f := cyl) (x := x) ht finrank_euclideanSpace_fin (ν x),
    immersionPrincipalCurvatures_cyl, Fin.prod_univ_two]
  simp

/-- The standard basis of the plane, as an orthonormal basis of the tangent space at {lean}`x`. -/
private def tangentBasis (x : ℝ²) : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℝ²) x) :=
  OrthonormalBasis.mk (v := ⇑(EuclideanSpace.basisFun (Fin 2) ℝ))
    -- `TangentSpace 𝓘(ℝ, ℝ²) x` is `ℝ²` by definition; the round trip through
    -- `orthonormal_iff_ite` transports orthonormality across that definitional equality.
    (by
      have h := orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
      exact orthonormal_iff_ite.2 h)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq.ge

/-- The vectors of {name}`TauCeti.CylinderCheck.tangentBasis` are $`e_{\theta}` and $`e_z`. -/
private theorem tangentBasis_apply (x : ℝ²) (i : Fin 2) :
    tangentBasis x i = (EuclideanSpace.single i 1 : ℝ²) := by
  unfold tangentBasis
  exact (congrFun (OrthonormalBasis.coe_mk _ _) i).trans (EuclideanSpace.basisFun_apply (Fin 2) ℝ i)

/-- *The mean curvature vector of the unit cylinder* is $`H = -\nu / 2`: the trace of $`B` is
$`-\nu`, divided by the dimension $`2`. -/
@[simp]
theorem immersionMeanCurvatureVector_cyl (x : ℝ²) :
    immersionMeanCurvatureVector (I := 𝓘(ℝ, ℝ²)) (leviCivitaConnection 𝓘(ℝ, ℝ³) ℝ³) cyl x =
      -(1 / 2 : ℝ) • ν x := by
  have h0 := immersionSecondFundamentalFormAt_cyl_eθ x
  have h1 := immersionSecondFundamentalFormAt_cyl_ez x
  have h : ((2 : ℕ) : ℝ)⁻¹ • (-ν x + 0 : ℝ³) = -(1 / 2 : ℝ) • ν x := by module
  rw [immersionMeanCurvatureVector_eq_sum (tangentBasis x), Fin.sum_univ_two,
    tangentBasis_apply, tangentBasis_apply, h0, h1, finrank_euclideanSpace_fin]
  -- the sum lives in the tangent space of `ℝ³` at `cyl x`, which is `ℝ³` by definition
  exact h

end TauCeti.CylinderCheck
