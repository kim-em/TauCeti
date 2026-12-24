/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.EllipticElliptic
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint.Manifold
import TauCeti.Analysis.Calculus.Morse.Index
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Williamson types of the equilibria of the spherical pendulum

The phase space of the spherical pendulum is
$`T^*S^2 = \{(q, p) : \|q\| = 1, \langle q, p\rangle = 0\}` inside
$`\mathbb{R}^3 \times \mathbb{R}^3` ({name}`TauCeti.sphericalPendulumPhaseSpace`), a smooth
four-manifold with the restriction $`\sigma` of the standard symplectic form of
$`\mathbb{R}^3 \times \mathbb{R}^3` ({name}`TauCeti.sphericalPendulumSymplecticForm`), and its
energy–momentum map is $`F = (H, J)`, $`H(q, p) = \|p\|^2 / 2 + q_3` and
$`J(q, p) = q_1 p_2 - q_2 p_1` ({name}`TauCeti.sphericalPendulumEnergyMomentumMap`). Its rank-zero
points on the phase space are the two equilibria at rest at the poles, $`(-e_3, 0)` and $`(e_3, 0)`
({name}`TauCeti.mvfderiv_sphericalPendulumEnergyMomentumMap_eq_zero_iff`). This file determines
their types in Williamson's classification:

* the stable equilibrium $`(-e_3, 0)` at the south pole is a nondegenerate point of type
  $`(2, 0, 0)`, elliptic–elliptic
  ({forward}`TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_two_zero_zero`);
* the unstable equilibrium $`(e_3, 0)` at the north pole is a nondegenerate point of type
  $`(0, 0, 1)`, focus–focus
  ({forward}`TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_zero_zero_one`).

The same holds for the integrable system {forward_lean}`![H, J]`
({name}`TauCeti.sphericalPendulumEnergyMomentumMapVec`), whose type at a point is that of $`(H, J)`.

The types are computed in canonical coordinates. Near each pole, the cotangent lift of the graph
parametrization of the hemisphere, {name}`TauCeti.sphericalPendulumLowerParam` near the south pole
and {name}`TauCeti.sphericalPendulumUpperParam` near the north pole, is a symplectic parametrization
of the phase space by $`\mathbb{R}^2 \times \mathbb{R}^2` sending the origin to the pole at rest. At
the origin the Hessians of $`H` and $`J` read in it span the space of the two elliptic blocks of a
Darboux basis of $`\mathbb{R}^2 \times \mathbb{R}^2`
({name}`TauCeti.exists_isDarbouxBasis_span_hessian_sphericalPendulumLowerParam_eq_span_elliptic`)
near the south pole, and near the north pole one half of each of them,
$`\tfrac{1}{2} \operatorname{Hess} H` and $`\tfrac{1}{2} \operatorname{Hess} J`, form the
focus–focus block $`q_1 p_1 + q_2 p_2`, $`q_1 p_2 - q_2 p_1` of a Darboux basis, since their
Hamiltonian endomorphisms are commuting square roots of $`1` and $`-1`. These are the linear types
({forward (full := TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumLowerParam)}`hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumLowerParam`
and
{forward (full := TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumUpperParam)}`hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumUpperParam`).
The Williamson type does not depend on the choice of symplectic coordinates
({name}`TauCeti.SymplecticForm.hasWilliamsonTypeAt_comp_right_iff`), so it transfers to the phase
space along the lift of each parametrization into $`T\cdot S^2`: the phase space is smoothly
embedded in $`\mathbb{R}^3 \times \mathbb{R}^3`, so the lift is smooth, and its differential pulls
$`\sigma` back to the standard form, so it is injective, hence invertible.

## Main results

* {forward}`TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_two_zero_zero`: the south
  pole at rest is elliptic–elliptic.
* {forward}`TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_zero_zero_one`: the north
  pole at rest is focus–focus.
* {forward}`TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMapVec_two_zero_zero`,
  {forward}`TauCeti.hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMapVec_zero_zero_one`: the
  same for the integrable system {forward_lean}`![H, J]`.

## References

* R. H. Cushman and L. M. Bates, _Global Aspects of Classical Integrable Systems_, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum and its equilibria).
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Chapter 1 (nondegenerate singular points and their
  elliptic and focus–focus types).
-/

public section

open Function Filter
open scoped InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

/-! ### The types in canonical coordinates -/

/-- *The stable equilibrium in canonical coordinates is elliptic–elliptic.* Read in the canonical
coordinates {name}`TauCeti.sphericalPendulumLowerParam` near the south pole $`(-e_3, 0)`, the
energy–momentum map has a nondegenerate point of Williamson type $`(2, 0, 0)` at the origin. -/
theorem hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumLowerParam :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).HasWilliamsonTypeAt
      (sphericalPendulumEnergyMomentumMap ∘ sphericalPendulumLowerParam) 0 2 0 0 := by
  have hF : ContDiffAt ℝ 2 (sphericalPendulumEnergyMomentumMap ∘ sphericalPendulumLowerParam) 0 :=
    contDiff_sphericalPendulumEnergyMomentumMap.contDiffAt.comp 0
      (contDiffAt_sphericalPendulumLowerParam (by simp))
  obtain ⟨b, hb, hspan⟩ :=
    exists_isDarbouxBasis_span_hessian_sphericalPendulumLowerParam_eq_span_elliptic
  rw [SymplecticForm.hasWilliamsonTypeAt_iff_of_fderiv_eq_zero
    fderiv_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumLowerParam_zero]
  refine And.intro
    isNondegenerateRankZeroPoint_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumLowerParam
      ((SymplecticForm.hasWilliamsonType_iff_of_span_eq ?_).2 hb.hasWilliamsonType_elliptic)
  rw [span_range_hessianQuadraticForm_prod hF, ← hspan]
  simp only [Function.comp_def, fst_sphericalPendulumEnergyMomentumMap,
    snd_sphericalPendulumEnergyMomentumMap]

/-- *The unstable equilibrium in canonical coordinates is focus–focus.* Read in the canonical
coordinates {name}`TauCeti.sphericalPendulumUpperParam` near the north pole $`(e_3, 0)`, the
energy–momentum map has a nondegenerate point of Williamson type $`(0, 0, 1)` at the origin: one
half of each of the Hessians of $`H` and $`J` there, $`\tfrac{1}{2} \operatorname{Hess} H` and
$`\tfrac{1}{2} \operatorname{Hess} J`, form the focus–focus block of a Darboux basis. -/
theorem hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumUpperParam :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).HasWilliamsonTypeAt
      (sphericalPendulumEnergyMomentumMap ∘ sphericalPendulumUpperParam) 0 0 0 1 := by
  have hF : ContDiffAt ℝ 2 (sphericalPendulumEnergyMomentumMap ∘ sphericalPendulumUpperParam) 0 :=
    contDiff_sphericalPendulumEnergyMomentumMap.contDiffAt.comp 0
      (contDiffAt_sphericalPendulumUpperParam (by simp))
  set QH := hessianQuadraticForm (sphericalPendulumHamiltonian ∘ sphericalPendulumUpperParam) 0
  set QJ := hessianQuadraticForm (angularMomentum (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) ∘ sphericalPendulumUpperParam) 0
  have h4 : (4 : Module.End ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =
      (4 : ℝ) • 1 := by
    norm_num [ofNat_smul_eq_nsmul (R := ℝ)]
  have hH :=
    hamiltonianEnd_hessian_sphericalPendulumHamiltonian_comp_sphericalPendulumUpperParam_mul_self
  have hJ :=
    hamiltonianEnd_hessianQuadraticForm_angularMomentum_comp_sphericalPendulumUpperParam_mul_self
  -- `½ A_H` and `½ A_J` are commuting square roots of `1` and `-1`, so `½ QH` and `½ QJ` are the
  -- focus–focus block of a Darboux basis.
  obtain ⟨b, hb, hbQ⟩ := (SymplecticForm.exists_isDarbouxBasis_focusFocus_eq_iff (by simp)
    (Q₁ := (1 / 2 : ℝ) • QH) (Q₂ := (1 / 2 : ℝ) • QJ)).2 ⟨by
      rw [map_smul, smul_mul_smul, hH, h4, smul_smul]
      norm_num, by
      rw [map_smul, smul_mul_smul, hJ, h4, smul_neg, smul_smul]
      norm_num, by
      rw [SymplecticForm.quadraticPoissonBracket_eq_zero_iff, map_smul, map_smul]
      exact ((SymplecticForm.quadraticPoissonBracket_eq_zero_iff _).1
        quadraticPoissonBracket_hessianQuadraticForm_comp_sphericalPendulumUpperParam_eq_zero)
        |>.smul_left _ |>.smul_right _⟩
  rw [SymplecticForm.hasWilliamsonTypeAt_iff_of_fderiv_eq_zero
    fderiv_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumUpperParam_zero]
  refine And.intro
    isNondegenerateRankZeroPoint_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumUpperParam
      ((SymplecticForm.hasWilliamsonType_iff_of_span_eq ?_).2 hb.hasWilliamsonType_focusFocus)
  -- The Hessians of the functions `ℓ ∘ F` span the same space as `QH` and `QJ`, hence as
  -- `½ QH` and `½ QJ`.
  rw [span_range_hessianQuadraticForm_prod hF, hbQ, ← Matrix.smul_vec2, Pi.smul_def,
    Set.range_smul, Submodule.span_smul_eq_of_isUnit _ _ (by norm_num)]
  simp only [QH, QJ, Function.comp_def, fst_sphericalPendulumEnergyMomentumMap,
    snd_sphericalPendulumEnergyMomentumMap]

/-! ### Transfer to the phase space -/

/-- A parametrization {lean}`P` of the phase space near {lean}`P y` by
$`\mathbb{R}^2 \times \mathbb{R}^2`, smooth at {lean}`y` and pulling the standard form of
$`\mathbb{R}^3 \times \mathbb{R}^3` back to that of $`\mathbb{R}^2 \times \mathbb{R}^2` at
{lean}`y`, carries the Williamson type of the energy–momentum map read in it at {lean}`y` to the
phase space at {lean}`P y`. -/
private theorem hasWilliamsonTypeAt_of_comp
    {P : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} {x : sphericalPendulumPhaseSpace}
    (hPy : P y = x) (hP : ContDiffAt ℝ ∞ P y)
    (hmem : ∀ᶠ z in 𝓝 y, P z ∈ sphericalPendulumPhaseSpace)
    (hω : ∀ u w, stdSymplecticForm (fderiv ℝ P y u) (fderiv ℝ P y w) = stdSymplecticForm u w)
    {kₑ kₕ k_f : ℕ}
    (h : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin 2))).HasWilliamsonTypeAt
      (sphericalPendulumEnergyMomentumMap ∘ P) y kₑ kₕ k_f) :
    isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate.HasWilliamsonTypeAt
      (fun x : sphericalPendulumPhaseSpace ↦ sphericalPendulumEnergyMomentumMap x) x kₑ kₕ k_f := by
  classical
  -- Lift `P` to a map into the phase space, with an arbitrary value where `P` leaves it.
  set φ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → sphericalPendulumPhaseSpace :=
    fun z ↦ if hz : P z ∈ sphericalPendulumPhaseSpace then ⟨P z, hz⟩ else x
  have hφy : φ y = x := by
    simp only [φ, hPy, Subtype.coe_prop, dite_true]
  have hφ : Subtype.val ∘ φ =ᶠ[𝓝 y] P :=
    hmem.mono fun z hz ↦ by simp only [φ, comp_apply, hz, dite_true]
  have hemb := isSmoothEmbedding_coe_sphericalPendulumPhaseSpace
  have hφs : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, Fin 4 → ℝ) ∞ φ y :=
    hemb.contMDiffAt_iff_comp.2 (hP.contMDiffAt.congr_of_eventuallyEq hφ)
  have hd : (mfderiv 𝓘(ℝ, Fin 4 → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) Subtype.val (φ y)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 4 → ℝ) φ y) =
        fderiv ℝ P y := by
    rw [← mfderiv_comp y (hemb.contMDiff.mdifferentiableAt (by simp))
      (hφs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hφ.fderiv_eq]
    -- The identifications `NormedSpace.fromTangentSpace` of the tangent spaces of the model spaces
    -- `ℝ² × ℝ²` and `ℝ³ × ℝ³` with themselves are the identity.
    rfl
  have hσ (u w) : SmoothBundleForm.eval₂ sphericalPendulumSymplecticForm (φ y)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 4 → ℝ) φ y u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 4 → ℝ) φ y w) =
        stdSymplecticForm u w := by
    rw [eval₂_sphericalPendulumSymplecticForm, ← hω u w, ← hd]
    -- The composite of the differentials, applied to `u`, is the differential of the composite.
    rfl
  -- The differential of the lift is injective, since it pulls `σ` back to the nondegenerate
  -- standard form, hence invertible between these four-dimensional spaces.
  have hinj : Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, Fin 4 → ℝ) φ y) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu ↦
      stdSymplecticForm.nondegenerate.1 u fun w ↦ ?_
    have h := hσ u w
    rw [hu, SmoothBundleForm.eval₂_zero_left] at h
    exact h.symm
  have hinv := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq (by simp)).2 hinj
  have hF : ContMDiffAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ × ℝ) 2
      (fun x : sphericalPendulumPhaseSpace ↦ sphericalPendulumEnergyMomentumMap x) (φ y) :=
    (contDiff_sphericalPendulumEnergyMomentumMap.contMDiff.comp hemb.contMDiff).contMDiffAt.of_le
      (by norm_num)
  rw [← hφy, ← SymplecticForm.hasWilliamsonTypeAt_comp_right_iff stdSymplecticForm
    (hφs.of_le (by norm_num)) hinv hσ hF]
  exact h.congr_of_eventuallyEq
    (hφ.mono fun z hz ↦ congrArg sphericalPendulumEnergyMomentumMap hz.symm)

/-- *The stable equilibrium of the spherical pendulum is elliptic–elliptic.* The equilibrium at
rest at the south pole, $`(q, p) = (-e_3, 0)`, is a nondegenerate point of the energy–momentum map
$`F = (H, J)` on the phase space $`T\cdot S^2`, of Williamson type $`(2, 0, 0)`. -/
theorem hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_two_zero_zero
    {x : sphericalPendulumPhaseSpace}
    (hx : (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =
      (-EuclideanSpace.single 2 1, 0)) :
    isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate.HasWilliamsonTypeAt
      (fun y : sphericalPendulumPhaseSpace ↦ sphericalPendulumEnergyMomentumMap y) x 2 0 0 :=
  hasWilliamsonTypeAt_of_comp (sphericalPendulumLowerParam_zero.trans hx.symm)
    (contDiffAt_sphericalPendulumLowerParam (by simp))
    ((continuous_fst.norm.tendsto 0).eventually (eventually_le_nhds (by simp)) |>.mono fun _ ↦
      sphericalPendulumLowerParam_mem_sphericalPendulumPhaseSpace)
    (stdSymplecticForm_fderiv_sphericalPendulumLowerParam (by simp))
    hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumLowerParam

/-- *The unstable equilibrium of the spherical pendulum is focus–focus.* The equilibrium at rest
at the north pole, $`(q, p) = (e_3, 0)`, is a nondegenerate point of the energy–momentum map
$`F = (H, J)` on the phase space $`T\cdot S^2`, of Williamson type $`(0, 0, 1)`. -/
theorem hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_zero_zero_one
    {x : sphericalPendulumPhaseSpace}
    (hx : (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =
      (EuclideanSpace.single 2 1, 0)) :
    isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate.HasWilliamsonTypeAt
      (fun y : sphericalPendulumPhaseSpace ↦ sphericalPendulumEnergyMomentumMap y) x 0 0 1 :=
  hasWilliamsonTypeAt_of_comp (sphericalPendulumUpperParam_zero.trans hx.symm)
    (contDiffAt_sphericalPendulumUpperParam (by simp))
    ((continuous_fst.norm.tendsto 0).eventually (eventually_le_nhds (by simp)) |>.mono fun _ ↦
      sphericalPendulumUpperParam_mem_sphericalPendulumPhaseSpace)
    (stdSymplecticForm_fderiv_sphericalPendulumUpperParam (by simp))
    hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_comp_sphericalPendulumUpperParam

/-- The stable equilibrium $`(-e_3, 0)` is a nondegenerate point of type $`(2, 0, 0)` of the
integrable system {forward_lean}`![H, J]` of the spherical pendulum. -/
theorem hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMapVec_two_zero_zero
    {x : sphericalPendulumPhaseSpace}
    (hx : (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =
      (-EuclideanSpace.single 2 1, 0)) :
    isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate.HasWilliamsonTypeAt
      sphericalPendulumEnergyMomentumMapVec x 2 0 0 := by
  rw [sphericalPendulumEnergyMomentumMapVec_eq_finTwoArrow_symm_comp,
    SmoothTwoForm.IsNondegenerate.hasWilliamsonTypeAt_continuousLinearEquiv_comp_iff]
  exact hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_two_zero_zero hx

/-- The unstable equilibrium $`(e_3, 0)` is a nondegenerate point of type $`(0, 0, 1)` of the
integrable system {forward_lean}`![H, J]` of the spherical pendulum. -/
theorem hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMapVec_zero_zero_one
    {x : sphericalPendulumPhaseSpace}
    (hx : (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) =
      (EuclideanSpace.single 2 1, 0)) :
    isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate.HasWilliamsonTypeAt
      sphericalPendulumEnergyMomentumMapVec x 0 0 1 := by
  rw [sphericalPendulumEnergyMomentumMapVec_eq_finTwoArrow_symm_comp,
    SmoothTwoForm.IsNondegenerate.hasWilliamsonTypeAt_continuousLinearEquiv_comp_iff]
  exact hasWilliamsonTypeAt_sphericalPendulumEnergyMomentumMap_zero_zero_one hx

end TauCeti
