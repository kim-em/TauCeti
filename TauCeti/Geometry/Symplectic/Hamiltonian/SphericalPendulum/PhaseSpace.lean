/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The phase space of the spherical pendulum as a smooth manifold

The phase space of the spherical pendulum is the cotangent bundle of the unit sphere, realized
inside $`\mathbb{R}^3 \times \mathbb{R}^3` as
$`T^*S^2 = \{(q, p) : \|q\| = 1, \langle q, p\rangle = 0\}`
({name}`TauCeti.sphericalPendulumPhaseSpace`). It is the level over $`(1, 0)` of the constraint map

$`g(q, p) = (\|q\|^2, \langle q, p\rangle)`

({forward}`TauCeti.sphericalPendulumConstraint`), whose differential
$`(a, b) \mapsto (2 \langle q, a\rangle, \langle q, b\rangle + \langle a, p\rangle)` is onto
$`\mathbb{R}^2` at every point of the level: the vector $`((u / 2) q, w q)` is sent to $`(u, w)`. So
$`(1, 0)` is a regular value of $`g`, and the phase space carries the atlas of a regular level
({name}`TauCeti.regularLevelChartedSpace`), modelled on $`\mathbb{R}^4`. With it, the phase space is
a smooth four-manifold, smoothly embedded in $`\mathbb{R}^3 \times \mathbb{R}^3`, and its tangent
space at $`(q, p)` is the kernel of $`dg`, the vectors $`(a, b)` with $`\langle q, a\rangle = 0` and
$`\langle q, b\rangle + \langle a, p\rangle = 0`.

This is the smooth structure on which the rank of the energy–momentum map of the pendulum, and
hence its critical points and critical values, are defined.

## Main declarations

* {forward}`TauCeti.sphericalPendulumConstraint`: the constraint map $`g`.
* {forward}`TauCeti.isRegularValue_sphericalPendulumConstraint`: $`(1, 0)` is a regular value of
  $`g`.
* The instances {forward_lean (ns := TauCeti)}`ChartedSpace (Fin 4 → ℝ) sphericalPendulumPhaseSpace`
  and
  {forward_lean (ns := TauCeti)}`IsManifold (modelWithCornersSelf ℝ (Fin 4 → ℝ)) (⊤ : ℕ∞) sphericalPendulumPhaseSpace`
  (smooth, $`C^\infty`).
* {forward}`TauCeti.isSmoothEmbedding_coe_sphericalPendulumPhaseSpace`: the phase space is a
  smoothly embedded submanifold of $`\mathbb{R}^3 \times \mathbb{R}^3`.
* {forward}`TauCeti.range_mfderiv_coe_sphericalPendulumPhaseSpace`: its tangent space is $`\ker dg`.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Corollary 5.14 and Proposition 5.38 (regular level sets and their tangent
  spaces).
* R. H. Cushman and L. M. Bates, _Global Aspects of Classical Integrable Systems_, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum).
-/

public section

open Function Module Set
open scoped InnerProductSpace Manifold ContDiff

namespace TauCeti

/-- The constraint map $`(q, p) \mapsto (\|q\|^2, \langle q, p\rangle)`, whose level over $`(1, 0)`
is the phase space $`T\cdot S^2` of the spherical pendulum. -/
noncomputable def sphericalPendulumConstraint
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (‖x.1‖ ^ 2, ⟪x.1, x.2⟫_ℝ)

@[simp]
theorem sphericalPendulumConstraint_apply (q p : EuclideanSpace ℝ (Fin 3)) :
    sphericalPendulumConstraint (q, p) = (‖q‖ ^ 2, ⟪q, p⟫_ℝ) :=
  (rfl)

/-- The phase space of the spherical pendulum is the level of the constraint map over $`(1, 0)`. -/
theorem sphericalPendulumConstraint_eq_iff
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    sphericalPendulumConstraint x = (1, 0) ↔ x ∈ sphericalPendulumPhaseSpace := by
  rw [sphericalPendulumConstraint, Prod.mk.injEq, mem_sphericalPendulumPhaseSpace,
    pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- The constraint map is smooth. -/
theorem contDiff_sphericalPendulumConstraint {n : WithTop ℕ∞} :
    ContDiff ℝ n sphericalPendulumConstraint :=
  (contDiff_norm_sq ℝ |>.comp contDiff_fst).prodMk (contDiff_fst.inner ℝ contDiff_snd)

/-- The differential of the constraint map:
$`(a, b) \mapsto (2 \langle q, a\rangle, \langle q, b\rangle + \langle a, p\rangle)`. -/
theorem fderiv_sphericalPendulumConstraint_apply
    (x v : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ sphericalPendulumConstraint x v =
      (2 * ⟪x.1, v.1⟫_ℝ, ⟪x.1, v.2⟫_ℝ + ⟪v.1, x.2⟫_ℝ) := by
  have h : HasFDerivAt sphericalPendulumConstraint _ x :=
    ((hasStrictFDerivAt_norm_sq x.1).hasFDerivAt.comp x hasFDerivAt_fst).prodMk
      (hasFDerivAt_fst.inner ℝ hasFDerivAt_snd)
  rw [h.fderiv]
  simp [fderivInnerCLM_apply]

/-! ### The phase space as a regular level -/

/-- $`(1, 0)` is a regular value of the constraint map
$`(q, p) \mapsto (\|q\|^2, \langle q, p\rangle)`: at a point of the phase space, the tangent vector
$`((u / 2) q, w q)` has image $`(u, w)`. -/
theorem isRegularValue_sphericalPendulumConstraint :
    IsRegularValue 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℝ)
      sphericalPendulumConstraint (1, 0) := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  rw [isRegularPoint_iff_surjective_fderiv]
  obtain ⟨hq, hqp⟩ := mem_sphericalPendulumPhaseSpace.1 (sphericalPendulumConstraint_eq_iff.1 hx)
  rintro ⟨u, w⟩
  refine ⟨((u / 2) • x.1, w • x.1), ?_⟩
  rw [fderiv_sphericalPendulumConstraint_apply]
  simp only [inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq, hq, hqp,
    RCLike.conj_to_real, Prod.mk.injEq]
  constructor <;> ring

/-- The phase space of the spherical pendulum, identified with the level of the constraint map over
$`(1, 0)`. It is the identity on points
({forward}`coe_sphericalPendulumPhaseSpaceHomeomorph_apply`). -/
noncomputable def sphericalPendulumPhaseSpaceHomeomorph :
    sphericalPendulumPhaseSpace ≃ₜ {x // sphericalPendulumConstraint x = (1, 0)} :=
  (Homeomorph.refl _).subtype fun _ ↦ sphericalPendulumConstraint_eq_iff.symm

@[simp]
theorem coe_sphericalPendulumPhaseSpaceHomeomorph_apply (x : sphericalPendulumPhaseSpace) :
    (sphericalPendulumPhaseSpaceHomeomorph x :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = x :=
  (rfl)

@[simp]
theorem coe_sphericalPendulumPhaseSpaceHomeomorph_symm_apply
    (x : {x // sphericalPendulumConstraint x = (1, 0)}) :
    (sphericalPendulumPhaseSpaceHomeomorph.symm x :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = x :=
  (rfl)

/-- The smoothness of the constraint map along its level, in the form the regular-level atlas
takes it. -/
private theorem contMDiffAt_sphericalPendulumConstraint {m : WithTop ℕ∞} :
    ∀ x, sphericalPendulumConstraint x = (1, 0) →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ × ℝ) m
        sphericalPendulumConstraint x :=
  fun _ _ ↦ contDiff_sphericalPendulumConstraint.contMDiff.contMDiffAt

/-- The regular level of the constraint map has dimension $`6 - 2 = 4`. -/
private theorem finrank_sub_finrank_sphericalPendulumConstraint :
    finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) - finrank ℝ (ℝ × ℝ) = 4 := by
  simp

/-- The preferred atlas of the regular level of the constraint map over $`(1, 0)`. -/
private noncomputable abbrev levelChartedSpace :
    ChartedSpace (Fin 4 → ℝ) {x // sphericalPendulumConstraint x = (1, 0)} :=
  regularLevelChartedSpace contMDiffAt_sphericalPendulumConstraint
    isRegularValue_sphericalPendulumConstraint finrank_sub_finrank_sphericalPendulumConstraint

private theorem isManifold_levelChartedSpace :
    letI := levelChartedSpace
    IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ {x // sphericalPendulumConstraint x = (1, 0)} :=
  isManifold_regularLevel (m := ∞) (by simp) contMDiffAt_sphericalPendulumConstraint
    isRegularValue_sphericalPendulumConstraint finrank_sub_finrank_sphericalPendulumConstraint

/-- The phase space $`T\cdot S^2` of the spherical pendulum, with the atlas of the regular level
$`\|q\|^2 = 1`, $`\langle q, p\rangle = 0` of $`\mathbb{R}^3 \times \mathbb{R}^3`
({name}`TauCeti.regularLevelChartedSpace`), transported along
{name}`TauCeti.sphericalPendulumPhaseSpaceHomeomorph`. -/
noncomputable instance : ChartedSpace (Fin 4 → ℝ) sphericalPendulumPhaseSpace :=
  -- The body of a public instance is exposed, so it cannot mention the private
  -- `levelChartedSpace`; this is the same term, up to the proofs of its hypotheses.
  letI := regularLevelChartedSpace (n := 4)
    (fun x _ ↦ contDiff_sphericalPendulumConstraint.contMDiff.contMDiffAt)
    isRegularValue_sphericalPendulumConstraint (by simp)
  sphericalPendulumPhaseSpaceHomeomorph.pullbackChartedSpace

/-- *The phase space of the spherical pendulum is a smooth four-manifold.* -/
instance : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ sphericalPendulumPhaseSpace :=
  letI := levelChartedSpace
  haveI := isManifold_levelChartedSpace
  sphericalPendulumPhaseSpaceHomeomorph.pullback_isManifold _ _

/-- The inclusion of the phase space is the inclusion of the regular level, after the
diffeomorphism pulled back from {name}`TauCeti.sphericalPendulumPhaseSpaceHomeomorph`. -/
private theorem coe_eq_coe_comp_pullbackDiffeomorph :
    letI := levelChartedSpace
    (Subtype.val : sphericalPendulumPhaseSpace → _) =
      Subtype.val ∘ sphericalPendulumPhaseSpaceHomeomorph.pullbackDiffeomorph
        𝓘(ℝ, Fin 4 → ℝ) ∞ := by
  funext x
  simp

/-- *The phase space of the spherical pendulum is a smoothly embedded submanifold* of
$`\mathbb{R}^3 \times \mathbb{R}^3`. -/
theorem isSmoothEmbedding_coe_sphericalPendulumPhaseSpace :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 4 → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
      (Subtype.val : sphericalPendulumPhaseSpace → _) := by
  let := levelChartedSpace
  have := isManifold_levelChartedSpace
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  rw [coe_eq_coe_comp_pullbackDiffeomorph]
  exact (isImmersionOfComplement_comp_diffeomorph _
    (isImmersionOfComplement_coe_regularLevel (m := ∞) (by simp)
      contMDiffAt_sphericalPendulumConstraint isRegularValue_sphericalPendulumConstraint
      finrank_sub_finrank_sphericalPendulumConstraint)).isImmersion

/-- *The tangent space of the phase space* at $`(q, p)` is the kernel of the differential of the
constraint map: the vectors $`(a, b)` of $`\mathbb{R}^3 \times \mathbb{R}^3` with
$`\langle q, a\rangle = 0` and $`\langle q, b\rangle + \langle a, p\rangle = 0`. -/
theorem range_mfderiv_coe_sphericalPendulumPhaseSpace (x : sphericalPendulumPhaseSpace) :
    (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        (Subtype.val : sphericalPendulumPhaseSpace → _) x).range =
      (fderiv ℝ sphericalPendulumConstraint x).ker := by
  let := levelChartedSpace
  have := isManifold_levelChartedSpace
  let e := sphericalPendulumPhaseSpaceHomeomorph.pullbackDiffeomorph 𝓘(ℝ, Fin 4 → ℝ) ∞
  -- The inclusion of the phase space is that of the regular level after the diffeomorphism `e`,
  -- so both have the same tangent image; the latter has range the kernel of `dg`.
  have h : (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (Subtype.val : sphericalPendulumPhaseSpace → _) x).range =
        (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          (Subtype.val : {x // sphericalPendulumConstraint x = (1, 0)} → _) (e x)).range := by
    rw [coe_eq_coe_comp_pullbackDiffeomorph]
    exact (e.isLocalDiffeomorph x).range_mfderiv_comp (by simp)
  have hex : ((e x : {x // sphericalPendulumConstraint x = (1, 0)}) :
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = x := by
    simp [e]
  rw [h, range_mfderiv_coe_regularLevel, mfderiv_eq_fderiv]
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_symm_apply, hex]
  -- Both sides say that `dg v = 0`; the left one is read in the tangent space of `ℝ × ℝ`.
  exact Iff.rfl

end TauCeti
