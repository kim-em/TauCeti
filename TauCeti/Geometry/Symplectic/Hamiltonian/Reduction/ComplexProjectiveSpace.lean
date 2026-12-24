/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced spaces of $`\mathbb{C}^{n+1}` by the diagonal circle are complex projective spaces

Give a finite-dimensional complex inner product space $`E`, such as
$`\mathbb{C}^{\iota} = \operatorname{EuclideanSpace}(\mathbb{C}, \iota)`, its symplectic form
$`\omega(v, w) = \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`
({name}`TauCeti.imInnerSymplecticForm`), which in the coordinates $`z_j = q_j + i p_j` of
$`\mathbb{C}^{\iota}` is $`\Sigma_j dq_j \land dp_j`, and let the circle
$`S^1 = \operatorname{Circle} \subseteq \mathbb{C}` act by scalar multiplication,
$`g \cdot z = g z`. Write $`\psi_0` for the functional $`\xi \mapsto \operatorname{Im}(\iota_* \xi)`
on the Lie algebra of the circle ({name}`TauCeti.imCircleLieAlgebra`), where
$`\iota_* \xi \in \mathbb{C}` is the image of $`\xi` under the derivative of the inclusion
$`\iota : S^1 \to \mathbb{C}`; it takes the value $`1` on the generator of $`t \mapsto \exp(t i)`.

*The moment map.* The circle acts by unitary, hence symplectic, linear maps, and its moment map
is

$`\mu(z) = -(\|z\|^2 / 2) \psi_0`

({name}`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`,
{name}`TauCeti.hamiltonianTorusData_circle`). Every value $`-(r^2 / 2) \psi_0` with $`r \ne 0` is a
regular value, its level is the sphere $`\|z\| = |r|`
({name}`TauCeti.mem_levelSubMulAction_circle_iff`), and the circle acts freely on it
({name}`TauCeti.isCancelSMul_levelSubMulAction_circle`). These facts hold in any finite-dimensional
complex inner product space and are proved in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Circle`.

*The reduced spaces.* For $`r > 0`, the Marsden–Weinstein–Meyer reduced space
$`\mu^{-1}(-(r^2 / 2) \psi_0) / S^1` of $`\mathbb{C}^{n+1}`, with the atlas of the
Marsden–Weinstein–Meyer theorem, is diffeomorphic to complex projective space $`\mathrm{CP}^n`
({forward}`TauCeti.circleReducedSpaceDiffeomorph`). The diffeomorphism sends the orbit of a point
$`z` of the level, a vector of length $`r`, to the complex line through it, $`[r^{-1} z]`
({forward}`TauCeti.circleReducedSpaceDiffeomorph_mk`), and it carries the reduced symplectic form to
$`\pi r^2` times the Fubini–Study form ({forward}`TauCeti.mpullback_circleReducedSpaceDiffeomorph`):

$`(\mu^{-1}(-(r^2 / 2) \psi_0) / S^1, \omega_{\mathrm{red}}) \cong (\mathrm{CP}^n, \pi r^2 \omega_{FS})`.

The Fubini–Study form {name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm` is normalized to give a
projective line the area $`1`, and the factor $`\pi r^2` is the area of a disc of radius $`r` in a
complex line of $`\mathbb{C}^{n+1}`. At the value $`-\tfrac{1}{2} \psi_0` the level is the unit
sphere $`S^{2n+1}` and the reduced form is $`\pi \omega_{FS}`; for $`n = 1` this is the Hopf
reduction of $`\mathbb{C}^2` to $`\mathrm{CP}^1`, which
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Hopf` computes in the model
$`S^2 \subseteq \mathbb{R}^3`. The dimension count
$`\dim \mathrm{CP}^n = 2n = \dim \mathbb{C}^{n+1} - \dim S^1 - \dim S^1` is the one of the
Marsden–Weinstein–Meyer theorem at a value fixed by the coadjoint action.

The diffeomorphism comes from the recognition of reduced spaces
({name}`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`), applied to the map
$`z \mapsto [r^{-1} z]` from the level to $`\mathrm{CP}^n`. Its fibres are the circle orbits, since
two unit vectors span the same line exactly when they differ by a unit scalar
({name}`TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff_exists_circle_smul`), and it pulls
$`\pi r^2 \omega_{FS}` back to the restriction of $`\omega` to the level, since the Fubini–Study
form is $`\pi^{-1}` times the restriction of $`\omega` to the unit sphere
({name}`TauCeti.ComplexProjectiveSpace.mpullback_mk_fubiniStudyForm`) and the dilation
$`z \mapsto r^{-1} z` scales $`\omega` by $`r^{-2}`
({name}`TauCeti.SymplecticForm.mpullback_smul_id_constSmooth`).

## Main definitions

* {forward}`TauCeti.circleReducedSpaceDiffeomorph`: the diffeomorphism from the reduced space of
  $`\mathbb{C}^{n+1}` at $`-(r^2 / 2) \psi_0` onto $`\mathrm{CP}^n`.

## Main results

* {forward}`TauCeti.circleReducedSpaceDiffeomorph_mk`,
  {forward}`TauCeti.circleReducedSpaceDiffeomorph_symm_mk`,
  {forward}`TauCeti.mpullback_circleReducedSpaceDiffeomorph`: the reduced space is
  $`(\mathrm{CP}^n, \pi r^2 \omega_{FS})`.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (symplectic reduction, with the reduction of $`\mathbb{C}^n` by the
  diagonal circle to $`\mathrm{CP}^{n-1}` among its examples).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 5.4 (symplectic reduction and complex projective space).
-/

public section

noncomputable section

open Complex Function Metric Module
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

namespace TauCeti

/-! ### The reduced spaces -/

section ReducedSpace

variable {n : ℕ} {r : ℝ}
  {h : (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth.IsEquivariantMomentMap
    fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra} (hr : 0 < r)
  (hreg : ∀ z : EuclideanSpace ℂ (Fin (n + 1)),
    (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra = (-(r ^ 2 / 2)) • imCircleLieAlgebra →
      Surjective (h.differential z))
  {k : ℕ} (hk : finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) -
    finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = k)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData (𝓡 1)
    ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
      ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) F)

/-- The point $`r^{-1} z` of the unit sphere, for a vector {lean}`z` of length $`r > 0` on the
level. -/
private def levelSphere (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨r⁻¹ • (z : EuclideanSpace ℂ (Fin (n + 1))),
    inv_smul_mem_sphere_of_mem_levelSubMulAction_circle hr z.property⟩

/-- The point {lean}`levelSphere hr z` of the unit sphere is the vector $`r^{-1} z`. -/
@[simp]
private theorem coe_levelSphere (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    (levelSphere hr z : EuclideanSpace ℂ (Fin (n + 1))) =
      r⁻¹ • (z : EuclideanSpace ℂ (Fin (n + 1))) :=
  rfl

/-- The complex line $`[r^{-1} z]` through a vector {lean}`z` of the level. -/
private def levelLine (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.mk n (levelSphere hr z)

/-- The map $`z \mapsto [r^{-1} z]` factors through the unit sphere. -/
private theorem levelLine_eq_comp :
    levelLine (h := h) hr = ComplexProjectiveSpace.mk n ∘ levelSphere hr :=
  rfl

/-- Every complex line is the line through a vector of the level: through $`r u` for a unit vector
$`u` spanning it. -/
private theorem levelLine_surjective : Surjective (levelLine (h := h) hr) := by
  intro x
  obtain ⟨u, rfl⟩ := ComplexProjectiveSpace.mk_surjective n x
  refine ⟨⟨r • (u : EuclideanSpace ℂ (Fin (n + 1))), smul_mem_levelSubMulAction_circle r u⟩, ?_⟩
  rw [levelLine]
  refine congrArg (ComplexProjectiveSpace.mk n) (Subtype.ext ?_)
  simp [levelSphere, smul_smul, inv_mul_cancel₀ hr.ne']

/-- Two vectors of the level span the same complex line exactly when they lie in the same circle
orbit. -/
private theorem levelLine_eq_iff
    (z z' : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    levelLine hr z = levelLine hr z' ↔
      (Quotient.mk _ z : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))) = Quotient.mk _ z' := by
  rw [h.quotientMk_eq_quotientMk_iff_levelSubMulAction, levelLine, levelLine,
    ComplexProjectiveSpace.mk_eq_mk_iff_exists_circle_smul]
  refine exists_congr fun g ↦ ?_
  rw [Subtype.ext_iff, Circle.coe_smul_sphere, Circle.smul_def]
  simp only [levelSphere]
  rw [smul_comm (g : ℂ) r⁻¹]
  exact (smul_right_injective _ (inv_ne_zero hr.ne')).eq_iff

include hr in
/-- The map $`z \mapsto r^{-1} z` from the level to the unit sphere is smooth. -/
private theorem contMDiff_levelSphere :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    ContMDiff 𝓘(ℝ, Fin k → ℝ) (𝓡 (2 * n + 1)) ∞ (levelSphere (h := h) hr) := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  have := h.isManifold_levelSubMulAction hreg hk
  exact ((r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin (n + 1)))).contMDiff.comp
    (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff).codRestrict_sphere
    fun z ↦ (levelSphere hr z).property

/-- The map $`z \mapsto [r^{-1} z]` from the level to $`\mathrm{CP}^n` is smooth. -/
private theorem contMDiff_levelLine :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ (levelLine (h := h) hr) := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  exact (ComplexProjectiveSpace.contMDiff_mk ∞).comp (contMDiff_levelSphere (h := h) hr hreg hk)

/-- The map $`z \mapsto [r^{-1} z]` pulls $`\pi r^2` times the Fubini–Study form back to the
restriction of $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to the level. -/
private theorem mpullback_levelLine :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    haveI := h.isManifold_levelSubMulAction hreg hk
    SmoothForm.mpullback (levelLine hr) (contMDiff_levelLine hr hreg hk)
        ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) =
      SmoothForm.mpullback Subtype.val
        (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  have := h.isManifold_levelSubMulAction hreg hk
  have hι := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
  have hs := contMDiff_levelSphere (h := h) hr hreg hk
  have hmk := ComplexProjectiveSpace.contMDiff_mk (n := n) ∞
  -- Step 1: `[r⁻¹ z]` factors through the unit sphere, on which the Fubini–Study form is `π⁻¹ ω`.
  have hsphere : SmoothForm.mpullback (levelLine hr) (contMDiff_levelLine hr hreg hk)
      (ComplexProjectiveSpace.fubiniStudyForm n) =
      Real.pi⁻¹ • SmoothForm.mpullback (levelSphere hr) hs
        (SmoothForm.mpullback ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _)
          contMDiff_coe_sphere (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth)
      := by
    rw [SmoothForm.mpullback_congr _ (hmk.comp hs) (levelLine_eq_comp hr),
      ← SmoothForm.mpullback_mpullback _ _ hs hmk,
      ComplexProjectiveSpace.mpullback_mk_fubiniStudyForm, SmoothForm.mpullback_smul]
  -- Step 2: the composite of `z ↦ r⁻¹ z` with the inclusion of the sphere is the dilation `L` by
  -- `r⁻¹`, which scales `ω` by `r⁻²`.
  set L := r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin (n + 1)))
  have hcomp : ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _) ∘ levelSphere hr =
      L ∘ (Subtype.val : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra) → _) :=
    funext fun z ↦ by simp [L]
  have hdilation : SmoothForm.mpullback (levelSphere hr) hs
      (SmoothForm.mpullback ((↑) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 → _)
        contMDiff_coe_sphere (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth) =
      (r⁻¹ ^ 2) • SmoothForm.mpullback Subtype.val hι
        (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_congr _ (L.contMDiff.comp hι) hcomp,
      ← SmoothForm.mpullback_mpullback _ _ hι L.contMDiff,
      SymplecticForm.mpullback_smul_id_constSmooth, SmoothForm.mpullback_smul]
  rw [SmoothForm.mpullback_smul, hsphere, hdilation, smul_smul, smul_smul,
    show Real.pi * r ^ 2 * Real.pi⁻¹ * r⁻¹ ^ 2 = 1 by field_simp, one_smul]

variable [IsCancelSMul
  ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
  (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))]

include hreg hk d in
/-- The reduced space of $`\mathbb{C}^{n+1}` at $`-(r^2 / 2) \psi_0` is recognized as
$`(\mathrm{CP}^n, \pi r^2 \omega_{FS})` through the map $`z \mapsto [r^{-1} z]`. -/
private theorem exists_reducedSpace_diffeomorph :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    haveI := h.isManifold_levelSubMulAction hreg hk
    haveI := h.isManifold_orbitRelQuotient hreg hk d
    ∃ Φ : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ)), 𝓘(ℝ, Fin n → ℂ)⟯
        ComplexProjectiveSpace n,
      (∀ z, Φ (Quotient.mk _ z) = levelLine hr z) ∧
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ))
          (MulAction.orbitRel.Quotient
            ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
              ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
            (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hk d).contMDiff
            η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
            (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth →
        SmoothForm.mpullback Φ Φ.contMDiff
          ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) = η := by
  let := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
  have := h.isManifold_levelSubMulAction hreg hk
  let := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
  have := h.isManifold_orbitRelQuotient hreg hk d
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hk d
  have hσ := SymplecticForm.isSymplectic_constSmooth
    (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1))))
  obtain ⟨η₀, ⟨hη₀s, hη₀⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg hk d hσ
      hamiltonianTorusData_circle.mpullback_smul
  -- Along the level, `ω` is the pullback of `π r² ω_FS`.
  have hpΨ : SmoothForm.mpullback _ (contMDiff_levelLine hr hreg hk)
      ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) =
      SmoothForm.mpullback _ hp.contMDiff η₀ := by
    rw [hη₀]
    exact mpullback_levelLine hr hreg hk
  -- The reduced space has dimension `2 (n + 1) - 1 - 1 = 2 n`.
  obtain ⟨z₀, -⟩ := levelLine_surjective (h := h) hr (Classical.arbitrary _)
  have hdim : finrank ℝ (ProperSMul.QuotientModelSpace F (Fin k → ℝ)) =
      finrank ℝ (Fin n → ℂ) := by
    have := h.finrank_quotientModelSpace_add_finrank_add_finrank_lieAnnihilator hreg hk d
      hσ.isNondegenerate z₀
    -- The circle is commutative, so it fixes every functional on its Lie algebra.
    rw [lieAnnihilator_eq_top, LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at this
    have hV : finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 1 + 1 :=
      (factFinrankEuclideanSpaceComplex n).out
    have h𝔤 : finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = 1 := by simp
    have hCP : finrank ℝ (Fin n → ℂ) = 2 * n := by
      rw [Module.finrank_pi_fintype]
      simp [mul_comm]
    omega
  obtain ⟨Φ, hΦp, hΦη⟩ := SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq hp
    Quotient.mk_surjective hη₀s.isNondegenerate (contMDiff_levelLine hr hreg hk)
    (levelLine_surjective hr) (fun z z' ↦ levelLine_eq_iff hr z z') hdim hpΨ
  refine ⟨Φ, fun z ↦ congrFun hΦp z, fun η hη ↦ hΦη.trans ?_⟩
  -- Pulling back along the orbit projection is injective, so `η` is the reduced form.
  exact SmoothForm.mpullback_injective_of_surjective hp.contMDiff Quotient.mk_surjective
    (fun _ ↦ hp.surjective_mfderiv (by simp) _) (hη₀.trans hη.symm)

variable (h) in
/-- *The reduced spaces of $`\mathbb{C}^{n+1}` by the diagonal circle are $`\mathrm{CP}^n`.* For
$`r > 0`, the Marsden–Weinstein–Meyer reduced space $`\mu^{-1}(-(r^2 / 2) \psi_0) / S^1` of the
circle acting on $`\mathbb{C}^{n+1}` by scalar multiplication, with the atlas of the
Marsden–Weinstein–Meyer theorem, is diffeomorphic to complex projective space $`\mathrm{CP}^n`. The
diffeomorphism sends the orbit of a vector $`z` of length {lean}`r` to the complex line
$`[r^{-1} z]` through it ({forward}`TauCeti.circleReducedSpaceDiffeomorph_mk`), and it carries the
reduced symplectic form to $`\pi r^2` times the Fubini–Study form
({forward}`TauCeti.mpullback_circleReducedSpaceDiffeomorph`).

The hypotheses {lean}`h`, {lean}`hreg` and the freeness instance are those of the atlas: they hold
by {name}`TauCeti.hamiltonianTorusData_circle`,
{name}`TauCeti.differential_surjective_circle_of_apply_eq` and
{name}`TauCeti.isCancelSMul_levelSubMulAction_circle`. -/
def circleReducedSpaceDiffeomorph :
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
          ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
        ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ)), 𝓘(ℝ, Fin n → ℂ)⟯
        ComplexProjectiveSpace n :=
  (exists_reducedSpace_diffeomorph hr hreg hk d).choose

/-- *The reduced space of $`\mathbb{C}^{n+1}`, in coordinates.* The diffeomorphism
$`\mu^{-1}(-(r^2 / 2) \psi_0) / S^1 \cong \mathrm{CP}^n` sends the orbit of a vector {lean}`z` of
the level, of length {lean}`r`, to the complex line $`[r^{-1} z]`. -/
@[simp]
theorem circleReducedSpaceDiffeomorph_mk
    (z : h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    circleReducedSpaceDiffeomorph h hr hreg hk d (Quotient.mk _ z) =
      ComplexProjectiveSpace.mk n ⟨r⁻¹ • (z : EuclideanSpace ℂ (Fin (n + 1))),
        inv_smul_mem_sphere_of_mem_levelSubMulAction_circle hr z.property⟩ :=
  (exists_reducedSpace_diffeomorph hr hreg hk d).choose_spec.1 z

/-- *The inverse of the reduced-space diffeomorphism.* It sends the complex line spanned by a
unit vector {lean}`u` to the orbit of $`r u`. -/
@[simp]
theorem circleReducedSpaceDiffeomorph_symm_mk (u : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    (circleReducedSpaceDiffeomorph h hr hreg hk d).symm (ComplexProjectiveSpace.mk n u) =
      Quotient.mk _ ⟨r • (u : EuclideanSpace ℂ (Fin (n + 1))),
        smul_mem_levelSubMulAction_circle r u⟩ := by
  let := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
  have hu : ComplexProjectiveSpace.mk n u = circleReducedSpaceDiffeomorph h hr hreg hk d
      (Quotient.mk _ ⟨r • (u : EuclideanSpace ℂ (Fin (n + 1))),
        smul_mem_levelSubMulAction_circle r u⟩) := by
    rw [circleReducedSpaceDiffeomorph_mk]
    congr 1
    ext
    simp [smul_smul, inv_mul_cancel₀ hr.ne']
  rw [hu, Diffeomorph.symm_apply_apply]

/-- *Reduction of $`\mathbb{C}^{n+1}` by the diagonal circle: the symplectic forms.* The
diffeomorphism $`\mu^{-1}(-(r^2 / 2) \psi_0) / S^1 \cong \mathrm{CP}^n` pulls $`\pi r^2` times the
Fubini–Study form back to the reduced symplectic form {lean}`η` of the Marsden–Weinstein–Meyer
theorem, the form on the reduced space with $`p^* \eta = i^* \omega` for the orbit projection $`p`
and the inclusion $`i` of the level into $`\mathbb{C}^{n+1}`
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback)}`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`
in {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). So the reduced space is symplectomorphic
to $`(\mathrm{CP}^n, \pi r^2 \omega_{FS})`; at $`r = 1`, to $`(\mathrm{CP}^n, \pi \omega_{FS})`. -/
theorem mpullback_circleReducedSpaceDiffeomorph :
    letI := h.levelSubMulActionChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk
    letI := h.orbitRelQuotientChartedSpace ((-(r ^ 2 / 2)) • imCircleLieAlgebra) hreg hk d
    haveI := h.isManifold_levelSubMulAction hreg hk
    haveI := h.isManifold_orbitRelQuotient hreg hk d
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin k → ℝ))
        (MulAction.orbitRel.Quotient
          ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
            ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
          (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra))),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hk d).contMDiff
          η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hk).contMDiff
          (imInnerSymplecticForm (EuclideanSpace ℂ (Fin (n + 1)))).constSmooth →
      SmoothForm.mpullback (circleReducedSpaceDiffeomorph h hr hreg hk d)
          (circleReducedSpaceDiffeomorph h hr hreg hk d).contMDiff
          ((Real.pi * r ^ 2) • ComplexProjectiveSpace.fubiniStudyForm n) = η :=
  (exists_reducedSpace_diffeomorph hr hreg hk d).choose_spec.2

end ReducedSpace

end TauCeti
