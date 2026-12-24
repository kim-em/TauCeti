/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Coordinates
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Rotation
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.Naturality
public import TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ReducedSpace
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# The reduced spaces of planar central forces

Identify the configuration plane with $`\mathbb{C}`, so that the phase space of a planar particle
kept away from the centre of force is the punctured phase space
$`M = \{(q, p) \in \mathbb{C} \times \mathbb{C} \mid q \ne 0\}`
({lean}`TauCeti.puncturedPhaseSpace ℂ`) with the restriction $`\sigma` of the standard symplectic
form $`\omega_0 = dq_1 \land dp_1 + dq_2 \land dp_2`. The circle acts on it by rotating positions
and momenta, and this action is Hamiltonian with moment map $`\mu(x) = L(x) \psi_0`, where
$`L = q_1 p_2 - q_2 p_1` is the angular momentum and
$`\psi_0(\xi) = \operatorname{Im}(\iota_*(\xi))` for the inclusion
$`\iota : \operatorname{Circle} \to \mathbb{C}` ({name}`TauCeti.imCircleLieAlgebra`,
{name}`TauCeti.hamiltonianTorusData_angularMomentum_puncturedPhaseSpace`). This file computes its
Marsden–Weinstein–Meyer reduced spaces.

The rotations act freely and properly on $`M`
({name}`TauCeti.stabilizer_circle_puncturedPhaseSpace_eq_bot`), so every value of $`\mu` is regular
({forward}`TauCeti.differential_surjective_angularMomentum_puncturedPhaseSpace`), and the level of
$`\mathcal{l} \psi_0` is the level $`L = \mathcal{l}` of the angular momentum
({forward}`TauCeti.mem_levelSubMulAction_angularMomentum_iff`). For every real $`\mathcal{l}`,
including $`\mathcal{l} = 0`, the reduced space $`\mu^{-1}(\mathcal{l} \psi_0) / S^1` of the
Marsden–Weinstein–Meyer theorem is the cotangent bundle
$`T\cdot(0, \infty) = (0, \infty) \times \mathbb{R}` of the radial half-line
({forward}`TauCeti.radialPhaseSpace`), with coordinates $`(r, p_r)` and symplectic form
$`dr \land dp_r`:

* the orbit of a state $`(q, p)` of angular momentum $`\mathcal{l}` is sent to its radius and radial
  momentum $`(\|q\|, \langle q, p \rangle / \|q\|)` ({name}`TauCeti.radialProjection`) by a
  diffeomorphism ({forward}`TauCeti.angularMomentumReducedSpaceDiffeomorph`,
  {forward}`TauCeti.coe_angularMomentumReducedSpaceDiffeomorph_mk`);
* this diffeomorphism pulls $`dr \land dp_r` back to the reduced symplectic form
  ({forward}`TauCeti.mpullback_angularMomentumReducedSpaceDiffeomorph`);
* a central-force Hamiltonian $`H = \|p\|^2 / (2m) + U(\|q\|)` descends to the reduced Hamiltonian
  $`H_{\mathcal{l}}(r, p_r) = p_r^2 / (2m) + U_{\mathcal{l}}(r)`, with the effective potential
  $`U_{\mathcal{l}}(r) = \mathcal{l}^2 / (2 m r^2) + U(r)`
  ({forward}`TauCeti.centralForceHamiltonian_effectivePotential_angularMomentumReducedSpaceDiffeomorph_mk`).

The diffeomorphism is obtained from the recognition of reduced spaces
({name}`TauCeti.SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq`). It has two inputs.

* *The fibres.* Two states with the same radius, radial momentum and angular momentum differ by a
  rotation, and conversely ({name}`TauCeti.exists_circle_smul_eq_iff`):
  $`\operatorname{conj}(q) \cdot p` has real part $`\langle q, p \rangle` and imaginary part $`L`,
  so the rotation by $`q / q'` carries $`(q', p')` to $`(q, p)`.
* *The forms.* Along any smooth map $`f` into the punctured phase space of an inner product plane on
  which the angular momentum is constant, $`f^* \omega_0 = (r, p_r)^* (dr \land dp_r)`
  ({name}`TauCeti.mpullback_stdSymplecticForm_of_angularMomentum_eq`): in the global polar canonical
  coordinates $`(r, p_r, \theta, L)` of {name}`TauCeti.polarCanonicalDiffeomorph`, the standard form
  is $`dr \land dp_r + d\theta \land dL`, and $`dL` pulls back to zero.

The statements take as arguments the data $`h`, $`\mathit{hreg}`, $`\mathit{hn}` and $`d` from which
the Marsden–Weinstein–Meyer theorem builds the atlases of the level and of the reduced space; $`h`
and $`\mathit{hreg}` hold by
{name}`TauCeti.hamiltonianTorusData_angularMomentum_puncturedPhaseSpace` and
{forward}`TauCeti.differential_surjective_angularMomentum_puncturedPhaseSpace`.

## Main definitions

* {forward}`TauCeti.radialPhaseSpace`: the phase space $`(0, \infty) \times \mathbb{R}` of the
  radial motion.
* {forward}`TauCeti.angularMomentumReducedSpaceDiffeomorph`: the diffeomorphism from the reduced
  space at angular momentum $`\mathcal{l}` onto $`(0, \infty) \times \mathbb{R}`.

## Main results

* {forward}`TauCeti.mpullback_angularMomentumReducedSpaceDiffeomorph`: the reduced space at angular
  momentum $`\mathcal{l}` is symplectomorphic to $`(T\cdot(0, \infty), dr \land dp_r)`.
* {forward}`TauCeti.centralForceHamiltonian_effectivePotential_angularMomentumReducedSpaceDiffeomorph_mk`:
  the reduced Hamiltonian is $`p_r^2 / (2m) + U_{\mathcal{l}}(r)`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 8 (the reduction of a central field to the radial
  motion in the effective potential).
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Chapter 1.7 and Chapter 11 (the rotational momentum map and the
  reduction of planar central-force problems).
-/

public section

noncomputable section

open Complex Function Module Real
open scoped Manifold InnerProductSpace ComplexConjugate ContDiff

namespace TauCeti

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local instance centralForceReducedSpaceTwoPiPos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

local notation "𝕄" => puncturedPhaseSpace ℂ

/-! ### The phase space of the radial motion -/

/-- The phase space $`T\cdot(0, \infty) = (0, \infty) \times \mathbb{R}` of the radial motion, with
coordinates $`(r, p_r)`: an open subset of $`\mathbb{R} \times \mathbb{R}`. Its area form
$`dr \land dp_r` is the pullback of {lean}`stdSymplecticForm (V := ℝ)` along {name}`Subtype.val`, in
the statements that use it. -/
def radialPhaseSpace : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{x | 0 < x.1}, isOpen_lt continuous_const continuous_fst⟩

@[simp]
theorem mem_radialPhaseSpace {x : ℝ × ℝ} : x ∈ radialPhaseSpace ↔ 0 < x.1 :=
  Iff.rfl

/-! ### The levels of the rotational moment map -/

/-- The standard symplectic form of the punctured planar phase space. -/
local notation "σL" => SmoothForm.mpullback (Subtype.val : 𝕄 → ℂ × ℂ) contMDiff_subtypeVal
  (SymplecticForm.constSmooth (stdSymplecticForm (V := ℂ)))

/-- The rotational moment map. -/
local notation "μL" => fun x : 𝕄 ↦ angularMomentum 1 I (x : ℂ × ℂ) • imCircleLieAlgebra

private theorem isSymplectic_σL : SmoothTwoForm.IsSymplectic (σL) :=
  SmoothTwoForm.IsSymplectic.mpullback_subtype_val (SymplecticForm.isSymplectic_constSmooth _) _

/-- *Every value of the rotational moment map is regular.* Since the rotations act freely on the
punctured planar phase space, the differential of the moment map $`x \mapsto L(x) \psi_0` is onto at
every point. -/
theorem differential_surjective_angularMomentum_puncturedPhaseSpace
    (h : SmoothTwoForm.IsEquivariantMomentMap (σL) μL) (x : 𝕄) :
    Surjective (h.differential x) :=
  h.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot
    (isSymplectic_σL.isNondegenerate.nondegenerate_bilinFormAt x)
    (stabilizer_circle_puncturedPhaseSpace_eq_bot x)

/-- The rotations act freely on every level of the rotational moment map. -/
instance (h : SmoothTwoForm.IsEquivariantMomentMap (σL) μL)
    (c : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle)) :
    IsCancelSMul ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer c)
      (h.levelSubMulAction c) :=
  h.isCancelSMul_levelSubMulAction fun x _ ↦ stabilizer_circle_puncturedPhaseSpace_eq_bot x

/-- *The levels of the rotational moment map are the levels of the angular momentum.* A state of the
punctured planar phase space lies on the level of $`\mathcal{l} \psi_0` exactly when its angular
momentum is {lean}`ℓ`. -/
theorem mem_levelSubMulAction_angularMomentum_iff
    {h : SmoothTwoForm.IsEquivariantMomentMap (σL) μL} {ℓ : ℝ} {x : 𝕄} :
    x ∈ h.levelSubMulAction (ℓ • imCircleLieAlgebra) ↔ angularMomentum 1 I (x : ℂ × ℂ) = ℓ := by
  rw [h.mem_levelSubMulAction]
  exact ⟨fun hx ↦ smul_left_injective ℝ imCircleLieAlgebra_ne_zero hx, fun hx ↦ by rw [hx]⟩

/-! ### The reduced spaces -/

section ReducedSpace

variable {ℓ : ℝ} {h : SmoothTwoForm.IsEquivariantMomentMap (σL) μL}
  (hreg : ∀ x : 𝕄, angularMomentum 1 I (x : ℂ × ℂ) • imCircleLieAlgebra = ℓ • imCircleLieAlgebra →
    Surjective (h.differential x))
  {n : ℕ} (hn : finrank ℝ (ℂ × ℂ) - finrank ℝ (GroupLieAlgebra (𝓡 1) Circle) = n)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (d : Lie.EmbeddedLieSubgroupData (𝓡 1)
    ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer (ℓ • imCircleLieAlgebra)) F)

/-- The radius and radial momentum of a state on the level of $`\mathcal{l} \psi_0`. -/
private def levelRadialProjection (z : h.levelSubMulAction (ℓ • imCircleLieAlgebra)) :
    radialPhaseSpace :=
  ⟨radialProjection ((z : 𝕄) : ℂ × ℂ), by
    rw [mem_radialPhaseSpace, radialProjection_fst]
    exact norm_pos_iff.2 (mem_puncturedPhaseSpace.1 (z : 𝕄).property)⟩

/-- Every point $`(r, p_r)` with $`r > 0` is the radius and radial momentum of the state
$`(r, p_r + (\mathcal{l} / r) i)` of angular momentum {lean}`ℓ`. -/
private theorem levelRadialProjection_surjective :
    Surjective (levelRadialProjection (ℓ := ℓ) (h := h)) := by
  rintro ⟨⟨r, s⟩, hr⟩
  rw [mem_radialPhaseSpace] at hr
  let x : 𝕄 := ⟨((r : ℂ), (s : ℂ) + ((ℓ / r : ℝ) : ℂ) * I),
    mem_puncturedPhaseSpace.2 (ofReal_ne_zero.2 hr.ne')⟩
  have hx : angularMomentum 1 I (x : ℂ × ℂ) = ℓ := by
    rw [angularMomentum_one_I]
    simp only [conj_ofReal, mul_im, ofReal_re, add_im, ofReal_im, I_im, I_re, add_re, mul_re]
    field_simp
    ring
  refine ⟨⟨x, mem_levelSubMulAction_angularMomentum_iff.2 hx⟩, Subtype.ext ?_⟩
  simp only [levelRadialProjection, radialProjection_apply, x, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, Prod.mk.injEq, true_and]
  simp only [Complex.inner, conj_ofReal, mul_re, ofReal_re, add_re, ofReal_im, mul_im, I_re,
    I_im, add_im]
  field_simp
  ring

/-- Two states on the level have the same radius and radial momentum exactly when they lie in the
same orbit. -/
private theorem levelRadialProjection_eq_iff (z z' : h.levelSubMulAction (ℓ • imCircleLieAlgebra)) :
    levelRadialProjection z = levelRadialProjection z' ↔
      (Quotient.mk _ z : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer (ℓ • imCircleLieAlgebra))
        (h.levelSubMulAction (ℓ • imCircleLieAlgebra))) = Quotient.mk _ z' := by
  have hL (z : h.levelSubMulAction (ℓ • imCircleLieAlgebra)) :
      angularMomentum 1 I ((z : 𝕄) : ℂ × ℂ) = ℓ :=
    mem_levelSubMulAction_angularMomentum_iff.1 z.property
  rw [Quotient.eq, h.orbitRel_levelSubMulAction_iff, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff, exists_circle_smul_eq_iff, hL, hL, levelRadialProjection,
    levelRadialProjection, Subtype.mk.injEq]
  exact (and_iff_left rfl).symm

include hreg hn d in
/-- The reduced space at angular momentum {lean}`ℓ` is recognized as
$`(T\cdot(0, \infty), dr \land dp_r)` through the radius and the radial momentum. -/
private theorem exists_reducedSpace_diffeomorph :
    letI := h.levelSubMulActionChartedSpace (ℓ • imCircleLieAlgebra) hreg hn
    letI := h.orbitRelQuotientChartedSpace (ℓ • imCircleLieAlgebra) hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∃ Φ : MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer (ℓ • imCircleLieAlgebra))
        (h.levelSubMulAction (ℓ • imCircleLieAlgebra))
        ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)), 𝓘(ℝ, ℝ × ℝ)⟯ radialPhaseSpace,
      (∀ z, Φ (Quotient.mk _ z) = levelRadialProjection z) ∧
      ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
          (MulAction.orbitRel.Quotient
            ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer (ℓ • imCircleLieAlgebra))
            (h.levelSubMulAction (ℓ • imCircleLieAlgebra))),
        SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
            η =
          SmoothForm.mpullback Subtype.val
            (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (σL) →
        SmoothForm.mpullback Φ Φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : radialPhaseSpace → ℝ × ℝ) contMDiff_subtypeVal
            (SymplecticForm.constSmooth (stdSymplecticForm (V := ℝ)))) = η := by
  let := h.levelSubMulActionChartedSpace (ℓ • imCircleLieAlgebra) hreg hn
  have := h.isManifold_levelSubMulAction hreg hn
  let := h.orbitRelQuotientChartedSpace (ℓ • imCircleLieAlgebra) hreg hn d
  have := h.isManifold_orbitRelQuotient hreg hn d
  have hι := (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff
  have hp := h.isSubmersion_quotientMk_levelSubMulAction hreg hn d
  obtain ⟨η₀, ⟨hη₀s, hη₀⟩, -⟩ :=
    h.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback hreg hn d isSymplectic_σL
      hamiltonianTorusData_angularMomentum_puncturedPhaseSpace.mpullback_smul
  have hΨ : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (levelRadialProjection (ℓ := ℓ) (h := h)) :=
    (ContMDiff.subtypeVal_comp_iff radialPhaseSpace _).1
      (contMDiff_radialProjection_comp_subtypeVal.comp hι)
  -- Along the level, `σ` is `dr ∧ dp_r`.
  have hpΨ : SmoothForm.mpullback _ hΨ
      (SmoothForm.mpullback (Subtype.val : radialPhaseSpace → ℝ × ℝ) contMDiff_subtypeVal
        (SymplecticForm.constSmooth (stdSymplecticForm (V := ℝ)))) =
      SmoothForm.mpullback _ hp.contMDiff η₀ := by
    rw [hη₀, SmoothForm.mpullback_mpullback,
      mpullback_stdSymplecticForm_of_angularMomentum_eq Complex.orthonormalBasisOneI hι
        fun z ↦ by simpa [Complex.coe_orthonormalBasisOneI] using
          mem_levelSubMulAction_angularMomentum_iff.1 z.property]
    -- Both sides pull back along `z ↦ radialProjection z`, through `radialPhaseSpace` or not.
    exact SmoothForm.mpullback_congr _ _ rfl _
  -- The reduced space has dimension `4 - 1 - 1 = 2`.
  obtain ⟨z₀⟩ : Nonempty (h.levelSubMulAction (ℓ • imCircleLieAlgebra)) :=
    (levelRadialProjection_surjective ⟨(1, 0), by simp⟩).nonempty
  have hdim : finrank ℝ (ProperSMul.QuotientModelSpace F (Fin n → ℝ)) = finrank ℝ (ℝ × ℝ) := by
    have := h.finrank_quotientModelSpace_add_finrank_add_finrank_lieAnnihilator hreg hn d
      isSymplectic_σL.isNondegenerate z₀
    -- The circle is commutative, so it fixes every functional on its Lie algebra.
    rw [lieAnnihilator_eq_top, LieSubalgebra.topEquiv.toLinearEquiv.finrank_eq] at this
    simp at this ⊢
    omega
  obtain ⟨Φ, hΦp, hΦη⟩ := SmoothTwoForm.exists_diffeomorph_comp_eq_and_mpullback_eq hp
    Quotient.mk_surjective hη₀s.isNondegenerate hΨ levelRadialProjection_surjective
    (fun z z' ↦ levelRadialProjection_eq_iff z z') hdim hpΨ
  refine ⟨Φ, fun z ↦ congrFun hΦp z, fun η hη ↦ hΦη.trans ?_⟩
  -- Pulling back along the orbit projection is injective, so `η` is the reduced form.
  exact SmoothForm.mpullback_injective_of_surjective hp.contMDiff Quotient.mk_surjective
    (fun _ ↦ hp.surjective_mfderiv (by simp) _) (hη₀.trans hη.symm)

variable (h) in
/-- *The reduced space of planar central forces at angular momentum {lean}`ℓ`.* For every real
{lean}`ℓ`, the Marsden–Weinstein–Meyer reduced space $`\mu^{-1}(\mathcal{l} \psi_0) / S^1` of the
rotations of the punctured planar phase space, with the atlas of the Marsden–Weinstein–Meyer
theorem, is diffeomorphic to the phase space $`(0, \infty) \times \mathbb{R}` of the radial motion.
The diffeomorphism sends the orbit of a state $`(q, p)` of angular momentum {lean}`ℓ` to its radius
and radial momentum $`(\|q\|, \langle q, p \rangle / \|q\|)`
({forward}`TauCeti.coe_angularMomentumReducedSpaceDiffeomorph_mk`), and it carries the reduced
symplectic form to $`dr \land dp_r`
({forward}`TauCeti.mpullback_angularMomentumReducedSpaceDiffeomorph`).

The hypotheses {lean}`h` and {lean}`hreg` are those of the atlas: they hold by
{name}`TauCeti.hamiltonianTorusData_angularMomentum_puncturedPhaseSpace` and
{name}`TauCeti.differential_surjective_angularMomentum_puncturedPhaseSpace`. -/
def angularMomentumReducedSpaceDiffeomorph :
    letI := h.orbitRelQuotientChartedSpace (ℓ • imCircleLieAlgebra) hreg hn d
    MulAction.orbitRel.Quotient
        ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer (ℓ • imCircleLieAlgebra))
        (h.levelSubMulAction (ℓ • imCircleLieAlgebra))
        ≃ₘ⟮𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ)), 𝓘(ℝ, ℝ × ℝ)⟯ radialPhaseSpace :=
  (exists_reducedSpace_diffeomorph hreg hn d).choose

/-- *The reduced space at angular momentum {lean}`ℓ`, in coordinates.* The diffeomorphism
$`\mu^{-1}(\mathcal{l} \psi_0) / S^1 \cong (0, \infty) \times \mathbb{R}` sends the orbit of a state
$`(q, p)` of angular momentum {lean}`ℓ` to its radius and radial momentum
$`(\|q\|, \langle q, p \rangle / \|q\|)`. -/
theorem coe_angularMomentumReducedSpaceDiffeomorph_mk
    (z : h.levelSubMulAction (ℓ • imCircleLieAlgebra)) :
    letI := h.orbitRelQuotientChartedSpace (ℓ • imCircleLieAlgebra) hreg hn d
    (angularMomentumReducedSpaceDiffeomorph h hreg hn d (Quotient.mk _ z) : ℝ × ℝ) =
      radialProjection ((z : 𝕄) : ℂ × ℂ) :=
  congrArg Subtype.val ((exists_reducedSpace_diffeomorph hreg hn d).choose_spec.1 z)

/-- *Reduction of planar central forces: the symplectic forms.* The diffeomorphism
$`\mu^{-1}(\mathcal{l} \psi_0) / S^1 \cong (0, \infty) \times \mathbb{R}` pulls the area form
$`dr \land dp_r` back to the reduced symplectic form {lean}`η` of the Marsden–Weinstein–Meyer
theorem, the form on the reduced space with $`\pi^* \eta = i^* \sigma` for the orbit projection
$`\pi` and the inclusion $`i` of the level into the punctured phase space
({name (full := TauCeti.SmoothTwoForm.IsEquivariantMomentMap.existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback)}`existsUnique_isSymplectic_mpullback_quotientMk_eq_mpullback`
in {name}`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). So the reduced space is symplectomorphic
to the cotangent bundle $`(T\cdot(0, \infty), dr \land dp_r)` of the radial half-line. -/
theorem mpullback_angularMomentumReducedSpaceDiffeomorph :
    letI := h.levelSubMulActionChartedSpace (ℓ • imCircleLieAlgebra) hreg hn
    letI := h.orbitRelQuotientChartedSpace (ℓ • imCircleLieAlgebra) hreg hn d
    haveI := h.isManifold_levelSubMulAction hreg hn
    haveI := h.isManifold_orbitRelQuotient hreg hn d
    ∀ η : SmoothTwoForm 𝓘(ℝ, ProperSMul.QuotientModelSpace F (Fin n → ℝ))
        (MulAction.orbitRel.Quotient
          ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer (ℓ • imCircleLieAlgebra))
          (h.levelSubMulAction (ℓ • imCircleLieAlgebra))),
      SmoothForm.mpullback _ (h.isSubmersion_quotientMk_levelSubMulAction hreg hn d).contMDiff
          η =
        SmoothForm.mpullback Subtype.val
          (h.isSmoothEmbedding_coe_levelSubMulAction hreg hn).contMDiff (σL) →
      SmoothForm.mpullback (angularMomentumReducedSpaceDiffeomorph h hreg hn d)
          (angularMomentumReducedSpaceDiffeomorph h hreg hn d).contMDiff
          (SmoothForm.mpullback (Subtype.val : radialPhaseSpace → ℝ × ℝ) contMDiff_subtypeVal
            (SymplecticForm.constSmooth (stdSymplecticForm (V := ℝ)))) = η :=
  (exists_reducedSpace_diffeomorph hreg hn d).choose_spec.2

/-- *Reduction of planar central forces: the reduced Hamiltonian.* On the level of angular momentum
{lean}`ℓ`, a central-force Hamiltonian $`H = \|p\|^2 / (2m) + U(\|q\|)` is the reduced Hamiltonian
$`H_{\mathcal{l}}(r, p_r) = p_r^2 / (2m) + U_{\mathcal{l}}(r)` of the image of the orbit in
$`(0, \infty) \times \mathbb{R}`, with the effective potential
$`U_{\mathcal{l}}(r) = \mathcal{l}^2 / (2 m r^2) + U(r)`. -/
theorem centralForceHamiltonian_effectivePotential_angularMomentumReducedSpaceDiffeomorph_mk
    (m : ℝ) (U : ℝ → ℝ) (z : h.levelSubMulAction (ℓ • imCircleLieAlgebra)) :
    letI := h.orbitRelQuotientChartedSpace (ℓ • imCircleLieAlgebra) hreg hn d
    centralForceHamiltonian m (effectivePotential m ℓ U)
        (angularMomentumReducedSpaceDiffeomorph h hreg hn d (Quotient.mk _ z) : ℝ × ℝ) =
      centralForceHamiltonian m U ((z : 𝕄) : ℂ × ℂ) := by
  rw [coe_angularMomentumReducedSpaceDiffeomorph_mk]
  refine centralForceHamiltonian_radialProjection (mem_puncturedPhaseSpace.1 (z : 𝕄).property) ?_
  rw [← sq_angularMomentum Complex.orthonormalBasisOneI]
  simp [Complex.coe_orthonormalBasisOneI, mem_levelSubMulAction_angularMomentum_iff.1 z.property]

end ReducedSpace

end TauCeti
