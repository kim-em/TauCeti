/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Action
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.LevelAction
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# The moment map of the diagonal circle action on a complex inner product space

Give a complex inner product space $`E`, such as $`\mathbb{C}^{\iota}` ({name}`EuclideanSpace`
$`\mathbb{C}` $`\iota`), its symplectic form
$`\omega(v, w) = \operatorname{Im} \langle v, w \rangle_{\mathbb{C}}`
({name}`TauCeti.imInnerSymplecticForm`), which in the coordinates $`z_j = q_j + i p_j` of
$`\mathbb{C}^{\iota}` is $`\Sigma_j dq_j \land dp_j`, and let the circle $`S^1` = {name}`Circle`
$`\subseteq \mathbb{C}` act by scalar multiplication, $`g \cdot z = g z`. Write $`\psi_0` for the
functional $`\xi \mapsto \operatorname{Im}(\iota_* \xi)` on the Lie algebra of the circle
({name}`TauCeti.imCircleLieAlgebra`), where $`\iota_* \xi \in \mathbb{C}` is the image of $`\xi`
under the derivative of the inclusion $`\iota : S^1 \to \mathbb{C}`; it takes the value $`1` on the
generator of $`t \mapsto \exp(t i)`.

The circle acts by unitary, hence symplectic, linear maps, and its moment map is

$`\mu(z) = -(\|z\|^2 / 2) \psi_0`

({forward}`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`): it is the moment map of a
Hamiltonian circle action ({forward}`TauCeti.hamiltonianTorusData_circle`), with the conventions
$`d\langle\mu, \xi\rangle = \iota_{\xi_M} \omega` for the fundamental vector field
$`\xi_M(z) = (\iota_* \xi) z`. The circle acts freely away from the origin
({name}`TauCeti.stabilizer_circle_eq_bot_of_ne_zero`), so every value $`-(r^2 / 2) \psi_0` with
$`r \ne 0` is a regular value, its level is the sphere $`\|z\| = |r|`
({forward}`TauCeti.mem_levelSubMulAction_circle_iff`), and the circle acts freely on it
({forward}`TauCeti.isCancelSMul_levelSubMulAction_circle`). For $`E = \mathbb{C}^{n+1}` the reduced
spaces at these values are complex projective spaces, which
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Reduction.ComplexProjectiveSpace`
computes.

## Main results

* {forward}`TauCeti.imInnerSymplecticForm_linearActionMomentMap_circle`,
  {forward}`TauCeti.hamiltonianTorusData_circle`: the diagonal circle action on a complex inner
  product space is Hamiltonian with moment map $`-(\|z\|^2 / 2) \psi_0`.
* {forward}`TauCeti.mem_levelSubMulAction_circle_iff`: the level of $`-(r^2 / 2) \psi_0` is the
  sphere $`\|z\|^2 = r^2`.
* {forward}`TauCeti.differential_surjective_circle_of_apply_eq`,
  {forward}`TauCeti.isCancelSMul_levelSubMulAction_circle`: for $`r \ne 0` the value
  $`-(r^2 / 2) \psi_0` is regular and the circle acts freely on its level.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (symplectic reduction, with the reduction of $`\mathbb{C}^n` by the
  diagonal circle to $`\mathrm{CP}^{n-1}` among its examples).
-/

public section

noncomputable section

open Complex Function Metric
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

namespace TauCeti

/-! ### The moment map of the diagonal circle action -/

section MomentMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- *The moment map of the diagonal circle action.* For the circle acting on a complex inner product
space by scalar multiplication, the quadratic moment map
$`\mu(z)(\xi) = \frac{1}{2} \omega(\xi_V z, z)` of the linear action, for
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, is
$`-(\|z\|^2 / 2) \psi_0`, where $`\psi_0(\xi) = \operatorname{Im}(\iota_* \xi)`. -/
theorem imInnerSymplecticForm_linearActionMomentMap_circle (z : E) :
    (imInnerSymplecticForm E).linearActionMomentMap (𝓡 1) Circle z =
      (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra := by
  ext ξ
  rw [SymplecticForm.linearActionMomentMap_apply, fundamentalLinearMap_circle_apply,
    imInnerSymplecticForm_apply, LinearMap.smul_apply, smul_eq_mul, imCircleLieAlgebra_apply]
  generalize mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = ζ
  -- `⟪ζ z, z⟫ = conj ζ ‖z‖²`, whose imaginary part is `-Im ζ ‖z‖²`.
  rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp [mul_im, ← ofReal_pow]
  ring

variable [FiniteDimensional ℝ E]

/-- *The diagonal circle action is Hamiltonian.* The circle acting on a finite-dimensional complex
inner product space by scalar multiplication is a Hamiltonian circle action for
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`, with moment map
$`z \mapsto -(\|z\|^2 / 2) \psi_0`, where $`\psi_0(\xi) = \operatorname{Im}(\iota_* \xi)`. -/
theorem hamiltonianTorusData_circle :
    (imInnerSymplecticForm E).constSmooth.HamiltonianTorusData
      fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra := by
  have h : (fun z : E ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra) =
      (imInnerSymplecticForm E).linearActionMomentMap (𝓡 1) Circle :=
    funext fun z ↦ (imInnerSymplecticForm_linearActionMomentMap_circle z).symm
  rw [h]
  exact SymplecticForm.hamiltonianTorusData_linearActionMomentMap (I := 𝓡 1) (T := Circle) _
    imInnerSymplecticForm_circle_smul

end MomentMap

/-! ### Regular values and free levels -/

section Level

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  {h : (imInnerSymplecticForm E).constSmooth.IsEquivariantMomentMap
    fun z ↦ (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra}

/-- *The levels of the diagonal circle action are spheres.* A vector lies on the level of
$`-(r^2 / 2) \psi_0` exactly when its squared length is $`r^2`. -/
theorem mem_levelSubMulAction_circle_iff {r : ℝ} {z : E} :
    z ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra) ↔ ‖z‖ ^ 2 = r ^ 2 := by
  rw [h.mem_levelSubMulAction]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by rw [hz]⟩
  have := smul_left_injective ℝ imCircleLieAlgebra_ne_zero hz
  linarith

/-- Every multiple {lean}`r • (u : E)` of a unit vector {lean}`u` lies on the level of
$`-(r^2 / 2) \psi_0`. -/
theorem smul_mem_levelSubMulAction_circle (r : ℝ) (u : sphere (0 : E) 1) :
    r • (u : E) ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra) := by
  rw [mem_levelSubMulAction_circle_iff, norm_smul, norm_eq_of_mem_sphere u, mul_one,
    Real.norm_eq_abs, sq_abs]

/-- For $`r > 0`, a vector {lean}`z` on the level of $`-(r^2 / 2) \psi_0` has length {lean}`r`, so
$`r^{-1} z` is a unit vector. -/
theorem inv_smul_mem_sphere_of_mem_levelSubMulAction_circle {r : ℝ} (hr : 0 < r) {z : E}
    (hz : z ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :
    r⁻¹ • z ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    (pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero).1 (mem_levelSubMulAction_circle_iff.1 hz),
    inv_mul_cancel₀ hr.ne']

/-- For $`r \ne 0`, the level of $`-(r^2 / 2) \psi_0` does not contain the origin. -/
theorem ne_zero_of_mem_levelSubMulAction_circle {r : ℝ} (hr : r ≠ 0) {z : E}
    (hz : z ∈ h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) : z ≠ 0 := by
  rintro rfl
  have := mem_levelSubMulAction_circle_iff.1 hz
  rw [norm_zero] at this
  exact hr (by simpa using this.symm)

/-- *Nonzero vectors are regular points of the moment map.* At every $`z \ne 0` the differential of
the moment map of the diagonal circle action is onto. -/
theorem differential_surjective_circle_of_ne_zero {z : E} (hz : z ≠ 0) :
    Surjective (h.differential z) :=
  h.toIsMomentMap.differential_surjective_of_stabilizer_eq_bot
    ((SymplecticForm.isSymplectic_constSmooth _).isNondegenerate.nondegenerate_bilinFormAt z)
    (stabilizer_circle_eq_bot_of_ne_zero hz)

/-- *Nonzero values are regular values.* For $`r \ne 0`, the differential of the moment map of the
diagonal circle action is onto at every point of the level of $`-(r^2 / 2) \psi_0`. -/
theorem differential_surjective_circle_of_apply_eq {r : ℝ} (hr : r ≠ 0) :
    ∀ z : E, (-(‖z‖ ^ 2 / 2)) • imCircleLieAlgebra = (-(r ^ 2 / 2)) • imCircleLieAlgebra →
      Surjective (h.differential z) := fun _ hz ↦
  differential_surjective_circle_of_ne_zero (h := h)
    (ne_zero_of_mem_levelSubMulAction_circle hr (h.mem_levelSubMulAction.2 hz))

/-- *The circle acts freely on the levels of nonzero values.* For $`r \ne 0` the circle acts freely
on the level of $`-(r^2 / 2) \psi_0`, the sphere of radius $`|r|`. -/
theorem isCancelSMul_levelSubMulAction_circle {r : ℝ} (hr : r ≠ 0) :
    IsCancelSMul
      ((Lie.coadjointRepresentation ℝ (𝓡 1) Circle).stabilizer
        ((-(r ^ 2 / 2)) • imCircleLieAlgebra))
      (h.levelSubMulAction ((-(r ^ 2 / 2)) • imCircleLieAlgebra)) :=
  h.isCancelSMul_levelSubMulAction fun _ hx ↦ stabilizer_circle_eq_bot_of_ne_zero
    (ne_zero_of_mem_levelSubMulAction_circle hr (h.mem_levelSubMulAction.2 hx))

end Level

end TauCeti
