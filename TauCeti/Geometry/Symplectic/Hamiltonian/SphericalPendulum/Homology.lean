/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Homology
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.PeriodLattice

import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.Fibration
import scripts.DocRoles

set_option doc.verso true

/-!
# The first homology of the Liouville tori of the spherical pendulum

The energy $`H` and the vertical angular momentum $`J` of the spherical pendulum generate an action
of $`\mathbb{R}^2` on the phase space $`T\cdot S^2` ({name}`TauCeti.sphericalPendulumFlowAction`).
Let $`(h, j)` be a value with $`j \ne 0` strictly above the curve of relative equilibria
({name}`TauCeti.sphericalPendulumTurningPointDomain`), and let $`L` be the connected component of a
state $`x` in its level $`F^{-1}(F x)` for {forward_lean}`F = ![H, J]`. The fibres of $`F` are
connected ({name}`TauCeti.isConnected_sphericalPendulumPhaseSpace_inter_preimage_singleton`), so
$`L` is the whole fibre over $`(h, j)`. Every point of $`L` is a regular point of $`F`
({name}`TauCeti.isRegularPoint_sphericalPendulumEnergyMomentumMapVec`), so $`L` is a Liouville
torus, and its first integral homology is the stabilizer of $`x`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`). That stabilizer is
free on $`(T(h, j), -\Theta(h, j))` and $`(0, 2\pi)`
({name}`TauCeti.sphericalPendulumStabilizerBasis`), for the period $`T` of the height and the
rotation angle $`\Theta`. Hence $`H_1(L; \mathbb{Z})` is free on the classes of two loops through
$`x` ({forward}`TauCeti.sphericalPendulumFirstHomologyBasis`):

* $`\gamma_2`, the period loop $`t \mapsto (t T, -t \Theta) \cdot x` of $`(T, -\Theta)`;
* $`\gamma_J`, the period loop $`t \mapsto (0, 2\pi t) \cdot x` of $`(0, 2\pi)`: one full turn of
  the rotation flow about the vertical axis.

The class of a loop $`t \mapsto \Gamma(t) \cdot x` depends only on the displacement
$`\Gamma(1) - \Gamma(0)` of the path $`\Gamma` in $`\mathbb{R}^2`
({name}`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass`). So
$`\gamma_2` has the class of the loop that follows the energy flow for the time $`T` of one
oscillation of the height and then the rotation flow backwards through the angle $`\Theta` swept
meanwhile.

These are the cycles of the classical description of the monodromy of the spherical pendulum. In the
period lattice, transport around the focus–focus value $`(1, 0)` fixes $`(0, 2\pi)` and sends
$`(T, -\Theta)` to $`(T, -\Theta) + (0, 2\pi)`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.LinearMonodromy")}`TauCeti.latticeMonodromy_sphericalPendulum_rotation`,
{name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.LinearMonodromy")}`TauCeti.latticeMonodromy_sphericalPendulum_period`).

## Main results

* {forward}`TauCeti.sphericalPendulumFirstHomologyBasis`: the basis $`([\gamma_2], [\gamma_J])` of
  $`H_1(L; \mathbb{Z})`.
* {forward}`TauCeti.sphericalPendulumFirstHomologyBasis_zero`,
  {forward}`TauCeti.sphericalPendulumFirstHomologyBasis_one`: its two vectors are the classes of the
  period loops of $`(T, -\Theta)` and $`(0, 2\pi)`.

## References

* R. H. Cushman and L. M. Bates, _Global Aspects of Classical Integrable Systems_, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum and its monodromy).
* K. Efstathiou, A. Giacobbe, P. Mardešić and D. Sugny, *Rotation forms and local Hamiltonian
  monodromy*, arXiv:1608.01579, Section III (the cycles $`\gamma_J` and $`\gamma_2`).
-/

public section

noncomputable section

open Set Module Real TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

/-- Every point of the connected component of a state over a value $`(h, j)` with $`j \ne 0` above
the curve of relative equilibria, in its level of {forward_lean}`![H, J]`, is a regular point of
{forward_lean}`![H, J]`. -/
private theorem isRegularPoint_of_mem_connectedComponentIn {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    ∀ y ∈ connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x,
      IsRegularPoint 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) sphericalPendulumEnergyMomentumMapVec y := by
  intro y hy
  refine isRegularPoint_sphericalPendulumEnergyMomentumMapVec hc ?_
  -- `y` has the same value of `![H, J]` as `x`, hence the same value of `(H, J)`.
  have hyx : sphericalPendulumEnergyMomentumMapVec y = sphericalPendulumEnergyMomentumMapVec x :=
    connectedComponentIn_subset _ _ hy
  rw [← hx]
  exact ((sphericalPendulumEnergyMomentumMapVec_eq_iff y _).1 hyx).trans
    ((sphericalPendulumEnergyMomentumMapVec_eq_iff x _).1 rfl).symm

/-- The phase space $`T\cdot S^2` of the spherical pendulum has dimension $`2 \cdot 2`. -/
private theorem two_mul_card_eq_finrank :
    2 * Fintype.card (Fin 2) = finrank ℝ (Fin 4 → ℝ) := by
  simp

/-- *The first homology of a Liouville torus of the spherical pendulum.* Let $`(h, j)` with
$`j \ne 0` lie strictly above the curve of relative equilibria, and let $`L` be the connected
component of a state {lean}`x` over $`(h, j)` in its level of {forward_lean}`![H, J]`, which is the
whole fibre over $`(h, j)`. Then $`H_1(L; \mathbb{Z})` is free with basis the classes of the period
loops of $`(T(h, j), -\Theta(h, j))` and of $`(0, 2\pi)`
({forward}`TauCeti.sphericalPendulumFirstHomologyBasis_zero`,
{forward}`TauCeti.sphericalPendulumFirstHomologyBasis_one`). -/
def sphericalPendulumFirstHomologyBasis {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    Basis (Fin 2) ℤ (((singularChains ℤ).obj (TopCat.of (connectedComponentIn
      (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x})
        x))).homology 1) :=
  (sphericalPendulumStabilizerBasis hc hx).map
    (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowFirstHomologyEquiv
      isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
      isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
      isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec
      two_mul_card_eq_finrank (isRegularPoint_of_mem_connectedComponentIn hc hx)).symm

/-- The basis vectors of {name}`sphericalPendulumFirstHomologyBasis` are the classes of the period
loops of the basis vectors $`(T, -\Theta)` and $`(0, 2\pi)` of the stabilizer. -/
private theorem sphericalPendulumFirstHomologyBasis_apply {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) (i : Fin 2) :
    sphericalPendulumFirstHomologyBasis hc hx i =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x))
        (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowPeriodLoop
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
          isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec x
          (sphericalPendulumStabilizerBasis hc hx i))) := by
  rw [sphericalPendulumFirstHomologyBasis, Basis.map_apply]
  exact SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_symm_apply _ _ _ _ _ _ _

/-- The first vector of {name}`sphericalPendulumFirstHomologyBasis` is the class of $`\gamma_2`, the
period loop $`t \mapsto (t T, -t \Theta) \cdot x` of $`(T(h, j), -\Theta(h, j))`. -/
theorem sphericalPendulumFirstHomologyBasis_zero {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    sphericalPendulumFirstHomologyBasis hc hx 0 =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x))
        (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowPeriodLoop
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
          isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec x
          ⟨_, mem_hamiltonianFlowStabilizer_sphericalPendulum_period hc hx⟩)) := by
  rw [sphericalPendulumFirstHomologyBasis_apply, sphericalPendulumStabilizerBasis_zero]

/-- The second vector of {name}`sphericalPendulumFirstHomologyBasis` is the class of $`\gamma_J`,
the period loop $`t \mapsto (0, 2\pi t) \cdot x` of $`(0, 2\pi)`: one full turn about the vertical
axis. -/
theorem sphericalPendulumFirstHomologyBasis_one {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {x : sphericalPendulumPhaseSpace}
    (hx : sphericalPendulumEnergyMomentumMap x = (h, j)) :
    sphericalPendulumFirstHomologyBasis hc hx 1 =
      H₁AddEquivHomology ℤ _ (loopClass ℤ (X := TopCat.of (connectedComponentIn
        (sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x}) x))
        (isSymplectic_sphericalPendulumSymplecticForm.hamiltonianFlowPeriodLoop
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff
          isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.poissonBracket_eq_zero
          isCompleteVectorField_hamiltonianVectorField_sphericalPendulumEnergyMomentumMapVec x
          ⟨_, mem_hamiltonianFlowStabilizer_sphericalPendulum_rotation x⟩)) := by
  rw [sphericalPendulumFirstHomologyBasis_apply, sphericalPendulumStabilizerBasis_one]

end TauCeti
