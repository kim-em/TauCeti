/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Covering.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SimplyConnected
public import TauCeti.Topology.Algebra.QuadraticForm.RealSpecialOrthogonal
public import TauCeti.Topology.Homotopy.HomotopyGroup.Covering
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher homotopy groups of $`\operatorname{SO}(n)` through the Spin double cover

The projection $`\operatorname{Spin}(n) \to \operatorname{SO}(n)` from the compact real Spin group
is a covering map ({name}`CliffordAlgebra.isCoveringMap_realCliffordSpinProjectionZero`), so it
identifies the homotopy groups of $`\operatorname{Spin}(n)` and $`\operatorname{SO}(n)` at the
identity in every dimension at least two
({forward}`CliffordAlgebra.realCliffordSpinProjectionZeroHomotopyGroupMulEquiv`). In rank three,
compact $`\operatorname{Spin}(3)` is the unit quaternion sphere $`S^3 \subseteq \mathbb{H}`
({name}`TauCeti.realSpinThreeHomeomorphQuaternionSphere`), so
$`\pi_k(\operatorname{SO}(3), 1) \cong \pi_k(S^3, 1)` for $`k \ge 2`
({forward}`CliffordAlgebra.realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere`). Since $`S^3` is
$`2`-connected, this gives the low-rank value

$`\pi_2(\operatorname{SO}(3)) = 0`

at every basepoint
({forward}`CliffordAlgebra.subsingleton_homotopyGroup_realSpecialOrthogonal_three`). This is the
case $`n = 3` of the torsion of $`\pi_{n - 1}(\operatorname{SO}(n))` for odd $`n`, which enters the
exact sequence
$`\pi_n(\operatorname{SO}(n + 1)) \to \pi_n(S^n) \to \pi_{n - 1}(\operatorname{SO}(n))` of the
fibration $`\operatorname{SO}(n) \to \operatorname{SO}(n + 1) \to S^n`. The same statements are
transported to the matrix group {lean}`Matrix.specialOrthogonalGroup (Fin 3) ℝ`
({forward}`TauCeti.specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere`,
{forward}`TauCeti.subsingleton_homotopyGroup_specialOrthogonalGroup_three`). In degree three the
comparison with $`S^3` gives $`\pi_3(\operatorname{SO}(3)) \cong \mathbb{Z}` at every basepoint
({forward}`TauCeti.specialOrthogonalGroupThreeHomotopyGroupThreeMulEquivInt`), so
$`\operatorname{SO}(3)` is not aspherical
({forward}`TauCeti.not_isAspherical_specialOrthogonalGroup_three`).

## Main definitions

* {forward}`CliffordAlgebra.realCliffordSpinProjectionZeroHomotopyGroupMulEquiv`:
  $`\pi_N(\operatorname{Spin}(n), 1) \simeq_{*} \pi_N(\operatorname{SO}(n), 1)` for
  {forward_lean}`Nat.card N ≥ 2`, induced by the Spin projection.
* {forward}`CliffordAlgebra.realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere`:
  $`\pi_N(\operatorname{SO}(3), 1) \simeq_{*} \pi_N(S^3, 1)` for {forward_lean}`Nat.card N ≥ 2`.
* {forward}`TauCeti.specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere`: the same isomorphism
  for the matrix group $`\operatorname{SO}(3)`.
* {forward}`TauCeti.specialOrthogonalGroupThreeHomotopyGroupThreeMulEquivInt`:
  $`\pi_3(\operatorname{SO}(3), S) \simeq_{*} \mathbb{Z}` for every $`S`, for the matrix group.

## Main results

* {forward}`CliffordAlgebra.subsingleton_homotopyGroup_realSpecialOrthogonal_three`:
  $`\pi_2(\operatorname{SO}(3), g)` is trivial for every $`g`.
* {forward}`TauCeti.subsingleton_homotopyGroup_specialOrthogonalGroup_three`: the same for the
  matrix group.
* {forward}`TauCeti.not_isAspherical_specialOrthogonalGroup_three`: the matrix group
  $`\operatorname{SO}(3)` is not aspherical at any basepoint.

## References

* A. Hatcher, _Algebraic Topology_ (2002), Proposition 4.1 and Section 4.2 (homotopy groups of
  covering spaces and of Lie groups).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, Section 2.
-/

public section

noncomputable section

open Metric
open scoped Quaternion Topology.Homotopy

namespace CliffordAlgebra

open TauCeti

variable {N : Type*} [DecidableEq N] [Nontrivial N]

/-- *The Spin projection is an isomorphism on higher homotopy groups.* Since
$`\operatorname{Spin}(n) \to \operatorname{SO}(n)` is a covering map, it induces
$`\pi_N(\operatorname{Spin}(n), 1) \simeq_{*} \pi_N(\operatorname{SO}(n), 1)` whenever {lean}`N` has
at least two elements, that is, in every dimension at least two. -/
def realCliffordSpinProjectionZeroHomotopyGroupMulEquiv (n : ℕ) [NeZero n] :
    HomotopyGroup N (realCliffordSpinGroupZero n) 1 ≃*
      HomotopyGroup N (QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)) 1 :=
  MulEquiv.ofBijective
    (HomotopyGroup.mapHom (realCliffordSpinProjectionZero n).toContinuousMap
      (map_one (realCliffordSpinProjectionZero n)))
    (HomotopyGroup.map_bijective (isCoveringMap_realCliffordSpinProjectionZero n) _)

/-- The isomorphism of higher homotopy groups is the map induced by the Spin projection. -/
@[simp]
theorem realCliffordSpinProjectionZeroHomotopyGroupMulEquiv_apply (n : ℕ) [NeZero n]
    (a : HomotopyGroup N (realCliffordSpinGroupZero n) 1) :
    realCliffordSpinProjectionZeroHomotopyGroupMulEquiv n a =
      HomotopyGroup.map (realCliffordSpinProjectionZero n).toContinuousMap
        (map_one (realCliffordSpinProjectionZero n)) a :=
  (rfl)

/-- *$`\pi_k(\operatorname{SO}(3)) \cong \pi_k(S^3)` for $`k \ge 2`.* Compact
$`\operatorname{Spin}(3)` is the unit quaternion sphere and double covers $`\operatorname{SO}(3)`,
so the higher homotopy groups of $`\operatorname{SO}(3)` at the identity are those of the
three-sphere $`S^3 \subseteq \mathbb{H}` at $`1`. -/
def realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere :
    HomotopyGroup N (QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0)) 1 ≃*
      HomotopyGroup N (sphere (0 : ℍ[ℝ]) 1) 1 :=
  (realCliffordSpinProjectionZeroHomotopyGroupMulEquiv 3).symm.trans
    (HomotopyGroup.homeomorphMulEquivOfEq realSpinThreeHomeomorphQuaternionSphere
      realSpinThreeHomeomorphQuaternionSphere_one)

/-- The inverse of {name}`realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere` is the map induced
by the Spin projection after the quaternion model of compact $`\operatorname{Spin}(3)`. -/
theorem realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere_symm_apply
    (a : HomotopyGroup N (sphere (0 : ℍ[ℝ]) 1) 1) :
    realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere.symm a =
      HomotopyGroup.map ((realCliffordSpinProjectionZero 3).toContinuousMap.comp
          ⟨realSpinThreeHomeomorphQuaternionSphere.symm,
            realSpinThreeHomeomorphQuaternionSphere.symm.continuous⟩)
        (by simp [realSpinThreeHomeomorphQuaternionSphere_symm_one,
          -realSpinThreeHomeomorphQuaternionSphere_symm_apply]) a := by
  rw [realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, realCliffordSpinProjectionZeroHomotopyGroupMulEquiv_apply,
    HomotopyGroup.homeomorphMulEquivOfEq_symm_apply]
  exact HomotopyGroup.map_comp_apply _ _ _ _ a

/-- *$`\pi_2(\operatorname{SO}(3)) = 0`.* The second homotopy group of the compact rotation group
$`\operatorname{SO}(3)` is trivial at every basepoint, since $`\operatorname{SO}(3)` is double
covered by the three-sphere. -/
theorem subsingleton_homotopyGroup_realSpecialOrthogonal_three {N : Type*} (hN : Nat.card N = 2)
    (g : QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0)) :
    Subsingleton
      (HomotopyGroup N (QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0)) g) := by
  classical
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Subsingleton (HomotopyGroup N (sphere (0 : ℍ[ℝ]) 1) 1) :=
    subsingleton_homotopyGroup_sphere_of_lt (by rw [Quaternion.finrank_eq_four]) (by omega) 1
  have : Subsingleton
      (HomotopyGroup N (QuadraticMap.specialOrthogonalGroup (realCliffordForm 3 0)) 1) :=
    realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere.toEquiv.subsingleton
  exact (HomotopyGroup.homeomorphEquivOfEq (Homeomorph.mulLeft g) (mul_one g)).symm.subsingleton

end CliffordAlgebra

namespace TauCeti

variable {N : Type*} [DecidableEq N] [Nontrivial N]

/-- *$`\pi_k(\operatorname{SO}(3)) \cong \pi_k(S^3)` for $`k \ge 2`, for the matrix group.* The real
special-orthogonal $`3 \times 3` matrices form a topological group isomorphic to the special
orthogonal group of {lean}`realCliffordForm 3 0`, whose higher homotopy groups are computed by
{name}`CliffordAlgebra.realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere`. -/
def specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere :
    HomotopyGroup N (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1 ≃*
      HomotopyGroup N (sphere (0 : ℍ[ℝ]) 1) 1 :=
  (HomotopyGroup.homeomorphMulEquivOfEq
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).toHomeomorph
    (map_one (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3))).trans
    CliffordAlgebra.realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere

/-- The matrix-group isomorphism first passes to the special orthogonal group of
{lean}`realCliffordForm 3 0` through the matrix comparison. -/
theorem specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere_apply
    (a : HomotopyGroup N (Matrix.specialOrthogonalGroup (Fin 3) ℝ) 1) :
    specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere a =
      CliffordAlgebra.realSpecialOrthogonalThreeHomotopyGroupMulEquivSphere
        (HomotopyGroup.map
          (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).toContinuousMap
          (map_one (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3))
          a) :=
  (rfl)

/-- *$`\pi_2(\operatorname{SO}(3)) = 0` for the matrix group.* The second homotopy group of the
group of real special-orthogonal $`3 \times 3` matrices is trivial at every basepoint. -/
theorem subsingleton_homotopyGroup_specialOrthogonalGroup_three {N : Type*} (hN : Nat.card N = 2)
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Subsingleton (HomotopyGroup N (Matrix.specialOrthogonalGroup (Fin 3) ℝ) g) :=
  have := CliffordAlgebra.subsingleton_homotopyGroup_realSpecialOrthogonal_three hN
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3 g)
  (HomotopyGroup.homeomorphEquivOfEq
    (QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm 3).toHomeomorph
    rfl).subsingleton

/-- *$`\pi_3(\operatorname{SO}(3)) \cong \mathbb{Z}` for the matrix group*, at every basepoint:
$`\pi_3(\operatorname{SO}(3)) \cong \pi_3(S^3)` through the double cover of $`\operatorname{SO}(3)`
by $`\operatorname{Spin}(3) \cong S^3`, and $`\pi_3(S^3) \cong \mathbb{Z}`. -/
def specialOrthogonalGroupThreeHomotopyGroupThreeMulEquivInt
    (S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    HomotopyGroup (Fin 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S ≃* Multiplicative ℤ :=
  -- Translate the basepoint to `1`, where the comparison with `S³` is stated.
  (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.mulLeft S) (mul_one S)).symm.trans <|
    specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere.trans <|
      homotopyGroupSphereQuaternionMulEquiv 1

/-- The isomorphism $`\pi_3(\operatorname{SO}(3)) \cong \mathbb{Z}` translates the basepoint to $`1`
by left multiplication, then applies
{name}`TauCeti.specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere` and
{name}`TauCeti.homotopyGroupSphereQuaternionMulEquiv`. -/
theorem specialOrthogonalGroupThreeHomotopyGroupThreeMulEquivInt_apply
    (S : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a : HomotopyGroup (Fin 3) (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S) :
    specialOrthogonalGroupThreeHomotopyGroupThreeMulEquivInt S a =
      homotopyGroupSphereQuaternionMulEquiv 1
        (specialOrthogonalGroupThreeHomotopyGroupMulEquivSphere
          ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.mulLeft S) (mul_one S)).symm a)) :=
  (rfl)

/-- *$`\operatorname{SO}(3)` is not aspherical*, at any basepoint, since
$`\pi_3(\operatorname{SO}(3)) \cong \mathbb{Z}` is nontrivial. -/
theorem not_isAspherical_specialOrthogonalGroup_three
    (S : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ¬IsAspherical (Matrix.specialOrthogonalGroup (Fin 3) ℝ) S := fun hS ↦ by
  have := hS.subsingleton_homotopyGroup 1
  exact not_subsingleton (Multiplicative ℤ)
    (specialOrthogonalGroupThreeHomotopyGroupThreeMulEquivInt S).symm.toEquiv.subsingleton

end TauCeti
