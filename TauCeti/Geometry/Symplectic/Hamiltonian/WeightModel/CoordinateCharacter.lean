/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.WeightModel.Orbit
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import TauCeti.Algebra.AddCircle
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate characters of the rotation torus

The torus $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}` acts on $`\mathbb{C}^{\iota}` by the rotations
$`z_j \mapsto \exp(-i \theta_j) z_j` ({name}`TauCeti.torusRotation`). It therefore acts on the
complex coordinate $`z_j = q_j + i p_j` (the $`j`-th coordinate of
{name}`TauCeti.complexEuclideanEquivRealProd`) through the *coordinate character*
$`\theta \mapsto \exp(-i \theta_j)` ({forward}`TauCeti.torusCoordinateCharacter`,
{forward}`TauCeti.complexEuclideanEquivRealProd_symm_torusRotation_apply`).

## Main definitions

* {forward_lean}`TauCeti.torusCoordinateCharacter j`: the character
  $`\theta \mapsto \exp(-i \theta_j)` of $`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`.

## Main results

* {forward}`TauCeti.complexEuclideanEquivRealProd_symm_torusRotation_apply`:
  $`(\exp(-i \theta) z)_j = \exp(-i \theta_j) z_j`.
-/

public section

noncomputable section

open Real

namespace TauCeti

variable {ι : Type*}

/-- The *coordinate character* $`\theta \mapsto \exp(-i \theta_j)` of the torus
$`(\mathbb{R} / 2\pi\mathbb{Z})^{\iota}`, in its multiplicative copy: the character through which
the rotation $`z \mapsto \exp(-i \theta) z` acts on the coordinate $`z_j`
({forward}`TauCeti.complexEuclideanEquivRealProd_symm_torusRotation_apply`). -/
def torusCoordinateCharacter (j : ι) : Multiplicative (ι → AddCircle (2 * π)) →ₜ* Circle where
  toFun θ := (AddCircle.toCircle (θ.toAdd j))⁻¹
  map_one' := by simp
  map_mul' θ θ' := by simp [AddCircle.toCircle_add, mul_comm]
  continuous_toFun :=
    (AddCircle.continuous_toCircle.comp ((continuous_apply j).comp continuous_toAdd)).inv

theorem torusCoordinateCharacter_apply (j : ι) (θ : Multiplicative (ι → AddCircle (2 * π))) :
    torusCoordinateCharacter j θ = (AddCircle.toCircle (θ.toAdd j))⁻¹ :=
  (rfl)

/-- On representatives {lean}`t` of the angles, the coordinate character is $`\exp(-i t_j)`. -/
@[simp]
theorem torusCoordinateCharacter_ofAdd_coe (j : ι) (t : ι → ℝ) :
    torusCoordinateCharacter j (Multiplicative.ofAdd fun k ↦ (t k : AddCircle (2 * π))) =
      Circle.exp (-t j) := by
  simp [torusCoordinateCharacter_apply, AddCircle.toCircle_apply_mk, two_pi_pos.ne']

/-- *The rotation torus acts on $`z_j` through the {lean}`j`-th coordinate character*: in the
complex coordinates $`z_j = q_j + i p_j` ({name}`TauCeti.complexEuclideanEquivRealProd`),
$`(\exp(-i \theta) z)_j = \exp(-i \theta_j) z_j`. -/
theorem complexEuclideanEquivRealProd_symm_torusRotation_apply [Fintype ι] (j : ι)
    (θ : ι → AddCircle (2 * π)) (x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (complexEuclideanEquivRealProd ι).symm (torusRotation θ x) j =
      torusCoordinateCharacter j (Multiplicative.ofAdd θ) *
        (complexEuclideanEquivRealProd ι).symm x j := by
  obtain ⟨t, rfl⟩ := AddCircle.exists_pi_coe_eq θ
  rw [torusRotation_coe, complexEuclideanEquivRealProd_symm_weightRotation_apply,
    torusCoordinateCharacter_ofAdd_coe, Circle.coe_exp, Complex.exp_mul_I]
  simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

end TauCeti
