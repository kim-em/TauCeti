/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Instances.AddCircle.Torus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.Unique
import scripts.DocRoles

set_option doc.verso true

/-!
# Toral endomorphisms

An integer matrix $`A \in \operatorname{Matrix}(\iota, \iota, \mathbb{Z})` acts on the unit torus
$`\operatorname{UnitAddTorus}(\iota) = (\mathbb{R} / \mathbb{Z})^{\iota}` by the continuous additive
map
$`\operatorname{toralEndomorphism}(A) = \operatorname{smulVecHom}(A, \operatorname{UnitAddCircle})`,
the map induced by the linear map $`A : \mathbb{R}^{\iota} \to \mathbb{R}^{\iota}`
({forward}`TauCeti.toralEndomorphism_coe_pi`, and
{forward}`TauCeti.toralEndomorphism_iterate_coe_pi` for its iterates). It is functorial in the
matrix ({forward}`TauCeti.toralEndomorphism_one`, {forward}`TauCeti.toralEndomorphism_mul`), so its
iterates are the toral endomorphisms of the powers of the matrix
({forward}`TauCeti.iterate_toralEndomorphism`).

When $`\det A \ne 0` the map is surjective ({forward}`TauCeti.toralEndomorphism_surjective`, from
{name}`Matrix.smulVecHom_addCircle_surjective`), since every $`t : \mathbb{R}^{\iota}` is
$`A(A^{-1} t)` over $`\mathbb{R}`, and its kernel has $`|\det A|` points
({forward}`TauCeti.natCard_ker_toralEndomorphism`); it is infinite exactly when $`\det A = 0`
({forward}`TauCeti.finite_ker_toralEndomorphism_iff`). A continuous surjective additive homomorphism
of compact groups carries a Haar measure to the Haar measure of the same total mass (Mathlib's
{name}`AddMonoidHom.measurePreserving`), so the toral endomorphism preserves the volume
({forward}`TauCeti.measurePreserving_toralEndomorphism`). When $`\det A = \pm1` the inverse matrix
is again an integer matrix, and {forward}`TauCeti.toralAutomorphism` applied to $`A` and a proof
hA is the toral endomorphism as a continuous additive automorphism of the torus, hence a
measurable one, preserving volume
({forward}`TauCeti.measurePreserving_toralAutomorphism`).

The matrix {lean}`!![2, 0; 0, 1]` gives a volume-preserving endomorphism of the two-torus that is
not injective ({forward}`TauCeti.not_injective_toralEndomorphism_two_zero_zero_one`).

## Main definitions

* {forward}`TauCeti.toralEndomorphism` of $`A`: the continuous additive endomorphism of
  {forward_lean}`UnitAddTorus ι` induced by the integer matrix $`A`.
* {forward}`TauCeti.toralAutomorphism` applied to $`A` and a proof hA: for $`\det A` a unit, the
  toral endomorphism as a continuous additive automorphism, with inverse
  {forward}`TauCeti.toralEndomorphism` of $`A^{-1}`.

## Main results

* {forward}`TauCeti.toralEndomorphism_surjective`: for $`\det A \ne 0`, the toral endomorphism is
  surjective.
* {forward}`TauCeti.measurePreserving_toralEndomorphism`: for $`\det A \ne 0`, the toral
  endomorphism preserves the volume.
* {forward}`TauCeti.measurePreserving_toralAutomorphism`: the toral automorphism preserves the
  volume.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The toral endomorphism of
$`\operatorname{UnitAddTorus}(\iota) = (\mathbb{R} / \mathbb{Z})^{\iota}` induced by an integer
matrix {lean}`A`: {lean}`fun x : UnitAddTorus ι => fun k => ∑ i, A k i • x i`. -/
noncomputable def toralEndomorphism (A : Matrix ι ι ℤ) :
    UnitAddTorus ι →ₜ+ UnitAddTorus ι :=
  A.smulVecHom UnitAddCircle

/-- The toral endomorphism of {lean}`A` is the map {lean}`Matrix.smulVecHom A UnitAddCircle`, so the
API of {name}`Matrix.smulVecHom` (its kernel, for instance) applies to it. -/
theorem toralEndomorphism_def (A : Matrix ι ι ℤ) :
    toralEndomorphism A = A.smulVecHom UnitAddCircle :=
  (rfl)

@[simp]
theorem toralEndomorphism_apply (A : Matrix ι ι ℤ) (x : UnitAddTorus ι) (k : ι) :
    toralEndomorphism A x k = ∑ i, A k i • x i :=
  A.smulVecHom_apply _ x k

/-- The toral endomorphism of {lean}`A` is induced by the linear map
$`A : \mathbb{R}^{\iota} \to \mathbb{R}^{\iota}`. -/
theorem toralEndomorphism_coe_pi (A : Matrix ι ι ℤ) (t : ι → ℝ) :
    toralEndomorphism A (fun i ↦ (t i : UnitAddCircle)) =
      fun k ↦ ((A.map ((↑) : ℤ → ℝ) *ᵥ t) k : UnitAddCircle) :=
  A.smulVecHom_coe_pi (1 : ℝ) t

/-- The toral endomorphism of a product of matrices is the composite of their toral
endomorphisms. -/
theorem toralEndomorphism_mul (A B : Matrix ι ι ℤ) :
    toralEndomorphism (A * B) = (toralEndomorphism A).comp (toralEndomorphism B) :=
  Matrix.smulVecHom_mul B _ A

variable [DecidableEq ι]

/-- The toral endomorphism of {lean}`A` intertwines the real matrix action with the quotient map,
for all iterates. -/
theorem toralEndomorphism_iterate_coe_pi (A : Matrix ι ι ℤ) (n : ℕ) (t : ι → ℝ) :
    (toralEndomorphism A)^[n] (fun i ↦ (t i : UnitAddCircle)) =
      fun k ↦ ((((A.map ((↑) : ℤ → ℝ)).toLin' ^ n) t k : ℝ) : UnitAddCircle) := by
  have hsemi : Function.Semiconj (fun t : ι → ℝ ↦ fun i ↦ (t i : UnitAddCircle))
      (A.map ((↑) : ℤ → ℝ)).toLin' (toralEndomorphism A) := fun t ↦ by
    rw [toLin'_apply', mulVecLin_apply, toralEndomorphism_coe_pi]
  rw [← hsemi.iterate_right n t, FunLike.coe_pow_eq_iterate]

/-- The identity matrix induces the identity of the torus. -/
@[simp]
theorem toralEndomorphism_one : toralEndomorphism (1 : Matrix ι ι ℤ) = .id _ :=
  Matrix.smulVecHom_one _

/-- The iterates of the toral endomorphism of {lean}`A` are the toral endomorphisms of the powers of
{lean}`A`. -/
theorem iterate_toralEndomorphism (A : Matrix ι ι ℤ) (n : ℕ) :
    (⇑(toralEndomorphism A))^[n] = ⇑(toralEndomorphism (A ^ n)) :=
  A.iterate_smulVecHom UnitAddCircle n

/-- A toral endomorphism of nonzero determinant is surjective. -/
theorem toralEndomorphism_surjective {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    Function.Surjective (toralEndomorphism A) :=
  Matrix.smulVecHom_addCircle_surjective (1 : ℝ) hA

/-- The kernel of the toral endomorphism of {lean}`A` has {name}`Nat.card` equal to {lean}`|det A|`:
when {lean}`det A ≠ 0` it has exactly {lean}`|det A|` points, and otherwise it is infinite and both
sides are $`0`. -/
theorem natCard_ker_toralEndomorphism (A : Matrix ι ι ℤ) :
    Nat.card (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι).ker = A.det.natAbs :=
  A.natCard_ker_smulVecHom (1 : ℝ) one_ne_zero

/-- The kernel of the toral endomorphism of {lean}`A` is finite exactly when {lean}`det A ≠ 0`. -/
theorem finite_ker_toralEndomorphism_iff (A : Matrix ι ι ℤ) :
    Finite (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι).ker ↔ A.det ≠ 0 :=
  A.finite_ker_smulVecHom_iff (p := (1 : ℝ))

/-- *Toral endomorphisms preserve volume.* For an integer matrix of nonzero determinant, the
toral endomorphism preserves the volume (Haar probability) of the torus. -/
theorem measurePreserving_toralEndomorphism {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    MeasurePreserving (toralEndomorphism A) volume volume :=
  AddMonoidHom.measurePreserving (f := (toralEndomorphism A : UnitAddTorus ι →+ UnitAddTorus ι))
    (toralEndomorphism A).continuous (toralEndomorphism_surjective hA) rfl

/-- The toral endomorphism of an integer matrix of determinant $`\pm1` (a unit of $`\mathbb{Z}`), as
a continuous additive automorphism of the torus with inverse the toral endomorphism of $`A^{-1}`.
Its measurable automorphism is {lean}`(toralAutomorphism A hA).toHomeomorph.toMeasurableEquiv`. -/
noncomputable def toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    UnitAddTorus ι ≃ₜ+ UnitAddTorus ι where
  toFun := toralEndomorphism A
  invFun := toralEndomorphism A⁻¹
  left_inv x := by
    have h := DFunLike.congr_fun (toralEndomorphism_mul A⁻¹ A) x
    rw [Matrix.nonsing_inv_mul A hA, toralEndomorphism_one] at h
    simpa using h.symm
  right_inv x := by
    have h := DFunLike.congr_fun (toralEndomorphism_mul A A⁻¹) x
    rw [Matrix.mul_nonsing_inv A hA, toralEndomorphism_one] at h
    simpa using h.symm
  map_add' := map_add _
  continuous_toFun := (toralEndomorphism A).continuous
  continuous_invFun := (toralEndomorphism A⁻¹).continuous

@[simp]
theorem coe_toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    ⇑(toralAutomorphism A hA) = toralEndomorphism A :=
  (rfl)

@[simp]
theorem coe_toralAutomorphism_symm (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    ⇑(toralAutomorphism A hA).symm = toralEndomorphism A⁻¹ :=
  (rfl)

/-- A toral endomorphism of determinant $`\pm1` is injective. -/
theorem toralEndomorphism_injective {A : Matrix ι ι ℤ} (hA : IsUnit A.det) :
    Function.Injective (toralEndomorphism A) :=
  (toralAutomorphism A hA).injective

/-- A toral automorphism preserves the volume of the torus. -/
theorem measurePreserving_toralAutomorphism (A : Matrix ι ι ℤ) (hA : IsUnit A.det) :
    MeasurePreserving (toralAutomorphism A hA) volume volume :=
  measurePreserving_toralEndomorphism hA.ne_zero

/-- *Check.* The matrix {lean}`!![2, 0; 0, 1]` induces a volume-preserving endomorphism of the
two-torus. -/
theorem measurePreserving_toralEndomorphism_two_zero_zero_one :
    MeasurePreserving (toralEndomorphism !![(2 : ℤ), 0; 0, 1]) volume volume :=
  measurePreserving_toralEndomorphism (by simp [Matrix.det_fin_two])

/-- *Check.* The volume-preserving toral endomorphism of {lean}`!![2, 0; 0, 1]` is not injective: it
sends $`([1/2], 0)` and $`0` to $`0`. -/
theorem not_injective_toralEndomorphism_two_zero_zero_one :
    ¬ Function.Injective (toralEndomorphism !![(2 : ℤ), 0; 0, 1]) := by
  intro h
  have hx : toralEndomorphism !![(2 : ℤ), 0; 0, 1] ![((1 / 2 : ℝ) : UnitAddCircle), 0] =
      toralEndomorphism !![(2 : ℤ), 0; 0, 1] 0 := by
    ext k
    fin_cases k <;> norm_num [Fin.sum_univ_two, ← AddCircle.coe_zsmul]
  -- `[1/2] = 0` would give an integer `n` with `n = 1/2`, so `2 * n = 1`.
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 (congr_fun (h hx) 0)
  have h2 : 2 * n = 1 := by
    rw [zsmul_one] at hn
    exact_mod_cast show (2 * n : ℝ) = 1 by rw [hn]; norm_num
  omega

end TauCeti
