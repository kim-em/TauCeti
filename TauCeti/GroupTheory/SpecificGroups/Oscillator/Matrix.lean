/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.GroupTheory.SpecificGroups.Oscillator
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import scripts.DocRoles

set_option doc.verso true

/-!
# The matrix realization of the oscillator group

The oscillator group {name}`TauCeti.Oscillator`, with coordinates $`(w, \alpha, \delta)`, is
realized by the complex $`3 \times 3` matrices

$`s(w, \alpha, \delta) = \begin{pmatrix} 1 & e^{-i\alpha} \operatorname{conj}(w) / 2 & i \delta - |w|^2 / 8 \\ 0 & e^{-i\alpha} & -w / 2 \\ 0 & 0 & 1 \end{pmatrix}`,

the matrices of Miller, _Lie Theory and Special Functions_, §4-11, (4.95), p. 113, with $`(3, 3)`
entry $`1` (printed there as $`0`, which makes every such matrix singular). The realization is
multiplicative, and its kernel consists of the elements $`(0, 2\pi k, 0)`, $`k \in \mathbb{Z}`: the
angle of {forward_lean (ns := TauCeti.Oscillator)}`Oscillator` is not reduced modulo $`2\pi`, and
the matrix only sees it modulo $`2\pi`.

## Main statements

* {forward}`TauCeti.Oscillator.toMatrix`: the matrix $`s(w, \alpha, \delta)` of an element of the
  oscillator group.
* {forward}`TauCeti.Oscillator.toMatrix_mul`:
  {forward (full := TauCeti.Oscillator.toMatrix)}`toMatrix` is multiplicative.
* {forward}`TauCeti.Oscillator.toMatrix_eq_one_iff`:
  {forward_lean (ns := TauCeti.Oscillator)}`toMatrix g = 1` exactly when $`w = 0`, $`\delta = 0` and
  $`\alpha \in 2\pi\mathbb{Z}`.

The same statements are formalized, for a differently constructed oscillator group, in lean-SFVK
({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0,
[SFVK/AffineHeisenberg/Groups.lean](https://github.com/bjbraams/lean-SFVK/blob/HEAD/SFVK/AffineHeisenberg/Groups.lean));
the proofs here are adapted from there to the coordinates and group law of
{name}`TauCeti.Oscillator`.

## References

* W. Miller, Jr., _Lie Theory and Special Functions_, Academic Press, 1968, §4-11, (4.95)–(4.97),
  p. 113.
* A. U. Klimyk and N. Ya. Vilenkin, _Representations of Lie Groups and Special Functions_, in
  A. A. Kirillov (ed.), _Representation Theory and Noncommutative Harmonic Analysis II_,
  Encyclopaedia of Mathematical Sciences 59, Springer, 1995, Part II, Chapter 1, §1.6,
  (14)–(15), p. 160.
-/

public section

namespace TauCeti.Oscillator

open Complex Matrix
open scoped ComplexConjugate

/-- The matrix realization of the oscillator group:
$`s(w, \alpha, \delta) = \begin{pmatrix} 1 & e^{-i\alpha} \operatorname{conj}(w) / 2 & i \delta - |w|^2 / 8 \\ 0 & e^{-i\alpha} & -w / 2 \\ 0 & 0 & 1 \end{pmatrix}`,
with the rotation factor $`e^{-i\alpha}` written as {forward_lean}`Circle.exp (-α)`, as in the group
law of {name}`Oscillator`. -/
noncomputable def toMatrix (g : Oscillator) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, (Circle.exp (-g.angle) : ℂ) * conj g.w / 2, (g.delta : ℂ) * I - (normSq g.w : ℂ) / 8;
    0, (Circle.exp (-g.angle) : ℂ), -g.w / 2;
    0, 0, 1]

/-- Unfolding {name}`toMatrix`. -/
theorem toMatrix_def (g : Oscillator) : toMatrix g =
    !![1, (Circle.exp (-g.angle) : ℂ) * conj g.w / 2, (g.delta : ℂ) * I - (normSq g.w : ℂ) / 8;
      0, (Circle.exp (-g.angle) : ℂ), -g.w / 2;
      0, 0, 1] :=
  (rfl)

/-- *Matrix realization of the oscillator group*: {name}`toMatrix` is multiplicative. -/
@[simp] theorem toMatrix_mul (g h : Oscillator) : toMatrix (g * h) = toMatrix g * toMatrix h := by
  have hu : (Circle.exp (-g.angle) : ℂ) * conj (Circle.exp (-g.angle) : ℂ) = 1 := by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hnorm (z : ℂ) : (normSq z : ℂ) = z * conj z := (mul_conj z).symm
  have him (z : ℂ) : (z.im : ℂ) * I = (z - conj z) / 2 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  simp only [toMatrix_def, mul_w, mul_angle, mul_delta, neg_add, Circle.exp_add, Circle.coe_mul]
  push_cast [-Circle.coe_exp]
  simp only [sub_mul, div_mul_eq_mul_div, him, hnorm]
  generalize (Circle.exp (-g.angle) : ℂ) = u at hu ⊢
  generalize (Circle.exp (-h.angle) : ℂ) = v
  ext i j : 2
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  · linear_combination (v * conj h.w / 2) * hu
  · linear_combination -(h.w * conj h.w / 8) * hu
  · ring

/-- *Kernel of the matrix realization*: {lean}`toMatrix g = 1` exactly when $`w = 0`, $`\delta = 0`
and the angle is an integer multiple of $`2\pi`. -/
theorem toMatrix_eq_one_iff (g : Oscillator) :
    toMatrix g = 1 ↔ g.w = 0 ∧ g.delta = 0 ∧ ∃ k : ℤ, g.angle = 2 * Real.pi * k := by
  have hexp : (Circle.exp (-g.angle) : ℂ) = 1 ↔ ∃ k : ℤ, g.angle = 2 * Real.pi * k := by
    rw [Circle.coe_eq_one, Circle.exp_eq_one]
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
    · push_cast
      linarith
    · push_cast
      linarith
  rw [toMatrix_def, ← hexp]
  constructor
  · intro h
    have hw : -g.w / 2 = 0 := by simpa using congrFun (congrFun h 1) 2
    have hw' : g.w = 0 := by linear_combination -2 * hw
    have hd : (g.delta : ℂ) * I - (normSq g.w : ℂ) / 8 = 0 := by
      simpa using congrFun (congrFun h 0) 2
    refine ⟨hw', ?_, by simpa using congrFun (congrFun h 1) 1⟩
    simpa [hw'] using hd
  · rintro ⟨hw, hd, he⟩
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [hw, hd, he, -Circle.coe_exp, -Circle.exp_neg]

/-- The matrix realization sends the identity oscillator to the identity matrix. -/
@[simp] theorem toMatrix_one : toMatrix 1 = 1 :=
  (toMatrix_eq_one_iff 1).2 ⟨one_w, one_delta, 0, by simp⟩

/-- The matrix realization of the oscillator group as a monoid homomorphism. -/
noncomputable def toMatrixHom : Oscillator →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun := toMatrix
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- The underlying function of {name}`toMatrixHom` is {name}`toMatrix`. -/
@[simp] theorem coe_toMatrixHom : ⇑toMatrixHom = toMatrix :=
  (rfl)

end TauCeti.Oscillator
