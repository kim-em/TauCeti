/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.RotationLoop
public import TauCeti.Topology.Circle.CoordinateRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The rotation matrix over the real circle is not stably elementary

Let $`A` = {lean}`TauCeti.CircleRing ℝ` = $`\mathbb{R}[x, y] / (x^2 + y^2 - 1)` be the coordinate
ring of the real circle. The rotation matrix {forward_lean}`M = !![x, -y; y, x]`
({name}`TauCeti.CircleRing.rotation`) has determinant one. This file proves that no identity
stabilization $`M \oplus 1` of it is a product of elementary matrices. Equivalently, its class in
algebraic $`K_1(A)` is nontrivial, and since its determinant is one, $`SK_1(A)` is nontrivial.

The argument is topological. Evaluating the entries on the unit circle of $`\mathbb{C}`
({name}`TauCeti.CircleRing.evalGL`), the stabilization $`M \oplus 1` of size $`k \ge 2` becomes the
loop
$`z \mapsto \operatorname{diag}\left(\begin{pmatrix} \operatorname{Re}(z) & -\operatorname{Im}(z) \\ \operatorname{Im}(z) & \operatorname{Re}(z) \end{pmatrix}, 1\right)`
of rotations in {forward_lean}`GL (Fin k) ℝ`, which is the identity at the base point $`1`. The loop
of an elementary matrix that is the identity at $`1` is nullhomotopic relative to $`1`. The rotation
loop is not: its lift through the Spin double cover runs from $`1` to $`-1`
({name}`TauCeti.not_homotopicRel_circleRotationLoop_const`).

## Main results

* {forward}`TauCeti.CircleRing.evalGL_stabilizeGL_rotation`: the loop of $`M \oplus 1` is the
  rotation loop.
* {forward}`TauCeti.CircleRing.stabilizeGL_rotation_notMem_elementarySubgroup`: no identity
  stabilization of $`M` is elementary.
* {forward}`TauCeti.CircleRing.mk_rotation_ne_one`: the class of $`M` in $`K_1(A)` is nontrivial.
* {forward}`TauCeti.CircleRing.specialAlgebraicK1_ne_bot`: $`SK_1(A)` is nontrivial.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Example 1.5.4.
-/

public section

open Matrix

namespace TauCeti.CircleRing

/-- *The loop of the stabilized rotation matrix is the rotation loop.* Evaluated on the unit circle,
the identity stabilization $`\begin{pmatrix} x & -y \\ y & x \end{pmatrix} \oplus 1` of size
$`k \ge 2` is the loop
$`z \mapsto \operatorname{diag}\left(\begin{pmatrix} \operatorname{Re}(z) & -\operatorname{Im}(z) \\ \operatorname{Im}(z) & \operatorname{Re}(z) \end{pmatrix}, 1\right)`.
-/
theorem evalGL_stabilizeGL_rotation {k : ℕ} (hk : 2 ≤ k) :
    evalGL (stabilizeGL (CircleRing ℝ) hk (SpecialLinearGroup.toGL rotation)) =
      circleRotationLoop hk := by
  ext z i j
  rw [coe_evalGL_apply, coe_stabilizeGL_apply, coe_circleRotationLoop_apply]
  split_ifs with h
  · obtain ⟨hi, hj⟩ := h
    obtain ⟨_ | _ | i, hi'⟩ := i <;> obtain ⟨_ | _ | j, hj'⟩ := j <;>
      first | omega | simp
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- *The stabilized rotation matrix is not elementary.* For every $`k \ge 2`, the identity
stabilization $`\begin{pmatrix} x & -y \\ y & x \end{pmatrix} \oplus 1` of size {lean}`k` over the
real circle is not a product of elementary matrices: its loop on the unit circle is the rotation
loop, which is not nullhomotopic relative to the base point, while the loop of an elementary matrix
is. -/
theorem stabilizeGL_rotation_notMem_elementarySubgroup {k : ℕ} (hk : 2 ≤ k) :
    stabilizeGL (CircleRing ℝ) hk (SpecialLinearGroup.toGL rotation) ∉
      elementarySubgroup (Fin k) (CircleRing ℝ) := by
  intro h
  have h₁ := evalGL_homotopicRel_one_of_mem_elementarySubgroup h
    (by rw [evalGL_stabilizeGL_rotation, circleRotationLoop_one])
  rw [evalGL_stabilizeGL_rotation] at h₁
  exact not_homotopicRel_circleRotationLoop_const hk h₁

/-- *The rotation matrix has nontrivial class in $`K_1`.* The class of
$`\begin{pmatrix} x & -y \\ y & x \end{pmatrix}` in algebraic $`K_1` of the real circle is not $`1`:
no identity stabilization of it is elementary. -/
theorem mk_rotation_ne_one :
    AlgebraicK1.mk (CircleRing ℝ) 2 (SpecialLinearGroup.toGL rotation) ≠ 1 := by
  rw [Ne, AlgebraicK1.mk_eq_one_iff]
  rintro ⟨k, hk, h⟩
  exact stabilizeGL_rotation_notMem_elementarySubgroup hk h

/-- *$`SK_1` of the real circle is nontrivial.* The class of the determinant-one rotation matrix
$`\begin{pmatrix} x & -y \\ y & x \end{pmatrix}` is a nontrivial element of $`SK_1` of the
coordinate ring of the real circle. -/
theorem specialAlgebraicK1_ne_bot : specialAlgebraicK1 (CircleRing ℝ) ≠ ⊥ :=
  (Subgroup.ne_bot_iff_exists_ne_one).2
    ⟨⟨_, AlgebraicK1.mk_mem_specialAlgebraicK1_iff.2 (by ext; simp)⟩,
      fun h ↦ mk_rotation_ne_one (congrArg Subtype.val h)⟩

end TauCeti.CircleRing
