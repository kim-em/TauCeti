/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Cube.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating concatenations and reversals of generalized loops

Mathlib's {name}`GenLoop.transAt` applied to $`i`, $`f` and $`g` concatenates two generalized loops
along the $`i`-th cube direction, running $`f` on $`t_i \le 1/2` and $`g` on $`t_i \ge 1/2`, each at
double speed. Its defining formula clamps the rescaled coordinate with {name}`Set.projIcc`. This
file states the two halves of that formula without the clamp: on each half, the concatenation is
$`f` or $`g` evaluated at the point whose $`i`-th coordinate is replaced by any $`a` with the
rescaled value; on the seam $`t_i = 1/2` it is the base point. Read through the affine maps
{name}`TauCeti.cubeLeftHalf` at $`i` and {name}`TauCeti.cubeRightHalf` at $`i` of the cube onto
these halves, the concatenation is $`f` and $`g` themselves. The file also evaluates the reversal
{forward_lean}`GenLoop.symmAt i f`, and reads Mathlib's {name}`HomotopyGroup.mul_spec`,
{name}`HomotopyGroup.inv_spec` and {name}`HomotopyGroup.one_def` in the additive group
{name}`Additive` of {name}`HomotopyGroup` at $`N`, $`X` and $`x`.

## Main declarations

* {forward}`GenLoop.transAt_apply_of_le`: on the first half, $`\operatorname{transAt}(i, f, g)` runs
  $`f` at double speed.
* {forward}`GenLoop.transAt_apply_of_lt`: on the second half, $`\operatorname{transAt}(i, f, g)`
  runs $`g` at double speed.
* {forward}`GenLoop.transAt_apply_of_coe_eq_half`: on the seam $`t_i = 1/2`,
  $`\operatorname{transAt}(i, f, g)` is the base point.
* {forward}`GenLoop.transAt_apply_cubeLeftHalf`, {forward}`GenLoop.transAt_apply_cubeRightHalf`:
  through the halving maps of the cube, $`\operatorname{transAt}(i, f, g)` is $`f` on the first half
  and $`g` on the second.
* {forward}`GenLoop.symmAt_apply`: $`\operatorname{symmAt}(i, f)` runs $`f` backwards in the $`i`-th
  direction.
* {forward}`HomotopyGroup.ofMul_transAt`, {forward}`HomotopyGroup.ofMul_symmAt` and
  {forward}`HomotopyGroup.ofMul_const`: concatenation, reversal and the constant loop in
  {name}`Additive` of {name}`HomotopyGroup` at $`N`, $`X` and $`x`.
-/

public section

open scoped unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace GenLoop

open TauCeti

variable {N X : Type*} [TopologicalSpace X] {x : X} [DecidableEq N]

/-- On the first half of the {lean}`i`-th direction, {lean}`transAt i f g` runs {lean}`f` at double
speed. -/
theorem transAt_apply_of_le (i : N) (f g : Ω^ N X x) {t : I^N} (h : (t i : ℝ) ≤ 1 / 2) {a : I}
    (ha : (a : ℝ) = 2 * t i) :
    transAt i f g t = f (Function.update t i a) := by
  rw [one_div] at h
  simp [transAt, coe_copy, h, ← ha]

/-- On the second half of the {lean}`i`-th direction, {lean}`transAt i f g` runs {lean}`g` at double
speed. -/
theorem transAt_apply_of_lt (i : N) (f g : Ω^ N X x) {t : I^N} (h : 1 / 2 < (t i : ℝ)) {a : I}
    (ha : (a : ℝ) = 2 * t i - 1) :
    transAt i f g t = g (Function.update t i a) := by
  rw [one_div] at h
  simp [transAt, coe_copy, h.not_ge, ← ha]

/-- On the seam $`t_i = 1/2`, {lean}`transAt i f g` is the base point. -/
theorem transAt_apply_of_coe_eq_half (i : N) (f g : Ω^ N X x) {t : I^N}
    (h : (t i : ℝ) = 1 / 2) : transAt i f g t = x := by
  rw [transAt_apply_of_le i f g h.le (a := 1) (by rw [h]; norm_num)]
  exact boundary f _ ⟨i, Or.inr (by simp)⟩

/-- The concatenation {lean}`transAt i f g` runs {lean}`f` on the half $`t_i \le 1/2` of the cube,
read through {lean}`TauCeti.cubeLeftHalf i`. -/
theorem transAt_apply_cubeLeftHalf (i : N) (f g : Ω^ N X x) (y : I^N) :
    transAt i f g (cubeLeftHalf i y) = f y := by
  rw [transAt_apply_of_le i f g (a := y i)
    (by rw [coe_cubeLeftHalf_apply_self]; linarith [unitInterval.le_one (y i)])
    (by rw [coe_cubeLeftHalf_apply_self]; ring), update_cubeLeftHalf_self]

/-- The concatenation {lean}`transAt i f g` runs {lean}`g` on the half $`t_i \ge 1/2` of the cube,
read through {lean}`TauCeti.cubeRightHalf i`. -/
theorem transAt_apply_cubeRightHalf (i : N) (f g : Ω^ N X x) (y : I^N) :
    transAt i f g (cubeRightHalf i y) = g y := by
  rcases (unitInterval.nonneg (y i)).eq_or_lt with h | h
  · -- Only the face `tᵢ = 0` is mapped to the seam, where both sides are the base point.
    rw [transAt_apply_of_coe_eq_half i f g (by rw [coe_cubeRightHalf_apply_self, ← h]; ring)]
    exact (boundary g y ⟨i, Or.inl (Subtype.ext h.symm)⟩).symm
  · rw [transAt_apply_of_lt i f g (a := y i)
      (by rw [coe_cubeRightHalf_apply_self]; linarith)
      (by rw [coe_cubeRightHalf_apply_self]; ring), update_cubeRightHalf_self]

/-- {lean}`symmAt i f` runs {lean}`f` backwards in the {lean}`i`-th direction. -/
@[simp]
theorem symmAt_apply (i : N) (f : Ω^ N X x) (t : I^N) :
    symmAt i f t = f (Function.update t i (σ (t i))) := by
  simp [symmAt, coe_copy, ← Function.update_apply]

end GenLoop

namespace HomotopyGroup

variable {N X : Type*} [TopologicalSpace X] {x : X} [DecidableEq N] [Nonempty N]

/-- Concatenation in the {lean}`i`-th direction is addition in
{lean}`Additive (HomotopyGroup N X x)`, with the summands in the order of
{name}`HomotopyGroup.mul_spec`. -/
@[simp]
theorem ofMul_transAt (i : N) (p q : Ω^ N X x) :
    Additive.ofMul (α := HomotopyGroup N X x) ⟦GenLoop.transAt i p q⟧ =
      Additive.ofMul (α := HomotopyGroup N X x) ⟦q⟧ +
        Additive.ofMul (α := HomotopyGroup N X x) ⟦p⟧ := by
  rw [← mul_spec]
  rfl

/-- Reversal in the {lean}`i`-th direction is negation in {lean}`Additive (HomotopyGroup N X x)`. -/
@[simp]
theorem ofMul_symmAt (i : N) (p : Ω^ N X x) :
    Additive.ofMul (α := HomotopyGroup N X x) ⟦GenLoop.symmAt i p⟧ =
      -Additive.ofMul (α := HomotopyGroup N X x) ⟦p⟧ := by
  rw [← inv_spec]
  rfl

/-- The class of the constant loop is zero in {lean}`Additive (HomotopyGroup N X x)`. -/
theorem ofMul_const : Additive.ofMul (α := HomotopyGroup N X x) ⟦GenLoop.const⟧ = 0 := by
  rw [← one_def]
  rfl

end HomotopyGroup
