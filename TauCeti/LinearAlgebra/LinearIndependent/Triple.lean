/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear independence of three vectors

Three vectors $`x`, $`y`, $`z` are linearly independent exactly when
$`r \cdot x + s \cdot y + t \cdot z = 0` forces $`r = s = t = 0`
({forward}`LinearIndependent.triple_iff`), the analogue for three vectors of Mathlib's
{name}`LinearIndependent.pair_iff`. Then a combination with a nonzero coefficient is nonzero
({forward}`LinearIndependent.smul_add_smul_add_smul_ne_zero`), and over a ring without zero divisors
$`x` stays independent of every combination of $`y` and $`z` with a nonzero coefficient
({forward}`LinearIndependent.pair_smul_add_smul`).

## Main statements

* {forward}`LinearIndependent.triple_iff`: three vectors are linearly independent exactly when their
  only relation is the trivial one.
* {forward}`LinearIndependent.smul_add_smul_add_smul_ne_zero`: a combination of three linearly
  independent vectors with a nonzero coefficient is nonzero.
* {forward}`LinearIndependent.pair_smul_add_smul`: $`x` and $`a \cdot y + b \cdot z` are linearly
  independent when $`a \ne 0` or $`b \ne 0`.
-/

public section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {x y z : M}

/-- Three vectors are linearly independent exactly when their only relation is the trivial
one. -/
theorem LinearIndependent.triple_iff :
    LinearIndependent R ![x, y, z] ↔
      ∀ r s t : R, r • x + s • y + t • z = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
  rw [Fintype.linearIndependent_iff]
  refine ⟨fun h r s t hrst => ?_, fun h g hg => ?_⟩
  · have := h ![r, s, t] (by simpa [Fin.sum_univ_three] using hrst)
    exact ⟨this 0, this 1, this 2⟩
  · obtain ⟨h₀, h₁, h₂⟩ := h (g 0) (g 1) (g 2) (by simpa [Fin.sum_univ_three] using hg)
    intro i
    fin_cases i
    exacts [h₀, h₁, h₂]

/-- A combination of three linearly independent vectors with a nonzero coefficient is
nonzero. -/
theorem LinearIndependent.smul_add_smul_add_smul_ne_zero (h : LinearIndependent R ![x, y, z])
    {r s t : R} (hrst : r ≠ 0 ∨ s ≠ 0 ∨ t ≠ 0) : r • x + s • y + t • z ≠ 0 := fun h₀ => by
  obtain ⟨rfl, rfl, rfl⟩ := triple_iff.1 h r s t h₀
  simp at hrst

/-- Over a ring without zero divisors, if {lean}`x`, {lean}`y`, {lean}`z` are linearly independent,
then so are {lean}`x` and every combination $`a \cdot y + b \cdot z` with $`a \ne 0` or $`b \ne 0`.
-/
theorem LinearIndependent.pair_smul_add_smul [NoZeroDivisors R] (h : LinearIndependent R ![x, y, z])
    {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) : LinearIndependent R ![x, a • y + b • z] := by
  refine LinearIndependent.pair_iff.2 fun r s hrs ↦ ?_
  obtain ⟨hr, hsa, hsb⟩ := triple_iff.1 h r (s * a) (s * b) <| by
    rwa [mul_smul, mul_smul, add_assoc, ← smul_add]
  exact ⟨hr, hab.elim (fun ha ↦ (mul_eq_zero.1 hsa).resolve_right ha)
    fun hb ↦ (mul_eq_zero.1 hsb).resolve_right hb⟩
