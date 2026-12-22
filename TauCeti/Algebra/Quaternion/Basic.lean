/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic facts about the Hamilton quaternions

This file collects elementary facts about the Hamilton quaternions $`\mathbb{H}[R]`, and more
generally the quaternion algebras $`\mathbb{H}[R,c_1,c_2,c_3]`, over a commutative ring $`R` that
depend on nothing beyond Mathlib's {module}`Mathlib.Algebra.Quaternion`.

## Main results

* {forward}`QuaternionAlgebra.instStarModule`: scalars from a ring with trivial star commute with
  the quaternion conjugation, so for example $`\mathbb{H}` is a real star module.
* {forward}`Quaternion.isLeftRegular_two`: if $`\mathbb{H}[R]` has no zero divisors then $`2` is
  left regular in $`R`, because the quaternion $`r + r i` squares to $`2 r^2 i`.
* {forward}`Quaternion.normSq_mk_div`: the norm of $`(a + b i + c j + d k) / e` is
  $`(a^2 + b^2 + c^2 + d^2) / e^2`.
* {forward}`Quaternion.normSq_mk_div_two`: the norm of $`(a + b i + c j + d k) / 2` is
  $`(a^2 + b^2 + c^2 + d^2) / 4`, as used for quaternions with half-integer coordinates.
* {forward}`Quaternion.re_mul_star_pos`: over an ordered ring,
  {forward_lean (ns := Quaternion)}`∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : ℍ[K]), (a * star a).re > 0`
  for a nonzero quaternion $`a`.
* {forward}`Quaternion.exists_star_mul_mul_eq_neg_smul_of_star_eq_neg`: over an ordered field, every
  pure quaternion $`a` is carried to a negative multiple of itself by a congruence
  $`a \mapsto \operatorname{star}(\gamma) \cdot a \cdot \gamma`.
-/

public section

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R] [Star R] [TrivialStar R] {c₁ c₂ c₃ : R}

/-- Quaternion conjugation commutes with scalars from a ring with trivial star. -/
instance : StarModule R ℍ[R,c₁,c₂,c₃] where
  star_smul r a := by rw [QuaternionAlgebra.star_smul, star_trivial r]

end QuaternionAlgebra

namespace Quaternion

variable {R : Type*} [CommRing R]

/-- If $`\mathbb{H}[R]` has no zero divisors then $`2` is left regular in {lean}`R`: for
$`2 \cdot r = 0` the quaternion $`r + r i` squares to $`2 r^2 i = 0`. -/
theorem isLeftRegular_two [NoZeroDivisors ℍ[R]] : IsLeftRegular (2 : R) := by
  intro a b (h : 2 * a = 2 * b)
  have hsq : (⟨a - b, a - b, 0, 0⟩ : ℍ[R]) * ⟨a - b, a - b, 0, 0⟩ = 0 := by
    ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_zero, imI_zero, imJ_zero, imK_zero]
    · ring
    · linear_combination (a - b) * h
    all_goals ring
  exact sub_eq_zero.mp (congrArg QuaternionAlgebra.re (mul_self_eq_zero.mp hsq))

/-- The norm of the quaternion $`(a + b i + c j + d k) / e` is $`(a^2 + b^2 + c^2 + d^2) / e^2`. -/
theorem normSq_mk_div {K : Type*} [Field K] (a b c d e : K) :
    normSq (⟨a / e, b / e, c / e, d / e⟩ : ℍ[K]) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / e ^ 2 := by
  simp only [normSq_def', div_pow, add_div]

/-- The norm of the quaternion $`(a + b i + c j + d k) / 2` is $`(a^2 + b^2 + c^2 + d^2) / 4`. -/
theorem normSq_mk_div_two {K : Type*} [Field K] (a b c d : K) :
    normSq (⟨a / 2, b / 2, c / 2, d / 2⟩ : ℍ[K]) = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 4 := by
  rw [normSq_mk_div]
  norm_num

/-- Over an ordered ring, the real part of {lean}`a * star a`, the norm of {lean}`a`, is positive
for a nonzero quaternion {lean}`a`. -/
theorem re_mul_star_pos [LinearOrder R] [IsStrictOrderedRing R] {a : ℍ[R]} (ha : a ≠ 0) :
    0 < (a * star a).re := by
  rw [self_mul_star, re_coe]
  exact normSq_nonneg.lt_of_ne' (normSq_ne_zero.mpr ha)

/-- Over an ordered field, every pure quaternion {lean}`a` (that is, {lean}`star a = -a`) is carried
to a negative multiple of itself by a congruence
$`a \mapsto \operatorname{star}(\gamma) \cdot a \cdot \gamma`: for $`a = b i + c j + d k` take
$`\gamma = -c i + b j`, orthogonal to {lean}`a`, which gives
$`\operatorname{star}(\gamma) \cdot a \cdot \gamma = -((b^2 + c^2) \cdot a)`, or $`\gamma = i` when
$`b = c = 0`. -/
theorem exists_star_mul_mul_eq_neg_smul_of_star_eq_neg {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a : ℍ[K]) (ha : star a = -a) :
    ∃ γ : ℍ[K], γ ≠ 0 ∧ ∃ s : K, 0 < s ∧ star γ * a * γ = -(s • a) := by
  have hre : a.re = 0 := by
    have := congrArg QuaternionAlgebra.re ha
    simp at this
    linarith
  by_cases h : a.imI = 0 ∧ a.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun h0 => by simpa using congrArg QuaternionAlgebra.imI h0, 1,
      one_pos, ?_⟩
    ext <;> simp [h.1, h.2, hre]
  · refine ⟨⟨0, -a.imJ, a.imI, 0⟩, fun h0 => h ?_, a.imI ^ 2 + a.imJ ^ 2, ?_, ?_⟩
    · exact ⟨by simpa using congrArg QuaternionAlgebra.imJ h0,
        by simpa using congrArg QuaternionAlgebra.imI h0⟩
    · rcases not_and_or.1 h with h | h <;> positivity
    · ext <;> simp [hre] <;> ring

end Quaternion
