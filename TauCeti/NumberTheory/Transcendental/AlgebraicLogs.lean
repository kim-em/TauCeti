/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Algebraic.Integral

import Mathlib.Algebra.Algebra.Hom.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithms of algebraic numbers

A complex number $`\lambda` is a _logarithm of an algebraic number_ if $`\exp \lambda` is algebraic
over $`\mathbb{Q}`. These numbers form a $`\mathbb{Q}`-subspace $`\mathcal{L}` of $`\mathbb{C}`: it
is closed under addition because $`\exp(\lambda + \mu) = \exp(\lambda) \exp(\mu)`, and under
multiplication by $`a / b \in \mathbb{Q}` because $`\exp((a / b) \lambda)^b = (\exp \lambda)^a`, and
a root of an algebraic number is algebraic.

The space $`\mathcal{L}` is the common carrier of the statements of transcendence theory about
logarithms: Hermite–Lindemann (every nonzero $`\lambda \in \mathcal{L}` is transcendental),
Gelfond–Schneider (two elements of $`\mathcal{L}` that are linearly independent over $`\mathbb{Q}`
are linearly independent over the algebraic numbers) and Baker's theorem. It contains every
logarithm, principal or not, of every nonzero algebraic number, so it is strictly larger than the
image of the algebraic numbers under the principal branch {name}`Complex.log`; for instance
$`2\pi i \in \mathcal{L}`, while {name}`Complex.log` takes values with imaginary part in
$`(-\pi, \pi]`.

## Main definitions

* {forward}`TauCeti.algebraicLogs`: the $`\mathbb{Q}`-subspace
  $`\mathcal{L} = \{\lambda \in \mathbb{C} \mid \exp \lambda \text{ is algebraic over } \mathbb{Q}\}`.

## Main results

* {forward}`TauCeti.mem_algebraicLogs`:
  $`\lambda \in \mathcal{L} \iff \operatorname{IsAlgebraic}(\mathbb{Q}, \exp(\lambda))`.
* {forward}`TauCeti.span_setOf_isAlgebraic_exp_eq`: $`\mathcal{L}` is the $`\mathbb{Q}`-span of its
  defining set.
* {forward}`TauCeti.mem_algebraicLogs_iff_exists_int`: $`\lambda \in \mathcal{L}` if and only if
  $`\lambda = \log \alpha + 2\pi i k` for a nonzero algebraic number $`\alpha` and an integer $`k`.
* {forward}`TauCeti.log_mem_algebraicLogs_iff`: the principal logarithm $`\log \alpha` lies in
  $`\mathcal{L}` if and only if $`\alpha` is algebraic.
* {forward}`TauCeti.ofReal_log_mem_algebraicLogs_iff`: the real logarithm {forward_lean}`Real.log x`
  lies in $`\mathcal{L}` if and only if $`x` is algebraic.
* {forward}`TauCeti.intCast_mul_two_pi_I_mem_algebraicLogs`: $`2\pi i k \in \mathcal{L}` for every
  integer $`k`.
* {forward}`TauCeti.conj_mem_algebraicLogs`: $`\mathcal{L}` is stable under complex conjugation.

## References

* M. Waldschmidt, _Diophantine Approximation on Linear Algebraic Groups_, Springer (2000),
  §1.1, Theorem 1.4.
* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), ch. 4, §4.3.
-/

public section

open Complex ComplexConjugate

namespace TauCeti

/-- The $`\mathbb{Q}`-subspace $`\mathcal{L}` of $`\mathbb{C}` of logarithms of algebraic numbers:
the complex numbers $`\lambda` such that $`\exp \lambda` is algebraic over $`\mathbb{Q}`. Every
branch of the logarithm of a nonzero algebraic number lies in $`\mathcal{L}`, not only the principal
one. -/
noncomputable def algebraicLogs : Submodule ℚ ℂ where
  carrier := {l | IsAlgebraic ℚ (exp l)}
  add_mem' {l μ} hl hμ := by
    simpa only [Set.mem_ofPred_eq, exp_add] using IsAlgebraic.mul hl hμ
  zero_mem' := by simpa only [Set.mem_ofPred_eq, exp_zero] using isAlgebraic_one
  smul_mem' q l hl := by
    -- `exp (q • l) ^ q.den = exp (q.num * l)` is algebraic, hence so is `exp (q • l)`.
    refine IsAlgebraic.of_pow q.den_pos ?_
    have h : (q.den : ℂ) * (q • l) = q.num * l := by
      rw [Rat.smul_def, ← mul_assoc]
      congr 1
      exact_mod_cast q.den_mul_eq_num
    rw [← exp_natCast_mul, h, exp_intCast_mul]
    rcases Int.eq_nat_or_neg q.num with ⟨m, hm | hm⟩ <;> rw [hm]
    · simpa using hl.pow m
    · simpa using (hl.pow m).inv

/-- Membership in $`\mathcal{L}`: $`\lambda \in \mathcal{L}` if and only if $`\exp \lambda` is
algebraic over $`\mathbb{Q}`. -/
@[simp]
theorem mem_algebraicLogs {l : ℂ} : l ∈ algebraicLogs ↔ IsAlgebraic ℚ (exp l) :=
  Iff.rfl

/-- The underlying set of $`\mathcal{L}` is the set of $`\lambda` such that $`\exp \lambda` is
algebraic over $`\mathbb{Q}`. -/
theorem coe_algebraicLogs : (algebraicLogs : Set ℂ) = {l | IsAlgebraic ℚ (exp l)} :=
  Set.ext fun _ ↦ mem_algebraicLogs

/-- $`\mathcal{L}` is the $`\mathbb{Q}`-span of the set of $`\lambda` such that $`\exp \lambda` is
algebraic over $`\mathbb{Q}`: this set is already a $`\mathbb{Q}`-subspace. -/
theorem span_setOf_isAlgebraic_exp_eq :
    Submodule.span ℚ {l : ℂ | IsAlgebraic ℚ (exp l)} = algebraicLogs := by
  rw [← coe_algebraicLogs, Submodule.span_eq]

/-- The principal logarithm {lean}`log α` lies in $`\mathcal{L}` if and only if {lean}`α` is
algebraic. This includes $`\alpha = 0`, where $`\log 0 = 0 \in \mathcal{L}` and $`0` is algebraic.
-/
theorem log_mem_algebraicLogs_iff {α : ℂ} : log α ∈ algebraicLogs ↔ IsAlgebraic ℚ α := by
  rcases eq_or_ne α 0 with rfl | h0
  · simpa using isAlgebraic_zero
  · rw [mem_algebraicLogs, exp_log h0]

/-- $`2\pi i k \in \mathcal{L}` for every integer {lean}`k`, since $`\exp(2\pi i k) = 1`. -/
theorem intCast_mul_two_pi_I_mem_algebraicLogs (k : ℤ) :
    (k : ℂ) * (2 * Real.pi * I) ∈ algebraicLogs := by
  rw [mem_algebraicLogs, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

/-- $`\pi i \in \mathcal{L}`, since $`\exp(\pi i) = -1`. -/
theorem pi_mul_I_mem_algebraicLogs : (Real.pi : ℂ) * I ∈ algebraicLogs := by
  rw [mem_algebraicLogs, exp_pi_mul_I]
  exact isAlgebraic_one.neg

/-- The elements of $`\mathcal{L}` are exactly the numbers $`\log \alpha + 2\pi i k` with $`\alpha`
a nonzero algebraic number and $`k` an integer: all branches of the logarithms of nonzero algebraic
numbers.
-/
theorem mem_algebraicLogs_iff_exists_int {l : ℂ} :
    l ∈ algebraicLogs ↔
      ∃ α : ℂ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧ ∃ k : ℤ, l = log α + k * (2 * Real.pi * I) := by
  refine ⟨fun hl ↦ ⟨exp l, hl, exp_ne_zero l, ?_⟩, ?_⟩
  · rw [← exp_eq_exp_iff_exists_int, exp_log (exp_ne_zero l)]
  · rintro ⟨α, hα, _, k, rfl⟩
    exact add_mem (log_mem_algebraicLogs_iff.2 hα) (intCast_mul_two_pi_I_mem_algebraicLogs k)

/-- The real logarithm {lean}`Real.log x` lies in $`\mathcal{L}` if and only if {lean}`x` is
algebraic; here {lean}`Real.log x = Real.log |x|`, and {lean}`Real.log 0 = 0`. In particular
$`\log q \in \mathcal{L}` for every rational number $`q`. -/
theorem ofReal_log_mem_algebraicLogs_iff {x : ℝ} :
    (Real.log x : ℂ) ∈ algebraicLogs ↔ IsAlgebraic ℚ x := by
  rw [← Real.log_abs, ofReal_log (abs_nonneg x), log_mem_algebraicLogs_iff, ← coe_algebraMap,
    isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective]
  -- `|x|` is `x` or `-x`, and `-x` is algebraic if and only if `x` is.
  rcases abs_choice x with h | h <;> rw [h]
  exact ⟨fun hx ↦ by simpa using hx.neg, .neg⟩

/-- $`\mathcal{L}` is stable under complex conjugation:
$`\exp(\operatorname{conj}(\lambda)) = \operatorname{conj}(\exp(\lambda))`, and the complex
conjugate of an algebraic number is algebraic. -/
theorem conj_mem_algebraicLogs {l : ℂ} (hl : l ∈ algebraicLogs) :
    conj l ∈ algebraicLogs := by
  rw [mem_algebraicLogs, exp_conj]
  exact hl.algHom (starRingEnd ℂ).toRatAlgHom

/-- $`\operatorname{conj}(\lambda) \in \mathcal{L}` if and only if $`\lambda \in \mathcal{L}`. -/
theorem conj_mem_algebraicLogs_iff {l : ℂ} : conj l ∈ algebraicLogs ↔ l ∈ algebraicLogs :=
  ⟨fun h ↦ by simpa using conj_mem_algebraicLogs h, conj_mem_algebraicLogs⟩

/-- `2πi ∈ 𝓛`, but `2πi` is not a value of the principal logarithm, whose imaginary part is at
most `π`: a definition of `𝓛` through `Complex.log` alone would miss it. -/
example : 2 * (Real.pi : ℂ) * I ∈ algebraicLogs ∧ 2 * (Real.pi : ℂ) * I ∉ Set.range log := by
  refine ⟨by simpa using intCast_mul_two_pi_I_mem_algebraicLogs 1, ?_⟩
  rintro ⟨z, hz⟩
  have h := log_im_le_pi z
  have him : (2 * (Real.pi : ℂ) * I).im = 2 * Real.pi := by simp
  rw [hz, him] at h
  linarith [Real.pi_pos]

example : (Real.log 2 : ℂ) ∈ algebraicLogs ∧ (Real.log 2 : ℂ) = log 2 :=
  ⟨by simpa using ofReal_log_mem_algebraicLogs_iff.2 (isAlgebraic_ratCast ℚ (2 : ℚ)),
    by simp⟩

end TauCeti
