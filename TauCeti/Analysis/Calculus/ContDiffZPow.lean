/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral powers of a $`C^n` function

Mathlib provides {name}`ContDiffAt.pow` for natural powers and {name}`ContDiffAt.inv` for the
inverse of a nonvanishing function, but no lemma for an integral power. This file supplies the
missing combination for functions valued in a normed division algebra $`\mathbb{k}'` over
$`\mathbb{k}`: an integral power of $`f` is as smooth as $`f` is, either away from a zero of $`f` or
for a nonnegative exponent. The hypothesis is the one carried by Mathlib's
{name (scope := "Mathlib.Analysis.Calculus.Deriv.ZPow")}`DifferentiableAt.zpow`.

## Main results

* {forward}`ContDiffWithinAt.zpow`: $`z \mapsto f(z)^{m}` with $`m \in \mathbb{Z}` is $`C^n` within
  a set at a point where $`f` is $`C^n` and either $`f` does not vanish or $`m` is nonnegative.
* {forward}`ContDiffAt.zpow`, {forward}`ContDiffOn.zpow` and {forward}`ContDiff.zpow`: the remaining
  members of the family, with the hypotheses of
  {name (scope := "Mathlib.Analysis.Calculus.Deriv.ZPow")}`DifferentiableOn.zpow` and
  {name (scope := "Mathlib.Analysis.Calculus.Deriv.ZPow")}`Differentiable.zpow`.
-/

public section

variable {𝕜 E 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedDivisionRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] {f : E → 𝕜'} {s : Set E} {x : E} {m : ℤ}
  {n : WithTop ℕ∞}

/-- An integral power of a $`C^n` function is $`C^n` within a set at a point where the function does
not vanish, and also, whatever the value there, for a nonnegative exponent. -/
@[fun_prop]
theorem ContDiffWithinAt.zpow (hf : ContDiffWithinAt 𝕜 n f s x) (h : f x ≠ 0 ∨ 0 ≤ m) :
    ContDiffWithinAt 𝕜 n (fun z ↦ f z ^ m) s x := by
  obtain ⟨i, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using hf.pow i
  rcases h with hx | hi
  · simpa [Ring.inverse_eq_inv, Function.comp_def] using (contDiffAt_ringInverse 𝕜
      (Units.mk0 _ (pow_ne_zero i hx))).comp_contDiffWithinAt x (hf.pow i)
  · obtain rfl : i = 0 := by omega
    simp [contDiffWithinAt_const]

/-- An integral power of a $`C^n` function is $`C^n` at a point where the function does not vanish,
and also, whatever the value there, for a nonnegative exponent. -/
@[fun_prop]
theorem ContDiffAt.zpow (hf : ContDiffAt 𝕜 n f x) (h : f x ≠ 0 ∨ 0 ≤ m) :
    ContDiffAt 𝕜 n (fun z ↦ f z ^ m) x :=
  hf.contDiffWithinAt.zpow h

/-- An integral power of a $`C^n` function is $`C^n` on a set where the function does not vanish,
and also, whatever its values there, for a nonnegative exponent. -/
@[fun_prop]
theorem ContDiffOn.zpow (hf : ContDiffOn 𝕜 n f s) (h : (∀ z ∈ s, f z ≠ 0) ∨ 0 ≤ m) :
    ContDiffOn 𝕜 n (fun z ↦ f z ^ m) s :=
  fun z hz ↦ (hf z hz).zpow (h.imp_left fun h ↦ h z hz)

/-- An integral power of a $`C^n` function is $`C^n` if the function does not vanish, and also,
whatever its values, for a nonnegative exponent. -/
@[fun_prop]
theorem ContDiff.zpow (hf : ContDiff 𝕜 n f) (h : (∀ z, f z ≠ 0) ∨ 0 ≤ m) :
    ContDiff 𝕜 n (fun z ↦ f z ^ m) :=
  contDiff_iff_contDiffAt.2 fun z ↦ hf.contDiffAt.zpow (h.imp_left fun h ↦ h z)
