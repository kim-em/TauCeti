/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq

import Mathlib.Tactic.Ring

set_option doc.verso true

/-!
# The Chinese remainder theorem for arbitrary integer moduli

Two integer congruences have a common solution precisely when their residues agree modulo the
greatest common divisor of their moduli. The statement includes negative and zero moduli; in
particular, congruence modulo zero is equality.

Mathlib's {name}`Int.modEq_and_modEq_iff_modEq_lcm` then describes the solution set, when nonempty,
as one congruence class modulo the least common multiple.

## Reference

Victor Shoup, _A Computational Introduction to Number Theory and Algebra_, Exercise 2.18.

## Provenance

The constructive proof was extracted from the principal-congruence-subgroup argument in
{module -checked}`TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic`. That argument was
ported from Chris Birkbeck's AINTLIB project (Apache-2.0), file
LeanModularForms/HeckeRIngs/GLn/CongruenceHecke/Foundation.lean.
-/

public section

namespace Int

variable {m n x y : ℤ}

/-- *Compatible integer congruences have a common solution.* If {lean}`x` and {lean}`y` agree modulo
$`\gcd(m, n)`, then some integer agrees with {lean}`x` modulo {lean}`m` and with {lean}`y` modulo
{lean}`n`.

No sign or nonzero hypotheses on the moduli are needed. -/
theorem exists_modEq_and_modEq_of_modEq_gcd (h : x ≡ y [ZMOD ↑(Int.gcd m n)]) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨x + m * (Int.gcdA m n * k), Int.modEq_add_fac_self,
    Int.modEq_iff_dvd.mpr ⟨Int.gcdB m n * k, ?_⟩⟩
  -- `y = x + gcd(m, n) * k`, and Bézout writes `gcd(m, n) = m * gcdA m n + n * gcdB m n`.
  rw [eq_add_of_sub_eq' hk, Int.gcd_eq_gcd_ab]
  ring

/-- *The compatibility criterion for two integer congruences.* Congruences to {lean}`x` modulo
{lean}`m` and to {lean}`y` modulo {lean}`n` have a simultaneous solution exactly when {lean}`x` and
{lean}`y` agree modulo $`\gcd(m, n)`.

There are no sign or nonzero assumptions: a zero modulus imposes equality. -/
theorem exists_modEq_and_modEq_iff_modEq_gcd :
    (∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD n]) ↔ x ≡ y [ZMOD ↑(Int.gcd m n)] :=
  ⟨fun ⟨_, hzx, hzy⟩ ↦
    (hzx.of_dvd (Int.gcd_dvd_left m n)).symm.trans (hzy.of_dvd (Int.gcd_dvd_right m n)),
    exists_modEq_and_modEq_of_modEq_gcd⟩

end Int

end
