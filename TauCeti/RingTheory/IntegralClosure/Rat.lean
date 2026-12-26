/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational algebraic integers

$`\mathbb{Z}` is integrally closed in $`\mathbb{Q}`, so an algebraic integer that happens to be
rational is an integer. This file records the numerical reading of that fact: an identity
$`n \cdot z = m` between an algebraic integer $`z` and two natural numbers is a divisibility
$`n \mid m`. It holds in an arbitrary ring of characteristic zero, which need not contain $`m / n`:
scaling the roots of a monic integer polynomial $`p` killing $`z` by $`n` gives one with the integer
root $`m`, so $`n \mid m` by the rational root test in $`\mathbb{Z}`.

## Main results

* {forward}`IsIntegral.dvd_of_natCast_mul_eq`: if $`(n : k) \cdot z = m` with $`z` integral over
  $`\mathbb{Z}` in a ring of characteristic zero, then $`n \mid m`.
-/

public section

open Polynomial

/-- *A rational algebraic integer is an integer*, read as a divisibility: if $`n \cdot z = m` for
natural numbers {lean}`m` and {lean}`n`, and {lean}`z` is integral over $`\mathbb{Z}` in a ring of
characteristic zero, then {lean}`n` divides {lean}`m`. -/
theorem IsIntegral.dvd_of_natCast_mul_eq {k : Type*} [Ring k] [CharZero k] {m n : ℕ} {z : k}
    (hz : IsIntegral ℤ z) (h : (n : k) * z = m) : n ∣ m := by
  obtain ⟨p, hp, hpz⟩ := hz
  -- scaling the roots of `p` by `n` moves the root `z` to the integer `n * z = m`
  have hm : (p.scaleRoots n).eval (m : ℤ) = 0 := by
    have := scaleRoots_aeval_eq_zero (r := (n : ℤ)) hpz
    rw [map_natCast, h, ← map_natCast (algebraMap ℤ k), aeval_algebraMap_apply] at this
    simpa using this
  -- so `m / n` is a root of the monic `p`, and the rational root test gives `n ∣ m`
  exact Int.natCast_dvd_natCast.mp (IsIntegrallyClosed.dvd_of_eval_scaleRoots_eq_zero hp hm)
