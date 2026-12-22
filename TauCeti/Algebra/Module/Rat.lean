/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational scalar actions

Every module over $`\mathbb{Q}` is a module over $`\mathbb{Q}\ge0` by restriction of scalars along
{lean}`algebraMap ℚ≥0 ℚ`. This is deliberately not a global instance: Mathlib already builds
{lean}`Module ℚ≥0 ℚ` structure on $`R` from {forward_lean}`DivisionSemiring R`, so a second global
path would put two structures on types such as $`\mathbb{Q}` itself; they agree by
{name (scope := "Mathlib.Algebra.Module.Rat")}`subsingleton_nnrat_module`, but not definitionally.

Consumers activate it where they need it with {lit}`attribute [local instance] TauCeti.moduleNNRat`.
The typical use is to obtain Mathlib's {name (scope := "Mathlib.RingTheory.Binomial")}`BinomialRing`
instance — which is stated for a {lean}`Module ℚ≥0` — on a possibly noncommutative
$`\mathbb{Q}`-algebra such as a universal enveloping algebra, so that
{name (scope := "Mathlib.RingTheory.Binomial")}`Ring.choose` elaborates there.

Over a semiring that is a $`\mathbb{Q}`-module, scaling by $`(n : \mathbb{Q})^{-1}` undoes
multiplication by a nonzero natural number $`n`. More generally, multiplication by a nonzero integer
is bijective on any module over a division ring of characteristic zero.

## Main definitions

* {forward}`TauCeti.moduleNNRat`: the $`\mathbb{Q}\ge0`-module structure on a $`\mathbb{Q}`-module.

## Main statements

* {forward}`TauCeti.inv_natCast_smul_natCast_mul`: $`(n : \mathbb{Q})^{-1} \cdot (n \cdot x) = x`
  for $`n \ne 0`.
* {forward}`TauCeti.inv_natCast_mul_smul_nsmul`:
  $`((n \cdot m : \mathbb{N}) : \mathbb{Q})^{-1} \cdot (n \cdot x) = (m : \mathbb{Q})^{-1} \cdot x`
  for $`n \ne 0`.
* {forward}`TauCeti.bijective_zsmul_of_ne_zero`: multiplication by a nonzero integer is bijective on
  a module over a division ring of characteristic zero.
-/

public section

namespace TauCeti

/-- The nonnegative-rational module structure induced on a rational module. -/
@[instance_reducible]
def moduleNNRat {A : Type*} [AddCommMonoid A] [Module ℚ A] : Module ℚ≥0 A :=
  Module.compHom _ (algebraMap ℚ≥0 ℚ)

/-- Over a semiring that is a $`\mathbb{Q}`-module, $`(n : \mathbb{Q})^{-1} \cdot` undoes
multiplication by a nonzero natural number {lean}`n`. -/
theorem inv_natCast_smul_natCast_mul {A : Type*} [Semiring A] [Module ℚ A] {n : ℕ} (hn : n ≠ 0)
    (x : A) : (n : ℚ)⁻¹ • ((n : A) * x) = x := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hn)]

/-- In a $`\mathbb{Q}`-module, a factor $`n \ne 0` of $`n \cdot m` cancels against $`n \cdot`:
$`((n \cdot m : \mathbb{N}) : \mathbb{Q})^{-1} \cdot (n \cdot x) = (m : \mathbb{Q})^{-1} \cdot x`.
-/
theorem inv_natCast_mul_smul_nsmul {A : Type*} [AddCommMonoid A] [Module ℚ A] {n m : ℕ}
    (hn : n ≠ 0) (x : A) : ((n * m : ℕ) : ℚ)⁻¹ • (n • x) = (m : ℚ)⁻¹ • x := by
  rw [Nat.cast_mul, mul_inv_rev, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hn)]

/-- Multiplication by a nonzero integer is bijective on a module over a division ring of
characteristic zero. -/
theorem bijective_zsmul_of_ne_zero (K : Type*) {M : Type*} [DivisionRing K] [CharZero K]
    [AddCommGroup M] [Module K M] {n : ℤ} (hn : n ≠ 0) : Function.Bijective fun x : M ↦ n • x := by
  simpa only [← Int.cast_smul_eq_zsmul K] using
    (Int.cast_ne_zero.mpr hn : (n : K) ≠ 0).isUnit.smul_bijective (β := M)

end TauCeti
