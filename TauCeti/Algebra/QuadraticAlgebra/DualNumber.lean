/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.DualNumber.Basic
import Mathlib.RingTheory.DualNumber
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadratic algebras with a repeated root

The quadratic algebra $`\operatorname{QuadraticAlgebra}(R, 0, 0)` is $`R[X]/(X^2)`, which is
Mathlib's ring of dual numbers $`R[\varepsilon]`. Mathlib's equivalence
{name}`QuadraticAlgebra.algEquivDualNumber` sends the generator $`\omega` to $`\varepsilon`; it is
the lift at $`\varepsilon`, with inverse {name}`DualNumber.lift` at $`\omega`. This file records its
coordinates.

More generally, when the defining polynomial $`X^2 - bX - a` of
{forward_lean}`QuadraticAlgebra R a b` is the square $`(X - r)^2`, that is $`a = -r^2` and
$`b = 2r`, the change of generator $`\omega \mapsto \omega - r` identifies the algebra with the dual
numbers
({forward (full := QuadraticAlgebra.algEquivDualNumberOfDoubleRoot)}`algEquivDualNumberOfDoubleRoot`).

In such an algebra the norm of $`x + y\omega` is $`(x + ry)^2`, and over a reduced ring the
nilpotent elements are exactly those with $`x + ry = 0`. In particular the algebra is not
reduced over a nontrivial ring, since the dual numbers are not. Whenever $`b = 0`, the trace of
$`x + y\omega` is $`2x`.
-/

public section

open DualNumber TrivSqZeroExt

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R]

theorem algEquivDualNumber_omega : algEquivDualNumber R (ω : QuadraticAlgebra R 0 0) = ε := by
  simp [algEquivDualNumber]

theorem fst_algEquivDualNumber (z : QuadraticAlgebra R 0 0) :
    (algEquivDualNumber R z).fst = z.re := by
  simp [algEquivDualNumber]

theorem snd_algEquivDualNumber (z : QuadraticAlgebra R 0 0) :
    (algEquivDualNumber R z).snd = z.im := by
  simp [algEquivDualNumber]

theorem algEquivDualNumber_symm_eps :
    (algEquivDualNumber R).symm ε = ω := by
  rw [AlgEquiv.symm_apply_eq, algEquivDualNumber_omega]

/-- The inverse of {name}`algEquivDualNumber` reads off the two coordinates of a dual number. -/
@[simp]
theorem algEquivDualNumber_symm_apply (x : R[ε]) :
    (algEquivDualNumber R).symm x = ⟨x.fst, x.snd⟩ := by
  rw [AlgEquiv.symm_apply_eq]
  ext <;> simp

/-- A quadratic algebra whose defining polynomial is $`(X - r)^2` is the ring of dual numbers,
with $`\omega \mapsto r + \varepsilon`. -/
def algEquivDualNumberOfDoubleRoot {a b : R} (r : R) (ha : a = -r ^ 2) (hb : b = 2 * r) :
    QuadraticAlgebra R a b ≃ₐ[R] R[ε] :=
  (changeGeneratorEquiv 0 0 1 r (by simp [ha]) (by simp [hb])).trans (algEquivDualNumber R)

@[simp]
theorem fst_algEquivDualNumberOfDoubleRoot {a b : R} (r : R) (ha : a = -r ^ 2)
    (hb : b = 2 * r) (z : QuadraticAlgebra R a b) :
    (algEquivDualNumberOfDoubleRoot r ha hb z).fst = z.re + r * z.im := by
  simp [algEquivDualNumberOfDoubleRoot, mul_comm]

@[simp]
theorem snd_algEquivDualNumberOfDoubleRoot {a b : R} (r : R) (ha : a = -r ^ 2)
    (hb : b = 2 * r) (z : QuadraticAlgebra R a b) :
    (algEquivDualNumberOfDoubleRoot r ha hb z).snd = z.im := by
  simp [algEquivDualNumberOfDoubleRoot]

theorem algEquivDualNumberOfDoubleRoot_omega {a b : R} (r : R) (ha : a = -r ^ 2)
    (hb : b = 2 * r) :
    algEquivDualNumberOfDoubleRoot r ha hb (ω : QuadraticAlgebra R a b) = inl r + ε := by
  ext <;> simp

/-- The inverse of {name}`algEquivDualNumberOfDoubleRoot` sends $`x + y\varepsilon` to
$`(x - ry) + y\omega`. -/
@[simp]
theorem algEquivDualNumberOfDoubleRoot_symm_apply {a b : R} (r : R) (ha : a = -r ^ 2)
    (hb : b = 2 * r) (x : R[ε]) :
    (algEquivDualNumberOfDoubleRoot r ha hb).symm x = ⟨x.fst - r * x.snd, x.snd⟩ := by
  rw [AlgEquiv.symm_apply_eq]
  ext <;> simp

/-- When the defining polynomial is $`(X - r)^2`, the norm of $`x + y\omega` is $`(x + ry)^2`. -/
theorem norm_eq_sq_of_double_root {a b : R} (r : R) (ha : a = -r ^ 2) (hb : b = 2 * r)
    (z : QuadraticAlgebra R a b) : norm z = (z.re + r * z.im) ^ 2 := by
  subst ha hb
  rw [norm_def]
  ring

/-- When $`b = 0`, so in particular in {lean}`QuadraticAlgebra R 0 0`, the trace of $`x + y\omega`
is $`2x`. -/
theorem trace_eq_two_mul_re {a : R} (z : QuadraticAlgebra R a 0) : trace z = 2 * z.re := by
  simp [trace_def]

/-- Over a reduced ring, when the defining polynomial is $`(X - r)^2`, an element $`x + y\omega` is
nilpotent exactly when $`x + ry = 0`. For {lean}`QuadraticAlgebra R 0 0` (take $`r = 0`) the
nilpotent elements form the line $`R \omega`. -/
theorem isNilpotent_iff_of_double_root [IsReduced R] {a b : R} (r : R) (ha : a = -r ^ 2)
    (hb : b = 2 * r) {z : QuadraticAlgebra R a b} :
    IsNilpotent z ↔ z.re + r * z.im = 0 := by
  rw [← IsNilpotent.map_iff (algEquivDualNumberOfDoubleRoot r ha hb).injective,
    isNilpotent_iff_isNilpotent_fst, isNilpotent_iff_eq_zero,
    fst_algEquivDualNumberOfDoubleRoot]

/-- Over a nontrivial ring, a quadratic algebra whose defining polynomial is $`(X - r)^2` is not
reduced, since the dual numbers are not. -/
theorem not_isReduced_of_double_root [Nontrivial R] {a b : R} (r : R) (ha : a = -r ^ 2)
    (hb : b = 2 * r) : ¬IsReduced (QuadraticAlgebra R a b) := fun _ ↦
  DualNumber.not_isReduced <|
    isReduced_of_injective (algEquivDualNumberOfDoubleRoot r ha hb).symm (AlgEquiv.injective _)

end QuadraticAlgebra
