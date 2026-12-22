/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Span
import Mathlib.NumberTheory.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of lifts of power maps

Let $`\varphi` be a ring endomorphism of a commutative ring $`R` that lifts the $`q`-th power map
modulo an element $`c`, in the sense that $`c \mid \varphi a - a^q` for every $`a`. The typical case
is a lift of the Frobenius of $`R / pR`, for a prime $`p`, with $`c = p` and $`q = p`. Then the
$`i`-th iterate of $`\varphi` lifts the $`q^i`-th power map modulo $`c`. This is the congruence
$`\sigma^i(a) \equiv a^{p^i}` modulo $`p` used in integrality arguments for Hazewinkel's functional
equation.

If a ring map $`f` intertwines $`\varphi` with the $`q`-th power map exactly, then it intertwines
the $`n`-th iterate of $`\varphi` with the $`q^n`-th power map.

Similarly, if $`\varphi` sends a single element $`q` exactly to $`q^p`, as the Frobenius lift of the
$`q`-de Rham prism does, then $`\varphi^s` sends $`q` to $`q^{p^s}`.

When moreover $`c` divides $`q`, raising to $`q`-th powers improves a congruence modulo $`c` by one
power of $`c`: $`a \equiv b` modulo $`c` gives $`a^{q^k} \equiv b^{q^k}` modulo $`c^{k + 1}`. This
is Mathlib's {name (scope := "Mathlib.LinearAlgebra.SModEq.Pow")}`SModEq.pow_pow_add_one` for the
ideal $`(c)`. For a lift $`\varphi` it turns the congruence $`\varphi a \equiv a^q` into
$`(\varphi a)^{q^k} \equiv a^{q^{k + 1}}` modulo $`c^{k + 1}`, which is what makes ghost components
of Witt-type vectors compatible with $`\varphi`.

## Main results

* {forward}`RingHom.map_pow_endomorphism_apply`: if $`f(\varphi(a)) = f(a)^q` for every $`a`, then
  $`f ((\varphi^n) a) = f a^{q^n}`.
* {forward}`TauCeti.pow_apply_of_apply_eq_pow`: if $`\varphi q = q^p` exactly, then
  $`\varphi^s q = q^{p^s}`.
* {forward}`TauCeti.dvd_pow_apply_sub_pow_pow`: if $`c \mid \varphi a - a^q` for all $`a`, then
  $`c \mid \varphi^i a - a^{q^i}`.
* {forward}`TauCeti.pow_factorization_succ_dvd_pow_sub_pow`: if $`p \mid u - v`, then
  $`p^{\operatorname{factorization}(m)(p) + 1} \mid u^m - v^m`, without primality assumptions on
  $`p`.
-/

public section

/-- If a ring map intertwines an endomorphism with the {lean}`q`-th power map, it intertwines
its {lean}`n`-th iterate with the $`q^n`-th power map. -/
theorem RingHom.map_pow_endomorphism_apply {A B : Type*} [Semiring A] [Semiring B]
    (f : A →+* B) {φ : A →+* A} {q : ℕ} (hφ : ∀ a, f (φ a) = f a ^ q)
    (n : ℕ) (a : A) : f ((φ ^ n) a) = f a ^ q ^ n := by
  have h : Function.Semiconj f φ (fun b : B ↦ b ^ q) := hφ
  simpa only [RingHom.coe_pow, pow_iterate] using (h.iterate_right n).eq a

namespace TauCeti

/-- If a ring endomorphism {lean}`φ` satisfies $`\varphi(q) = q^p`, its iterates satisfy
$`\varphi^s(q) = q^{p^s}`. -/
theorem pow_apply_of_apply_eq_pow {R : Type*} [Semiring R] {φ : R →+* R} {q : R} {p : ℕ}
    (hq : φ q = q ^ p) (s : ℕ) : (φ ^ s) q = q ^ p ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [RingHom.coe_pow, Function.iterate_succ_apply', ← RingHom.coe_pow, ih, map_pow, hq,
      ← pow_mul, ← pow_succ']

variable {R : Type*} [CommRing R]

/-- A congruence modulo a natural number {lean}`p` gives a congruence between {lean}`m`-th powers
modulo {lean}`p ^ (m.factorization p + 1)`. This holds for all {lean}`p` and {lean}`m`, including
zero, without assuming that {lean}`p` is prime. -/
theorem pow_factorization_succ_dvd_pow_sub_pow {p : ℕ} {u v : R}
    (h : (p : R) ∣ u - v) (m : ℕ) :
    (p : R) ^ (m.factorization p + 1) ∣ u ^ m - v ^ m := by
  refine (dvd_sub_pow_of_dvd_sub h (m.factorization p)).trans ?_
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p, pow_mul, pow_mul]
  exact sub_dvd_pow_sub_pow _ _ _

/-- If a ring endomorphism {lean}`φ` lifts the {lean}`q`-th power map modulo {lean}`c`, that is
{lean}`c ∣ φ a - a ^ q` for every {lean}`a`, then its {lean}`i`-th iterate lifts the $`q^i`-th power
map: $`c \mid \varphi^i a - a^{q^i}`. -/
theorem dvd_pow_apply_sub_pow_pow {c : R} {q : ℕ} {φ : R →+* R} (hφ : ∀ a, c ∣ φ a - a ^ q)
    (i : ℕ) (a : R) : c ∣ (φ ^ i) a - a ^ q ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, pow_succ, pow_mul]
    -- `φ (φⁱ a) ≡ (φⁱ a) ^ q ≡ (a ^ q ^ i) ^ q`
    have := dvd_add (hφ ((φ ^ i) a)) (ih.trans (sub_dvd_pow_sub_pow _ _ q))
    rwa [sub_add_sub_cancel] at this

end TauCeti
