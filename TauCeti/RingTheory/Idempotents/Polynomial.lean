/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Ideal.Quotient.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotents modulo an ideal from coprime factorizations

Let $`I` be an ideal of a commutative ring $`R`, let $`S` be an $`R`-algebra, and let $`s : S` be
idempotent modulo $`IS`. Suppose $`a g + b h = 1` over $`R`, where $`g \equiv X^{m+1}` and
$`h \equiv (X - 1)^{n+1}` modulo $`I`. Then $`a(s) g(s) \equiv s` modulo $`IS`
({forward}`Ideal.aeval_mul_sub_mem_map_of_add_eq_one`). When moreover $`g h` annihilates $`s`, the
element $`a(s) g(s)` is an idempotent of $`S`, so this is how lifts of factorizations of a monic
polynomial over $`R / I` produce lifts of idempotents.

For an idempotent $`b` of a possibly noncommutative $`R`-algebra, a polynomial $`Q` satisfies
$`Q(b) b = Q(1) b` and $`Q(b) (1 - b) = Q(0) (1 - b)` ({forward}`IsIdempotentElem.aeval_mul_self`,
{forward}`IsIdempotentElem.aeval_mul_one_sub`). If an ideal $`I` acts by zero on $`B`, evaluation at
elements of $`B` sees only reductions modulo $`I` ({forward}`Ideal.aeval_eq_of_map_eq`,
{forward}`Ideal.algebraMap_eq_one_of_mk_eq_one`).
-/

public section

open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) {S : Type*} [CommRing S] [Algebra R S]

/-- Let $`a g + b h = 1` over {lean}`R` with $`g \equiv X^{m+1}` and $`h \equiv (X - 1)^{n+1}`
modulo {lean}`I`, and let {lean}`s` be idempotent modulo $`IS`. Then $`a(s) g(s) \equiv s` modulo
$`IS`: there $`g(s) \equiv s^{m+1} = s` and $`h(s) s \equiv (s - 1)^{n+1} s = 0`. -/
theorem aeval_mul_sub_mem_map_of_add_eq_one {s : S}
    (hs : s * s - s ∈ I.map (algebraMap R S)) {a b g h : R[X]} {m n : ℕ}
    (hab : a * g + b * h = 1) (hgmap : g.map (Ideal.Quotient.mk I) = X ^ (m + 1))
    (hhmap : h.map (Ideal.Quotient.mk I) = (X - C 1) ^ (n + 1)) :
    aeval s (a * g) - s ∈ I.map (algebraMap R S) := by
  set J := I.map (algebraMap R S)
  set φ : R ⧸ I →+* S ⧸ J := Ideal.quotientMap J (algebraMap R S) Ideal.le_comap_map
  set t := Ideal.Quotient.mk J s
  have hφ (f : R[X]) :
      Ideal.Quotient.mk J (aeval s f) = (f.map (Ideal.Quotient.mk I)).eval₂ φ t := by
    rw [aeval_def, hom_eval₂, eval₂_map, Ideal.quotientMap_comp_mk]
  have ht : IsIdempotentElem t := Ideal.Quotient.isIdempotentElem_mk_iff.mpr hs
  have htt : (t - 1) ^ (n + 1) * t = 0 := by
    rw [pow_succ, mul_assoc, sub_mul, one_mul, ht.eq, sub_self, mul_zero]
  have hab' := congrArg (fun f : R[X] ↦ (f.map (Ideal.Quotient.mk I)).eval₂ φ t) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, hgmap, hhmap, eval₂_add, eval₂_mul,
    eval₂_pow, eval₂_sub, eval₂_X, map_one, Polynomial.map_one, eval₂_one] at hab'
  rw [← Ideal.Quotient.eq, hφ, Polynomial.map_mul, eval₂_mul, hgmap, eval₂_X_pow]
  linear_combination t * hab' - (eval₂ φ t (b.map (Ideal.Quotient.mk I))) * htt +
    (eval₂ φ t (a.map (Ideal.Quotient.mk I))) * (1 - t) * ht.pow_succ_eq m -
    (eval₂ φ t (a.map (Ideal.Quotient.mk I))) * ht.eq

end Ideal

namespace IsIdempotentElem

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {b : B}

/-- A polynomial evaluated at an idempotent {lean}`b`, multiplied by {lean}`b`, is $`Q(1) b`. -/
theorem aeval_mul_self (hb : IsIdempotentElem b) (Q : R[X]) :
    aeval b Q * b = algebraMap R B (Q.eval 1) * b := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, one_pow, mul_one, mul_assoc, ← pow_succ, hb.pow_succ_eq]

/-- A polynomial evaluated at an idempotent {lean}`b`, multiplied by $`1 - b`, is $`Q(0) (1 - b)`.
-/
theorem aeval_mul_one_sub (hb : IsIdempotentElem b) (Q : R[X]) :
    aeval b Q * (1 - b) = algebraMap R B (Q.eval 0) * (1 - b) := by
  have h := hb.one_sub.aeval_mul_self (Q.comp (1 - X))
  rw [aeval_comp, map_sub, map_one, aeval_X, sub_sub_cancel, eval_comp, eval_sub, eval_one,
    eval_X, sub_self] at h
  exact h

end IsIdempotentElem

namespace Ideal

variable {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {I : Ideal R}
  (hI : ∀ r ∈ I, algebraMap R B r = 0)
include hI

/-- If {lean}`I` acts by zero on {lean}`B`, then {lean}`aeval b Q` depends only on the reduction of
{lean}`Q` modulo {lean}`I`. -/
theorem aeval_eq_of_map_eq (b : B) {P Q : R[X]}
    (h : P.map (Ideal.Quotient.mk I) = Q.map (Ideal.Quotient.mk I)) :
    aeval b P = aeval b Q := by
  have hφ : algebraMap R B = (Ideal.Quotient.lift I (algebraMap R B) hI).comp
      (Ideal.Quotient.mk I) := rfl
  rw [aeval_def, aeval_def, hφ, ← eval₂_map, ← eval₂_map, h]

/-- If {lean}`I` acts by zero on {lean}`B`, an element congruent to $`1` modulo {lean}`I` acts as
$`1`. -/
theorem algebraMap_eq_one_of_mk_eq_one {r : R} (h : Ideal.Quotient.mk I r = 1) :
    algebraMap R B r = 1 := by
  rw [← sub_eq_zero, ← map_one (algebraMap R B), ← map_sub]
  exact hI _ (Ideal.Quotient.eq.mp (h.trans (map_one _).symm))

end Ideal
