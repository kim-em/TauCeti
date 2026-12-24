/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.CommunicationComplexity.FoolingSet
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# The communication complexity of equality

Alice and Bob hold $`n`-bit strings $`x` and $`y` and want to learn whether $`x = y`. For $`n \ge 1`
this needs $`n + 1` bits: Alice sends her string and Bob announces the answer, and no protocol does
better. For the lower bound, the diagonal pairs $`(x, x)` form a fooling set with value {name}`true`
of $`2^n` pairs, and equality takes the value {name}`false` off the diagonal, so
$`2^n < 2^{D(\mathrm{EQ}_n)}`. For $`n = 0` there is a single string, equality is constantly
{name}`true`, and its communication complexity is $`0`.

## Main definitions

* {forward_lean}`TauCeti.CommunicationComplexity.equality n`: equality of two $`n`-bit strings.

## Main statements

* {forward}`TauCeti.CommunicationComplexity.isFoolingSet_equality_diag`: the diagonal is a fooling
  set of equality with value {name}`true`.
* {forward}`TauCeti.CommunicationComplexity.commComplexity_equality`: $`D(\mathrm{EQ}_n) = n + 1`
  for $`n \ge 1`.
* {forward}`TauCeti.CommunicationComplexity.commComplexity_equality_zero`: $`D(\mathrm{EQ}_0) = 0`.

## References

* Troy Lee and Adi Shraibman, _Lower Bounds in Communication Complexity_, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, p. 2 and p. 44.
* Sanjeev Arora and Boaz Barak, _Computational Complexity: A Modern Approach_, draft of January
  2007, Chapter 12, Lemma 12.4, p. 12.3.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

/-- Equality of two {lean}`n`-bit strings: {name}`true` exactly when $`x = y`. -/
def equality (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-- Equality of {lean}`x` and {lean}`y` is {name}`true` exactly when $`x = y`. -/
@[simp]
theorem equality_eq_true {n : ℕ} {x y : Fin n → Bool} : equality n x y = true ↔ x = y :=
  decide_eq_true_iff

/-- Equality of {lean}`x` and {lean}`y` is {name}`false` exactly when $`x \ne y`. -/
@[simp]
theorem equality_eq_false {n : ℕ} {x y : Fin n → Bool} : equality n x y = false ↔ x ≠ y :=
  decide_eq_false_iff_not

/-- The diagonal pairs $`(x, x)` form a fooling set of equality with value {name}`true`: for
$`x \ne x'` the crossed pair $`(x, x')` has value {name}`false`. -/
theorem isFoolingSet_equality_diag (n : ℕ) :
    IsFoolingSet (equality n) true (univ : Finset (Fin n → Bool)).diag := by
  refine isFoolingSet_iff.2 ⟨fun q hq => equality_eq_true.2 (mem_diag.1 hq).2, ?_⟩
  rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' hne
  obtain rfl : x = y := (mem_diag.1 hq).2
  obtain rfl : x' = y' := (mem_diag.1 hq').2
  exact Or.inl (by simpa using fun h : x = x' => hne (h ▸ rfl))

/-- For $`n \ge 1`, the communication complexity of equality of {lean}`n`-bit strings is $`n + 1`.
-/
theorem commComplexity_equality {n : ℕ} (hn : n ≠ 0) : commComplexity (equality n) = n + 1 := by
  refine commComplexity_eq_add_one_of_isFoolingSet (by simp) (isFoolingSet_equality_diag n)
    (by simp) ?_
  -- equality is `false` at the constant strings `false` and `true`, which differ at `0`
  exact ⟨fun _ => false, fun _ => true, equality_eq_false.2 fun h =>
    Bool.false_ne_true (congrFun h ⟨0, Nat.pos_of_ne_zero hn⟩)⟩

/-- For $`n = 0` there is a single string, equality is constantly {name}`true`, and its
communication complexity is $`0`. -/
@[simp]
theorem commComplexity_equality_zero : commComplexity (equality 0) = 0 := by
  have h : equality 0 = fun _ _ => true :=
    funext₂ fun x y => equality_eq_true.2 (Subsingleton.elim x y)
  rw [h, commComplexity_const]

end TauCeti.CommunicationComplexity
