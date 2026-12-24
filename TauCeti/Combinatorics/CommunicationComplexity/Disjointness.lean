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
# The communication complexity of disjointness

Alice and Bob hold $`n`-bit strings $`x` and $`y`, the indicator functions of two subsets of
{forward_lean}`Fin n`, and want to learn whether no position carries {name}`true` in both. For
$`n \ge 1` this needs $`n + 1` bits: Alice sends her string and Bob announces the answer, and no
protocol does better. For the lower bound, the pairs $`(x, \neg x)` of a string and its complement
form a fooling set with value {name}`true` of $`2^n` pairs: for $`x \ne x'` some position has
$`x i \ne x' i`, and there $`x` meets $`\neg x'` or $`x'` meets $`\neg x`. Disjointness takes the
value {name}`false` at the pair of all-{name}`true` strings, so
$`2^n < 2^{D(\operatorname{DISJ}_n)}`. For $`n = 0` there is a single string, disjointness is
constantly {name}`true`, and its communication complexity is $`0`.

## Main definitions

* {forward_lean}`TauCeti.CommunicationComplexity.disjointness n`: disjointness of two $`n`-bit
  strings.

## Main statements

* {forward}`TauCeti.CommunicationComplexity.isFoolingSet_disjointness_compl`: the pairs of a string
  and its complement form a fooling set of disjointness with value {name}`true`.
* {forward}`TauCeti.CommunicationComplexity.commComplexity_disjointness`:
  $`D(\operatorname{DISJ}_n) = n + 1` for $`n \ge 1`.
* {forward}`TauCeti.CommunicationComplexity.commComplexity_disjointness_zero`:
  $`D(\operatorname{DISJ}_0) = 0`.

## References

* Troy Lee and Adi Shraibman, _Lower Bounds in Communication Complexity_, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, p. 2 and pp. 17 to 18.
* Sanjeev Arora and Boaz Barak, _Computational Complexity: A Modern Approach_, draft of January
  2007, Chapter 12, Lemma 12.4, p. 12.3.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

/-- Disjointness of two {lean}`n`-bit strings: {name}`true` exactly when no position carries
{name}`true` in both {lean}`x` and {lean}`y`. -/
def disjointness (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (∀ i, ¬(x i = true ∧ y i = true))

/-- Disjointness of {lean}`x` and {lean}`y` is {name}`true` exactly when no position carries
{name}`true` in both. -/
@[simp]
theorem disjointness_eq_true {n : ℕ} {x y : Fin n → Bool} :
    disjointness n x y = true ↔ ∀ i, ¬(x i = true ∧ y i = true) :=
  decide_eq_true_iff

/-- Disjointness of {lean}`x` and {lean}`y` is {name}`false` exactly when some position carries
{name}`true` in both. -/
@[simp]
theorem disjointness_eq_false {n : ℕ} {x y : Fin n → Bool} :
    disjointness n x y = false ↔ ∃ i, x i = true ∧ y i = true := by
  rw [disjointness, decide_eq_false_iff_not, not_forall_not]

/-- The pairs $`(x, \neg x)` of a string and its complement form a fooling set of disjointness with
value {name}`true`: for $`x \ne x'` some position has $`x i \ne x' i`, and there $`x` meets
$`\neg x'` or $`x'` meets $`\neg x`. -/
theorem isFoolingSet_disjointness_compl (n : ℕ) :
    IsFoolingSet (disjointness n) true
      ((univ : Finset (Fin n → Bool)).image fun x => (x, fun i => !x i)) := by
  refine isFoolingSet_iff.2 ⟨fun q hq => ?_, fun q hq q' hq' hne => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hq
    simp
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hq
    obtain ⟨x', -, rfl⟩ := mem_image.1 hq'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun h : x = x' => hne (h ▸ rfl)
    -- at a position `i` with `x i ≠ x' i`, the string with `true` at `i` meets the complement
    -- of the other
    cases hx : x i
    · -- `x' i = true` meets `!x i = true`
      have hx' : x' i = true := Bool.eq_true_of_ne_false fun h => hi (hx.trans h.symm)
      exact Or.inr <| Bool.ne_true_of_eq_false <|
        disjointness_eq_false.2 ⟨i, hx', by simp [hx]⟩
    · -- `x i = true` meets `!x' i = true`
      have hx' : x' i = false := Bool.eq_false_iff.2 fun h => hi (hx.trans h.symm)
      exact Or.inl <| Bool.ne_true_of_eq_false <|
        disjointness_eq_false.2 ⟨i, hx, by simp [hx']⟩

/-- For $`n \ge 1`, the communication complexity of disjointness of {lean}`n`-bit strings is
$`n + 1`. -/
theorem commComplexity_disjointness {n : ℕ} (hn : n ≠ 0) :
    commComplexity (disjointness n) = n + 1 := by
  refine commComplexity_eq_add_one_of_isFoolingSet (by simp) (isFoolingSet_disjointness_compl n)
    ?_ ?_
  · -- the pairs `(x, ¬x)` are distinct for distinct `x`
    rw [card_image_of_injective _ fun _ _ h => congrArg Prod.fst h]
    simp
  · -- disjointness is `false` at the pair of all-`true` strings, which meet at `0`
    exact ⟨fun _ => true, fun _ => true,
      disjointness_eq_false.2 ⟨⟨0, Nat.pos_of_ne_zero hn⟩, rfl, rfl⟩⟩

/-- For $`n = 0` there is a single string, disjointness is constantly {name}`true`, and its
communication complexity is $`0`. -/
@[simp]
theorem commComplexity_disjointness_zero : commComplexity (disjointness 0) = 0 := by
  have h : disjointness 0 = fun _ _ => true :=
    funext₂ fun _ _ => disjointness_eq_true.2 fun i => i.elim0
  rw [h, commComplexity_const]

end TauCeti.CommunicationComplexity
