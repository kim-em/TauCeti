/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# The carry from $`\mathbb{Z}/4` to $`\mathbb{F}_2`

A residue $`x` modulo four has canonical representative {name}`ZMod.val` of $`x`, in
$`\{0, 1, 2, 3\}`, whose binary digits are $`x \bmod 2` and the carry
$`\lfloor \operatorname{val}(x) / 2 \rfloor`. Reducing the carry modulo two gives the function
{forward}`ZMod.carryFour`, a map $`\mathbb{Z}/4 \to \mathbb{F}_2`. Its failure to be additive is
measured by the product of the residues modulo two:
$`\lfloor (u + v)/2 \rfloor = \lfloor u/2 \rfloor + \lfloor v/2 \rfloor + (u \bmod 2)(v \bmod 2)`.
This is the identity behind the vanishing of the cup square of a class of $`H^1(G, \mathbb{F}_2)`
that lifts to a character to $`\mathbb{Z}/4`.

## Main results

* {forward}`ZMod.carryFour`: the carry
  $`\lfloor \operatorname{val}(x) / 2 \rfloor : \mathbb{Z}/4 \to \mathbb{F}_2`.
* {forward}`ZMod.carryFour_add`: *the carry identity*
  $`\lfloor (u + v)/2 \rfloor = \lfloor u/2 \rfloor + \lfloor v/2 \rfloor + (u \bmod 2)(v \bmod 2)`.
* {forward}`ZMod.carryFour_zero`: the carry of $`0` is $`0`.
* {forward}`ZMod.cast_add_two_mul_cast_sub_mul`: the lift $`(u, s) \mapsto u + 2s` of a pair of
  residues modulo two to $`\mathbb{Z}/4` is additive up to the carry $`u v` in the second
  coordinate.
* {forward}`ZMod.cast_cast_add_two_mul_cast`: that lift reduces to its first coordinate modulo $`2`.
* {forward}`ZMod.cast_add_two_mul_cast_sub_add_eq_zero`: if $`a - b + c = 0` and $`p - q + r = c a`
  in $`\mathbb{F}_2`, the lifts $`a + 2 p`, $`b + 2 q`, $`c + 2 r` have alternating sum $`0` in
  $`\mathbb{Z}/4`.
* {forward}`ZMod.castHom_eq_zero_of_two_smul_eq_zero`: an element of $`\mathbb{Z}/4` killed by $`2`
  reduces to $`0` modulo $`2`.
* {forward}`ZMod.eq_zero_or_eq_one_or_eq_two_or_eq_three`: every residue modulo four is $`0`, $`1`,
  $`2` or $`3`.
* {forward}`TauCeti.forall_multiplicative_zmod_four`: a statement holds on
  {forward_lean}`C₄ = Multiplicative (ZMod 4)` iff it holds at $`\operatorname{ofAdd}(0)`,
  $`\operatorname{ofAdd}(1)`, $`\operatorname{ofAdd}(2)` and $`\operatorname{ofAdd}(3)`.
* {forward}`TauCeti.univ_multiplicative_zmod_four`: the elements of $`C_4` are
  $`\operatorname{ofAdd}(0)`, $`\operatorname{ofAdd}(1)`, $`\operatorname{ofAdd}(2)` and
  $`\operatorname{ofAdd}(3)`.
-/

public section

namespace ZMod

/-- The carry $`\lfloor \operatorname{val}(x) / 2 \rfloor : \mathbb{Z}/4 \to \mathbb{F}_2`: the
binary digit of weight two of the canonical representative of a residue modulo four. -/
def carryFour (x : ZMod 4) : ZMod 2 := ((x.val / 2 : ℕ) : ZMod 2)

/-- The carry of $`0` is $`0`. -/
@[simp]
theorem carryFour_zero : carryFour 0 = 0 := by
  decide

/-- *The carry identity in $`\mathbb{Z}/4`*:
$`\lfloor (u + v)/2 \rfloor = \lfloor u/2 \rfloor + \lfloor v/2 \rfloor + (u \bmod 2)(v \bmod 2)` in
$`\mathbb{F}_2`. -/
@[simp]
theorem carryFour_add (u v : ZMod 4) :
    carryFour (u + v) = carryFour u + carryFour v + (cast u : ZMod 2) * cast v := by
  decide +revert

/-- *The lift $`(u, s) \mapsto u + 2s` of two residues modulo two to $`\mathbb{Z}/4` is additive up
to the carry*: $`(u + v) + 2 (s + t - u v) = (u + 2 s) + (v + 2 t)` in $`\mathbb{Z}/4`, where the
residues are lifted through {name}`ZMod.cast`. This is the identity that turns a character
$`G \to \mathbb{F}_2` with vanishing cup square into a character $`G \to \mathbb{Z}/4`. -/
theorem cast_add_two_mul_cast_sub_mul (u v s t : ZMod 2) :
    (cast (u + v) : ZMod 4) + 2 * cast (s + t - u * v) =
      (cast u + 2 * cast s) + (cast v + 2 * cast t) := by
  decide +revert

/-- The lift $`(u, s) \mapsto u + 2s` on the three faces of a $`2`-simplex: if $`a - b + c = 0` and
$`p - q + r = c a` in $`\mathbb{F}_2`, the lifts $`a + 2 p`, $`b + 2 q`, $`c + 2 r` have alternating
sum $`0` in $`\mathbb{Z}/4`. -/
theorem cast_add_two_mul_cast_sub_add_eq_zero {a b c p q r : ZMod 2} (h : a - b + c = 0)
    (h' : p - q + r = c * a) :
    ((cast a : ZMod 4) + 2 * cast p) - ((cast b : ZMod 4) + 2 * cast q) +
      ((cast c : ZMod 4) + 2 * cast r) = 0 := by
  obtain rfl : b = c + a := eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← h]; ring)
  obtain rfl : q = r + p - c * a :=
    eq_of_sub_eq_zero (by rw [← neg_eq_zero, ← sub_eq_zero.2 h']; ring)
  rw [cast_add_two_mul_cast_sub_mul c a r p]
  ring

/-- The lift $`u + 2s` of a pair of residues modulo two reduces to {lean}`u` modulo $`2`. -/
@[simp]
theorem cast_cast_add_two_mul_cast (u s : ZMod 2) :
    (cast ((cast u : ZMod 4) + 2 * cast s) : ZMod 2) = u := by
  decide +revert

/-- An element of $`\mathbb{Z}/4` killed by $`2` reduces to $`0` modulo $`2`. -/
theorem castHom_eq_zero_of_two_smul_eq_zero {m : ZMod 4} (h : (2 : ℤ) • m = 0) :
    castHom (by decide : 2 ∣ 4) (ZMod 2) m = 0 := by
  revert m h
  decide

/-- Every residue modulo four is $`0`, $`1`, $`2` or $`3`. -/
theorem eq_zero_or_eq_one_or_eq_two_or_eq_three (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  decide +revert

end ZMod

namespace TauCeti

open Multiplicative

/-- A statement holds for every element of {forward_lean}`C₄ = Multiplicative (ZMod 4)` if and only
if it holds at {lean}`ofAdd 0`, {lean}`ofAdd 1`, {lean}`ofAdd 2` and {lean}`ofAdd 3`. -/
theorem forall_multiplicative_zmod_four {P : Multiplicative (ZMod 4) → Prop} :
    (∀ g, P g) ↔ P (ofAdd 0) ∧ P (ofAdd 1) ∧ P (ofAdd 2) ∧ P (ofAdd 3) := by
  refine ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h₀, h₁, h₂, h₃⟩ g ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ofAdd.surjective g
  rcases ZMod.eq_zero_or_eq_one_or_eq_two_or_eq_three a with rfl | rfl | rfl | rfl <;> assumption

/-- The elements of {forward_lean}`C₄ = Multiplicative (ZMod 4)` are {lean}`ofAdd 0`,
{lean}`ofAdd 1`, {lean}`ofAdd 2` and {lean}`ofAdd 3`. -/
theorem univ_multiplicative_zmod_four :
    (Finset.univ : Finset (Multiplicative (ZMod 4))) = {ofAdd 0, ofAdd 1, ofAdd 2, ofAdd 3} := by
  decide

end TauCeti
