/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Cup
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.CupNorm
public import TauCeti.FieldTheory.SquareClassGroup.Real
public import TauCeti.NumberTheory.HilbertSymbol.Archimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# Kummer cup products over $`\mathbb{R}`

The absolute Galois group of $`\mathbb{R}` is $`\operatorname{Gal}(\mathbb{C}/\mathbb{R})`, a group
of order two. This file computes the mod-two Kummer cup pairing

```
ℝˣ/(ℝˣ)² × ℝˣ/(ℝˣ)² → H²(G_ℝ, 𝔽₂),   ([a], [b]) ↦ [a] ⌣ [b]
```

completely. By the cup-norm theorem, $`[a] \smile [b]` vanishes exactly when $`b = x^2 - a y^2` is
solvable in $`\mathbb{R}`, which happens unless both $`a` and $`b` are negative. In particular
$`[-1] \smile [-1] \ne 0`, since $`-1` is not a sum of two real squares, that is, not a norm from
$`\mathbb{C}`. This is the Galois form of the nonvanishing of the cup square of the nontrivial class
of $`H^1(C_2, \mathbb{F}_2)`, and the smallest example of a Kummer cup detecting a non-norm.

Since the real square-class group has only the classes $`0` and $`[-1]`, the pairing is
nondegenerate: $`x \smile y = 0` exactly when $`x = 0` or $`y = 0`.

## Main results

* {forward}`TauCeti.cup_kummerClass_eq_zero_iff_real`: $`(a) \cup (b) = 0` over $`\mathbb{R}` if and
  only if $`a > 0` or $`b > 0`.
* {forward}`TauCeti.cup_kummerClass_neg_one_neg_one_ne_zero_real`: $`(-1) \cup (-1) \ne 0` in
  $`H^2(G_{\mathbb{R}}, \mathbb{F}_2)`.
* {forward}`TauCeti.kummerCup_squareClass_real`: the full real cup table; $`[a] \smile [b]` is
  $`[-1] \smile [-1]` when $`a` and $`b` are both negative and $`0` otherwise.
* {forward}`TauCeti.kummerCup_eq_zero_iff_real`: the real Kummer cup pairing is nondegenerate.

## References

* J.-P. Serre, _A Course in Arithmetic_, Chapter III, §1.1, for the real Hilbert symbol.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, second edition,
  (6.2.2), for the Kummer cup pairing.
-/

public section

noncomputable section

namespace TauCeti

/-- Over $`\mathbb{R}`, the cup $`(a) \cup (b)` of two Kummer classes vanishes if and only if
{lean}`a` or {lean}`b` is positive. -/
@[simp]
theorem cup_kummerClass_eq_zero_iff_real (a b : ℝˣ) :
    (trivialF2TopPairing (AbsoluteGaloisGroup ℝ)).cup 1 1 (kummerClass a) (kummerClass b) = 0 ↔
      0 < (a : ℝ) ∨ 0 < (b : ℝ) :=
  (cup_kummerClass_eq_zero_iff_hilbertSymbol_eq_one a b).trans (hilbertSymbol_real_eq_one_iff a b)

/-- *$`(-1) \cup (-1) \ne 0` over $`\mathbb{R}`.* The cup square of the Kummer class of $`-1` is
nonzero in $`H^2(G_{\mathbb{R}}, \mathbb{F}_2)`, because $`-1` is not a sum of two real squares. -/
theorem cup_kummerClass_neg_one_neg_one_ne_zero_real :
    (trivialF2TopPairing (AbsoluteGaloisGroup ℝ)).cup 1 1
      (kummerClass (-1 : ℝˣ)) (kummerClass (-1 : ℝˣ)) ≠ 0 := by
  rw [Ne, cup_kummerClass_eq_zero_iff_real]
  norm_num

/-- *The real Kummer cup table.* The cup $`[a] \smile [b]` is the nonzero class $`[-1] \smile [-1]`
when {lean}`a` and {lean}`b` are both negative, and vanishes otherwise. -/
theorem kummerCup_squareClass_real (a b : ℝˣ) :
    kummerCup ℝ (squareClass a) (squareClass b) =
      if (a : ℝ) < 0 ∧ (b : ℝ) < 0 then
        kummerCup ℝ (squareClass (-1 : ℝˣ)) (squareClass (-1 : ℝˣ))
      else 0 := by
  split_ifs with h
  · rw [(Units.squareClass_eq_squareClass_neg_one_iff_neg a).2 h.1,
      (Units.squareClass_eq_squareClass_neg_one_iff_neg b).2 h.2]
  · rw [kummerCup_squareClass_squareClass, cup_kummerClass_eq_zero_iff_real]
    grind [a.ne_zero, b.ne_zero]

/-- *The real Kummer cup pairing is nondegenerate*: {lean}`kummerCup ℝ x y = 0` exactly when one of
the square classes {lean}`x`, {lean}`y` is trivial. -/
theorem kummerCup_eq_zero_iff_real (x y : SquareClassGroup ℝ) :
    kummerCup ℝ x y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← squareClass_toMul_out x, ← squareClass_toMul_out y,
    kummerCup_squareClass_squareClass, cup_kummerClass_eq_zero_iff_real,
    Units.squareClass_eq_zero_iff_pos, Units.squareClass_eq_zero_iff_pos]

end TauCeti
