/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Topology.Compactification.OnePoint.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Division on the projective line

For a division ring $`F`, the projective line $`\mathbb{P}^1(F) = F \cup \{\infty\}` is
{forward_lean}`OnePoint F`. This file defines the quotient $`a / b` of two of its points by the
usual extended arithmetic: $`a / 0 = \infty` for $`a \ne 0`, $`a / \infty = 0` for $`a \ne \infty`,
$`\infty / b = \infty` for $`b \ne \infty`, and the quotient in $`F` of two finite points with
nonzero denominator. In particular $`1 / 0 = \infty` and $`1 / \infty = 0`, so $`X \mapsto 1 / X` is
the inversion of the projective line.

The two _indeterminate_ quotients $`0 / 0` and $`\infty / \infty` have no meaningful value. The
predicate {forward}`OnePoint.IsIndeterminateDiv` singles them out, so that constructions using
projective quotients, such as the five-term relations of projective presentations of Bloch groups,
can exclude them. {forward}`OnePoint.projDiv` gives them the value $`\infty`, which agrees with the
rule for a zero denominator and with the rule for an infinite numerator.

## Main definitions

* {forward}`OnePoint.projDiv` applied to $`a` and $`b`: the quotient $`a / b` of two points of the
  projective line.
* {forward}`OnePoint.IsIndeterminateDiv` applied to $`a` and $`b`: the quotient $`a / b` is $`0 / 0`
  or $`\infty / \infty`.
-/

public section

namespace OnePoint

section DivisionRing

variable {F : Type*} [DivisionRing F]

open scoped Classical in
/-- The quotient $`a / b` of two points of the projective line {lean}`OnePoint F`: $`a / 0 = \infty`
for $`a \ne 0`, $`a / \infty = 0` for $`a \ne \infty`, $`\infty / b = \infty` for $`b \ne \infty`,
and the quotient in {lean}`F` for finite $`a` and finite nonzero $`b`. The indeterminate quotients
$`0 / 0` and $`\infty / \infty` ({forward}`OnePoint.IsIndeterminateDiv`) are given the value
$`\infty`. -/
noncomputable def projDiv : OnePoint F → OnePoint F → OnePoint F
  | ∞, _ => ∞
  | some _, ∞ => ((0 : F) : OnePoint F)
  | some a, some b => if b = 0 then ∞ else ((a / b : F) : OnePoint F)

@[simp]
theorem infty_projDiv (b : OnePoint F) : projDiv ∞ b = ∞ := by
  cases b <;> simp [projDiv]

@[simp]
theorem coe_projDiv_infty (a : F) : projDiv (a : OnePoint F) ∞ = ((0 : F) : OnePoint F) := by
  simp [projDiv]

@[simp]
theorem coe_projDiv_coe_zero (a : F) : projDiv (a : OnePoint F) ((0 : F) : OnePoint F) = ∞ := by
  simp [projDiv]

@[simp]
theorem coe_projDiv_coe (a : F) {b : F} (hb : b ≠ 0) :
    projDiv (a : OnePoint F) (b : OnePoint F) = ((a / b : F) : OnePoint F) := by
  simp [projDiv, hb]

end DivisionRing

section Zero

variable {F : Type*} [Zero F]

/-- The quotient $`a / b` of two points of the projective line is _indeterminate_ when it is
$`0 / 0` or $`\infty / \infty`. -/
def IsIndeterminateDiv (a b : OnePoint F) : Prop :=
  a = ((0 : F) : OnePoint F) ∧ b = ((0 : F) : OnePoint F) ∨ a = ∞ ∧ b = ∞

theorem isIndeterminateDiv_iff {a b : OnePoint F} :
    IsIndeterminateDiv a b ↔
      a = ((0 : F) : OnePoint F) ∧ b = ((0 : F) : OnePoint F) ∨ a = ∞ ∧ b = ∞ :=
  Iff.rfl

end Zero

end OnePoint
