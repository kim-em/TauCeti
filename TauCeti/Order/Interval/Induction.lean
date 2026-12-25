/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteLattice.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Induction on closed intervals of a complete linear order

Let $`\alpha` be a complete linear order and $`P(a, b)` a property of the closed interval $`[a, b]`
of $`\alpha`. Suppose that $`P` is closed under unions of overlapping intervals, and that every
point other than $`\top` is the left endpoint of a nondegenerate interval with $`P`, while every
point other than $`\bot` is the right endpoint of one. If moreover $`P \bot \bot` holds, then
$`P \bot \top` holds ({forward}`TauCeti.interval_induction_bot_top`). If $`P` is also closed under
passing to subintervals, it holds for every interval ({forward}`TauCeti.interval_induction`).

The proof takes the supremum $`s` of the right endpoints $`b` with $`P \bot b`. Extending downwards
from $`s` and gluing shows $`P \bot s`, and extending upwards from $`s` would contradict the choice
of $`s` unless $`s = \top`.

This is the induction on prime intervals of Bhatt and Mathew. The primes of a valuation domain form
a complete linear order
({name (scope := "TauCeti.RingTheory.Spectrum.Prime.ValuationRing")}`PrimeSpectrum.instCompleteLinearOrder`),
and a property of the rings of its prime intervals, such as universal descent for the
prime-splitting cover, holds on the whole spectrum once it holds on short intervals, extends
outwards from every point, and glues along overlaps.

All hypotheses are needed. The extensions must be strict: in a valuation domain whose primes are
$`0` and a strictly decreasing sequence $`p_1 \supsetneq p_2 \supsetneq \cdots` with intersection
$`0`, the intervals avoiding $`0`, together with $`[0, 0]`, satisfy every other hypothesis, and
singletons extend non-strictly, but $`[0, p_1]` is not among them. Completeness is needed as well:
in the rational interval $`[0, 1]`, the intervals lying entirely below or entirely above
$`1 / \sqrt{2}` satisfy all the hypotheses, but $`[0, 1]` is not one of them.

## Main results

* {forward}`TauCeti.interval_induction_bot_top`: under the extension and gluing hypotheses,
  $`P \bot \top`.
* {forward}`TauCeti.interval_induction`: if also $`P` passes to subintervals, then $`P(a, b)`
  whenever $`a \le b`.

## References

* B. Bhatt and A. Mathew, _The arc-topology_, Forum Math. Pi 9 (2021), Lemma 4.7.
-/

public section

namespace TauCeti

variable {α : Type*} [CompleteLinearOrder α] {P : α → α → Prop}

/-- *Induction on intervals.* Let $`P(a, b)` be a property of the closed interval $`[a, b]` of a
complete linear order, closed under unions of overlapping intervals. If $`P \bot \bot` holds, every
point other than $`\top` is the left endpoint of an interval $`[a, b]` with $`a < b` and $`P(a, b)`,
and every point other than $`\bot` is the right endpoint of such an interval, then $`P \bot \top`
holds. -/
theorem interval_induction_bot_top (hbot : P ⊥ ⊥)
    (hunion : ∀ ⦃a b c d⦄, a ≤ c → c ≤ b → b ≤ d → P a b → P c d → P a d)
    (hup : ∀ a ≠ ⊤, ∃ b > a, P a b) (hdown : ∀ b ≠ ⊥, ∃ a < b, P a b) : P ⊥ ⊤ := by
  -- `s` is the supremum of the right endpoints `b` with `P ⊥ b`.
  obtain ⟨s, hs_def⟩ : ∃ s, s = sSup {b | P ⊥ b} := ⟨_, rfl⟩
  -- First `P ⊥ s`: otherwise extend downwards from `s` and glue to some `[⊥, b]` with `b` near `s`.
  have hs : P ⊥ s := by
    by_contra hs
    have hs0 : s ≠ ⊥ := fun h ↦ hs (h ▸ hbot)
    obtain ⟨r, hrs, hr⟩ := hdown s hs0
    obtain ⟨b, hb, hrb⟩ := lt_sSup_iff.1 (hs_def ▸ hrs)
    exact hs (hunion bot_le hrb.le (hs_def ▸ le_sSup hb) hb hr)
  -- Then `s = ⊤`: otherwise extend upwards from `s`, past the supremum.
  by_contra htop
  obtain ⟨t, hst, ht⟩ := hup s fun h ↦ htop (h ▸ hs)
  exact hst.not_ge (hs_def ▸ le_sSup (hunion bot_le le_rfl hst.le hs ht))

/-- *Induction on intervals.* Let {lean}`P a b` be a property of the closed interval $`[a, b]` of a
complete linear order, closed under subintervals and under unions of overlapping intervals. If
$`P \bot \bot` holds, every point other than $`\top` is the left endpoint of an interval $`[a, b]`
with $`a < b` and {lean}`P a b`, and every point other than $`\bot` is the right endpoint of such an
interval, then {lean}`P a b` holds for all $`a \le b`. -/
theorem interval_induction (hbot : P ⊥ ⊥)
    (hsub : ∀ ⦃a b c d⦄, a ≤ b → b ≤ c → c ≤ d → P a d → P b c)
    (hunion : ∀ ⦃a b c d⦄, a ≤ c → c ≤ b → b ≤ d → P a b → P c d → P a d)
    (hup : ∀ a ≠ ⊤, ∃ b > a, P a b) (hdown : ∀ b ≠ ⊥, ∃ a < b, P a b) {a b : α} (hab : a ≤ b) :
    P a b :=
  hsub bot_le hab le_top (interval_induction_bot_top hbot hunion hup hdown)

end TauCeti
