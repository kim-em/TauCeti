/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Option
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Splice
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit counts of permutations of {forward_lean}`Option α`

A permutation $`\tau` of $`\alpha` extends to {forward_lean}`Option α` by the fixed point
{name}`none`, as {forward_lean (ns := Equiv.Perm)}`optionCongr τ`. This adds one orbit. Multiplying
the extension by the transposition of {name}`none` and {forward_lean}`some a` inserts {name}`none`
into the orbit of $`a` instead, which keeps the number of orbits. By Mathlib's
{name (scope := "Mathlib.GroupTheory.Perm.Option")}`Equiv.Perm.decomposeOption` every permutation of
{forward_lean}`Option α` arises in exactly one of these ways.

## Main results

* {forward}`Equiv.Perm.orbitCount_optionCongr`: {forward_lean (ns := Equiv.Perm)}`optionCongr τ` has
  one orbit more than $`\tau`, if it has finitely many.
* {forward}`TauCeti.orbitCount_swap_none_some_mul_optionCongr`:
  $`\operatorname{swap}(\operatorname{none}, \operatorname{some}(a)) \cdot \operatorname{optionCongr}(\tau)`
  has as many orbits as $`\tau`.
-/

public section

open Equiv Equiv.Perm

namespace TauCeti

variable {α : Type*}

/-- Adjoining {name}`none` as a fixed point adds one orbit, if there are finitely many orbits. -/
@[simp] theorem _root_.Equiv.Perm.orbitCount_optionCongr (τ : Perm α)
    [Finite (Quotient (SameCycle.setoid (optionCongr τ)))] :
    orbitCount (optionCongr τ) = orbitCount τ + 1 :=
  (orbitCount_add_one_eq_of_semiconj (f := some) (p := none) (Option.some_injective α)
    Option.some_ne_none (fun _ hy ↦ Option.ne_none_iff_exists.1 hy) fun x ↦ by simp).symm

/-- Inserting {name}`none` into the orbit of {lean}`a` keeps the number of orbits. -/
@[simp] theorem orbitCount_swap_none_some_mul_optionCongr [DecidableEq α] (a : α)
    (τ : Perm α) : orbitCount (swap none (some a) * optionCongr τ) = orbitCount τ := by
  rw [orbitCount_mul_comm, swap_comm, orbitCount_def, orbitCount_def]
  exact Nat.card_congr (orbitQuotientEquivSplice τ (optionCongr τ) some none a
    (Option.some_injective α) Option.some_ne_none
    (fun _ hy ↦ Option.ne_none_iff_exists.1 hy) fun x ↦ by simp).symm

end TauCeti
