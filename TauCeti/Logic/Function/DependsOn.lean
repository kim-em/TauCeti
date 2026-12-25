/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Logic.Function.DependsOn
import scripts.DocRoles

set_option doc.verso true

/-!
# Algebraic operations on functions depending on some variables

Mathlib's {forward_lean}`DependsOn f s` says that $`f(x)` only depends on the coordinates of $`x` in
$`s`. This file records that the predicate is preserved by pointwise operations: a pointwise product
(or sum) of a function depending on $`s` and one depending on $`t` depends on $`s \cup t`
({forward}`DependsOn.mul`, {forward}`DependsOn.add`), and a scalar multiple of a function depending
on $`s` depends on $`s` ({forward}`DependsOn.smul`, {forward}`DependsOn.vadd`). It also records that
the indicator of the set of points agreeing with a fixed point on $`s` depends on $`s`
({forward}`TauCeti.dependsOn_setOf_eqOn_indicator_const`).
-/

public section

variable {ι : Type*} {α : ι → Type*} {β : Type*} {f g : (Π i, α i) → β} {s t : Set ι}

namespace DependsOn

/-- The pointwise product of a function depending on {lean}`s` and one depending on {lean}`t`
depends on $`s \cup t`. -/
@[to_additive /-- The pointwise sum of a function depending on {lean}`s` and one depending on
{lean}`t` depends on $`s \cup t`. -/]
theorem mul [Mul β] (hf : DependsOn f s) (hg : DependsOn g t) : DependsOn (f * g) (s ∪ t) :=
  fun _ _ h ↦ congrArg₂ (· * ·) (hf fun i hi ↦ h i (.inl hi)) (hg fun i hi ↦ h i (.inr hi))

/-- A pointwise scalar multiple of a function depending on {lean}`s` depends on {lean}`s`. -/
@[to_additive /-- A pointwise additive translate of a function depending on {lean}`s` depends on
{lean}`s`. -/]
theorem smul {M : Type*} [SMul M β] (c : M) (hf : DependsOn f s) : DependsOn (c • f) s :=
  fun _ _ h ↦ congrArg (c • ·) (hf h)

end DependsOn

namespace TauCeti

/-- The indicator, with constant value {lean}`c`, of the set of points agreeing with {lean}`u` on
{lean}`S` depends only on the coordinates in {lean}`S`. -/
theorem dependsOn_setOf_eqOn_indicator_const {M : Type*} [Zero M] (S : Set ι) (u : Π i, α i)
    (c : M) : DependsOn ({x : Π i, α i | ∀ i ∈ S, x i = u i}.indicator fun _ ↦ c) S :=
  fun _ _ hxy ↦ Set.indicator_const_eq_indicator_const (forall₂_congr fun i hi ↦ by rw [hxy i hi])

end TauCeti
