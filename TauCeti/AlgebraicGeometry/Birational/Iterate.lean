/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of a dominant rational self-map

A rational map can be composed with another one only after a dominant one, so the iterates of a
rational self-map
{forward_lean (ns := AlgebraicGeometry.Scheme.RationalMap)}`∀ {X : AlgebraicGeometry.Scheme} (f : X ⤏ X), True`
of an irreducible scheme are defined when $`f` is dominant. They are $`f^0 = id` and
$`f^{n+1} = f^n \circ f`; in Mathlib's order of composition, where
{name}`AlgebraicGeometry.Scheme.RationalMap.comp` applied to $`f` and $`g` applies $`f` first, this
is
{forward_lean (ns := AlgebraicGeometry.Scheme.RationalMap)}`∀ {X : AlgebraicGeometry.Scheme} [IrreducibleSpace X] (f : X ⤏ X) [f.IsDominant] (n : ℕ), f.iterate (n + 1) = f.comp (f.iterate n)`.
Every iterate is dominant.

Composition of rational maps out of an irreducible scheme is associative, so
$`f^{m+n} = f^n \circ f^m`, and in particular $`f^{n+1} = f \circ f^n`. An $`S`-rational map has
$`S`-rational iterates.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.RationalMap.iterate`: the $`n`-th iterate $`f^n` of a dominant
  rational self-map $`f`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.RationalMap.isDominant_iterate`: every iterate is dominant.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.iterate_add`: $`f^{m+n} = f^n \circ f^m`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.iterate_succ'`: $`f^{n+1} = f \circ f^n`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.isOver_iterate`: the iterates of an $`S`-rational
  map are $`S`-rational.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.RationalMap

variable {X : Scheme.{u}}

variable [IrreducibleSpace X] (f : X ⤏ X) [f.IsDominant]

/-- The $`n`-th iterate $`f^n` of a dominant rational self-map {lean}`f : X ⤏ X`: $`f^0 = id` and
$`f^{n+1} = f^n \circ f`, which in Mathlib's order of composition is
{name}`AlgebraicGeometry.Scheme.RationalMap.comp` applied to {lean}`f` and the iterate
{forward}`AlgebraicGeometry.Scheme.RationalMap.iterate` of {lean}`f` at $`n`. -/
noncomputable def iterate : ℕ → (X ⤏ X)
  | 0 => RationalMap.id X
  | n + 1 => f.comp (iterate n)

@[simp]
theorem iterate_zero : f.iterate 0 = RationalMap.id X := (rfl)

theorem iterate_succ (n : ℕ) : f.iterate (n + 1) = f.comp (f.iterate n) := (rfl)

/-- Every iterate of a dominant rational self-map is dominant. -/
instance isDominant_iterate (n : ℕ) : (f.iterate n).IsDominant := by
  induction n with
  | zero => rw [iterate_zero]; infer_instance
  | succ n ih => rw [iterate_succ]; infer_instance

@[simp]
theorem iterate_one : f.iterate 1 = f := by
  rw [iterate_succ, iterate_zero, comp_id]

/-- *Iterates add.* $`f^{m+n} = f^n \circ f^m`, that is
{lean}`f.iterate (m + n) = (f.iterate m).comp (f.iterate n)`. -/
theorem iterate_add (m n : ℕ) : f.iterate (m + n) = (f.iterate m).comp (f.iterate n) := by
  induction m with
  | zero => simp only [Nat.zero_add, iterate_zero, id_comp]
  | succ m ih => simp only [Nat.add_right_comm, iterate_succ, ih, comp_assoc]

/-- $`f^{n+1} = f \circ f^n`, that is {lean}`f.iterate (n + 1) = (f.iterate n).comp f`. -/
theorem iterate_succ' (n : ℕ) : f.iterate (n + 1) = (f.iterate n).comp f := by
  rw [iterate_add, iterate_one]

/-- *The iterates of an {lean}`S`-rational map are {lean}`S`-rational.* -/
instance isOver_iterate {S : Scheme.{u}} (sX : X ⟶ S) [f.IsOver sX sX] (n : ℕ) :
    (f.iterate n).IsOver sX sX := by
  induction n with
  | zero =>
    have := Hom.isOver_toPartialMap (Category.id_comp sX)
    rw [iterate_zero, RationalMap.id]
    infer_instance
  | succ n ih => rw [iterate_succ]; exact isOver_comp f inferInstance _ ih

end AlgebraicGeometry.Scheme.RationalMap
