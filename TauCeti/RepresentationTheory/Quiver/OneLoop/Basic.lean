/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Fintype.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The loop quiver

The loop quiver $`\bullet\circlearrowleft` has a single vertex and a single arrow from it to itself.
It is the smallest quiver that is not acyclic, which makes it the standard boundary case of the
theory: its path algebra is the infinite-dimensional $`k[X]`
({module -checked}`TauCeti.RepresentationTheory.Quiver.OneLoop.PathAlgebra`), and it has infinite
representation type over every field
({module -checked}`TauCeti.RepresentationTheory.Quiver.OneLoop.FiniteRepType`).

This file defines the vertex and arrow data and classifies paths by their length, independently
of the algebra and representation theory.

## Main definitions

* {forward}`TauCeti.Quiver.OneLoop`: the vertex type, a singleton, with a {name}`Quiver` instance
  whose only arrow type is {name}`PUnit`.
* {forward}`TauCeti.Quiver.OneLoop.loop`: the unique arrow, from the vertex to itself.
* {forward}`TauCeti.Quiver.OneLoop.totalPathEquivNat`: paths are classified by their length.
-/

public section

namespace TauCeti

open _root_.Quiver

namespace Quiver

/-- The quiver with one vertex and one loop. -/
inductive OneLoop : Type
  | vertex
  deriving DecidableEq

namespace OneLoop

instance : Unique OneLoop where
  default := vertex
  uniq x := by cases x; rfl

instance : _root_.Quiver OneLoop where
  Hom _ _ := PUnit

instance (a b : OneLoop) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The unique loop in the one-loop quiver. -/
def loop : (vertex : OneLoop) ⟶ vertex := PUnit.unit

private def pathOfLength : ℕ → _root_.Quiver.Path (vertex : OneLoop) vertex
  | 0 => .nil
  | n + 1 => (pathOfLength n).cons loop

@[simp]
private theorem length_pathOfLength (n : ℕ) : (pathOfLength n).length = n := by
  induction n <;> simp [pathOfLength, *]

/-- Paths in the one-loop quiver are classified by their length. -/
def totalPathEquivNat : (Σ a b : OneLoop, _root_.Quiver.Path a b) ≃ ℕ where
  toFun x := x.2.2.length
  invFun n := ⟨vertex, vertex, pathOfLength n⟩
  left_inv := by
    rintro ⟨⟨⟩, b, p⟩
    induction p with
    | nil => rfl
    | @cons b c p e ih =>
      cases b; cases c
      obtain rfl := Subsingleton.elim e loop
      simp_all [pathOfLength]
  right_inv := length_pathOfLength

/-- The path classification sends each path to its length. -/
@[simp]
theorem totalPathEquivNat_apply (x : Σ a b : OneLoop, _root_.Quiver.Path a b) :
    totalPathEquivNat x = x.2.2.length := (rfl)

/-- The canonical path associated with {lean}`n` has length {lean}`n`. -/
@[simp]
theorem length_totalPathEquivNat_symm (n : ℕ) :
    (totalPathEquivNat.symm n).2.2.length = n :=
  totalPathEquivNat.apply_symm_apply n

end OneLoop

end Quiver

end TauCeti

end
