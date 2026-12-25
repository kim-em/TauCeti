/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear and additive codes

This file fixes the carrier conventions for finite-coordinate codes. A linear code over a semiring,
usually a finite field, is a submodule of the word space, while an additive code over a commutative
additive group is an additive subgroup. Consequently, the lattice operations, maps, comaps, and
membership notation are exactly those of {name}`Submodule` and {name}`AddSubgroup` rather than
parallel wrappers.

These aliases let matrix presentations, Hamming invariants, and duality share Mathlib's existing
subobject APIs. Coordinate types are arbitrary; results about dimensions or matrices add
finiteness assumptions where needed, and particular codes may use {forward_lean}`Fin n` to display a
conventional matrix.
-/

public section

namespace TauCeti

/-- A linear code over {lean}`R` with coordinate set {lean}`ι` is a submodule of the word space
$`\iota \to R`. Over a field this is a linear subspace; over a ring such as
$`\mathbb{Z}/4\mathbb{Z}` it is a ring-linear code. -/
abbrev LinearCode (R ι : Type*) [Semiring R] := Submodule R (ι → R)

/-- An additive code over {lean}`A` with coordinate set {lean}`ι` is an additive subgroup of the
word space $`\iota \to A`. No scalar closure is implicit in this notion. -/
abbrev AdditiveCode (A ι : Type*) [AddCommGroup A] := AddSubgroup (ι → A)

end TauCeti
