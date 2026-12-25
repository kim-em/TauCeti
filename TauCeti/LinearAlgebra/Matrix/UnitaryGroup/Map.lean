/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Entrywise maps of unitary matrices

A ring hom $`\sigma` from $`R` to $`S` of commutative star rings that commutes with {name}`star`
maps unitary matrices over $`R` to unitary matrices over $`S` when applied to their entries, and
this is a monoid hom from the unitary group of {forward_lean}`Matrix n n R` to that of
{forward_lean}`Matrix n n S`.

## Main definitions and results

* {forward}`Matrix.unitaryMap` of σ and hσ: $`\sigma` applied to the entries of a unitary matrix, as
  a monoid hom from {name}`unitary` of {forward_lean}`Matrix n n R` to {name}`unitary` of
  {forward_lean}`Matrix n n S`.
* {forward}`Matrix.coe_unitaryMap`: the matrix of the image of $`g` under
  {forward}`Matrix.unitaryMap` is $`g` with $`\sigma` applied to its entries.

## Provenance

Ported from the source's declaration New.U.mapEnd in [src/Lib/GaloisRep/BaseChange/Defs.lean][Defs]
of the Riemann Hypothesis repository
({url}`https://github.com/leanprover-community/riemann-hypothesis`, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0, descended from
{url}`https://github.com/lsernau/grh-lean`). Here it is {name}`Unitary.map` of
{name}`RingHom.mapMatrix` of $`\sigma`.

[Defs]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/GaloisRep/BaseChange/Defs.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

namespace Matrix

variable {R S n : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S] [Fintype n]
  [DecidableEq n]

/-- A ring hom {lean}`σ : R →+* S` commuting with {name}`star`, applied to the entries of a unitary
matrix. -/
def unitaryMap (σ : R →+* S) (hσ : ∀ x, σ (star x) = star (σ x)) :
    unitary (Matrix n n R) →* unitary (Matrix n n S) :=
  let f : Matrix n n R →⋆* Matrix n n S :=
    { toMonoidHom := (RingHom.mapMatrix (m := n) σ).toMonoidHom
      map_star' := fun M ↦ by
        simp [star_eq_conjTranspose, conjTranspose_map σ hσ] }
  (Unitary.map f).toMonoidHom

/-- The matrix of {lean}`unitaryMap σ hσ g` is {lean}`g` with {lean}`σ` applied to its entries. -/
@[simp]
theorem coe_unitaryMap (σ : R →+* S) (hσ : ∀ x, σ (star x) = star (σ x))
    (g : unitary (Matrix n n R)) :
    (unitaryMap σ hσ g : Matrix n n S) = (g : Matrix n n R).map σ :=
  (rfl)

end Matrix
