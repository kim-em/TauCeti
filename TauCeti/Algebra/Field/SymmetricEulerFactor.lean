/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Symmetric Euler factors

For a list of integer exponents $`\mathit{exps}`, an eigenvalue $`a` and a parameter $`q` in a
division ring $`K`, the symmetric Euler factor is
$`\prod_{e \in \mathit{exps}} (1 - a q^{-e})(1 - a^{-1} q^{-e})`. These factors describe how the
evaluations of a Stickelberger system change when a place is added.

## Main declarations

* {forward}`TauCeti.symmetricEulerFactor`: the symmetric Euler factor, with
  {forward}`TauCeti.symmetricEulerFactor_nil`, {forward}`TauCeti.symmetricEulerFactor_cons`,
  {forward}`TauCeti.symmetricEulerFactor_append`, and {forward}`RingHom.map_symmetricEulerFactor`.
* Over a field: {forward}`TauCeti.symmetricEulerFactor_inv`,
  {forward}`TauCeti.symmetricEulerFactor_zpow_units`, and
  {forward}`TauCeti.symmetricEulerFactor_perm`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/New/Congruences/Selmer/StickelbergerSystems.lean][StickelbergerSystems]:
New.Selmer.eulerFactor, New.Selmer.eulerFactor\_nil, New.Selmer.eulerFactor\_cons, and
New.Selmer.eulerFactor\_zpow\_units.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[StickelbergerSystems]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/StickelbergerSystems.lean
-/

public section

namespace TauCeti

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The symmetric Euler factor $`\prod_{e \in \mathit{exps}} (1 - a q^{-e})(1 - a^{-1} q^{-e})`
attached to a list of integer exponents {lean}`exps`, an eigenvalue $`a : K`, and a parameter
$`q : K`. -/
def symmetricEulerFactor (exps : List ℤ) (a q : K) : K :=
  (exps.map fun e ↦ (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e))).prod

/-- The symmetric Euler factor of the empty exponent list is $`1`. -/
@[simp]
theorem symmetricEulerFactor_nil (a q : K) : symmetricEulerFactor [] a q = 1 := by
  simp [symmetricEulerFactor]

/-- Cons unfolding of {name}`symmetricEulerFactor`. -/
@[simp]
theorem symmetricEulerFactor_cons (e : ℤ) (exps : List ℤ) (a q : K) :
    symmetricEulerFactor (e :: exps) a q =
      (1 - a * q ^ (-e)) * (1 - a⁻¹ * q ^ (-e)) * symmetricEulerFactor exps a q := by
  simp [symmetricEulerFactor]

/-- Concatenating exponent lists multiplies symmetric Euler factors. -/
@[simp]
theorem symmetricEulerFactor_append (exps₁ exps₂ : List ℤ) (a q : K) :
    symmetricEulerFactor (exps₁ ++ exps₂) a q =
      symmetricEulerFactor exps₁ a q * symmetricEulerFactor exps₂ a q := by
  simp [symmetricEulerFactor]

end DivisionRing

section Field

variable {K : Type*} [Field K]

/-- Over a field, the symmetric Euler factor is invariant under inverting {lean}`a`. -/
@[simp]
theorem symmetricEulerFactor_inv (exps : List ℤ) (a q : K) :
    symmetricEulerFactor exps a⁻¹ q = symmetricEulerFactor exps a q := by
  induction exps with
  | nil => simp
  | cons e exps ih =>
    simp only [symmetricEulerFactor_cons, inv_inv, ih, mul_comm (1 - a⁻¹ * q ^ (-e))]

/-- Over a field, the symmetric Euler factor is invariant under replacing {lean}`a` by $`a^{\pm1}`.
-/
theorem symmetricEulerFactor_zpow_units (exps : List ℤ) (a q : K) (δ : ℤˣ) :
    symmetricEulerFactor exps (a ^ (δ : ℤ)) q = symmetricEulerFactor exps a q := by
  rcases Int.units_eq_one_or δ with rfl | rfl
  · simp
  · simp

/-- Over a field, permuting the exponent list leaves {name}`symmetricEulerFactor` unchanged. -/
theorem symmetricEulerFactor_perm {exps₁ exps₂ : List ℤ} (h : exps₁.Perm exps₂) (a q : K) :
    symmetricEulerFactor exps₁ a q = symmetricEulerFactor exps₂ a q :=
  (h.map _).prod_eq

end Field

end TauCeti

namespace RingHom

variable {K L : Type*} [DivisionRing K] [DivisionRing L]

/-- Ring homomorphisms between division rings preserve {name}`TauCeti.symmetricEulerFactor`. -/
theorem map_symmetricEulerFactor (φ : K →+* L) (exps : List ℤ) (a q : K) :
    φ (TauCeti.symmetricEulerFactor exps a q) =
      TauCeti.symmetricEulerFactor exps (φ a) (φ q) := by
  induction exps with
  | nil => simp
  | cons e exps ih =>
    simp [TauCeti.symmetricEulerFactor_cons, ih, map_zpow₀]

end RingHom
