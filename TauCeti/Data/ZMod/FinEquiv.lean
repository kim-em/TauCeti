/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Applying {name}`ZMod.finEquiv`

Mathlib defines {name}`ZMod.finEquiv`, a ring isomorphism from {forward_lean}`Fin n` to
{forward_lean}`ZMod n` for $`n \ne 0` and states nothing about applying it. This file states the two
evaluation rules as {attr}`@[simp]` lemmas, so that an argument indexed by {forward_lean}`Fin n`
rewrites into {forward_lean}`ZMod n` arithmetic instead of being unfolded at each use. Through
{name}`ZMod.finEquiv`, for $`n > 0`, a sum or product over the residues modulo $`n` of a function of
the least nonnegative representative is a sum or product over {forward_lean}`Finset.range n`.

## Main results

* {forward}`ZMod.finEquiv_apply`: {name}`ZMod.finEquiv` applied to $`n` and $`j` is the natural cast
  of {forward_lean}`(j : Fin n).val`.
* {forward}`ZMod.finEquiv_symm_apply_val`: the canonical {forward_lean}`Fin n` representative of
  {forward_lean}`(z : ZMod n)`, its image under the inverse of {name}`ZMod.finEquiv`, has natural
  value {forward_lean}`(z : ZMod n).val`.
* {forward}`ZMod.prod_val_eq_prod_range`, {forward}`ZMod.sum_val_eq_sum_range`: multiplying or
  summing a function of the representatives over {forward_lean}`Finset.range n`.
* {forward}`ZMod.prod_val_sub_eq_prod_range`, {forward}`ZMod.sum_val_sub_eq_sum_range`: the same for
  the representatives of a shift $`x - c`.
* {forward}`TauCeti.mulModEquiv`: multiplication by $`d` modulo $`p` as a permutation of
  {forward_lean}`Fin p`, for $`d` coprime to $`p`, with its evaluation rule
  {forward}`TauCeti.mulModEquiv_apply_val`. These take a modulus rather than a {name}`ZMod` value,
  so they are not dot notation on {name}`ZMod` and live in the TauCeti namespace.
-/

public section

namespace ZMod

open Fin.CommRing in
/-- *Applying {name}`ZMod.finEquiv` is the natural cast.* {lean}`ZMod.finEquiv n j` is the image of
{lean}`j.val` under {name}`Nat.cast`.

Mathlib defines {name}`finEquiv` and states no evaluation rule for it in either direction, so this
is the lemma a {lean}`Fin n`-indexed statement rewrites through to reach {lean}`ZMod n`. -/
@[simp]
lemma finEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n) j = ((j : ℕ) : ZMod n) := by
  -- Through stated lemmas rather than defeq: `map_natCast` moves the cast of `j.val` back across
  -- the ring hom, and `Fin.cast_val_eq_self` recognises it as `j`. So the proof does not depend
  -- on `finEquiv` being defined by cases on `n`. `Fin.instCommRing` is scoped
  -- (`Mathlib/Data/ZMod/Defs.lean`), hence the `open Fin.CommRing in` above.
  rw [← map_natCast (ZMod.finEquiv n), Fin.cast_val_eq_self]

/-- *The canonical {lean}`Fin n` representative of {lean}`z : ZMod n` has natural value
{lean}`z.val`.* The representative is {lean}`(ZMod.finEquiv n).symm z`. This is the companion of
{name}`finEquiv_apply`, and the form needed to index by {lean}`Fin n` an element obtained by solving
in {lean}`ZMod n`. -/
@[simp]
lemma finEquiv_symm_apply_val {n : ℕ} [NeZero n] (z : ZMod n) :
    (((ZMod.finEquiv n).symm z : Fin n) : ℕ) = z.val := by
  -- Through the stated rules rather than the `ZMod (k+1) = Fin (k+1)` reduction: the
  -- representative is below `n`, so it is the `val` of its own cast, which `finEquiv_apply`
  -- identifies with `finEquiv` applied to it, that is with `z`.
  rw [← ZMod.val_natCast_of_lt ((ZMod.finEquiv n).symm z).isLt, ← finEquiv_apply,
    RingEquiv.apply_symm_apply]

/-- *Multiplying over the representatives.* For $`n > 0`, a function of the least nonnegative
representative multiplied over the residues modulo {lean}`n` is its product over
{forward_lean}`Finset.range n`. -/
@[to_additive /-- *Summing over the representatives.* For $`n > 0`, a function of the least
nonnegative representative summed over the residues modulo {lean}`n` is its sum over
{forward_lean}`Finset.range n`. -/]
theorem prod_val_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M) :
    ∏ x : ZMod n, f x.val = ∏ i ∈ Finset.range n, f i := by
  rw [Finset.prod_range, ← (finEquiv n).symm.toEquiv.prod_comp]
  simp

/-- *Multiplying over shifted representatives.* For $`n > 0`, a function of the representative of
$`x - c` multiplied over the residues modulo {lean}`n` is its product over
{forward_lean}`Finset.range n`. -/
@[to_additive /-- *Summing over shifted representatives.* For $`n > 0`, a function of the
representative of $`x - c` summed over the residues modulo {lean}`n` is its sum over
{forward_lean}`Finset.range n`. -/]
theorem prod_val_sub_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M)
    (c : ZMod n) : ∏ x : ZMod n, f (x - c).val = ∏ i ∈ Finset.range n, f i := by
  simpa only [Equiv.subRight_apply] using
    ((Equiv.subRight c).prod_comp fun x ↦ f x.val).trans (prod_val_eq_prod_range f)

end ZMod

namespace TauCeti

/-- *Multiplication by a unit permutes the residues*: for {lean}`d` coprime to {lean}`p`, the map
$`b \mapsto d b \bmod p` is a permutation of {lean}`Fin p`. It is multiplication by the unit
{lean}`ZMod.unitOfCoprime d hdp` of {lean}`ZMod p`, read through {name}`ZMod.finEquiv`. -/
noncomputable def mulModEquiv (p : ℕ) {d : ℕ} [NeZero p] (hdp : Nat.Coprime d p) :
    Fin p ≃ Fin p :=
  (ZMod.finEquiv p).toEquiv.trans <|
    (Units.mulLeft (ZMod.unitOfCoprime d hdp)).trans (ZMod.finEquiv p).toEquiv.symm

/-- *The value of {name}`TauCeti.mulModEquiv`*: it sends {lean}`b` to the residue $`d b \bmod p`. -/
@[simp]
lemma mulModEquiv_apply_val (p : ℕ) {d : ℕ} [NeZero p] (hdp : Nat.Coprime d p) (b : Fin p) :
    (mulModEquiv p hdp b : ℕ) = d * (b : ℕ) % p := by
  simp [mulModEquiv, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.val_natCast]

end TauCeti
