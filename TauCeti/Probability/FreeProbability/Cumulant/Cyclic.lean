/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import TauCeti.Combinatorics.NoncrossingPartition.Rotate
public import TauCeti.Data.List.Rotate
public import TauCeti.Probability.FreeProbability.Cumulant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclic invariance of free cumulants under a trace

Free cumulants are defined from block moments by Möbius inversion on the lattice of noncrossing
partitions, so they transport along any order isomorphism
$`\operatorname{NC}(s) \simeq_o \operatorname{NC}(t)` that matches the block moments of two words
({name}`TauCeti.partitionCumulant_eq_of_orderIso` and {name}`TauCeti.freeCumulant_eq_of_orderIso`).

This file applies this to a _tracial_ functional, $`\varphi(x \cdot y) = \varphi(y \cdot x)`.
Rotating the letters of a word $`a_1, \ldots, a_n` to $`a_2, \ldots, a_n, a_1`, that is precomposing
$`a` with {forward_lean}`finRotate n`, changes each block moment $`\varphi_{\pi}` into the block
moment of the rotated partition $`\operatorname{rotate}(n, \pi)`: a block $`B` of $`\pi` not
containing the last position is read in the same order after rotation, and a block containing it has
its last letter moved to the front, which does not change its moment under a trace. Hence the free
cumulants of a trace are invariant under cyclic rotation of their arguments,
$`\kappa_n(a_2, \ldots, a_n, a_1) = \kappa_n(a_1, \ldots, a_n)`.

## Main results

* {forward}`TauCeti.partitionMoment_comp_finRotate` and
  {forward}`TauCeti.partitionCumulant_comp_finRotate` — for a tracial $`\varphi`, rotating the word
  rotates the partition.
* {forward}`TauCeti.freeCumulant_comp_finRotate` — free cumulants of a tracial $`\varphi` are
  invariant under cyclic rotation of their arguments, and
  {forward}`TauCeti.freeCumulant_comp_finRotate_pow` under every power of the rotation.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lecture 11.
-/

public section

open Finset

namespace TauCeti

variable {R A : Type*} [Monoid A] {n : ℕ}

section Moment

variable [CommMonoid R] {φ : A → R}

/-- For a tracial {lean}`φ`, rotating the letters of a word $`a_1, \ldots, a_n` to
$`a_2, \ldots, a_n, a_1` changes the block moment of a noncrossing partition {lean}`π` into the
block moment of the rotated partition $`\operatorname{rotate}(n, \pi)`. -/
theorem partitionMoment_comp_finRotate (hφ : ∀ x y, φ (x * y) = φ (y * x)) (a : Fin n → A)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    partitionMoment φ (a ∘ finRotate n) π.val =
      partitionMoment φ a (NoncrossingPartition.rotate n π).val := by
  rw [partitionMoment_def, partitionMoment_def, NoncrossingPartition.prod_parts_rotate]
  refine prod_congr rfl fun B _ => ?_
  -- The two words along `B` differ by a cyclic rotation, which a trace does not see.
  rw [← List.map_map]
  exact ((B.isRotated_sort_map_finRotate).map a).apply_prod_eq hφ

end Moment

section Cumulant

variable [CommRing R] {φ : A → R}

/-- For a tracial {lean}`φ`, rotating the letters of a word $`a_1, \ldots, a_n` to
$`a_2, \ldots, a_n, a_1` changes the free cumulant of a noncrossing partition {lean}`π` into that of
the rotated partition $`\operatorname{rotate}(n, \pi)`. -/
theorem partitionCumulant_comp_finRotate (hφ : ∀ x y, φ (x * y) = φ (y * x)) (a : Fin n → A)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    partitionCumulant φ (a ∘ finRotate n) π =
      partitionCumulant φ a (NoncrossingPartition.rotate n π) :=
  partitionCumulant_eq_of_orderIso φ _ (partitionMoment_comp_finRotate hφ a) π

/-- *Cyclic invariance of free cumulants.* For a tracial {lean}`φ`, the free cumulants are invariant
under cyclic rotation of their arguments,
$`\kappa_n(a_2, \ldots, a_n, a_1) = \kappa_n(a_1, \ldots, a_n)`. -/
theorem freeCumulant_comp_finRotate (hφ : ∀ x y, φ (x * y) = φ (y * x)) (a : Fin n → A) :
    freeCumulant φ (a ∘ finRotate n) univ = freeCumulant φ a univ :=
  freeCumulant_eq_of_orderIso φ _ (partitionMoment_comp_finRotate hφ a)

/-- For a tracial {lean}`φ`, the free cumulants are invariant under every cyclic rotation of their
arguments, $`\kappa_n(a_{k+1}, \ldots, a_n, a_1, \ldots, a_k) = \kappa_n(a_1, \ldots, a_n)`. -/
theorem freeCumulant_comp_finRotate_pow (hφ : ∀ x y, φ (x * y) = φ (y * x)) (a : Fin n → A)
    (k : ℕ) : freeCumulant φ (a ∘ ⇑(finRotate n ^ k)) univ = freeCumulant φ a univ := by
  rw [Equiv.Perm.coe_pow]
  induction k with
  | zero => rw [Function.iterate_zero, Function.comp_id]
  | succ k ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc, freeCumulant_comp_finRotate hφ, ih]

end Cumulant

end TauCeti
