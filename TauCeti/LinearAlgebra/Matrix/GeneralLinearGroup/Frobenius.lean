/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.frobeniusFixedSubring`, its membership criterion and its behaviour under divisibility
-- of the exponent; this module also supplies Mathlib's `iterateFrobenius`.
public import TauCeti.Algebra.CharP.Frobenius.Fixed
-- `TauCeti.fixedSubgroup` and `TauCeti.fixedSubgroup_eq_top_iff`.
public import TauCeti.GroupTheory.FixedSubgroup
-- The `GL` notation, `Matrix.GeneralLinearGroup.map` and its entrywise description.
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertible matrices fixed by the entrywise Frobenius

Let $`A` be a commutative ring of exponential characteristic $`p`. Raising every entry to the
$`p^k`-th power is a group endomorphism {name}`Matrix.GeneralLinearGroup.map` applied to
{name}`iterateFrobenius` with arguments A, p and k of $`\operatorname{GL} \iota A`, and this file
describes its fixed points: an invertible matrix is fixed exactly when all of its entries lie in
{forward}`TauCeti.frobeniusFixedSubring` with arguments A, p and k. In the motivating case, $`p`
prime, $`0 < k`, $`A` an algebraic closure of {forward_lean}`ZMod p` and $`q = p^k`, the fixed
subgroup is $`\operatorname{GL}_n(\mathbb{F}_q)` inside $`\operatorname{GL}_n(A)`, and the
divisibility statement below is the inclusion
$`\operatorname{GL}_n(\mathbb{F}_{p^m}) \subseteq \operatorname{GL}_n(\mathbb{F}_{p^l})`.

Nothing here needs $`A` to be a field, algebraically closed, or finite, and no coordinate ring or
Hopf-algebra theory is involved. Characteristic-free descent to subalgebras and the equalizers of
entrywise algebra endomorphisms are treated in
{module -checked}`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra`; the group-scheme
reading is {module -checked}`TauCeti.Algebra.AlgebraicGroup.Frobenius.GeneralLinear`.

## Main results

* {forward}`Matrix.GeneralLinearGroup.map_iterateFrobenius_eq_self_iff`: an invertible matrix is
  fixed by the entrywise Frobenius exactly when all of its entries are.
* {forward}`Matrix.GeneralLinearGroup.fixedSubgroup_map_iterateFrobenius_zero`: the zeroth iterate
  fixes everything.
* {forward}`Matrix.GeneralLinearGroup.fixedSubgroup_map_iterateFrobenius_le_of_dvd`: the fixed
  subgroups grow along divisibility of the exponent.

## References

These are the matrix-coordinate form of the Frobenius-fixed points used to construct the finite
groups of Lie type; see R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex
Characters*, §1.17.
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

variable (p : ℕ) {A : Type*} [CommRing A] [ExpChar A p]

/-- An invertible matrix is fixed by the entrywise $`p^k`-power Frobenius exactly when every one
of its entries lies in the Frobenius-fixed subring. -/
-- Equation form matches the normal form of `mem_fixedSubgroup` and
-- `TauCeti.Bialgebra.iterateFrobeniusPoints_eq_self_iff`.
@[simp]
theorem map_iterateFrobenius_eq_self_iff (k : ℕ) (g : Matrix.GeneralLinearGroup ι A) :
    Matrix.GeneralLinearGroup.map (iterateFrobenius A p k) g = g ↔
      ∀ i j, (g : Matrix ι ι A) i j ∈ frobeniusFixedSubring A p k := by
  simp only [ext_iff, Matrix.GeneralLinearGroup.map_apply, iterateFrobenius_def,
    mem_frobeniusFixedSubring]

/-- The zeroth Frobenius iterate fixes every invertible matrix. -/
-- Not `@[simp]`: `iterateFrobenius_zero`, `map_id` and `fixedSubgroup_eq_top_iff` suffice.
theorem fixedSubgroup_map_iterateFrobenius_zero :
    fixedSubgroup (Matrix.GeneralLinearGroup.map (n := ι) (iterateFrobenius A p 0)) = ⊤ := by
  rw [iterateFrobenius_zero, Matrix.GeneralLinearGroup.map_id]
  exact fixedSubgroup_eq_top_iff.mpr rfl

/-- The subgroups of entrywise Frobenius-fixed matrices grow along divisibility of the exponent. In
the motivating case this is the inclusion
$`\operatorname{GL}_n(\mathbb{F}_{p^m}) \subseteq \operatorname{GL}_n(\mathbb{F}_{p^l})`. -/
theorem fixedSubgroup_map_iterateFrobenius_le_of_dvd {m l : ℕ} (hml : m ∣ l) :
    fixedSubgroup (Matrix.GeneralLinearGroup.map (n := ι) (iterateFrobenius A p m)) ≤
      fixedSubgroup (Matrix.GeneralLinearGroup.map (n := ι) (iterateFrobenius A p l)) :=
  fun g hg =>
  mem_fixedSubgroup.mpr ((map_iterateFrobenius_eq_self_iff p l g).mpr fun i j =>
    frobeniusFixedSubring_le_of_dvd hml
      ((map_iterateFrobenius_eq_self_iff p m g).mp (mem_fixedSubgroup.mp hg) i j))

end Matrix.GeneralLinearGroup
