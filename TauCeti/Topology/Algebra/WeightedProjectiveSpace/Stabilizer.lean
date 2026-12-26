/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.Topology.Algebra.WeightedProjectiveSpace
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.GroupWithZero.Units.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizers of the weighted scaling

The units of a field $`K` act on $`K^{\iota}` by the weighted scaling
$`c \cdot z = (c^{w(i)} z(i))_i` ({name}`TauCeti.weightedScale`), whose orbit space on the nonzero
vectors is the weighted projective space $`\mathbb{P}_w(K)`. This file computes the stabilizer of a
vector $`z`: a unit $`c` fixes $`z` exactly when $`c^w i = 1` for every coordinate $`z i \ne 0`
({forward}`TauCeti.weightedScale_eq_self_iff`), that is, when $`c` is a root of unity of order
dividing the greatest common divisor $`d` of the weights of the nonzero coordinates of $`z`
({forward}`TauCeti.weightedScale_eq_self_iff_mem_rootsOfUnity`). Over $`\mathbb{C}` the stabilizer
therefore has $`d` elements ({forward}`TauCeti.natCard_weightedScale_eq_self`); when $`d = 0`, for
instance for $`z = 0`, it is all of $`\mathbb{C}^x`, which is infinite, and both sides are $`0`.

These are the isotropy groups of the orbifold $`\mathbb{P}(w)`: the point $`[z]` is a smooth point
when $`d = 1` and an orbifold point with structure group $`\mathbb{Z} / d` otherwise. Two cases are
singled out, for a finite index type:

* on the coordinate hyperplane $`z(j) = 0`, at the points with all other coordinates nonzero, the
  stabilizer has $`\gcd \{w(k) \mid k \ne j\}` elements
  ({forward}`TauCeti.natCard_weightedScale_eq_self_of_apply_eq_zero`);
* at the coordinate point with only $`z j \ne 0` it has $`w(j)` elements
  ({forward}`TauCeti.natCard_weightedScale_eq_self_of_apply_ne_zero`).

## Main results

* {forward}`TauCeti.weightedScale_eq_self_iff`: the stabilizer condition, coordinate by coordinate.
* {forward}`TauCeti.weightedScale_eq_self_iff_mem_rootsOfUnity`: the stabilizer is a group of roots
  of unity.
* {forward}`TauCeti.natCard_weightedScale_eq_self`: its order over $`\mathbb{C}`.

## References

* I. Dolgachev, _Weighted projective varieties_, in _Group Actions and Vector Fields_,
  Lecture Notes in Mathematics 956, Springer, 1982, pp. 34–71, Section 1.
* E. Lerman and S. Tolman, *Hamiltonian torus actions on symplectic orbifolds and toric
  varieties*, Trans. Amer. Math. Soc. 349 (1997), 4201–4230, Section 9.
-/

public section

namespace TauCeti

variable {K ι : Type*} [Field K] (w : ι → ℕ)

/-- A unit fixes a vector under the weighted scaling exactly when its $`w(i)`-th power is one for
every nonzero coordinate $`z(i)`. -/
theorem weightedScale_eq_self_iff {c : Kˣ} {z : ι → K} :
    weightedScale w c z = z ↔ ∀ i, z i ≠ 0 → c ^ w i = 1 := by
  simp only [funext_iff, weightedScale_apply]
  refine forall_congr' fun i ↦ ?_
  rw [← Units.val_pow_eq_pow_val, ← Units.val_eq_one]
  by_cases hz : z i = 0 <;> simp [hz, mul_eq_right₀]

/-- *The stabilizer of a vector is a group of roots of unity.* If {lean}`s` is the set of indices of
the nonzero coordinates of {lean}`z`, a unit fixes {lean}`z` under the weighted scaling exactly when
it is a root of unity of order dividing the greatest common divisor of the weights $`w(i)`,
$`i \in s`. -/
theorem weightedScale_eq_self_iff_mem_rootsOfUnity {c : Kˣ} {z : ι → K} {s : Finset ι}
    (hs : ∀ i, i ∈ s ↔ z i ≠ 0) : weightedScale w c z = z ↔ c ∈ rootsOfUnity (s.gcd w) K := by
  simp [weightedScale_eq_self_iff, mem_rootsOfUnity, Finset.pow_gcd_eq_one, hs]

/-- *The order of a stabilizer.* If {lean}`s` is the set of indices of the nonzero coordinates of
$`z : \iota \to \mathbb{C}`, the units of $`\mathbb{C}` fixing {lean}`z` under the weighted scaling
are the roots of unity of order dividing $`d = \gcd \{w(i) \mid i \in s\}`, so there are $`d` of
them. When $`d = 0` they form all of $`\mathbb{C}^x`, an infinite group, and both sides are $`0`. -/
theorem natCard_weightedScale_eq_self {z : ι → ℂ} {s : Finset ι} (hs : ∀ i, i ∈ s ↔ z i ≠ 0) :
    Nat.card {c : ℂˣ // weightedScale w c z = z} = s.gcd w := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
    weightedScale_eq_self_iff_mem_rootsOfUnity w hs)]
  rcases eq_or_ne (s.gcd w) 0 with h | h
  · rw [h, rootsOfUnity_zero]
    exact (Subgroup.card_top (G := ℂˣ)).trans Nat.card_eq_zero_of_infinite
  · have : NeZero (s.gcd w) := ⟨h⟩
    exact Complex.card_rootsOfUnity _

variable [Fintype ι] [DecidableEq ι]

/-- *Isotropy along a coordinate hyperplane.* A vector $`z : \iota \to \mathbb{C}` with
{lean}`z j = 0` and all other coordinates nonzero is fixed by exactly $`\gcd \{w(k) \mid k \ne j\}`
units of $`\mathbb{C}`. -/
theorem natCard_weightedScale_eq_self_of_apply_eq_zero {z : ι → ℂ} {j : ι} (hj : z j = 0)
    (hz : ∀ k, k ≠ j → z k ≠ 0) :
    Nat.card {c : ℂˣ // weightedScale w c z = z} = (Finset.univ.erase j).gcd w :=
  natCard_weightedScale_eq_self w fun k ↦ by
    by_cases hk : k = j
    · simp [hk, hj]
    · simp [hk, hz k hk]

omit [Fintype ι] [DecidableEq ι] in
/-- *Isotropy at a coordinate point.* A vector $`z : \iota \to \mathbb{C}` whose only nonzero
coordinate is {lean}`z j` is fixed by exactly {lean}`w j` units of $`\mathbb{C}`. -/
theorem natCard_weightedScale_eq_self_of_apply_ne_zero {z : ι → ℂ} {j : ι} (hj : z j ≠ 0)
    (hz : ∀ k, k ≠ j → z k = 0) :
    Nat.card {c : ℂˣ // weightedScale w c z = z} = w j := by
  rw [natCard_weightedScale_eq_self w (s := {j}) fun k ↦ ?_, Finset.gcd_singleton, normalize_eq]
  by_cases hk : k = j
  · simp [hk, hj]
  · simp [hk, hz k hk]

end TauCeti
