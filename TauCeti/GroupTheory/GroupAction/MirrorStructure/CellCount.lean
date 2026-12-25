/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.MirrorStructure
public import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting the cells of the unfolding of a mirror structure

Let $`M` be a mirror structure on $`Q` with values in a group $`G`. A cell decomposition of $`Q`
whose open cells each lie in exactly the same mirrors lifts to the unfolding: the cells over a cell
$`\sigma` are the points of the unfolding over a chosen point $`x_{\sigma}` of $`\sigma`. When the
isotropy group $`G_{x_{\sigma}}` is finite there are $`|G|/|G_{x_{\sigma}}|` of them
({name}`TauCeti.MirrorStructure.card_fiber_mul_card_isotropy`). Consequently, when every isotropy
group is finite, the alternating count of the lifted cells is $`|G|` times the alternating sum of
the inverse orders of the isotropy groups, the orbifold Euler characteristic of $`Q`
({forward}`TauCeti.MirrorStructure.sum_mul_card_fiber`).

All cardinalities are {name}`Nat.card`, which is $`0` for an infinite type. So for infinite $`G` the
counts read $`0 = 0`, and the finiteness of the isotropy groups cannot be dropped: an infinite
isotropy group $`G_x = G` has a single point over $`x`, while $`|G|/|G_x| = 0/0 = 0`.

These are statements about the numbers of points over the chosen points. The unfolding carries no
topology here. Their application to polygonal billiard tables, the Euler characteristic and genus
formulas for the Katok–Zemlyakov surface, is in
{module -checked}`TauCeti.Dynamics.Billiard.UnfoldingCount`.

## Main results

* {forward}`TauCeti.MirrorStructure.card_fiber_eq_div`: the fibre over $`x` has $`|G|/|G_x|` points
  when $`G_x` is finite.
* {forward}`TauCeti.MirrorStructure.sum_mul_card_fiber`: a weighted count of the points over
  finitely many points $`x_c` with finite isotropy groups $`G_{x_c}` is $`|G|` times the weighted
  sum of the $`1/|G_{x_c}|`.

## References

* H. Masur, S. Tabachnikov, _Rational billiards and flat structures_, Handbook of Dynamical
  Systems 1A (2002), Section 1.
-/
public section

open Finset

namespace TauCeti

namespace MirrorStructure

variable {ι Q G : Type*} [Group G] (M : MirrorStructure ι Q G)

/-- When the isotropy group $`G_x` is finite, the fibre of the projection over {lean}`x` has
$`|G|/|G_x|` points, in any division semiring of characteristic zero. For infinite {lean}`G` both
sides are $`0`. -/
theorem card_fiber_eq_div {K : Type*} [DivisionSemiring K] [CharZero K] {x : Q}
    (hx : Nat.card (M.isotropy x) ≠ 0) :
    (Nat.card (M.proj ⁻¹' {x}) : K) = Nat.card G / Nat.card (M.isotropy x) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hx), ← Nat.cast_mul, card_fiber_mul_card_isotropy]

/-- A weighted count of the points of the unfolding over finitely many points $`x(c)` with finite
isotropy groups is $`|G|` times the weighted sum of the $`1/|G_{x c}|`. With $`x(c)` a point of the
cell $`c` of a cell decomposition of {lean}`Q` and the weight $`(-1)^{\dim c}`, the left side is the
alternating count of the lifted cells and the right side is $`|G|` times the orbifold Euler
characteristic $`\sum_c (-1)^{\dim c} / |G_{x c}|`. -/
theorem sum_mul_card_fiber {K κ : Type*} [DivisionSemiring K] [CharZero K] (s : Finset κ)
    (x : κ → Q) (w : κ → K) (hx : ∀ c ∈ s, Nat.card (M.isotropy (x c)) ≠ 0) :
    ∑ c ∈ s, w c * Nat.card (M.proj ⁻¹' {x c}) =
      Nat.card G * ∑ c ∈ s, w c / Nat.card (M.isotropy (x c)) := by
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [M.card_fiber_eq_div (hx c hc), div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
    ← mul_assoc, (Nat.cast_commute _ _).eq]

end MirrorStructure

end TauCeti
