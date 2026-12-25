/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DegreeSlab
public import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Forms

set_option doc.verso true

/-!
# The volume budget for bounded-defect forms

The Pieri share formula and the volume of a unit-width degree slab give a bound in terms of the
actual cardinality of the cycle's exponent type. When $`q = P^N` is a prime power, the product of
geometric sums on the volume side counts complete flags in dimension $`k + 1` over the field with
$`q` elements. This supplies the analytic comparison in the source's lemma bounding the index times
the rank of the defect conditions in
[grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/ElementaryDivisors/DefectCount.lean)
of lsernau/grh-lean at [72fead1](https://github.com/lsernau/grh-lean/commit/72fead1).
-/

public section

open MeasureTheory Set

namespace TauCeti.FrobeniusCycle

/-- The Pieri region in a degree slab, multiplied by the product of geometric sums, has volume at
most $`1 + \theta` times the number of monomials of degree {lean}`n` in each letter. The bound
allows each upper degree to exceed {lean}`n` by at most {lean}`A`, with a budget proportional to
{lean}`n` and inversely proportional to the number of letters and {lean}`k` (one less than the block
rank). -/
theorem prod_mul_volume_real_inter_degreeSlab_le_card_exponent {N : ℕ} [NeZero N]
    {k n : ℕ} {v : ZMod N → Bool} {P A θ : ℝ} {D : ZMod N → ℝ}
    {Ω : Set (Fin (k + 1) × ZMod N → ℝ)} (hP : 1 < P)
    (hΩ : pieriStepMap v P 1 ⁻¹' Ω = pieriCone v P)
    (hn : 0 < n) (hA : 0 ≤ A) (hθ : θ ≤ 1) (hD : ∀ j, D j ≤ n + A)
    (hsmall : 2 * (N : ℝ) * k * A ≤ θ * n) :
    (∏ l : Fin (k + 1), ((P ^ N) ^ (l.val + 1) - 1) / (P ^ N - 1)) *
      volume.real (Ω ∩ degreeSlab (k + 1) D) ≤
        (1 + θ) * (Fintype.card (Exponent N (k + 1) n) : ℝ) := by
  rw [prod_mul_volume_real_inter_degreeSlab hP D hΩ, card_exponent, Nat.cast_pow]
  simpa only [ZMod.card] using volume_real_degreeSlab_le_choose_pow hn hA hθ hD
    (by simpa only [ZMod.card] using hsmall)

end TauCeti.FrobeniusCycle
