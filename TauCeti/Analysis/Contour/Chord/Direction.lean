/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import TauCeti.Analysis.Normed.Module.Normalize
import scripts.DocRoles

set_option doc.verso true

/-!
# The direction of a chord at a point the curve passes through

Let $`\gamma t_0 = z_0`, so the chord $`\gamma t - z_0` vanishes at $`t_0`. If the one-sided slope
$`(\gamma t - \gamma t_0) / (t - t_0)` converges to a non-zero $`L`, then although the chord shrinks
to zero its _direction_ still converges: to the normalisation of $`L` from the right, and to its
negative from the left.

The sign is the substance. Approaching from the left $`t - t_0 < 0`, so the chord is a _negative_
multiple of the slope and points opposite to it. This is why the interior angle swept at a crossing
is measured from the outgoing tangent to the reversed incoming one, as
{name (scope := "TauCeti.Analysis.Contour.RegularityConditions")}`TauCeti.Contour.crossingAngle`
does, and hence why a smooth crossing has angle $`\pi` and contributes $`\tfrac{1}{2}` rather than
$`0`.

Both statements are exact rather than asymptotic: away from $`t_0` the chord _is_ a real multiple of
the slope (Mathlib's {name}`sub_smul_slope`), so {name}`NormedSpace.normalize_smul_of_pos` and
{name (full := NormedSpace.normalize_smul_of_neg)}`normalize_smul_of_neg` give the identity
pointwise, and the limits are the slope limits transported.

Nothing here mentions curves, crossings or immersions, nor anything specific to $`\mathbb{C}`: the
hypotheses are a point equality and a one-sided slope limit, so the results hold for any
$`\gamma : \mathbb{R} \to V` into a real normed space.

## Main results

* {forward}`TauCeti.Contour.tendsto_normalize_sub_nhdsGT` — the outgoing direction limit.
* {forward}`TauCeti.Contour.tendsto_normalize_sub_nhdsLT` — the incoming direction limit, reversed.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997, Proposition 2.2.
-/

public section

namespace TauCeti.Contour

open Filter Set Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {γ : ℝ → V} {z₀ L : V} {t₀ : ℝ}

/-- *The outgoing chord direction.* As $`t \to t_0^+` the direction of $`\gamma t - z_0` tends to
that of the one-sided slope limit. -/
theorem tendsto_normalize_sub_nhdsGT (hcross : γ t₀ = z₀) (hL : L ≠ 0)
    (hslope : Tendsto (slope γ t₀) (𝓝[>] t₀) (𝓝 L)) :
    Tendsto (fun t => NormedSpace.normalize (γ t - z₀)) (𝓝[>] t₀)
      (𝓝 (NormedSpace.normalize L)) := by
  refine (hslope.normalize hL).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← hcross, ← vsub_eq_sub (γ t) (γ t₀), ← sub_smul_slope γ t₀ t,
    NormedSpace.normalize_smul_of_pos (sub_pos.mpr ht)]

/-- *The incoming chord direction, reversed.* As $`t \to t_0^-` the direction of $`\gamma t - z_0`
tends to the _negative_ of that of the one-sided slope limit, since $`t - t_0` is negative there. -/
theorem tendsto_normalize_sub_nhdsLT (hcross : γ t₀ = z₀) (hL : L ≠ 0)
    (hslope : Tendsto (slope γ t₀) (𝓝[<] t₀) (𝓝 L)) :
    Tendsto (fun t => NormedSpace.normalize (γ t - z₀)) (𝓝[<] t₀)
      (𝓝 (-NormedSpace.normalize L)) := by
  refine (hslope.normalize hL).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [← hcross, ← vsub_eq_sub (γ t) (γ t₀), ← sub_smul_slope γ t₀ t,
    NormedSpace.normalize_smul_of_neg (sub_neg.mpr ht)]

end TauCeti.Contour
