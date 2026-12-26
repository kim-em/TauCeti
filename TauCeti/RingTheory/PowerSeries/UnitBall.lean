/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.Analysis.Normed.Ring.UnitBall
import scripts.DocRoles

set_option doc.verso true

/-!
# Power series over the closed unit ball

Let $`K` be an ultrametric normed field, with closed unit ball $`K^0` given by
{name}`Subring.unitClosedBall` applied to $`K`. A power series over $`K` whose coefficients are
close to those of a power series $`M` over $`K^0` lifts to $`K^0`, congruently to $`M`.

## Main results

* {forward}`TauCeti.exists_map_eq_and_C_dvd_sub_of_norm_coeff_le`: if every coefficient of $`F - M`
  has norm at most $`\|\pi\|`, with $`\pi \in K^0`, then $`F` lifts to $`G` over $`K^0` with
  $`C \pi \mid G - M`.

## Provenance

* Extracted from the coefficient calculation of
  [New.CMLattice.exists\_seriesToCp\_eq\_exponentSeries\_of\_ramified][Exponent-446] in
  [grh/src/New/Derivatives/FormalGroup/Exponent.lean][Exponent] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207)
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* Ports the approach of @sqrt-of-2,
  [Tau Ceti PR #49061](https://github.com/TauCetiProject/TauCeti/pull/49061).

[Exponent]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/Exponent.lean
[Exponent-446]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/Exponent.lean#L446
-/

public section

open PowerSeries

namespace TauCeti

/-- *Lifting an approximation to the closed unit ball.* If every coefficient of
$`F - \operatorname{map}(\iota, M)` has norm at most $`\|\pi\|`, where $`\iota` is the inclusion of
the closed unit ball of {lean}`K` and {lean}`π` lies in it, then {lean}`F` lifts to a power series
$`G` over the closed unit ball with $`C \pi \mid G - M`. -/
theorem exists_map_eq_and_C_dvd_sub_of_norm_coeff_le {K : Type*} [NormedField K]
    [IsUltrametricDist K]
    {π : Subring.unitClosedBall K} {M : (Subring.unitClosedBall K)⟦X⟧} {F : K⟦X⟧}
    (h : ∀ n, ‖coeff n (F - M.map (Subring.unitClosedBall K).subtype)‖ ≤ ‖(π : K)‖) :
    ∃ G : (Subring.unitClosedBall K)⟦X⟧, G.map (Subring.unitClosedBall K).subtype = F ∧
      C π ∣ G - M := by
  rcases eq_or_ne (π : K) 0 with hπ | hπ
  · refine ⟨M, ext fun n ↦ ?_, by simp⟩
    have hn := h n
    rw [hπ, norm_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hn
    exact hn.symm
  -- Lift the quotient of the error by `π`, so the correction is visibly a multiple of `C π`.
  let E := (π : K)⁻¹ • (F - M.map (Subring.unitClosedBall K).subtype)
  have hE (n : ℕ) : coeff n E ∈ Subring.unitClosedBall K := by
    rw [Subring.mem_unitClosedBall, coeff_smul, smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div,
      div_le_one (norm_pos_iff.mpr hπ)]
    exact h n
  let Q := E.toSubring (Subring.unitClosedBall K) hE
  refine ⟨M + C π * Q, ?_, ⟨Q, by rw [add_comm M, add_sub_cancel_right]⟩⟩
  simp only [Q, map_add, map_mul, map_C, map_toSubring]
  simp [E, ← smul_eq_C_mul, smul_smul, hπ]

end TauCeti
