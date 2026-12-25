/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
-- `TauCeti.Analysis.Normed.Lp.PiLp.Basic` is imported privately: its comparisons of the Euclidean
-- and the sup norm are used only inside the proof.
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
-- `Mathlib.Tactic.Positivity.Finset` lets `positivity` see that `#ι` is positive.
import Mathlib.Tactic.Positivity.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# The centred maximal function for Euclidean and sup-distance balls

Lebesgue measure on $`\mathbb{R}^n` and the centred Hardy–Littlewood maximal function
{name}`TauCeti.maximalFunction` on {forward_lean}`EuclideanSpace ℝ ι` use balls of the Euclidean
distance, while on $`\iota \to \mathbb{R}` they use balls of the sup distance. This file compares
the two: in positive dimension $`n = \# \iota`, the maximal function for Euclidean balls is at most
$`\sqrt{n}^n` times the one for balls of the sup distance read in coordinates
({forward}`TauCeti.maximalFunction_le_ofReal_mul_maximalFunction_comp_toLp`). The Euclidean ball of
radius $`r` lies between the cubes of half-sides $`r / \sqrt{n}` and $`r` about its centre, whose
volumes differ by that factor.

## References

* E. Stein, _Harmonic Analysis_, Chapter I.
* L. Grafakos, _Classical Fourier Analysis_, Section 2.1.
-/

public section

namespace TauCeti

open MeasureTheory Module

variable {ι : Type*} [Fintype ι] {F : Type*} [ENorm F]

/-- *The centred maximal function for Euclidean balls is controlled by the one for balls of the sup
distance*: on {lean}`EuclideanSpace ℝ ι` of positive dimension $`n = \# \iota`,
$`M f(x) \le \sqrt{n}^n \, M(f \circ \operatorname{toLp})(\operatorname{ofLp}(x))`, where the
right-hand maximal function is taken on $`\iota \to \mathbb{R}` with balls of the sup distance. The
coordinate map {name}`WithLp.ofLp` is $`1`-Lipschitz and preserves volume, and its inverse is
$`\sqrt{n}`-Lipschitz, so this is {name}`TauCeti.maximalFunction_le_ofReal_mul_maximalFunction_map`.
-/
theorem maximalFunction_le_ofReal_mul_maximalFunction_comp_toLp [Nonempty ι]
    (f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) :
    maximalFunction volume f x ≤ ENNReal.ofReal (√(Fintype.card ι) ^ Fintype.card ι) *
      maximalFunction volume (fun y => f (WithLp.toLp 2 y)) (WithLp.ofLp x) := by
  have h := maximalFunction_le_ofReal_mul_maximalFunction_map volume
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)) one_pos
    (by positivity : 0 < √(Fintype.card ι : ℝ))
    (fun y => by
      simpa only [PiLp.coe_continuousLinearEquiv, one_mul] using PiLp.norm_ofLp_le y)
    (fun z => by
      simpa only [PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp] using
        PiLp.norm_le_sqrt_card_mul_norm_ofLp (WithLp.toLp 2 z)) f x
  rwa [PiLp.coe_continuousLinearEquiv, PiLp.coe_symm_continuousLinearEquiv,
    (PiLp.volume_preserving_ofLp ι).map_eq, one_mul, finrank_euclideanSpace] at h

end TauCeti
