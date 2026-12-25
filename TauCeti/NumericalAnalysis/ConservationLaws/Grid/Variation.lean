/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.Basic
public import TauCeti.Topology.EMetricSpace.BoundedVariation
import Mathlib.Order.SuccPred.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# Grid variation as pointwise variation

The grid variation {name}`TauCeti.gridTV` $`v = \sum_j \|v(j + 1) - v(j)\|_e` of a grid function
$`v : \mathbb{Z} \to E` is Mathlib's (pointwise) variation {name}`eVariationOn` $`v` on
{name}`Set.univ` of $`v` on the linearly ordered set $`\mathbb{Z}`, in $`\mathbb{R}\ge0\infty` and
including the case of infinite variation. This is the case of the linear order $`\mathbb{Z}` in
{name}`eVariationOn.univ_eq_tsum_edist_succ`, which holds on every locally finite successor order.

## Main results

* {forward}`TauCeti.gridTV_eq_eVariationOn`:
  $`\operatorname{gridTV}(v) = \operatorname{eVariationOn}(v, \operatorname{univ})`.

## References

* R. J. LeVeque, _Finite Volume Methods for Hyperbolic Problems_, Cambridge University Press,
  2002, §6.7.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The grid variation of a grid function is its pointwise variation on $`\mathbb{Z}`, finite or
not. -/
theorem gridTV_eq_eVariationOn (v : ℤ → E) : gridTV v = eVariationOn v univ := by
  simp only [gridTV_def, eVariationOn.univ_eq_tsum_edist_succ, Order.succ_eq_add_one,
    eDist_eq_eNorm_sub]

end TauCeti
