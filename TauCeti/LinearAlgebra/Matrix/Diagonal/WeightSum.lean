/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Matrix.Basic
import TauCeti.Algebra.BigOperators.Intervals
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of coordinate-cut threshold projections

Given an integer weight $`w : n \to \mathbb{Z}` with values in $`[a, b]`, each coordinate $`i` lies
in the level set $`\{i \mid t \le w(i)\}` for exactly $`w(i) - a` integer thresholds
{forward_lean}`t ∈ Finset.Ioc a b`. Summing the indicator functions over
{forward_lean}`t ∈ Finset.Ioc a b` gives $`w(i) - a`
(cast to $`R`) at coordinate $`i`, so the coordinate projections $`P_t` =
{forward_lean}`Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)` sum to
{forward_lean}`Matrix.diagonal (fun i ↦ (w i : R) - a)`.

## Main results

* {forward}`TauCeti.sum_Ioc_diagonal_ite_eq_diagonal_sub`:
  {forward_lean}`∑ t ∈ Finset.Ioc a b, Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) =
  Matrix.diagonal (fun i ↦ (w i : R) - a)`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): factored out of
  [New.DiscreteSeries.sum\_trace\_coordProj\_mul][GaussianShape-113] in
  [src/New/Appendix/DiscreteSeries/GaussianShape.lean][GaussianShape] and generalized from
  $`\mathbb{C}` to arbitrary {forward_lean}`[AddCommGroupWithOne R]`.

[GaussianShape]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/GaussianShape.lean
[GaussianShape-113]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/GaussianShape.lean#L113
-/

public section

namespace TauCeti

/-- For an integer weight $`w : n \to \mathbb{Z}` with values in $`[a, b]` and any
{lean}`AddCommGroupWithOne R`, the coordinate threshold projections
{forward_lean}`Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0)` over
{forward_lean}`t ∈ Finset.Ioc a b` sum to
{lean}`Matrix.diagonal (fun i ↦ (w i : R) - a)`. -/
theorem sum_Ioc_diagonal_ite_eq_diagonal_sub {n R : Type*} [DecidableEq n] [AddCommGroupWithOne R]
    {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b) :
    ∑ t ∈ Finset.Ioc a b, Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) =
      Matrix.diagonal (fun i ↦ (w i : R) - a) := by
  refine (map_sum (Matrix.diagonalAddMonoidHom n R) _ _).symm.trans
    (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  rw [Finset.sum_apply]
  exact Finset.sum_Ioc_ite_le_eq_sub (hw i).1 (hw i).2

end TauCeti
