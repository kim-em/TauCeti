/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Diagonal.WeightSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums of coordinate-cut threshold projections

Given an integer weight $`w : n \to \mathbb{Z}` with values in $`[a, b]`, the coordinate projections
$`P_t = \operatorname{diagonal}(i \mapsto \text{if } t \le w(i) \text{ then } 1 \text{ else } 0)`
over {forward_lean}`t ∈ Finset.Ioc (a : ℤ) b` sum to $`\operatorname{diagonal}(i \mapsto w(i) - a)`
({name}`TauCeti.sum_Ioc_diagonal_ite_eq_diagonal_sub`). Multiplying by a square matrix $`X` and
taking traces then yields
$`\operatorname{trace}(\operatorname{diagonal}(i \mapsto w(i)) \cdot X) - a \cdot \operatorname{trace}(X)`.

## Main results

* {forward}`TauCeti.sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub`:
  $`\sum_{t \in (a, b]} \operatorname{trace}(P_t \cdot X) =
  \operatorname{trace}(\operatorname{diagonal}(i \mapsto w(i)) \cdot X)
  - a \cdot \operatorname{trace}(X)`.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC): adapted from
  the source's lemma on sums of traces of coordinate projections times a matrix in
  [src/New/Appendix/DiscreteSeries/GaussianShape.lean][GaussianShape], factored through the diagonal
  matrix identity and generalized from $`\mathbb{C}` to arbitrary {forward_lean}`[NonAssocRing R]`.

[GaussianShape]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/GaussianShape.lean
-/

public section

namespace TauCeti

/-- For an integer weight $`w : n \to \mathbb{Z}` with values in $`[a, b]` and any square matrix
{lean}`X` over a non-associative ring {lean}`R`, the traces $`\operatorname{trace}(P_t \cdot X)` of
the coordinate projections $`P_t` onto $`\{i \mid t \le w(i)\}` ($`a < t \le b`) sum to
{lean}`(Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace`. -/
theorem sum_Ioc_trace_diagonal_ite_mul_eq_trace_sub {n R : Type*} [Fintype n] [DecidableEq n]
    [NonAssocRing R] {a b : ℤ} {w : n → ℤ} (hw : ∀ i, a ≤ w i ∧ w i ≤ b) (X : Matrix n n R) :
    ∑ t ∈ Finset.Ioc a b, (Matrix.diagonal (fun i ↦ if t ≤ w i then (1 : R) else 0) * X).trace =
      (Matrix.diagonal (fun i ↦ (w i : R)) * X).trace - (a : R) * X.trace := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_Ioc_diagonal_ite_eq_diagonal_sub hw,
    ← Matrix.diagonal_sub (fun i ↦ (w i : R)) (fun _ ↦ (a : R)), Matrix.sub_mul, Matrix.trace_sub]
  congr 1
  rw [← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]

end TauCeti
