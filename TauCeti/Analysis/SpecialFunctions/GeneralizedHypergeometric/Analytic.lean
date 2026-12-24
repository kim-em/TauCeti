/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Analytic
import scripts.DocRoles

set_option doc.verso true

/-!
# Holomorphy of the generalized hypergeometric function in its parameters

Write the parameters of $`\mathbf{F}(\mathbf{a}; \mathbf{b}; z) =`
{forward_lean}`Complex.regularizedGeneralizedHypergeometric a b z` as vectors
{forward_lean}`(α : Fin p → ℂ)` and {forward_lean}`(β : Fin q → ℂ)`, that is
{forward_lean}`a = (Finset.univ : Finset (Fin p)).val.map α` and
{forward_lean}`b = (Finset.univ : Finset (Fin q)).val.map β`, with $`p \le q + 1`. This file shows
that $`\mathbf{F}` is jointly holomorphic in $`(\alpha, \beta, z)` on the whole space
{forward_lean}`(Fin p → ℂ) × (Fin q → ℂ) × ℂ` when $`p \le q`, where the domain of
$`\mathbf{F}(\mathbf{a}; \mathbf{b}; \cdot)` is the whole plane, and where $`\|z\| < 1` when
$`p = q + 1` (DLMF §16.2(v)).

On that set $`\mathbf{F}` agrees with Mathlib's series near every point, so the statement follows
from the joint holomorphy of the series, {name}`Complex.analyticOnNhd_uncurry_regularizedHGFun`.

## Main results

* {forward}`Complex.analyticOnNhd_uncurry_regularizedGeneralizedHypergeometric`: for $`p \le q + 1`,
  $`(\alpha, \beta, z) \mapsto \mathbf{F}(\{\alpha(i)\}_i; \{\beta(j)\}_j; z)` is analytic where
  $`\|z\| < 1`, and everywhere when $`p \le q`.

## References

* NIST Digital Library of Mathematical Functions, §16.2(v).
-/

public section

open Filter Finset

namespace Complex

variable {p q : ℕ}

/-- *Joint holomorphy of $`\mathbf{F}` in its parameters and argument* (DLMF §16.2(v)), on
$`\|z\| < 1`, and everywhere when $`p \le q`. With {lean}`p` upper parameters
{forward_lean}`(α : Fin p → ℂ)` and {lean}`q` lower parameters {forward_lean}`(β : Fin q → ℂ)`,
where $`p \le q + 1`, the function
$`(\alpha, \beta, z) \mapsto \mathbf{F}(\{\alpha(i)\}_i; \{\beta(j)\}_j; z)` is analytic at every
point with $`\|z\| < 1`, and at every point when $`p \le q`. -/
theorem analyticOnNhd_uncurry_regularizedGeneralizedHypergeometric (h : p ≤ q + 1) :
    AnalyticOnNhd ℂ (fun x : (Fin p → ℂ) × (Fin q → ℂ) × ℂ =>
        regularizedGeneralizedHypergeometric (univ.val.map x.1) (univ.val.map x.2.1) x.2.2)
      {x | p = q + 1 → ‖x.2.2‖ < 1} := by
  intro x hx
  refine (analyticOnNhd_uncurry_regularizedHGFun h x hx).congr ?_
  rcases h.lt_or_eq with h | h
  · -- For `p ≤ q`, `𝐅` is Mathlib's series by definition.
    exact Eventually.of_forall fun y =>
      (regularizedGeneralizedHypergeometric_of_card_ne (by simp; omega) _).symm
  · -- For `p = q + 1`, `𝐅` is the principal continuation, which is the series on the unit disk.
    have hopen : IsOpen {y : (Fin p → ℂ) × (Fin q → ℂ) × ℂ | ‖y.2.2‖ < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds (hx h)] with y hy
    exact ((isPrincipalContinuation_regularizedGeneralizedHypergeometric (by simp [h])).eqOn_ball
      (mem_ball_zero_iff.2 hy)).symm

end Complex
