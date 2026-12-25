/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
public import TauCeti.NumberTheory.DirichletCharacter.Quadratic.LegendreTwist
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Contour.Residue.LogDeriv
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet L-functions with the pole removed

For a Dirichlet character $`\chi` modulo $`N`, {name}`DirichletCharacter.entireLFunction` at $`\chi`
(written $`E_{\chi}`) is $`L(s, \chi)` if $`\chi` is not principal and the entire continuation of
$`(s - 1) L(s, \chi)` (Mathlib's {name}`DirichletCharacter.LFunctionTrivChar₁`) if it is.
{forward}`DirichletCharacter.regularizedLFunction` at $`\chi` (written $`f_{\chi}`) is $`E_{\chi}`,
divided by $`s` when $`\chi` is principal: it is holomorphic on $`\operatorname{Re} s > 0` and has
the size of $`L(s, \chi)` for large $`|s|`.

$`E_{\chi}` is entire and has no zero on $`\operatorname{Re} s \ge 1`; for
$`\operatorname{Re} s > 1`,
$`\sum \chi(n) \Lambda(n) n^{-s} = \delta_{\chi} / (s - 1) - E_{\chi}'(s) / E_{\chi}(s)` with
$`\delta_{\chi} = 1` for principal $`\chi` and $`0` otherwise; and the residue of
$`E_{\chi}' / E_{\chi}` at any point is the order of vanishing of $`E_{\chi}` there.

For an odd prime $`d` not dividing $`N`, the Legendre twist
{name}`DirichletCharacter.legendreTwist` of $`\chi` by $`d` is not principal, so its $`E` is its
L-function.

## Main definitions

* {forward}`DirichletCharacter.regularizedLFunction`: $`f_{\chi}`. The function $`E_{\chi}` itself,
  {name}`DirichletCharacter.entireLFunction`, is defined in
  {module}`TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic`.

## Main results

* {forward}`DirichletCharacter.differentiable_entireLFunction`,
  {forward}`DirichletCharacter.entireLFunction_ne_zero_of_one_le_re`: $`E_{\chi}` is entire and has
  no zero on $`\operatorname{Re} s \ge 1`.
* {forward}`DirichletCharacter.LSeriesHasSum_twist_vonMangoldt`: the Dirichlet series of
  $`\chi \Lambda` is $`\delta_{\chi} / (s - 1) - E_{\chi}' / E_{\chi}` on
  $`\operatorname{Re} s > 1`.
* {forward}`DirichletCharacter.analyticOrderAt_entireLFunction`: $`E_{\chi}` and $`L(\cdot, \chi)`
  have the same analytic order at every point.
* {forward}`DirichletCharacter.analyticOrderAt_LFunctionTrivChar₁_one`: the case $`N = 1`, the
  entire extension of $`(s - 1) \zeta(s)` and $`\zeta` have the same analytic order at every point.
* {forward}`DirichletCharacter.tendsto_sub_mul_logDeriv_entireLFunction`: the residue of
  $`E_{\chi}' / E_{\chi}` at $`s` is the order of vanishing of $`E_{\chi}` at $`s`.
* {forward}`DirichletCharacter.entireLFunction_legendreTwist`: $`E` of a Legendre twist by an odd
  prime not dividing the level is its L-function.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC): New.entireL in
[src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean),
New.regularL and New.differentiableAt\_regularL in
[src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean),
and New.analyticAt\_entireL, New.entireL\_ne\_zero, New.LSeriesHasSum\_mul\_vonMangoldt and
New.tendsto\_sub\_mul\_logDeriv\_entireL\_analyticOrderNatAt in
[src/Lib/Analytic/EntireLFunction.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/Lib/Analytic/EntireLFunction.lean).
-/

public section

open Complex Filter ArithmeticFunction
open scoped Topology

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}

/-- $`E_{\chi}(s) = (s - 1) L(s, \chi)` for principal $`\chi` and $`s \ne 1`. -/
theorem entireLFunction_one_apply (hs : s ≠ 1) :
    (1 : DirichletCharacter ℂ N).entireLFunction s =
      (s - 1) * (1 : DirichletCharacter ℂ N).LFunction s := by
  rw [entireLFunction_one, LFunctionTrivChar₁_apply_of_ne_one N hs, LFunctionTrivChar]

/-- $`E_{\chi}` is entire. -/
@[fun_prop]
theorem differentiable_entireLFunction : Differentiable ℂ χ.entireLFunction := by
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [entireLFunction_one]
    exact differentiable_LFunctionTrivChar₁ N
  · rw [entireLFunction_of_ne_one hχ]
    exact differentiable_LFunction hχ

@[fun_prop]
theorem analyticAt_entireLFunction (s : ℂ) : AnalyticAt ℂ χ.entireLFunction s :=
  χ.differentiable_entireLFunction.analyticAt s

/-- $`E_{\chi}` has no zero on $`\operatorname{Re} s \ge 1`. -/
theorem entireLFunction_ne_zero_of_one_le_re (hs : 1 ≤ s.re) : χ.entireLFunction s ≠ 0 := by
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [entireLFunction_one]
    obtain rfl | hs_ne := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁_apply_of_ne_one N hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · rw [entireLFunction_of_ne_one hχ]
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

open Classical in
/-- For $`\operatorname{Re} s > 1`,
$`\sum \chi(n) \Lambda(n) n^{-s} = \delta_{\chi} / (s - 1) - E_{\chi}'(s) / E_{\chi}(s)`, where
$`\delta_{\chi}` is $`1` if {lean}`χ` is principal and $`0` otherwise. -/
theorem LSeriesHasSum_twist_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv χ.entireLFunction s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [entireLFunction_one, ite_eq_left rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      LFunctionTrivChar₁_apply_of_ne_one N hs_ne, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div, entireLFunction_of_ne_one hχ]

theorem analyticOrderAt_entireLFunction_ne_top (s : ℂ) : analyticOrderAt χ.entireLFunction s ≠ ⊤ :=
  -- An entire function of infinite order at a point is zero, but `E_χ(1) ≠ 0`.
  fun h_top ↦ χ.entireLFunction_ne_zero_of_one_le_re (s := 1) le_rfl
    (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 h_top) 1)

/-- $`E_{\chi}` and $`L(\cdot, \chi)` have the same analytic order at every point. For principal
{lean}`χ` and $`s \ne 1`, $`E_{\chi}` is $`L(\cdot, \chi)` times the factor $`z - 1`, analytic and
nonzero at {lean}`s`. At $`s = 1` both orders are $`0`: $`E_{\chi}(1) \ne 0`, and Mathlib's
{name}`analyticOrderAt` is $`0` at the pole of the principal L-function, where it is not analytic.
It is a pre-simp lemma, so that it applies before {tactic}`simp` rewrites the L-function of an
explicitly principal {lean}`χ`. -/
@[simp↓]
theorem analyticOrderAt_entireLFunction (s : ℂ) :
    analyticOrderAt χ.entireLFunction s = analyticOrderAt χ.LFunction s := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · rcases eq_or_ne s 1 with rfl | hs
    · rw [(analyticAt_entireLFunction _ 1).analyticOrderAt_eq_zero.mpr
          (entireLFunction_ne_zero_of_one_le_re _ (by simp)),
        analyticOrderAt_of_not_analyticAt (by simp)]
    have hev : (1 : DirichletCharacter ℂ N).entireLFunction =ᶠ[𝓝 s]
        (fun z ↦ z - 1) * (1 : DirichletCharacter ℂ N).LFunction :=
      mem_of_superset (isOpen_ne.mem_nhds hs) fun z hz ↦ entireLFunction_one_apply hz
    have hlin : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) s := by fun_prop
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul hlin (analyticAt_LFunction _ (.inl hs)),
      hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs), zero_add]
  · rw [entireLFunction_of_ne_one hχ]

/-- The analytic orders of {lean}`LFunctionTrivChar₁ 1` (the entire extension of
$`(s - 1) \zeta(s)`) and of $`\zeta` agree everywhere; at $`s = 1` both are $`0`, since
{lean}`LFunctionTrivChar₁ 1 1 = 1` and $`\zeta` is not analytic at $`1`. The case $`N = 1` of
{name}`DirichletCharacter.analyticOrderAt_entireLFunction`. -/
theorem analyticOrderAt_LFunctionTrivChar₁_one {ρ : ℂ} :
    analyticOrderAt (LFunctionTrivChar₁ 1) ρ = analyticOrderAt riemannZeta ρ := by
  rw [← entireLFunction_one, analyticOrderAt_entireLFunction, LFunction_modOne_eq]

/-- $`E_{\chi}` and $`L(\cdot, \chi)` have the same {name}`analyticOrderNatAt` at every point. At
the pole $`s = 1` of the principal L-function both values are $`0`: $`E_{\chi}(1) \ne 0`, and
{name}`analyticOrderAt` is $`0` at a point where the function is not analytic. A pre-simp lemma,
like {name}`DirichletCharacter.analyticOrderAt_entireLFunction`. -/
@[simp↓]
theorem analyticOrderNatAt_entireLFunction (s : ℂ) :
    analyticOrderNatAt χ.entireLFunction s = analyticOrderNatAt χ.LFunction s := by
  rw [analyticOrderNatAt, analyticOrderAt_entireLFunction, analyticOrderNatAt]

/-- The residue of $`E_{\chi}' / E_{\chi}` at any point {lean}`s` is the order of vanishing of
$`E_{\chi}` at {lean}`s`: so $`E_{\chi}' / E_{\chi}` has at most simple poles. -/
theorem tendsto_sub_mul_logDeriv_entireLFunction (s : ℂ) :
    Tendsto (fun z ↦ (z - s) * logDeriv χ.entireLFunction z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt χ.entireLFunction s : ℂ)) := by
  have hm : MeromorphicAt χ.entireLFunction s := (χ.analyticAt_entireLFunction s).meromorphicAt
  have h_ord : meromorphicOrderAt χ.entireLFunction s =
      ((analyticOrderNatAt χ.entireLFunction s : ℤ) : WithTop ℤ) := by
    rw [(χ.analyticAt_entireLFunction s).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (χ.analyticOrderAt_entireLFunction_ne_top s), ENat.map_natCast]
  have h := TauCeti.Contour.tendsto_sub_mul_nhds_residue hm.logDeriv
    (TauCeti.Contour.neg_one_le_meromorphicOrderAt_logDeriv hm)
  rwa [TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt hm h_ord, Int.cast_natCast] at h

/-! ### The regularized L-function -/

open Classical in
/-- $`f_{\chi}`: $`E_{\chi}(s)` if {lean}`χ` is not principal, and $`E_{\chi}(s) / s` if it is; so
$`f_{\chi}(s) = L(s, \chi_0) (s - 1) / s` for principal $`\chi_0` and $`s \ne 1`. -/
noncomputable def regularizedLFunction (s : ℂ) : ℂ :=
  χ.entireLFunction s / if χ = 1 then s else 1

theorem regularizedLFunction_of_ne_one (hχ : χ ≠ 1) :
    χ.regularizedLFunction = χ.LFunction := by
  ext s
  simp [regularizedLFunction, hχ, entireLFunction_of_ne_one]

@[simp]
theorem regularizedLFunction_one_apply (s : ℂ) :
    (1 : DirichletCharacter ℂ N).regularizedLFunction s =
      (1 : DirichletCharacter ℂ N).entireLFunction s / s := by
  simp [regularizedLFunction]

/-- $`f_{\chi}` is holomorphic away from $`0`, and everywhere if {lean}`χ` is not principal. -/
theorem differentiableAt_regularizedLFunction (hs : s ≠ 0 ∨ χ ≠ 1) :
    DifferentiableAt ℂ χ.regularizedLFunction s := by
  classical
  have h_denom : DifferentiableAt ℂ (fun z : ℂ ↦ if χ = 1 then z else 1) s := by
    split_ifs <;> fun_prop
  have h_ne : (if χ = 1 then s else 1) ≠ 0 := by
    split_ifs with hχ
    exacts [hs.resolve_right (not_not.2 hχ), one_ne_zero]
  exact (χ.analyticAt_entireLFunction s).differentiableAt.div h_denom h_ne

open Classical in
/-- For $`\operatorname{Re} s > 1`, $`f_{\chi}(s) = L(s, \chi) (s - \delta_{\chi}) / s`. -/
theorem regularizedLFunction_eq_LSeries (hs : 1 < s.re) :
    χ.regularizedLFunction s = LSeries (fun n ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs_zero : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [regularizedLFunction, ← χ.LFunction_eq_LSeries hs]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [entireLFunction_one, ite_eq_left rfl, ite_eq_left rfl,
      LFunctionTrivChar₁_apply_of_ne_one N (ne_of_apply_ne re hs.ne')]
    ring
  · rw [entireLFunction_of_ne_one hχ, ite_eq_right hχ, ite_eq_right hχ]
    field

/-- $`f_{\chi}` has no zero on $`\operatorname{Re} s \ge 1`. -/
theorem regularizedLFunction_ne_zero_of_one_le_re (hs : 1 ≤ s.re) :
    χ.regularizedLFunction s ≠ 0 := by
  refine div_ne_zero (χ.entireLFunction_ne_zero_of_one_le_re hs) ?_
  split_ifs
  exacts [ne_zero_of_re_pos (by linarith), one_ne_zero]

/-! ### Legendre twists -/

section LegendreTwist

variable (d : ℕ) [Fact d.Prime]

/-- For an odd prime {lean}`d` not dividing {lean}`N`, $`E` of the Legendre twist is its L-function.
-/
theorem entireLFunction_legendreTwist (hd : d ≠ 2) (hN : N.Coprime d) :
    (χ.legendreTwist d).entireLFunction = (χ.legendreTwist d).LFunction :=
  entireLFunction_of_ne_one (χ.legendreTwist_ne_one d hd hN)

end LegendreTwist

end DirichletCharacter
