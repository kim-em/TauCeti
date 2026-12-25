/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.LSeries.EntireExtension
import TauCeti.NumberTheory.ModularForms.FiniteDimensional
import TauCeti.NumberTheory.LSeries.MeanSquare
import TauCeti.Analysis.SpecialFunctions.Gamma.Archimedean
import scripts.DocRoles

set_option doc.verso true

/-!
# Dirichlet series of modular forms

Mathlib's {module}`Mathlib.NumberTheory.ModularForms.LFunction` defines the completed
L-function {name}`ModularForm.Λ` and the L-function {name}`ModularForm.L` of a modular form for an
arithmetic level, with the Dirichlet-series identities {name}`ModularForm.hasSum_L` and
{name}`CuspForm.hasSum_L` on their convergence half-planes, and — for cusp forms — entire
continuation ({name}`CuspForm.differentiable_L`). This file supplies the interface between that
API and Mathlib's {name}`LSeries` of the $`q`-expansion coefficients:

* abscissa-of-absolute-convergence bounds for the coefficient series, and
* the identification of {name}`LSeries` of the coefficients with {name}`ModularForm.L` on the
  convergence half-plane, in both the modular and the cuspidal ranges.

## Main results

* {forward}`ModularForm.abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos`: in weight
  $`k \le 0`, all positive $`q`-expansion coefficients vanish
  ({name}`ModularForm.qExpansion_coeff_eq_zero_of_weight_nonpos`), so the abscissa of absolute
  convergence is {lean}`(⊥ : EReal)`.
* {forward}`ModularForm.abscissaOfAbsConv_qExpansion_coeff_le`: for a modular form of weight $`k`,
  the abscissa of absolute convergence of the coefficient series is at most $`k + 1` (from
  $`a_n = O(n^k)`), with {forward}`ModularForm.LSeriesSummable_qExpansion_coeff` giving absolute
  convergence on $`\operatorname{Re} s > k + 1`.
* {forward}`CuspForm.abscissaOfAbsConv_qExpansion_coeff_le`: for a cusp form, at most $`(k+1)/2`
  (from Mathlib's mean-square coefficient bound and Cauchy–Schwarz). In weight one this
  gives the bound $`1`, which the pointwise estimate $`a_n = O(n^{k/2})` does not give.
  {forward}`CuspForm.LSeriesSummable_qExpansion_coeff` is the resulting absolute convergence on
  $`\operatorname{Re} s > (k+1)/2`.
* {forward}`ModularForm.LSeries_qExpansion_coeff_eq`,
  {forward}`CuspForm.LSeries_qExpansion_coeff_eq`: on the respective half-planes, {name}`LSeries` of
  the coefficients is $`w^{-s} \cdot L(f, s)` (with $`w` the strict width at infinity
  {name}`Subgroup.strictWidthInfty` of $`\Gamma`, coerced to $`\mathbb{C}`, and $`L` taken with the
  positivity hypothesis $`hk`) for Mathlib's {name}`ModularForm.L`.
* {forward}`ModularForm.Λ_natCast_add_one`:
  $`\Lambda(f, n + 1) = n! / (2\pi)^{n+1} \cdot L(f, n + 1)` at the positive integers, so that there
  $`\Lambda` and $`L` vanish together ({forward}`ModularForm.Λ_natCast_add_one_eq_zero_iff`).
* {forward}`CuspForm.hasEntireExtension_qExpansion_coeff`: the coefficient series of a cusp form
  has an entire extension.
* {forward}`CuspForm.L_ne_zero_of_qExpansion_coeff_ne_zero`: a nonzero coefficient makes
  the entire L-function nonzero.
* {forward}`CuspForm.eq_strictWidthInfty_cpow_mul_L`: uniqueness of the width-normalized entire
  continuation.

The non-cuspidal abscissa bound $`k + 1` is weaker than Diamond–Shurman Prop. 5.9.1 (which gives
convergence for $`\operatorname{Re} s > k`). On any level containing $`\Gamma_1(N)`,
{name (scope := "TauCeti.NumberTheory.ModularForms.LFunction.Abscissa")}`TauCeti.ModularFormClass.abscissaOfAbsConv_qExpansion_coeff_le_of_Gamma1_le`
sharpens it to $`k` in all weights (for the period-$`1` $`q`-expansion), via $`a_n = O(n^{k-1})` in
weight $`k \ge 3`, $`a_n = O(n^{1+\varepsilon})` in weight two, and the weight-one cusp–Eisenstein
decomposition combined with the cuspidal mean-square bound in weight one. The entire continuation of
the cusp-form series is {forward}`CuspForm.hasEntireExtension_qExpansion_coeff` below.

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/Modularforms/LFunction.lean](https://github.com/CBirkbeck/AINTLIB/blob/main/projects/LeanModularForms/Modularforms/LFunction.lean)),
rebuilt to consume Mathlib's {name}`ModularForm.L` rather than defining a parallel Dirichlet series.
The sharper cuspidal abscissa uses Mathlib's
{name}`CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO`, followed by Cauchy–Schwarz and Abel
summation through {name}`TauCeti.LSeries.abscissaOfAbsConv_le_of_sum_norm_sq_bigO`.

## References

* \[DS\] Diamond–Shurman, _A First Course in Modular Forms_, §5.9
* \[Miy\] Miyake, _Modular Forms_, Thm 4.5.16
* The AINTLIB LeanModularForms project,
  {url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`
  ([Modularforms/LFunction.lean](https://github.com/CBirkbeck/AINTLIB/blob/main/projects/LeanModularForms/Modularforms/LFunction.lean))
-/

public section

noncomputable section

open Filter LSeries UpperHalfPlane

variable {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
variable {F : Type*} [FunLike F ℍ ℂ] {s : ℂ}

/-- The {name}`HasSum`-to-{name}`LSeries` boundary shared by the identification theorems below:
plain Dirichlet sums at $`s \ne 0` converging to {lean}`v` identify {lean}`LSeries a s` with
{lean}`v`. -/
private lemma LSeries_eq_of_hasSum {a : ℕ → ℂ} {v : ℂ} (hs0 : s ≠ 0)
    (h : HasSum (fun n : ℕ ↦ a n / (n : ℂ) ^ s) v) : LSeries a s = v := by
  rw [← funext (LSeries.term_of_ne_zero' hs0 a)] at h
  exact LSeriesHasSum.LSeries_eq h

namespace ModularForm

/-- Bundling a modular form preserves its weak functional-equation pair. -/
@[simp] theorem weakFEPair_modularForm [ModularFormClass F Γ k] (hk : 0 < k) (f : F) :
    weakFEPair hk (ModularFormClass.modularForm f) = weakFEPair hk f := by
  unfold weakFEPair
  simp only [coe_translate, ModularFormClass.coe_modularForm]

/-- Bundling a modular form preserves its completed L-function. -/
@[simp] theorem Λ_modularForm [ModularFormClass F Γ k] (hk : 0 < k) (f : F) :
    Λ hk (ModularFormClass.modularForm f) = Λ hk f :=
  congrArg WeakFEPair.Λ (weakFEPair_modularForm hk f)

/-- Bundling a modular form preserves its ordinary L-function at every argument. -/
@[simp] theorem L_modularForm [ModularFormClass F Γ k] (hk : 0 < k) (f : F) :
    L hk (ModularFormClass.modularForm f) = L hk f := by
  funext s
  by_cases hs : s = 0
  · subst s
    simp only [L_apply_zero, ModularFormClass.coe_modularForm]
  · rw [L_apply_of_ne_zero hk _ hs, L_apply_of_ne_zero hk _ hs, Λ_modularForm]

/-- In nonpositive weight $`k \le 0`, the $`q`-expansion coefficient L-series has abscissa of
absolute convergence {lean}`(⊥ : EReal)`, for any width {lean}`h`. -/
theorem abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos (hk : k ≤ 0) {h : ℝ}
    [ModularFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion h f).coeff n) = ⊥ := by
  rw [LSeries.abscissaOfAbsConv_congr (g := 0) fun hn ↦
    qExpansion_coeff_eq_zero_of_weight_nonpos hk f hn]
  exact eq_bot_iff.mpr (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun _ _ ↦
    LSeriesSummable_zero)

/-- *Hecke's abscissa bound for modular forms*: the Dirichlet series of the $`q`-expansion
coefficients converges absolutely for $`\operatorname{Re} s > k + 1` (from $`a_n = O(n^k)` for
$`k \ge 0`; in negative weight the form is zero). -/
theorem abscissaOfAbsConv_qExpansion_coeff_le [ModularFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) ≤
      ((k : ℝ) : EReal) + 1 := by
  by_cases hk : 0 ≤ k
  · refine LSeries.abscissaOfAbsConv_le_of_isBigO_rpow ?_
    refine (ModularFormClass.qExpansion_isBigO hk f).congr' EventuallyEq.rfl
      (Eventually.of_forall fun n ↦ ?_)
    simp only [Real.rpow_intCast]
  · rw [abscissaOfAbsConv_qExpansion_coeff_eq_bot_of_weight_nonpos (le_of_not_ge hk) f]
    exact bot_le

/-- The Dirichlet series of the $`q`-expansion coefficients of a modular form converges absolutely
on the half-plane $`\operatorname{Re} s > k + 1`. -/
theorem LSeriesSummable_qExpansion_coeff [ModularFormClass F Γ k] (f : F)
    (hs : (k : ℝ) + 1 < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt (mod_cast hs))

/-- On the half-plane $`\operatorname{Re} s > k + 1`, the Dirichlet series of the $`q`-expansion
coefficients is Mathlib's {name}`ModularForm.L`, up to the width factor. Not {attr}`@[simp]`: the
positivity witness {lean}`hk` occurs in the right-hand side {lean}`L hk f s`, so the rewrite cannot
fire from the left-hand side alone (simpNF rejects it). -/
theorem LSeries_qExpansion_coeff_eq (hk : 0 < k) [ModularFormClass F Γ k] (f : F)
    (hs : k + 1 < s.re) :
    LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s =
      (Γ.strictWidthInfty : ℂ) ^ (-s) * L hk f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    have hk' : (0 : ℝ) ≤ (k : ℝ) := mod_cast hk.le
    linarith
  exact LSeries_eq_of_hasSum hs0 (hasSum_L hk f hs)

/-- At a positive integer $`n + 1` the completed {name}`L`-function of a modular form is
$`\Lambda(f, n + 1) = n! / (2\pi)^{n+1} \cdot L(f, n + 1)`: the archimedean factor
$`\Gamma_{\mathbb{C}}(s) / 2 = (2\pi)^{-s} \Gamma(s)` at $`s = n + 1`. -/
theorem Λ_natCast_add_one (hk : 0 < k) [ModularFormClass F Γ k] (f : F) (n : ℕ) :
    Λ hk f (n + 1) = n.factorial / (2 * Real.pi) ^ (n + 1) * L hk f (n + 1) := by
  have h2π : (2 * Real.pi : ℂ) ^ (n + 1) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne')
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [L_apply_of_ne_zero hk f (by exact_mod_cast n.succ_ne_zero), Complex.Gammaℂ_natCast_add_one]
  field_simp

/-- At a positive integer the completed {name}`L`-function of a modular form vanishes exactly when
its {name}`L`-function does. -/
theorem Λ_natCast_add_one_eq_zero_iff (hk : 0 < k) [ModularFormClass F Γ k] (f : F) (n : ℕ) :
    Λ hk f (n + 1) = 0 ↔ L hk f (n + 1) = 0 := by
  rw [Λ_natCast_add_one, mul_eq_zero, or_iff_right]
  exact div_ne_zero (by exact_mod_cast n.factorial_ne_zero)
    (pow_ne_zero _ (by exact_mod_cast Real.two_pi_pos.ne'))

end ModularForm

namespace CuspForm

/-- *The mean-square abscissa bound for cusp forms*: the Dirichlet series of the $`q`-expansion
coefficients converges absolutely for $`\operatorname{Re} s > (k+1)/2`. In particular its abscissa
is at most one in weight one. -/
theorem abscissaOfAbsConv_qExpansion_coeff_le [CuspFormClass F Γ k] (f : F) :
    abscissaOfAbsConv (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) ≤
      ((((k : ℝ) + 1) / 2 : ℝ) : EReal) := by
  by_cases hk : 0 ≤ k
  · lift k to ℕ using hk
    have hO : (fun n ↦ ∑ j ∈ Finset.Icc 1 n,
        ‖(qExpansion Γ.strictWidthInfty f).coeff j‖ ^ 2) =O[atTop]
        fun n ↦ (n : ℝ) ^ (k : ℝ) :=
      TauCeti.isBigO_sum_Icc_of_sum_range (fun _ ↦ sq_nonneg _)
        (by simpa only [Real.rpow_natCast] using
          CuspFormClass.sum_range_norm_sq_qExpansion_coeff_isBigO f)
    simpa only [Int.cast_natCast] using
      TauCeti.LSeries.abscissaOfAbsConv_le_of_sum_norm_sq_bigO hO
        (le_trans (by norm_num) (Nat.cast_nonneg k))
  · refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y _ ↦ ?_
    rw [qExpansion_eq_zero_of_weight_nonpos (le_of_lt (lt_of_not_ge hk)) f]
    simp only [map_zero]
    exact LSeriesSummable_zero

/-- The Dirichlet series of the $`q`-expansion coefficients of a cusp form converges absolutely
on the half-plane $`\operatorname{Re} s > (k+1)/2`. -/
theorem LSeriesSummable_qExpansion_coeff [CuspFormClass F Γ k] (f : F)
    (hs : ((k : ℝ) + 1) / 2 < s.re) :
    LSeriesSummable (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt (mod_cast hs))

/-- On the half-plane $`\operatorname{Re} s > k/2 + 1`, the Dirichlet series of the $`q`-expansion
coefficients of a cusp form is Mathlib's {name}`ModularForm.L`, up to the width factor.
Not {attr}`@[simp]`: as with the modular-form version, {lean}`hk` occurs in the right-hand side. -/
theorem LSeries_qExpansion_coeff_eq (hk : 0 < k) [CuspFormClass F Γ k] (f : F)
    (hs : k / 2 + 1 < s.re) :
    LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s =
      (Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_re] at hs
    have hk' : (0 : ℝ) < (k : ℝ) := mod_cast hk
    linarith
  exact LSeries_eq_of_hasSum hs0 (hasSum_L hk f hs)

/-- *Entire continuation of the L-series of a cusp form*: the Dirichlet series of the $`q`-expansion
coefficients of a cusp form has an entire extension, namely $`s \mapsto w^{-s} \cdot L(f, s)` (with
$`w` the strict width at infinity {name}`Subgroup.strictWidthInfty` of $`\Gamma`, coerced to
$`\mathbb{C}`, and $`L` taken with the positivity hypothesis $`hk`) in positive weight (in
nonpositive weight the form is zero). -/
theorem hasEntireExtension_qExpansion_coeff [CuspFormClass F Γ k] (f : F) :
    LSeries.HasEntireExtension (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) := by
  rcases lt_or_ge 0 k with hk | hk
  · refine LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re (c := (k : ℝ) / 2 + 1)
      ?_ ?_ (fun {s} hs ↦ (LSeries_qExpansion_coeff_eq hk f hs).symm)
    · refine (abscissaOfAbsConv_qExpansion_coeff_le f).trans_lt ?_
      exact EReal.coe_lt_top _
    · exact (Differentiable.const_cpow differentiable_neg
        (Or.inl (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'))).mul
        (differentiable_L hk f)
  · refine LSeries.hasEntireExtension_of_support_finite ?_
    rw [qExpansion_eq_zero_of_weight_nonpos hk f]
    simp

/-- The entire L-function of a positive-weight cusp form is nonzero if one of its
coefficients is nonzero (the constant coefficient is always zero). This ensures that its
analytic order is finite. -/
theorem L_ne_zero_of_qExpansion_coeff_ne_zero [CuspFormClass F Γ k] (f : F) (hk : 0 < k)
    {n : ℕ} (hcoeff : (qExpansion Γ.strictWidthInfty f).coeff n ≠ 0) :
    ModularForm.L hk f ≠ 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact hcoeff (CuspFormClass.qExpansion_coeff_zero f Γ.strictWidthInfty_pos
      Γ.strictWidthInfty_mem_strictPeriods)
  intro hL
  have hzero :
      (fun x : ℝ ↦ LSeries (fun m ↦ (qExpansion Γ.strictWidthInfty f).coeff m) x)
        =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop ((k : ℝ) / 2 + 2)] with x hx
    have hs : (k : ℝ) / 2 + 1 < x := by linarith
    simpa [hL] using CuspForm.LSeries_qExpansion_coeff_eq hk f hs
  rcases LSeries_eventually_eq_zero_iff'.mp hzero with hzero | habscissa
  · exact hcoeff (hzero n hn)
  · have hfinite := (CuspForm.hasEntireExtension_qExpansion_coeff f).abscissa_lt_top
    rw [habscissa] at hfinite
    exact (lt_irrefl ⊤ hfinite).elim

/-- A positive-weight cusp form with a nonzero coefficient has finite analytic
order at every point. -/
theorem analyticOrderAt_L_ne_top_of_qExpansion_coeff_ne_zero [CuspFormClass F Γ k] (f : F)
    (hk : 0 < k) (s : ℂ) {n : ℕ}
    (hcoeff : (qExpansion Γ.strictWidthInfty f).coeff n ≠ 0) :
    analyticOrderAt (ModularForm.L hk f) s ≠ ⊤ := by
  intro htop
  apply L_ne_zero_of_qExpansion_coeff_ne_zero f hk hcoeff
  exact (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s fun _ ↦
    (CuspForm.differentiable_L hk f).analyticAt _).mp htop

/-- Any entire function agreeing with the coefficient Dirichlet series of a positive-weight
cusp form on its convergence half-plane is the width-normalized entire L-function. -/
theorem eq_strictWidthInfty_cpow_mul_L [CuspFormClass F Γ k] (f : F) (hk : 0 < k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hGL : ∀ {s : ℂ}, (k : ℝ) / 2 + 1 < s.re →
      G s = LSeries (fun n ↦ (qExpansion Γ.strictWidthInfty f).coeff n) s) :
    G = fun s ↦ (Γ.strictWidthInfty : ℂ) ^ (-s) * ModularForm.L hk f s := by
  exact (Complex.analyticOnNhd_univ_iff_differentiable.mpr hG).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr
      ((Differentiable.const_cpow differentiable_neg
        (Or.inl (Complex.ofReal_ne_zero.mpr Γ.strictWidthInfty_pos.ne'))).mul
        (CuspForm.differentiable_L hk f))) (by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{s : ℂ | (k : ℝ) / 2 + 1 < s.re}, ?_, ?_⟩
      · exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
          simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
          linarith : (((k : ℝ) / 2 + 2 : ℝ) : ℂ) ∈
            {s : ℂ | (k : ℝ) / 2 + 1 < s.re})
      · intro s hs
        exact (hGL hs).trans (CuspForm.LSeries_qExpansion_coeff_eq hk f hs))

end CuspForm
