/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv.Bound
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic

import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard
public import TauCeti.Analysis.Complex.Hadamard.RealPart
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Growth
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.LogDeriv
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Zeros
import scripts.DocRoles

set_option doc.verso true

/-!
# Hadamard factorization and retained-zero inequalities for Dirichlet L-functions

Let $`\chi` be a primitive Dirichlet character modulo $`N`, and write
$`\Lambda_0 = \operatorname{entireCompletion}(\operatorname{dirichletData}(\chi, h\chi))`. For
$`\chi \ne 1`, $`\Lambda_0` has no poles to clear, while at conductor $`N = 1` it recovers
{forward_lean (ns := TauCeti.LFunctions)}`zetaEntireCompletion`. In all cases $`\Lambda_0` satisfies
$`\Lambda_0 0 \ne 0`, has growth order at most $`1`, has all its zeros inside the open critical
strip $`0 < \operatorname{Re} \rho < 1`, and obeys the combined functional and conjugation identity
$`\Lambda_0(1 - z) = \varepsilon(\chi) \cdot \operatorname{conj}(\Lambda_0(\operatorname{conj}(z)))`.
Specializing {name}`TauCeti.hadamard_of_orderLE_one` and the record-level real-part cancellation
theorems of {module}`TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard` gives:

* *Hadamard factorization*
  ({forward (full := TauCeti.LFunctions.dirichletData_entireCompletion_hadamard)}`dirichletData_entireCompletion_hadamard`):
  for every primitive $`\chi`, $`\Lambda_0` factors globally as $`\exp (a + b \cdot s)` times the
  multipliable genus-one canonical product over its zeros.
* *Real-part cancellation*
  ({forward (full := TauCeti.LFunctions.re_logDeriv_dirichletData_entireCompletion_zero)}`re_logDeriv_dirichletData_entireCompletion_zero`
  and
  {forward (full := TauCeti.LFunctions.re_logDeriv_dirichletData_entireCompletion_eq_tsum)}`re_logDeriv_dirichletData_entireCompletion_eq_tsum`):
  for every primitive $`\chi` (real or complex),
  $`\operatorname{Re}(\operatorname{logDeriv}(\Lambda_0, 0)) = -\sum_{\rho} m_{\rho} \cdot \operatorname{Re}(1 / \rho)`,
  so off the zeros one has
  $`\operatorname{Re}(\operatorname{logDeriv}(\Lambda_0, s)) = \sum_{\rho} m_{\rho} \cdot \operatorname{Re}(1 / (s - \rho))`
  with no additive constant.
* *The sum through $`L'/L`*
  ({forward}`DirichletCharacter.tsum_divisor_mul_re_one_div_sub_eq_re_logDeriv_LFunction_add`): for
  nonprincipal $`\chi`, the same sum equals
  $`\operatorname{Re} (L'/L)(s, \chi) + \tfrac{1}{2} \log N + \operatorname{Re} (\Gamma_{\mathbb{R}}'/\Gamma_{\mathbb{R}})(s + \kappa)`,
  where $`\kappa` is the parity of $`\chi`, on the positive half-plane off the zeros.
* *Retained-zero inequalities* (in the namespace {name}`DirichletCharacter`,
  {forward (full := DirichletCharacter.sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add)}`sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add`,
  {forward (full := DirichletCharacter.analyticOrderNatAt_LFunction_div_sub_le_re_logDeriv_LFunction_add)}`analyticOrderNatAt_LFunction_div_sub_le_re_logDeriv_LFunction_add`,
  and
  {forward (full := DirichletCharacter.one_div_sub_le_re_logDeriv_LFunction_add)}`one_div_sub_le_re_logDeriv_LFunction_add`):
  for nonprincipal primitive $`\chi \ne 1` and $`\sigma \in [1, 2]`, every zero summand
  $`m_{\rho} \cdot \operatorname{Re} (1 / (\sigma - \rho))` is nonnegative and the archimedean
  logarithmic derivative is bounded in norm by {name}`TauCeti.gammaLogDerivBound` ($`C_{\Gamma}`),
  so discarding all zeros outside a chosen finite set $`S` (or keeping a single real zero
  $`0 < \beta`) yields
  $`\sum_{\rho \in S} \operatorname{analyticOrderNatAt}(L(\chi, \cdot), \rho) \cdot \operatorname{Re}(1 / (\sigma - \rho)) \le \operatorname{Re} (L'/L)(\sigma, \chi) + \tfrac{1}{2} \log N + C_{\Gamma}`
  and
  $`1 / (\sigma - \beta) \le \operatorname{Re} (L'/L)(\sigma, \chi) + \tfrac{1}{2} \log N + C_{\Gamma}`.

Dropping outside nonnegative zero terms on $`\sigma \in [1, 2]` turns lower bounds on
$`-\operatorname{Re} (L'/L)(\sigma, \chi)` (equivalently upper bounds on
$`\operatorname{Re} (L'/L)(\sigma, \chi)`) into quantitative bounds on zeros near
$`\operatorname{Re} s = 1` (for zero-free regions and real-zero exclusion), and conversely yields
upper bounds on $`-\operatorname{Re} (L'/L)(\sigma, \chi)` from retained zeros. In
{forward (full := DirichletCharacter.sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add)}`sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add`,
the hypothesis $`0 < \operatorname{Re} \rho` on $`S` restricts to the right half-plane where
$`\Lambda_0` and $`L(\cdot, \chi)` share the same zero multiplicities, excluding the trivial
Gamma-cancelled zero $`L(0, \chi) = 0` of even characters while allowing non-zeros in $`S` since
they contribute $`\operatorname{analyticOrderNatAt}(L(\chi, \cdot), \rho) = 0`.

The same cancellation is also stated with the sums over zeros indexed by $`\mathbb{C}` and weighted
by {name}`analyticOrderNatAt`, which agrees with the multiplicity of $`\rho` as a nontrivial zero of
Mathlib's $`\Lambda(\cdot, \chi)`
({name (full := TauCeti.LFunctions.analyticOrderNatAt_dirichletData_entireCompletion)}`analyticOrderNatAt_dirichletData_entireCompletion`).
For nonprincipal primitive $`\chi`, on $`0 < \operatorname{Re} s` off the zeros of $`L(s, \chi)`
({forward}`DirichletCharacter.re_logDeriv_LFunction_add_eq_tsum`),
$`\operatorname{Re} (L'/L(s, \chi)) + \tfrac{1}{2} \log N + \operatorname{Re} (\gamma'/\gamma(s, \chi)) = \sum_{\rho} m_{\rho} \operatorname{Re} (1 / (s - \rho))`,
and
$`\operatorname{Re} (\Lambda'/\Lambda(0, \chi)) + \tfrac{1}{2} \log N = -\sum_{\rho} m_{\rho} \operatorname{Re} (1 / \rho)`
({forward}`DirichletCharacter.re_logDeriv_completedLFunction_zero_add_eq_neg_tsum`). Dropping
nonnegative zero terms on $`1 \le \operatorname{Re} s` keeps the exact archimedean term
({forward}`DirichletCharacter.sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_add_gammaFactor`,
{forward}`DirichletCharacter.re_one_div_sub_le_re_logDeriv_LFunction_add_gammaFactor`), and on
$`\sigma \in [1, 2]` a single complex zero $`\rho` with $`0 < \operatorname{Re} \rho` gives
$`\operatorname{Re} (1 / (\sigma - \rho)) \le \operatorname{Re} (L'/L)(\sigma, \chi) + \tfrac{1}{2} \log N + C_{\Gamma}`
({forward}`DirichletCharacter.re_one_div_sub_le_re_logDeriv_LFunction_add`).

## References

* H. L. Montgomery and R. C. Vaughan, _Multiplicative Number Theory I_ (2006), §§10.2 and
  11.1–11.2, Theorem 10.16 and Corollary 10.18, (10.37)–(10.38).
* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapters 12 and 14.
-/

public section

open Complex ComplexConjugate Filter Topology Bornology
open scoped BigOperators

namespace TauCeti.LFunctions

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)

/-! ### Hadamard factorization and real-part cancellation -/

/-- *Hadamard product for primitive Dirichlet completions.* For every primitive Dirichlet character
{lean}`χ`, {lean}`(dirichletData χ hχ).entireCompletion` factors globally as $`\exp (a + b \cdot s)`
times the multipliable genus-one canonical product over its zeros, with
$`\exp(a) = \operatorname{entireCompletion}(\operatorname{dirichletData}(\chi, h\chi))(0)` and
$`b = \operatorname{logDeriv}(\operatorname{entireCompletion}(\operatorname{dirichletData}(\chi, h\chi)), 0)`.
-/
theorem dirichletData_entireCompletion_hadamard :
    ∃ a b : ℂ, exp a = (dirichletData χ hχ).entireCompletion 0 ∧
      b = logDeriv (dirichletData χ hχ).entireCompletion 0 ∧ ∀ s : ℂ,
      Multipliable (fun ρ : ℂ ↦
        weierstrassFactor 1 (ρ⁻¹ * s) ^
          (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat) ∧
      (dirichletData χ hχ).entireCompletion s = exp (a + b * s) * ∏' ρ : ℂ,
        weierstrassFactor 1 (ρ⁻¹ * s) ^
          (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat :=
  hadamard_of_orderLE_one
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)

/-- *Real-part formula for the Hadamard linear constant.* For every primitive Dirichlet character
{lean}`χ` (real or complex), the real part of
{lean}`logDeriv (dirichletData χ hχ).entireCompletion 0` equals
$`-\sum_{\rho} m_{\rho} \cdot \operatorname{Re} (1 / \rho)`. -/
theorem re_logDeriv_dirichletData_entireCompletion_zero :
    (logDeriv (dirichletData χ hχ).entireCompletion 0).re =
      -∑' ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support,
        ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
          (1 / (ρ : ℂ)).re :=
  (dirichletData_hasFunctionalEquation χ hχ).re_logDeriv_entireCompletion_zero
    (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (fun _ ↦ dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ)

/-- *Cancelled real-part partial-fraction expansion.* Off the zeros of
{lean}`(dirichletData χ hχ).entireCompletion`, its logarithmic derivative has real part
$`\sum_{\rho} m_{\rho} \cdot \operatorname{Re} (1 / (s - \rho))`, with no additive constant. -/
theorem re_logDeriv_dirichletData_entireCompletion_eq_tsum {s : ℂ}
    (hs : (dirichletData χ hχ).entireCompletion s ≠ 0) :
    (logDeriv (dirichletData χ hχ).entireCompletion s).re =
      ∑' ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support,
        ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
          (1 / (s - ρ)).re :=
  (dirichletData_hasFunctionalEquation χ hχ).re_logDeriv_entireCompletion_eq_tsum
    (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (fun _ ↦ dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ) hs

/-! ### Partial fractions and positivity -/

/-- *Partial fractions.* Off its zeros, the logarithmic derivative of a primitive Dirichlet entire
completion is $`B(\chi) + \sum_{\rho} m_{\rho} (1 / (s - \rho) + 1 / \rho)` with
$`B(\chi) = \Lambda_0'/\Lambda_0 (0)`. -/
theorem logDeriv_dirichletData_entireCompletion_eq_add_tsum {s : ℂ}
    (hs : (dirichletData χ hχ).entireCompletion s ≠ 0) :
    logDeriv (dirichletData χ hχ).entireCompletion s =
      logDeriv (dirichletData χ hχ).entireCompletion 0 +
        ∑' ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support,
          ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℂ) *
            (1 / (s - ρ) + 1 / ρ) :=
  (dirichletData_entireCompletion_orderLE_one χ hχ).logDeriv_eq_add_tsum
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
    (dirichletData_entireCompletion_zero_ne_zero χ hχ) hs

/-- The partial-fraction series of a primitive Dirichlet entire completion converges
absolutely. -/
theorem summable_norm_divisor_dirichletData_entireCompletion_mul_one_div_sub_add_one_div
    (s : ℂ) :
    Summable (fun ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion
        Set.univ).support ↦
      ‖((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℂ) *
        (1 / (s - ρ) + 1 / ρ)‖) :=
  OrderLE.summable_norm_divisor_mul_one_div_sub_add_one_div
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion (by norm_num) s

/-- The partial-fraction series of a primitive Dirichlet entire completion converges
locally uniformly off its zeros to $`\Lambda_0'/\Lambda_0 - B(\chi)`. -/
theorem hasSumLocallyUniformlyOn_logDeriv_dirichletData_entireCompletion_sub :
    HasSumLocallyUniformlyOn
      (fun (ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support)
          s ↦
        ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℂ) *
          (1 / (s - ρ) + 1 / ρ))
      (fun s ↦ logDeriv (dirichletData χ hχ).entireCompletion s -
        logDeriv (dirichletData χ hχ).entireCompletion 0)
      ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support)ᶜ :=
  (dirichletData_entireCompletion_orderLE_one χ hχ).hasSumLocallyUniformlyOn_logDeriv_sub
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)

/-! ### Real parts of the sum over zeros -/

/-- Every zero of $`\Lambda_0` has $`|\operatorname{Re} \rho| \le 1`. -/
private theorem abs_re_le_one_of_divisor_dirichletData_entireCompletion_pos (ρ : ℂ)
    (hρ : 0 < MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ) :
    |ρ.re| ≤ 1 :=
  have h := re_mem_Ioo_of_divisor_dirichletData_entireCompletion_pos χ hχ hρ
  abs_le.mpr ⟨by linarith [h.1], h.2.le⟩

/-- The real parts $`m_{\rho} \operatorname{Re} (1 / \rho)` over the zeros form a summable family.
-/
theorem summable_divisor_dirichletData_entireCompletion_mul_re_one_div :
    Summable (fun ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion
        Set.univ).support ↦
      ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
        (1 / (ρ : ℂ)).re) :=
  (dirichletData_entireCompletion_orderLE_one χ hχ).summable_divisor_mul_re_one_div
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion
    (by norm_num) (abs_re_le_one_of_divisor_dirichletData_entireCompletion_pos χ hχ)

/-- The real parts $`m_{\rho} \operatorname{Re} (1 / (s - \rho))` form a summable family. The
complex terms $`m_{\rho} / (s - \rho)` are not absolutely summable. -/
theorem summable_divisor_dirichletData_entireCompletion_mul_re_one_div_sub (s : ℂ) :
    Summable (fun ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion
        Set.univ).support ↦
      ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
        (1 / (s - ρ)).re) :=
  (dirichletData_entireCompletion_orderLE_one χ hχ).summable_divisor_mul_re_one_div_sub
    (dirichletData_hasMeromorphicContinuation χ hχ).differentiable_entireCompletion (by norm_num)
    (abs_re_le_one_of_divisor_dirichletData_entireCompletion_pos χ hχ) s

/-- For $`1 \le \operatorname{Re} s`, each weighted summand
$`m_{\rho} \operatorname{Re} (1 / (s - \rho))` is nonnegative. -/
theorem divisor_dirichletData_entireCompletion_mul_re_one_div_sub_nonneg {s : ℂ}
    (hs : 1 ≤ s.re) (ρ : ℂ) :
    0 ≤ ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
      (1 / (s - ρ)).re :=
  divisor_toNat_mul_re_one_div_sub_nonneg fun hρ ↦
    (re_mem_Ioo_of_divisor_dirichletData_entireCompletion_pos χ hχ hρ).2.le.trans hs

/-- For $`1 \le \operatorname{Re} s`, the weighted summand
$`m_{\rho} \operatorname{Re} (1 / (s - \rho))` at a zero {lean}`ρ` is positive, since
$`\operatorname{Re} \rho < 1 \le \operatorname{Re} s`. -/
theorem divisor_dirichletData_entireCompletion_mul_re_one_div_sub_pos {s ρ : ℂ}
    (hs : 1 ≤ s.re)
    (hρ : 0 < MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ) :
    0 < ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
      (1 / (s - ρ)).re :=
  divisor_toNat_mul_re_one_div_sub_pos hρ
    ((re_mem_Ioo_of_divisor_dirichletData_entireCompletion_pos χ hχ hρ).2.trans_le hs)

/-- *Positivity of the sum over zeros.* For $`1 \le \operatorname{Re} s`,
$`0 \le \sum_{\rho} m_{\rho} \operatorname{Re} (1 / (s - \rho))`, an absolutely convergent sum of
nonnegative terms. -/
theorem tsum_divisor_dirichletData_entireCompletion_mul_re_one_div_sub_nonneg
    {s : ℂ} (hs : 1 ≤ s.re) :
    0 ≤ ∑' ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support,
      ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
        (1 / (s - ρ)).re :=
  tsum_nonneg fun ρ ↦
    divisor_dirichletData_entireCompletion_mul_re_one_div_sub_nonneg χ hχ hs ρ

/-- For $`1 \le \operatorname{Re} s`, the real part of $`\Lambda_0'/\Lambda_0 (s)` is nonnegative.
-/
theorem re_logDeriv_dirichletData_entireCompletion_nonneg {s : ℂ}
    (hs : 1 ≤ s.re) : 0 ≤ (logDeriv (dirichletData χ hχ).entireCompletion s).re := by
  rw [re_logDeriv_dirichletData_entireCompletion_eq_tsum χ hχ
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ hs)]
  exact tsum_divisor_dirichletData_entireCompletion_mul_re_one_div_sub_nonneg χ hχ hs

/-! ### Sums over zeros weighted by natural multiplicities -/

/-- The zeros of a primitive Dirichlet entire completion have bounded real parts. -/
theorem isBounded_re_divisor_support_dirichletData_entireCompletion :
    IsBounded (Complex.re ''
      (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support) :=
  (dirichletData_hasFunctionalEquation χ hχ).isBounded_re_divisor_support_entireCompletion
    (dirichletData_hasMeromorphicContinuation χ hχ) (B := 1) fun _ hρ ↦
      (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ).2.le

/-- Absolute summability of
$`(\operatorname{analyticOrderNatAt}(\Lambda_0, \rho)) \cdot \operatorname{Re}(1 / (s - \rho))` over
$`\mathbb{C}` for a primitive Dirichlet entire completion. -/
theorem summable_norm_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div_sub
    (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      ‖(analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / (s - ρ)).re‖) :=
  (dirichletData_hasMeromorphicContinuation χ hχ
    ).summable_norm_analyticOrderNatAt_entireCompletion_mul_re_one_div_sub
    (dirichletData_entireCompletion_orderLE_one χ hχ) (by norm_num)
    (isBounded_re_divisor_support_dirichletData_entireCompletion χ hχ) s

/-- Signed summability of
$`(\operatorname{analyticOrderNatAt}(\Lambda_0, \rho)) \cdot \operatorname{Re}(1 / (s - \rho))` over
$`\mathbb{C}` for a primitive Dirichlet entire completion. -/
theorem summable_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div_sub (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      (analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / (s - ρ)).re) :=
  (summable_norm_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div_sub χ hχ
    s).of_norm

/-- Absolute summability of
$`(\operatorname{analyticOrderNatAt}(\Lambda_0, \rho)) \cdot \operatorname{Re}(1 / \rho)` over
$`\mathbb{C}` for a primitive Dirichlet entire completion. -/
theorem summable_norm_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div :
    Summable (fun ρ : ℂ ↦
      ‖(analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / ρ).re‖) :=
  (dirichletData_hasMeromorphicContinuation χ hχ
    ).summable_norm_analyticOrderNatAt_entireCompletion_mul_re_one_div
    (dirichletData_entireCompletion_orderLE_one χ hχ) (by norm_num)
    (isBounded_re_divisor_support_dirichletData_entireCompletion χ hχ)

/-- Signed summability of
$`(\operatorname{analyticOrderNatAt}(\Lambda_0, \rho)) \cdot \operatorname{Re}(1 / \rho)` over
$`\mathbb{C}` for a primitive Dirichlet entire completion. -/
theorem summable_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div :
    Summable (fun ρ : ℂ ↦
      (analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / ρ).re) :=
  (summable_norm_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div χ hχ).of_norm

/-- *Unpaired real-part partial fractions over $`\mathbb{C}`.* Off the zeros of
$`\Lambda_0(s, \chi)`,
$`\operatorname{Re}(\operatorname{logDeriv}(\Lambda_0, s)) = \sum_{\rho \in \mathbb{C}} m_{\rho} \operatorname{Re} (1 / (s - \rho))`
with $`m_{\rho} = \operatorname{analyticOrderNatAt}(\Lambda_0, \rho)`. -/
theorem re_logDeriv_dirichletData_entireCompletion {s : ℂ}
    (hs : (dirichletData χ hχ).entireCompletion s ≠ 0) :
    (logDeriv (dirichletData χ hχ).entireCompletion s).re =
      ∑' ρ : ℂ,
        (analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / (s - ρ)).re :=
  (dirichletData_hasFunctionalEquation χ hχ).re_logDeriv_entireCompletion
    (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (isBounded_re_divisor_support_dirichletData_entireCompletion χ hχ) hs

/-- On $`1 \le \operatorname{Re} s`, any finite sum of zero terms of a primitive Dirichlet entire
completion is bounded by $`\operatorname{Re}(\operatorname{logDeriv}(\Lambda_0, s))`. -/
theorem sum_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div_sub_le
    {s : ℂ} (hs : 1 ≤ s.re) (S : Finset ℂ) :
    (∑ ρ ∈ S,
        (analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / (s - ρ)).re) ≤
      (logDeriv (dirichletData χ hχ).entireCompletion s).re :=
  (dirichletData_hasFunctionalEquation χ hχ
    ).sum_analyticOrderNatAt_entireCompletion_mul_re_one_div_sub_le
    (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ hs)
    (fun _ hρ ↦ (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hρ).2.le.trans hs) S

/-- On $`1 \le \operatorname{Re} s`, every zero {lean}`ρ` of a primitive Dirichlet entire completion
satisfies
$`\operatorname{Re} (1 / (s - \rho)) \le \operatorname{Re}(\operatorname{logDeriv}(\Lambda_0, s))`.
-/
theorem re_one_div_sub_le_re_logDeriv_dirichletData_entireCompletion
    {ρ : ℂ} (hρ : (dirichletData χ hχ).entireCompletion ρ = 0) {s : ℂ} (hs : 1 ≤ s.re) :
    (1 / (s - ρ)).re ≤ (logDeriv (dirichletData χ hχ).entireCompletion s).re :=
  (dirichletData_hasFunctionalEquation χ hχ).re_one_div_sub_le_re_logDeriv_entireCompletion
    (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ hs)
    (fun _ hz ↦ (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hz).2.le.trans hs)
    hρ

end TauCeti.LFunctions

/-! ### Retained-zero inequalities -/

namespace DirichletCharacter

open TauCeti.LFunctions

/-- *The sum over zeros through $`L'/L`.* On the positive half-plane, away from the zeros of
$`L(\chi, \cdot)`,
$`\sum_{\rho} m_{\rho} \operatorname{Re} (1 / (s - \rho)) = \operatorname{Re} (L'/L)(s, \chi) + \tfrac{1}{2} \log N + \operatorname{Re} (\Gamma_{\mathbb{R}}'/\Gamma_{\mathbb{R}})(s + \kappa)`,
the sum running over all zeros of the entire completion with multiplicity. -/
theorem tsum_divisor_mul_re_one_div_sub_eq_re_logDeriv_LFunction_add
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (hL : χ.LFunction s ≠ 0) :
    ∑' ρ : (MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ).support,
        ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat : ℝ) *
          (1 / (s - ρ)).re =
      (logDeriv χ.LFunction s).re + Real.log N / 2 + (logDeriv χ.gammaFactor s).re := by
  have hΛ : (dirichletData χ hχ).entireCompletion s ≠ 0 :=
    (dirichletData_entireCompletion_eq_zero_iff χ hχ hs).not.mpr hL
  rw [← re_logDeriv_dirichletData_entireCompletion_eq_tsum χ hχ hΛ,
    χ.re_logDeriv_dirichletData_entireCompletion hχ hne hL]
  ring

/-- *Finite retained-zero inequality.* For any primitive nonprincipal Dirichlet character {lean}`χ`
of conductor {lean}`N` (real or complex), any finite set {forward_lean}`S ⊆ {ρ : ℂ | 0 < ρ.re}`, and
any $`\sigma \in [1, 2]`, the multiplicity-weighted sum over {lean}`S` satisfies
$`\sum_{\rho \in S} \operatorname{analyticOrderNatAt}(L(\chi, \cdot), \rho) \cdot \operatorname{Re} (1 / (\sigma - \rho)) \le`
$`\operatorname{Re} (L'/L)(\sigma, \chi) + \tfrac{1}{2} \log N +`
{name}`TauCeti.gammaLogDerivBound`. -/
theorem sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, 0 < ρ.re) {σ : ℝ} (hσ : σ ∈ Set.Icc 1 2) :
    ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re ≤
      (logDeriv χ.LFunction σ).re + Real.log N / 2 + TauCeti.gammaLogDerivBound := by
  have hσ1 : 1 ≤ (σ : ℂ).re := by simpa using hσ.1
  have hLσ : χ.LFunction σ ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inl hne) hσ1
  have hfin :=
    (dirichletData_hasFunctionalEquation χ hχ
      ).sum_divisor_entireCompletion_toNat_mul_re_one_div_sub_le_re_logDeriv
      (dirichletData_hasMeromorphicContinuation χ hχ)
      (dirichletData_entireCompletion_orderLE_one χ hχ)
      (fun _ ↦ dirichletData_entireCompletion_ne_zero_of_one_le_re χ hχ) hσ1 S
  have hsum_eq : ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re =
      ∑ ρ ∈ S, ((MeromorphicOn.divisor (dirichletData χ hχ).entireCompletion Set.univ ρ).toNat :
        ℝ) * (1 / ((σ : ℂ) - ρ)).re := by
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [toNat_divisor_dirichletData_entireCompletion_eq_analyticOrderNatAt χ hχ (hS ρ hρ)]
  have hdecomp : (logDeriv (dirichletData χ hχ).entireCompletion σ).re =
      Real.log N / 2 + (logDeriv χ.gammaFactor σ).re + (logDeriv χ.LFunction σ).re := by
    exact χ.re_logDeriv_dirichletData_entireCompletion hχ hne hLσ
  have hgamma : (logDeriv χ.gammaFactor σ).re ≤ TauCeti.gammaLogDerivBound :=
    (le_abs_self _).trans ((abs_re_le_norm _).trans (χ.norm_logDeriv_gammaFactor_ofReal_le hσ))
  linarith

/-- *A real zero with its multiplicity.* For a nonprincipal primitive character {lean}`χ` modulo
{lean}`N`, real $`0 < \beta` and $`1 \le \sigma \le 2`,
$`m_{\beta} / (\sigma - \beta) \le \operatorname{Re} (L'/L)(\sigma, \chi) + \tfrac{1}{2} \log N + C_{\Gamma}`,
where $`m_{\beta}` is the analytic order of $`L(\chi, \cdot)` at {lean}`β`. -/
theorem analyticOrderNatAt_LFunction_div_sub_le_re_logDeriv_LFunction_add
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {β σ : ℝ} (hβ : 0 < β)
    (hσ₁ : 1 ≤ σ) (hσ₂ : σ ≤ 2) :
    (analyticOrderNatAt χ.LFunction β : ℝ) / (σ - β) ≤
      (logDeriv χ.LFunction σ).re + Real.log N / 2 + TauCeti.gammaLogDerivBound := by
  have h := χ.sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add
    hχ hne {(β : ℂ)}
    (by simpa only [Finset.mem_singleton, forall_eq, ofReal_re] using hβ) ⟨hσ₁, hσ₂⟩
  have hre : (1 / ((σ : ℂ) - β)).re = 1 / (σ - β) := by norm_cast
  simpa only [Finset.sum_singleton, hre, ← div_eq_mul_one_div] using h

/-- *One-zero inequality.* For any primitive nonprincipal Dirichlet character {lean}`χ` of conductor
{lean}`N` (real or complex), any real zero $`0 < \beta` of $`L(\cdot, \chi)`, and any
$`\sigma \in [1, 2]`,
$`1 / (\sigma - \beta) \le \operatorname{Re} (L'/L)(\sigma, \chi) + \tfrac{1}{2} \log N +`
{name}`TauCeti.gammaLogDerivBound`. -/
theorem one_div_sub_le_re_logDeriv_LFunction_add {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {β σ : ℝ} (hβ : 0 < β) (hzero : χ.LFunction β = 0)
    (hσ : σ ∈ Set.Icc 1 2) :
    1 / (σ - β) ≤ (logDeriv χ.LFunction σ).re + Real.log N / 2 + TauCeti.gammaLogDerivBound := by
  have hβre : 0 < ((β : ℂ)).re := by simpa using hβ
  have hΛβ : (dirichletData χ hχ).entireCompletion β = 0 :=
    (dirichletData_entireCompletion_eq_zero_iff χ hχ hβre).mpr hzero
  have hβ1 : β < 1 := by
    simpa using (re_mem_Ioo_of_dirichletData_entireCompletion_eq_zero χ hχ hΛβ).2
  have hσβ : 0 < σ - β := by linarith [hσ.1]
  have hm_pos : 1 ≤ analyticOrderNatAt χ.LFunction β :=
    χ.one_le_analyticOrderNatAt_LFunction_iff.mpr ⟨hzero, .inr hne⟩
  have hsingle :=
    χ.analyticOrderNatAt_LFunction_div_sub_le_re_logDeriv_LFunction_add hχ hne hβ hσ.1 hσ.2
  have hle : 1 / (σ - β) ≤ (analyticOrderNatAt χ.LFunction β : ℝ) / (σ - β) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm_pos) hσβ.le
  exact hle.trans hsingle

/-! ### Formulas in terms of {name}`DirichletCharacter.LFunction` -/

section Formulas

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Absolute summability of
$`\operatorname{analyticOrderNatAt}(\Lambda(\cdot, \chi), \rho) \cdot \operatorname{Re} (1 / (s - \rho))`
over $`\mathbb{C}` for a nonprincipal primitive character {lean}`χ`. -/
theorem summable_norm_analyticOrderNatAt_completedLFunction_mul_re_one_div_sub
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      ‖(analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / (s - ρ)).re‖) := by
  simpa only [analyticOrderNatAt_dirichletData_entireCompletion χ hχ hne] using
    summable_norm_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div_sub χ hχ s

/-- Signed summability of
$`\operatorname{analyticOrderNatAt}(\Lambda(\cdot, \chi), \rho) \cdot \operatorname{Re} (1 / (s - \rho))`
over $`\mathbb{C}` for a nonprincipal primitive character {lean}`χ`. -/
theorem summable_analyticOrderNatAt_completedLFunction_mul_re_one_div_sub
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (s : ℂ) :
    Summable (fun ρ : ℂ ↦
      (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / (s - ρ)).re) :=
  (χ.summable_norm_analyticOrderNatAt_completedLFunction_mul_re_one_div_sub hχ hne s).of_norm

/-- Absolute summability of
$`\operatorname{analyticOrderNatAt}(\Lambda(\cdot, \chi), \rho) \cdot \operatorname{Re} (1 / \rho)`
over $`\mathbb{C}` for a nonprincipal primitive character {lean}`χ`. -/
theorem summable_norm_analyticOrderNatAt_completedLFunction_mul_re_one_div
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable (fun ρ : ℂ ↦ ‖(analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / ρ).re‖) := by
  simpa only [analyticOrderNatAt_dirichletData_entireCompletion χ hχ hne] using
    summable_norm_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div χ hχ

/-- Signed summability of
$`\operatorname{analyticOrderNatAt}(\Lambda(\cdot, \chi), \rho) \cdot \operatorname{Re} (1 / \rho)`
over $`\mathbb{C}` for a nonprincipal primitive character {lean}`χ`. -/
theorem summable_analyticOrderNatAt_completedLFunction_mul_re_one_div
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    Summable (fun ρ : ℂ ↦ (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / ρ).re) :=
  (χ.summable_norm_analyticOrderNatAt_completedLFunction_mul_re_one_div hχ hne).of_norm

/-- *Real part of the Hadamard constant for Mathlib's completed Dirichlet L-function.* For a
nonprincipal primitive character {lean}`χ` modulo {lean}`N`,
$`\operatorname{Re}(\operatorname{logDeriv}(\Lambda(\cdot, \chi), 0)) + \tfrac{1}{2} \log N = -\sum_{\rho} m_{\rho} \operatorname{Re} (1 / \rho)`.
-/
theorem re_logDeriv_completedLFunction_zero_add_eq_neg_tsum (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    (logDeriv χ.completedLFunction 0).re + Real.log N / 2 =
      -∑' ρ : ℂ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / ρ).re := by
  have h0 : χ.completedLFunction 0 ≠ 0 := by
    have hΛ := dirichletData_entireCompletion_zero_ne_zero χ hχ
    rw [dirichletData_entireCompletion_eq χ hχ hne] at hΛ
    exact right_ne_zero_of_mul hΛ
  have hzero := (dirichletData_hasFunctionalEquation χ hχ
    ).re_logDeriv_entireCompletion_zero_of_isBounded
    (dirichletData_hasMeromorphicContinuation χ hχ)
    (dirichletData_entireCompletion_orderLE_one χ hχ)
    (dirichletData_entireCompletion_zero_ne_zero χ hχ)
    (isBounded_re_divisor_support_dirichletData_entireCompletion χ hχ)
  have hlog := congrArg Complex.re
    (logDeriv_dirichletData_entireCompletion_eq_completed χ hχ hne h0)
  rw [add_re, div_ofNat_re, ofReal_re, hzero] at hlog
  simp_rw [← analyticOrderNatAt_dirichletData_entireCompletion χ hχ hne]
  linarith

/-- *Unpaired real-part partial fractions for {name}`DirichletCharacter.LFunction`.* For a
nonprincipal primitive character {lean}`χ` modulo {lean}`N`, on $`0 < \operatorname{Re} s` away from
the zeros of $`L(s, \chi)`,
$`\operatorname{Re} (L'/L(s, \chi)) + \tfrac{1}{2} \log N + \operatorname{Re} (\gamma'/\gamma(s, \chi)) = \sum_{\rho} m_{\rho} \operatorname{Re} (1 / (s - \rho))`,
where $`m_{\rho}` is the multiplicity of $`\rho` as a nontrivial zero
($`\operatorname{analyticOrderNatAt}(\Lambda(\cdot, \chi), \rho)`). -/
theorem re_logDeriv_LFunction_add_eq_tsum (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (hL : χ.LFunction s ≠ 0) :
    (logDeriv χ.LFunction s).re + Real.log N / 2 + (logDeriv χ.gammaFactor s).re =
      ∑' ρ : ℂ, (analyticOrderNatAt χ.completedLFunction ρ : ℝ) * (1 / (s - ρ)).re := by
  have hΛ : (dirichletData χ hχ).entireCompletion s ≠ 0 :=
    (dirichletData_entireCompletion_eq_zero_iff χ hχ hs).not.mpr hL
  have hlog := χ.re_logDeriv_dirichletData_entireCompletion hχ hne hL
  rw [TauCeti.LFunctions.re_logDeriv_dirichletData_entireCompletion χ hχ hΛ] at hlog
  simp_rw [← analyticOrderNatAt_dirichletData_entireCompletion χ hχ hne]
  linarith

/-- *Retained finite zero sum on $`1 \le \operatorname{Re} s`.* For a nonprincipal primitive
character {lean}`χ` modulo {lean}`N`, any finite set {lean}`S` in the open right half-plane
$`0 < \operatorname{Re} \rho`, and any {lean}`s` with $`1 \le \operatorname{Re} s`, the finite sum
of $`m_{\rho} \operatorname{Re} (1 / (s - \rho))` weighted by the analytic multiplicities of
{lean}`χ.LFunction` is bounded by
$`\operatorname{Re} (L'/L(s, \chi)) + \tfrac{1}{2} \log N + \operatorname{Re} (\gamma'/\gamma(s, \chi))`.
-/
theorem sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_add_gammaFactor
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {S : Finset ℂ} (hS : ∀ ρ ∈ S, 0 < ρ.re)
    {s : ℂ} (hs : 1 ≤ s.re) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / (s - ρ)).re) ≤
      (logDeriv χ.LFunction s).re + Real.log N / 2 + (logDeriv χ.gammaFactor s).re := by
  have hL : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inl hne) hs
  have hsum : (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / (s - ρ)).re) =
      ∑ ρ ∈ S,
        (analyticOrderNatAt (dirichletData χ hχ).entireCompletion ρ : ℝ) * (1 / (s - ρ)).re := by
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    rw [analyticOrderNatAt_dirichletData_entireCompletion_eq_LFunction χ hχ (hS ρ hρ)]
  have hlog := χ.re_logDeriv_dirichletData_entireCompletion hχ hne hL
  have hle := sum_analyticOrderNatAt_dirichletData_entireCompletion_mul_re_one_div_sub_le χ hχ
    hs S
  linarith

/-- *Single-zero lower bound on $`1 \le \operatorname{Re} s`.* For a nonprincipal primitive
character {lean}`χ` modulo {lean}`N`, if {lean}`ρ` is a zero of {lean}`χ.LFunction` with
$`0 < \operatorname{Re} \rho` and $`1 \le \operatorname{Re} s`, then
$`\operatorname{Re} (1 / (s - \rho)) \le \operatorname{Re} (L'/L(s, \chi)) + \tfrac{1}{2} \log N + \operatorname{Re} (\gamma'/\gamma(s, \chi))`.
-/
theorem re_one_div_sub_le_re_logDeriv_LFunction_add_gammaFactor (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {ρ : ℂ} (hρ : 0 < ρ.re) (hz : χ.LFunction ρ = 0) {s : ℂ} (hs : 1 ≤ s.re) :
    (1 / (s - ρ)).re ≤
      (logDeriv χ.LFunction s).re + Real.log N / 2 + (logDeriv χ.gammaFactor s).re := by
  have hL : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inl hne) hs
  have hΛ0 : (dirichletData χ hχ).entireCompletion ρ = 0 :=
    (dirichletData_entireCompletion_eq_zero_iff χ hχ hρ).mpr hz
  have hle := re_one_div_sub_le_re_logDeriv_dirichletData_entireCompletion χ hχ hΛ0 hs
  have hlog := χ.re_logDeriv_dirichletData_entireCompletion hχ hne hL
  linarith

/-- *Single complex zero lower bound on $`[1, 2]`.* For a nonprincipal primitive character {lean}`χ`
modulo {lean}`N`, if {lean}`ρ` is a zero of {lean}`χ.LFunction` with $`0 < \operatorname{Re} \rho`
and $`\sigma \in [1, 2]`, then
$`\operatorname{Re} (1 / (\sigma - \rho)) \le \operatorname{Re} (L'/L(\sigma, \chi)) + \tfrac{1}{2} \log N +`
{name}`TauCeti.gammaLogDerivBound`. -/
theorem re_one_div_sub_le_re_logDeriv_LFunction_add (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {ρ : ℂ} (hρ : 0 < ρ.re) (hz : χ.LFunction ρ = 0) {σ : ℝ} (hσ : σ ∈ Set.Icc 1 2) :
    (1 / ((σ : ℂ) - ρ)).re ≤
      (logDeriv χ.LFunction σ).re + Real.log N / 2 + TauCeti.gammaLogDerivBound := by
  have hle := χ.re_one_div_sub_le_re_logDeriv_LFunction_add_gammaFactor hχ hne hρ hz
    (s := (σ : ℂ)) (by simpa using hσ.1)
  have hγ : (logDeriv χ.gammaFactor (σ : ℂ)).re ≤ TauCeti.gammaLogDerivBound :=
    (re_le_norm _).trans (χ.norm_logDeriv_gammaFactor_ofReal_le hσ)
  linarith

end Formulas

/-! ### Examples -/

open TauCeti

/-- Specializing `sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add`
to the empty set at `σ = 2` shows that for every primitive nonprincipal Dirichlet character `χ`
modulo `N`, `0 ≤ Re (L'/L)(2, χ) + ½ log N + TauCeti.gammaLogDerivBound`. -/
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1) :
    0 ≤ (logDeriv χ.LFunction 2).re + Real.log N / 2 + TauCeti.gammaLogDerivBound := by
  have h := χ.sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add hχ
    hne ∅ (by simp) (σ := 2) ⟨by norm_num, le_rfl⟩
  simpa using h

/-- The retained zero-sum bound specializes directly when `S` consists of nontrivial zeros in the
open critical strip and `1 < σ ≤ 2`. -/
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, (0 < ρ.re ∧ ρ.re < 1) ∧ χ.LFunction ρ = 0)
    {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ ≤ 2) :
    ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (1 / ((σ : ℂ) - ρ)).re ≤
      (logDeriv χ.LFunction σ).re + Real.log N / 2 + TauCeti.gammaLogDerivBound :=
  χ.sum_analyticOrderNatAt_LFunction_mul_re_one_div_sub_le_re_logDeriv_LFunction_add hχ hne S
    (fun ρ hρ ↦ (hS ρ hρ).1.1) ⟨hσ₁.le, hσ₂⟩

/-- Every nonprincipal Dirichlet character has modulus `N ≥ 3`, so `Real.log N / 2 > 0` in the
retained-zero inequalities (moduli `1` and `2` admit only the principal character). -/
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1) :
    3 ≤ N ∧ 0 < Real.log N / 2 := by
  have hN3 : 3 ≤ N := by
    by_contra hlt
    have hpos : 0 < N := NeZero.pos N
    interval_cases N
    · exact hne <| MulChar.ext fun u ↦ by
        rw [(by decide : ∀ u : (ZMod 1)ˣ, (u : ZMod 1) = 1) u]
        simp
    · exact hne <| MulChar.ext fun u ↦ by
        rw [(by decide : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1) u]
        simp
  refine ⟨hN3, div_pos (Real.log_pos ?_) two_pos⟩
  exact_mod_cast (by omega : 1 < N)

/-- A double real zero `β` contributes `2 / (σ - β)`: weighting every zero by `1` would halve
it. -/
example {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (hne : χ ≠ 1) {β σ : ℝ}
    (hβ : 0 < β) (h₂ : analyticOrderNatAt χ.LFunction β = 2) (hσ₁ : 1 ≤ σ) (hσ₂ : σ ≤ 2) :
    2 / (σ - β) ≤ (logDeriv χ.LFunction σ).re + Real.log N / 2 + gammaLogDerivBound := by
  have h := analyticOrderNatAt_LFunction_div_sub_le_re_logDeriv_LFunction_add χ hχ hne hβ hσ₁ hσ₂
  rwa [h₂, Nat.cast_ofNat] at h

/-- This algebraic point checks the sign of a discarded term; it is not asserted to be an
L-function zero. Reversing the denominator would give the negative real part. -/
example :
    (1 / ((2 : ℂ) - ((1 / 2 : ℂ) + 14 * I))).re = 6 / 793 ∧
      0 < (1 / ((2 : ℂ) - ((1 / 2 : ℂ) + 14 * I))).re := by
  norm_num [Complex.div_re, Complex.normSq_apply]

end DirichletCharacter
