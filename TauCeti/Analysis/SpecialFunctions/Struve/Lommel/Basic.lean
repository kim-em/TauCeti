/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TauCeti.Analysis.SpecialFunctions.Struve.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lommel function $`s_{\mu,\nu}`

The Lommel function $`s_{\mu,\nu}` is the power-series particular solution of the inhomogeneous
Bessel equation with power forcing,

$`w'' + w'/z + (1 - \nu^2/z^2) w = z^{\mu-1}`

(DLMF 11.9.1). With $`a = \tfrac{1}{2}(\mu - \nu + 1)`, $`b = \tfrac{1}{2}(\mu + \nu + 1)` and the
regularized hypergeometric series
$`\mathbf{F}_{12}(b_1, b_2; x) = \sum_k x^k / (\Gamma(b_1 + k) \Gamma(b_2 + k))`, which is
{forward_lean}`Complex.regularizedHGFun {1} {b₁, b₂} x`, it is

$`s_{\mu,\nu}(z) = 2^{\mu-1} \Gamma(a) \Gamma(b) (z/2)^{\mu+1} \mathbf{F}_{12}(a + 1, b + 1; -(z/2)^2)`,

with principal powers, so that it is holomorphic on the slit plane. At the regular parameters, where
neither $`a` nor $`b` is a pole of $`\Gamma` (that is,
$`\mu \pm \nu \notin \{-1, -3, -5, \ldots\}`), this is DLMF's series 11.9.3; at the other parameters
DLMF leaves $`s_{\mu,\nu}` undefined, and the definition takes the junk value $`0` of Mathlib's
$`\Gamma` at its poles.

This file defines {forward}`Complex.lommelSmallS` and proves:

* the power series $`s_{\mu,\nu}(z) = z^{\mu+1} \sum_k (-1)^k z^{2k} / a_{k+1}(\mu, \nu)` with
  $`a_k(\mu, \nu) = \prod_{m=1}^k ((\mu + 2m - 1)^2 - \nu^2)` at regular parameters
  ({forward}`Complex.hasSum_lommelSmallS`, DLMF 11.9.3–11.9.4);
* holomorphy on the slit plane and the symmetry $`s_{\mu,-\nu} = s_{\mu,\nu}` (DLMF 11.9.6);
* Lommel's equation at regular parameters ({forward}`Complex.lommelSmallS_ode`, DLMF 11.9.1);
* the recurrence $`s_{\mu+2,\nu} = z^{\mu+1} - ((\mu + 1)^2 - \nu^2) s_{\mu,\nu}` and the derivative
  identities $`s'_{\mu,\nu} + (\nu/z) s_{\mu,\nu} = (\mu + \nu - 1) s_{\mu-1,\nu-1}`,
  $`s'_{\mu,\nu} - (\nu/z) s_{\mu,\nu} = (\mu - \nu - 1) s_{\mu-1,\nu+1}` with their sum and
  difference (Gradshteyn–Ryzhik 8.575);
* the Struve function as a Lommel function,
  $`s_{\nu,\nu} = 2^{\nu-1} \sqrt{\pi} \Gamma(\nu + \tfrac{1}{2}) \mathbf{H}_\nu`
  ({forward}`Complex.lommelSmallS_self`), and $`s_{1,0} = 1 - J_0`
  ({forward}`Complex.lommelSmallS_one_zero`).

The function $`(z/2)^{a+b} \mathbf{F}_{12}(a + 1, b + 1; -(z/2)^2)` is the Lommel kernel
{name}`Complex.lommelKernel` at $`\sigma = -1` of
{module}`TauCeti.Analysis.SpecialFunctions.Struve.Basic`, shared with the Struve functions. The
derivative identities come from its derivatives, which lower one parameter
({name}`Complex.hasDerivAt_lommelKernel`), the recurrence from lowering both parameters
({name}`Complex.lommelKernel_sub_one_sub_one`), and Lommel's equation from the kernel's
({name}`Complex.lommelKernel_ode`). The power series comes from the series
$`\Gamma(a + 1) \Gamma(b + 1) \mathbf{F}_{12}(a + 1, b + 1; x) = \sum_k x^k / ((a + 1)_k (b + 1)_k)`
at regular parameters ({name}`Complex.hasSum_prod_Gamma_mul_regularizedHGFun_one_left`). The
derivative identities need no regularity, only $`\mu \mp \nu \ne 1` (where the coefficient
$`\mu \mp \nu - 1` vanishes): at the irregular parameters both sides take the junk value $`0`.

## References

* _NIST Digital Library of Mathematical Functions_, §11.9, {url}`https://dlmf.nist.gov/11.9`.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §3.10.1.
* I. S. Gradshteyn and I. M. Ryzhik, _Table of Integrals, Series, and Products_, 7th ed.,
  8.570–8.577.
-/

public section

noncomputable section

open scoped Real Topology

namespace Complex

/-- The Lommel function
$`s_{\mu,\nu}(z) = 2^{\mu-1} \Gamma(a) \Gamma(b) (z/2)^{\mu+1} \mathbf{F}_{12}(a + 1, b + 1; -(z/2)^2)`
with $`a = \tfrac{1}{2}(\mu - \nu + 1)`, $`b = \tfrac{1}{2}(\mu + \nu + 1)` (DLMF 11.9.3), where
$`\mathbf{F}_{12}(b_1, b_2; x)` is {forward_lean}`Complex.regularizedHGFun {1} {b₁, b₂} x`. It is
DLMF's $`s_{\mu,\nu}` when neither $`a` nor $`b` is a pole of $`\Gamma`, and $`0` otherwise. -/
def lommelSmallS (μ ν z : ℂ) : ℂ :=
  2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) * (z / 2) ^ (μ + 1) *
    regularizedHGFun {1} {(μ - ν + 3) / 2, (μ + ν + 3) / 2} (-(z / 2) ^ 2)

/-- The defining formula of the Lommel function $`s_{\mu,\nu}`. -/
theorem lommelSmallS_def (μ ν z : ℂ) :
    lommelSmallS μ ν z =
      2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) * (z / 2) ^ (μ + 1) *
        regularizedHGFun {1} {(μ - ν + 3) / 2, (μ + ν + 3) / 2} (-(z / 2) ^ 2) :=
  (rfl)

/-- The symmetry $`s_{\mu,-\nu} = s_{\mu,\nu}` of the Lommel function (DLMF 11.9.6). -/
@[simp]
theorem lommelSmallS_neg (μ ν z : ℂ) : lommelSmallS μ (-ν) z = lommelSmallS μ ν z := by
  rw [lommelSmallS_def, lommelSmallS_def, sub_neg_eq_add, ← sub_eq_add_neg, Multiset.pair_comm]
  ring

/-! ### The Lommel function through the Lommel kernel -/

/-- The Lommel function $`s_{\mu,\nu}` as $`2^{\mu-1} \Gamma(a) \Gamma(b)` times the Lommel kernel
$`(z/2)^{a+b} \mathbf{F}_{12}(a + 1, b + 1; -(z/2)^2)` ({name}`Complex.lommelKernel` at
$`\sigma = -1`), for parameters {lean}`a`, {lean}`b` given in any form equal to
$`\tfrac{1}{2}(\mu - \nu + 1)`, $`\tfrac{1}{2}(\mu + \nu + 1)`. -/
private theorem lommelSmallS_eq_mul_lommelKernel {μ ν a b : ℂ} (ha : (μ - ν + 1) / 2 = a)
    (hb : (μ + ν + 1) / 2 = b) (z : ℂ) :
    lommelSmallS μ ν z = 2 ^ (μ - 1) * Gamma a * Gamma b * lommelKernel (-1) a b z := by
  have hab : a + b = μ + 1 := by rw [← ha, ← hb]; ring
  have ha' : a + 1 = (μ - ν + 3) / 2 := by rw [← ha]; ring
  have hb' : b + 1 = (μ + ν + 3) / 2 := by rw [← hb]; ring
  rw [lommelSmallS_def, lommelKernel_def, hab, ha', hb', ha, hb, neg_one_mul]
  ring

private theorem lommelSmallS_eq_lommelKernel (μ ν : ℂ) :
    lommelSmallS μ ν = fun z => 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) *
      Gamma ((μ + ν + 1) / 2) * lommelKernel (-1) ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z :=
  funext (lommelSmallS_eq_mul_lommelKernel rfl rfl)

/-! ### Holomorphy and the power series -/

/-- The Lommel function $`s_{\mu,\nu}` is analytic on the slit plane. -/
theorem analyticAt_lommelSmallS (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelSmallS μ ν) z := by
  rw [lommelSmallS_eq_lommelKernel]
  exact analyticAt_const.mul (analyticAt_lommelKernel _ _ _ hz)

/-- The Lommel function $`s_{\mu,\nu}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_lommelSmallS (μ ν : ℂ) : AnalyticOnNhd ℂ (lommelSmallS μ ν) slitPlane :=
  fun _ hz => analyticAt_lommelSmallS μ ν hz

/-- Away from $`\mu \mp \nu = -1`, the Lommel function in terms of the series at the raised
parameters:
$`s_{\mu,\nu}(z) = z^{\mu+1} \Gamma(a + 1) \Gamma(b + 1) \mathbf{F}_{12}(a + 1, b + 1; -(z/2)^2) / ((\mu + 1)^2 - \nu^2)`,
since $`2^{\mu-1} \Gamma(a) \Gamma(b) (z/2)^{\mu+1} = z^{\mu+1} \Gamma(a + 1) \Gamma(b + 1) / (4ab)`
and $`4ab = (\mu + 1)^2 - \nu^2`. -/
private theorem lommelSmallS_eq_div_mul_Gamma_mul_Gamma_mul {μ ν : ℂ}
    (h₁ : μ - ν ≠ -1) (h₂ : μ + ν ≠ -1) (z : ℂ) :
    lommelSmallS μ ν z = z ^ (μ + 1) / ((μ + 1) ^ 2 - ν ^ 2) *
      (Gamma ((μ - ν + 3) / 2) * Gamma ((μ + ν + 3) / 2) *
        regularizedHGFun {1} {(μ - ν + 3) / 2, (μ + ν + 3) / 2} (-(z / 2) ^ 2)) := by
  have ha0 : μ - ν + 1 ≠ 0 := fun h => h₁ (by linear_combination h)
  have hb0 : μ + ν + 1 ≠ 0 := fun h => h₂ (by linear_combination h)
  have hA : (μ - ν + 3) / 2 = (μ - ν + 1) / 2 + 1 := by ring
  have hB : (μ + ν + 3) / 2 = (μ + ν + 1) / 2 + 1 := by ring
  have hμ : (μ + 1) ^ 2 - ν ^ 2 = 4 * ((μ - ν + 1) / 2) * ((μ + ν + 1) / 2) := by ring
  have h2 : (2 : ℂ) ^ (μ + 1) = 2 ^ (μ - 1) * 4 := by
    have e : μ + 1 = μ - 1 + 2 := by ring
    rw [e, cpow_add _ _ two_ne_zero, cpow_two]
    norm_num
  have hpow : (z / 2) ^ (μ + 1) = z ^ (μ + 1) / 2 ^ (μ + 1) := by
    simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z (μ + 1)
  have h2ne : (2 : ℂ) ^ (μ - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  rw [lommelSmallS_def, hpow, h2, hμ, hA, hB, Gamma_add_one _ (div_ne_zero ha0 two_ne_zero),
    Gamma_add_one _ (div_ne_zero hb0 two_ne_zero)]
  field_simp

/-- The power series of the Lommel function (DLMF 11.9.3–11.9.4): at the regular parameters
$`\mu \pm \nu \notin \{-1, -3, -5, \ldots\}`, for every {lean}`z`,
$`s_{\mu,\nu}(z) = z^{\mu+1} \sum_k (-1)^k z^{2k} / a_{k+1}(\mu, \nu)` with
$`a_k(\mu, \nu) = \prod_{m=1}^k ((\mu + 2m - 1)^2 - \nu^2)`, and the principal power $`z^{\mu+1}`.
-/
theorem hasSum_lommelSmallS {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) (z : ℂ) :
    HasSum (fun k : ℕ => z ^ (μ + 1) * ((-1) ^ k * z ^ (2 * k) /
      ∏ m ∈ Finset.range (k + 1), ((μ + 2 * m + 1) ^ 2 - ν ^ 2))) (lommelSmallS μ ν z) := by
  have hμ0 : (μ + 1) ^ 2 - ν ^ 2 ≠ 0 := by
    have e : (μ + 1) ^ 2 - ν ^ 2 = (μ - ν + 1) * (μ + ν + 1) := by ring
    rw [e]
    exact mul_ne_zero (fun h => h₁ 0 (by push_cast; linear_combination h))
      (fun h => h₂ 0 (by push_cast; linear_combination h))
  -- the lower parameters `a + 1 = ½(μ − ν + 3)` and `b + 1 = ½(μ + ν + 3)` are regular
  have hreg : ∀ c ∈ ({(μ - ν + 3) / 2, (μ + ν + 3) / 2} : Multiset ℂ), ∀ m : ℕ, c ≠ -m := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro c (rfl | rfl) m h
    exacts [h₁ (m + 1) (by push_cast; linear_combination 2 * h),
      h₂ (m + 1) (by push_cast; linear_combination 2 * h)]
  have hS := hasSum_prod_Gamma_mul_regularizedHGFun_one_left (by simp) hreg (-(z / 2) ^ 2)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hS
  simp only [← Multiset.insert_eq_cons] at hS
  rw [lommelSmallS_eq_div_mul_Gamma_mul_Gamma_mul (by simpa using h₁ 0) (by simpa using h₂ 0)]
  refine (hS.mul_left _).congr_fun fun k => ?_
  -- `∏_{m<k+1} ((μ + 2m + 1)² − ν²) = ((μ + 1)² − ν²) 4ᵏ (a + 1)ₖ (b + 1)ₖ`
  have hP : ∏ m ∈ Finset.range (k + 1), ((μ + 2 * m + 1) ^ 2 - ν ^ 2) =
      ((μ + 1) ^ 2 - ν ^ 2) * (4 ^ k * (ascPochhammer ℂ k).eval ((μ - ν + 3) / 2) *
        (ascPochhammer ℂ k).eval ((μ + ν + 3) / 2)) := by
    have h := TauCeti.prod_range_sq_sub_sq_eq_ascPochhammer_eval_mul (μ + 2) ν k
    have e₁ : (μ + 2 - ν + 1) / 2 = (μ - ν + 3) / 2 := by ring
    have e₂ : (μ + 2 + ν + 1) / 2 = (μ + ν + 3) / 2 := by ring
    rw [e₁, e₂] at h
    rw [Finset.prod_range_succ', ← h, mul_comm ((μ + 1) ^ 2 - ν ^ 2)]
    push_cast
    congr 1
    · exact Finset.prod_congr rfl fun m _ => by ring
    · ring
  have hpa := TauCeti.ascPochhammer_eval_ne_zero (hreg ((μ - ν + 3) / 2) (by simp)) k
  have hpb := TauCeti.ascPochhammer_eval_ne_zero (hreg ((μ + ν + 3) / 2) (by simp)) k
  have hx : (-(z / 2) ^ 2) ^ k = (-1) ^ k * z ^ (2 * k) / 4 ^ k := by
    rw [neg_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
    norm_num [pow_mul]
    ring
  rw [hP, hx]
  field_simp

/-! ### Lommel's equation -/

/-- At regular parameters the constant $`2^{\mu-1} \Gamma(a) \Gamma(b)` cancels the reciprocal Gamma
factors of the forcing term of the normalized Lommel function. -/
private theorem two_cpow_mul_Gamma_mul_Gamma_mul_cpow {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) (z : ℂ) :
    2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
      ((z / 2) ^ ((μ - ν + 1) / 2 + (μ + ν + 1) / 2 - 2) *
        ((Gamma ((μ - ν + 1) / 2))⁻¹ * (Gamma ((μ + ν + 1) / 2))⁻¹)) = z ^ (μ - 1) := by
  have hGa : Gamma ((μ - ν + 1) / 2) ≠ 0 :=
    Gamma_ne_zero fun n h => h₁ n (by linear_combination 2 * h)
  have hGb : Gamma ((μ + ν + 1) / 2) ≠ 0 :=
    Gamma_ne_zero fun n h => h₂ n (by linear_combination 2 * h)
  have h2 : (2 : ℂ) ^ (μ - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hpow : (z / 2) ^ (μ - 1) = z ^ (μ - 1) / 2 ^ (μ - 1) := by
    simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z (μ - 1)
  have he : (μ - ν + 1) / 2 + (μ + ν + 1) / 2 - 2 = μ - 1 := by ring
  rw [he, hpow]
  field_simp

/-- Lommel's equation (DLMF 11.9.1): at the regular parameters
$`\mu \pm \nu \notin \{-1, -3, -5, \ldots\}`, the Lommel function $`s_{\mu,\nu}` solves
$`w'' + w'/z + (1 - \nu^2/z^2) w = z^{\mu-1}` on the slit plane. -/
theorem lommelSmallS_ode {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelSmallS μ ν) z + deriv (lommelSmallS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelSmallS μ ν z = z ^ (μ - 1) := by
  have h := lommelKernel_ode (-1) ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) hz
  have hν : (μ + ν + 1) / 2 - (μ - ν + 1) / 2 = ν := by ring
  rw [hν] at h
  rw [lommelSmallS_eq_lommelKernel, Function.iterate_succ_apply', Function.iterate_one,
    deriv_const_mul_field', deriv_const_mul_field']
  beta_reduce
  rw [← two_cpow_mul_Gamma_mul_Gamma_mul_cpow h₁ h₂ z, ← h, Function.iterate_succ_apply',
    Function.iterate_one]
  ring

/-! ### Recurrences and derivative identities -/

/-- $`2^{\mu-1} \Gamma(a) = (\mu - \nu - 1) 2^{\mu-2} \Gamma(a - 1)` for
$`a = \tfrac{1}{2}(\mu - \nu + 1) \ne 1`, with Mathlib's functional equation of $`\Gamma`, valid
also at the poles. -/
private theorem two_cpow_mul_Gamma_eq {μ ν : ℂ} (h : μ - ν ≠ 1) :
    2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) =
      (μ - ν - 1) * (2 ^ (μ - 1 - 1) * Gamma ((μ - ν + 1) / 2 - 1)) := by
  have ha : (μ - ν + 1) / 2 - 1 ≠ 0 := fun h0 => h (by linear_combination 2 * h0)
  have hΓ := Gamma_add_one _ ha
  rw [sub_add_cancel] at hΓ
  have h2 : (2 : ℂ) ^ (μ - 1) = 2 ^ (μ - 1 - 1) * 2 := by
    rw [← TauCeti.cpow_add_one_of_ne_zero two_ne_zero, sub_add_cancel]
  rw [hΓ, h2]
  ring

/-- The derivative identity
$`s'_{\mu,\nu}(z) = (\nu/z) s_{\mu,\nu}(z) + (\mu - \nu - 1) s_{\mu-1,\nu+1}(z)` of the Lommel
function on the slit plane, for $`\mu - \nu \ne 1` (Gradshteyn–Ryzhik 8.575). -/
theorem hasDerivAt_lommelSmallS {μ ν : ℂ} (h : μ - ν ≠ 1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelSmallS μ ν)
      (ν / z * lommelSmallS μ ν z + (μ - ν - 1) * lommelSmallS (μ - 1) (ν + 1) z) z := by
  rw [lommelSmallS_eq_mul_lommelKernel (μ := μ - 1) (ν := ν + 1) (a := (μ - ν + 1) / 2 - 1)
    (b := (μ + ν + 1) / 2) (by ring) (by ring)]
  simp only [lommelSmallS_eq_lommelKernel]
  refine ((hasDerivAt_lommelKernel _ _ _ hz).const_mul _).congr_deriv ?_
  rw [two_cpow_mul_Gamma_eq h]
  ring

/-- The derivative identity
$`s'_{\mu,\nu}(z) = (\mu + \nu - 1) s_{\mu-1,\nu-1}(z) - (\nu/z) s_{\mu,\nu}(z)` of the Lommel
function on the slit plane, for $`\mu + \nu \ne 1` (Gradshteyn–Ryzhik 8.575). -/
theorem hasDerivAt_lommelSmallS' {μ ν : ℂ} (h : μ + ν ≠ 1) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelSmallS μ ν)
      ((μ + ν - 1) * lommelSmallS (μ - 1) (ν - 1) z - ν / z * lommelSmallS μ ν z) z := by
  have h' := hasDerivAt_lommelSmallS (ν := -ν) (by rwa [sub_neg_eq_add]) hz
  have hfun : lommelSmallS μ (-ν) = lommelSmallS μ ν := funext (lommelSmallS_neg μ ν)
  have hν : -ν + 1 = -(ν - 1) := by ring
  rw [hfun, hν, lommelSmallS_neg] at h'
  refine h'.congr_deriv ?_
  ring

/-- $`2 s'_{\mu,\nu}(z) = (\mu + \nu - 1) s_{\mu-1,\nu-1}(z) + (\mu - \nu - 1) s_{\mu-1,\nu+1}(z)`
on the slit plane, for $`\mu \pm \nu \ne 1` (Gradshteyn–Ryzhik 8.575). -/
theorem two_mul_deriv_lommelSmallS {μ ν : ℂ} (h₁ : μ + ν ≠ 1) (h₂ : μ - ν ≠ 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    2 * deriv (lommelSmallS μ ν) z =
      (μ + ν - 1) * lommelSmallS (μ - 1) (ν - 1) z +
        (μ - ν - 1) * lommelSmallS (μ - 1) (ν + 1) z := by
  linear_combination (hasDerivAt_lommelSmallS' h₁ hz).deriv +
    (hasDerivAt_lommelSmallS h₂ hz).deriv

/-- The three-term relation
$`2\nu s_{\mu,\nu}(z) = z ((\mu + \nu - 1) s_{\mu-1,\nu-1}(z) - (\mu - \nu - 1) s_{\mu-1,\nu+1}(z))`
on the slit plane, for $`\mu \pm \nu \ne 1` (Gradshteyn–Ryzhik 8.575, multiplied by {lean}`z`). -/
theorem two_mul_mul_lommelSmallS {μ ν : ℂ} (h₁ : μ + ν ≠ 1) (h₂ : μ - ν ≠ 1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    2 * ν * lommelSmallS μ ν z =
      z * ((μ + ν - 1) * lommelSmallS (μ - 1) (ν - 1) z -
        (μ - ν - 1) * lommelSmallS (μ - 1) (ν + 1) z) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have e := (hasDerivAt_lommelSmallS' h₁ hz).unique (hasDerivAt_lommelSmallS h₂ hz)
  field_simp at e
  linear_combination -e

/-- Lommel's recurrence in the first order (Gradshteyn–Ryzhik 8.575): at the regular parameters
$`\mu \pm \nu \notin \{-1, -3, -5, \ldots\}`,
$`s_{\mu+2,\nu}(z) = z^{\mu+1} - ((\mu + 1)^2 - \nu^2) s_{\mu,\nu}(z)` for $`z \ne 0`. -/
theorem lommelSmallS_add_two {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ≠ 0) :
    lommelSmallS (μ + 2) ν z = z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelSmallS μ ν z := by
  set a := (μ - ν + 1) / 2 with ha_def
  set b := (μ + ν + 1) / 2 with hb_def
  have ha : ∀ n : ℕ, a ≠ -n := fun n h => h₁ n (by linear_combination 2 * h)
  have hb : ∀ n : ℕ, b ≠ -n := fun n h => h₂ n (by linear_combination 2 * h)
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hb0 : b ≠ 0 := by simpa using hb 0
  have hGa := Gamma_ne_zero ha
  have hGb := Gamma_ne_zero hb
  have h2 : (2 : ℂ) ^ (μ + 1) = 2 ^ (μ - 1) * 4 := by
    have e : μ + 1 = μ - 1 + 2 := by ring
    rw [e, cpow_add _ _ two_ne_zero, cpow_two]
    norm_num
  have h2' : (2 : ℂ) ^ (μ + 2 - 1) = 2 ^ (μ - 1) * 4 := by
    rw [← h2, add_sub_assoc]
    norm_num
  have h2ne : (2 : ℂ) ^ (μ - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  have hpow : (z / 2) ^ (μ + 1) = z ^ (μ + 1) / (2 ^ (μ - 1) * 4) := by
    rw [← h2]
    simpa using TauCeti.div_ofReal_cpow (r := 2) zero_le_two z (μ + 1)
  have he : a + 1 + (b + 1) - 2 = μ + 1 := by rw [ha_def, hb_def]; ring
  have hμ : (μ + 1) ^ 2 - ν ^ 2 = 4 * a * b := by rw [ha_def, hb_def]; ring
  -- lowering both parameters of `L_{a+1,b+1}` expresses `L_{a,b}` through it
  have hL := lommelKernel_sub_one_sub_one (-1) (a + 1) (b + 1) hz
  rw [add_sub_cancel_right, add_sub_cancel_right, he, hpow, Gamma_add_one a ha0,
    Gamma_add_one b hb0] at hL
  rw [lommelSmallS_eq_mul_lommelKernel (μ := μ + 2) (a := a + 1) (b := b + 1)
      (by rw [ha_def]; ring) (by rw [hb_def]; ring),
    lommelSmallS_eq_mul_lommelKernel ha_def.symm hb_def.symm, h2', Gamma_add_one a ha0,
    Gamma_add_one b hb0, hL, hμ]
  field_simp
  ring

/-! ### Special cases -/

/-- The Struve function as a Lommel function (Gradshteyn–Ryzhik 8.573):
$`s_{\nu,\nu}(z) = 2^{\nu-1} \sqrt{\pi} \Gamma(\nu + \tfrac{1}{2}) \mathbf{H}_\nu(z)` for every
order {lean}`ν` and argument {lean}`z`. -/
theorem lommelSmallS_self (ν z : ℂ) :
    lommelSmallS ν ν z = 2 ^ (ν - 1) * √π * Gamma (ν + 1 / 2) * struveH ν z := by
  have h₁ : (ν + ν + 1) / 2 = ν + 1 / 2 := by ring
  have h₃ : (ν + ν + 3) / 2 = ν + 3 / 2 := by ring
  simp only [lommelSmallS_def, struveH_def, sub_self, zero_add]
  rw [h₁, h₃, Gamma_one_half_eq_sqrt]
  ring

/-- $`s_{1,0}(z) = 1 - J_0(z)` for every {lean}`z`: the Lommel function with forcing $`1` that
vanishes at the origin. -/
theorem lommelSmallS_one_zero (z : ℂ) : lommelSmallS 1 0 z = 1 - besselJ 0 z := by
  -- `𝐅₁₂(1, 1; x) = ₀F₁(; 1; x)`, since `Γ(1 + n) = n!`
  have hF : regularizedHGFun {1} {1, 1} = regularizedHGFun 0 {1} := by
    ext x
    refine (hasSum_regularizedHGFun (by simp) x).unique
      ((hasSum_regularizedHGFun (by simp) x).congr_fun fun n => ?_)
    rw [Multiset.insert_eq_cons, regularizedHGFunCoeff_one_pair,
      regularizedHGFunCoeff_zero_singleton, add_comm (1 : ℂ), Gamma_nat_eq_factorial, mul_inv]
  have h := regularizedHGFun_one_left_eq_inv_prod_add_mul (b := {1, 1}) (by simp) (-(z / 2) ^ 2)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Gamma_one, mul_one, inv_one] at h
  simp only [← Multiset.insert_eq_cons] at h
  rw [hF] at h
  rw [lommelSmallS_def, besselJ, cpow_zero, one_mul, zero_add, h]
  norm_num

end Complex
