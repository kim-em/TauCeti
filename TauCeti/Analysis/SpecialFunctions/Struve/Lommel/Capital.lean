/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
public import TauCeti.Analysis.SpecialFunctions.Struve.Lommel.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.DSlope.Analytic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.OnePair
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lommel function $`S_{\mu,\nu}`

The Lommel function $`S_{\mu,\nu}` is the solution of the inhomogeneous Bessel equation with power
forcing,

$`w'' + w'/z + (1 - \nu^2/z^2) w = z^{\mu-1}`

(DLMF 11.9.1), obtained from $`s_{\mu,\nu}` ({name}`Complex.lommelSmallS`) by adding a solution of
Bessel's equation (DLMF 11.9.5):

$`S_{\mu,\nu}(z) = s_{\mu,\nu}(z) + 2^{\mu-1} \Gamma(a) \Gamma(b) \left(\sin(\tfrac{1}{2}(\mu - \nu)\pi) J_\nu(z) - \cos(\tfrac{1}{2}(\mu - \nu)\pi) Y_\nu(z)\right)`,

with $`a = \tfrac{1}{2}(\mu - \nu + 1)` and $`b = \tfrac{1}{2}(\mu + \nu + 1)`. This formula is
{forward}`Complex.lommelCapitalSFormula`. At the exceptional parameters
$`\mu \pm \nu \in \{-1, -3, -5, \ldots\}`, where $`a` or $`b` is a pole of $`\Gamma`, the Lommel
function {forward}`Complex.lommelCapitalS` is defined as the limit of the formula in $`\mu`. For
$`z \ne 0` these singularities are removable; at $`z = 0`, where the formula may diverge, the value
at the exceptional parameters is unspecified.

## Main results

* {forward}`Complex.analyticAt_uncurry_lommelCapitalS`: $`S_{\mu,\nu}(z)` is jointly analytic in
  $`\mu` and in $`z` in the slit plane.
* {forward}`Complex.differentiable_lommelCapitalS`,
  {forward}`Complex.tendsto_lommelCapitalSFormula`: for $`z \ne 0`, $`\mu \mapsto S_{\mu,\nu}(z)` is
  entire, and it is the limit of the formula at every $`\mu`.
* {forward}`Complex.lommelCapitalS_neg`: the symmetry $`S_{\mu,-\nu} = S_{\mu,\nu}` (DLMF 11.9.6).
* {forward}`Complex.lommelCapitalS_ode`: Lommel's equation (DLMF 11.9.1), at all parameters, on the
  slit plane.
* {forward}`Complex.lommelCapitalS_add_two`:
  $`S_{\mu+2,\nu}(z) = z^{\mu+1} - ((\mu + 1)^2 - \nu^2) S_{\mu,\nu}(z)`, at all parameters, for
  $`z \ne 0` (Gradshteyn–Ryzhik 8.575).

## Proof outline

With the Lommel kernel $`L_{a,b}` ({name}`Complex.lommelKernel` at $`\sigma = -1`), the formula is
$`2^{\mu-1} \Gamma(a) \Gamma(b) N(a, b, z)` with the numerator
$`N(a, b, z) = L_{a,b}(z) - \cos(a\pi) J_{b-a}(z) - \sin(a\pi) Y_{b-a}(z)`. Throughout, $`z \ne 0`.
The numerator vanishes at $`a = -n`, where the series of $`L_{-n,b}` reduces to that of
$`(-1)^n J_{b+n}`, and it is symmetric in $`a` and $`b`, by the connection formulas
{name}`Complex.besselJ_neg_left` and {name}`Complex.besselY_neg_left`. So at every $`\mu_0` the
numerator vanishes to at least the order of the pole of $`\Gamma(a) \Gamma(b)`, and the formula is,
near $`\mu_0`, an analytic function times an iterated divided difference in $`\mu` of the numerator,
which is entire in $`\mu` and, for $`z` in the slit plane, jointly analytic in $`(\mu, z)` by
{name}`AnalyticAt.dslope_fst`. Lommel's equation (on the slit plane) and the recurrence hold at the
regular parameters by those of $`s_{\mu,\nu}`, $`J_{\nu}` and $`Y_{\nu}`, and extend to the
exceptional ones by continuity in $`\mu`.

The numerator and the extension by continuity are adapted from B. Braams,
[bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF),
{url}`https://github.com/bjbraams/lean-DLMF`, file DLMF/Struve/Lommel.lean (the source's numerator
definition, its parameter-limit lemma, its Lommel-equation lemma, its recurrence lemma for the shift
by two), with AI assistance (Claude); the joint analyticity replaces its locally uniform limits.

## References

* _NIST Digital Library of Mathematical Functions_, §11.9, {url}`https://dlmf.nist.gov/11.9`.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, 3rd ed., Springer, 1966, §3.10.1.
* I. S. Gradshteyn and I. M. Ryzhik, _Table of Integrals, Series, and Products_, 7th ed.,
  8.570–8.577.
-/

public section

noncomputable section

open Filter
open scoped Real Topology

namespace Complex

/-- The right side of DLMF 11.9.5,
$`s_{\mu,\nu}(z) + 2^{\mu-1} \Gamma(a) \Gamma(b) \left(\sin(\tfrac{1}{2}(\mu - \nu)\pi) J_\nu(z) - \cos(\tfrac{1}{2}(\mu - \nu)\pi) Y_\nu(z)\right)`
with $`a = \tfrac{1}{2}(\mu - \nu + 1)`, $`b = \tfrac{1}{2}(\mu + \nu + 1)`. It is the Lommel
function $`S_{\mu,\nu}` at the regular parameters $`\mu \pm \nu \notin \{-1, -3, -5, \ldots\}`. -/
def lommelCapitalSFormula (μ ν z : ℂ) : ℂ :=
  lommelSmallS μ ν z + 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
    (sin ((μ - ν) * π / 2) * besselJ ν z - cos ((μ - ν) * π / 2) * besselY ν z)

open scoped Classical in
/-- The Lommel function $`S_{\mu,\nu}(z)` (DLMF 11.9.5): the formula
{name}`Complex.lommelCapitalSFormula` at the regular parameters, and {name}`limUnder` of the formula
in {lean}`μ` at the exceptional parameters $`\mu \pm \nu \in \{-1, -3, -5, \ldots\}`. For $`z \ne 0`
this limit exists ({forward}`Complex.tendsto_lommelCapitalSFormula`); for $`z = 0` it may not, and
then the value, e.g. of {lean}`lommelCapitalS (-1) 0 0`, is unspecified. -/
def lommelCapitalS (μ ν z : ℂ) : ℂ :=
  if ∃ n : ℕ, μ - ν = -(2 * n + 1) ∨ μ + ν = -(2 * n + 1) then
    limUnder (𝓝[≠] μ) (fun μ' => lommelCapitalSFormula μ' ν z)
  else lommelCapitalSFormula μ ν z

/-- The defining formula {name}`Complex.lommelCapitalSFormula`. -/
theorem lommelCapitalSFormula_def (μ ν z : ℂ) :
    lommelCapitalSFormula μ ν z =
      lommelSmallS μ ν z + 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
        (sin ((μ - ν) * π / 2) * besselJ ν z - cos ((μ - ν) * π / 2) * besselY ν z) :=
  (rfl)

/-- At the regular parameters $`\mu \pm \nu \notin \{-1, -3, -5, \ldots\}`, the Lommel function
$`S_{\mu,\nu}` is given by the formula DLMF 11.9.5. -/
theorem lommelCapitalS_eq_lommelCapitalSFormula {μ ν : ℂ}
    (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) (z : ℂ) :
    lommelCapitalS μ ν z = lommelCapitalSFormula μ ν z := by
  have h : ¬∃ n : ℕ, μ - ν = -(2 * n + 1) ∨ μ + ν = -(2 * n + 1) := by
    rintro ⟨n, hn | hn⟩
    exacts [h₁ n hn, h₂ n hn]
  rw [lommelCapitalS, ite_eq_right h]

/-! ### The numerator -/

/-- The numerator $`N(a, b, z) = L_{a,b}(z) - \cos(a\pi) J_{b-a}(z) - \sin(a\pi) Y_{b-a}(z)` of the
formula, with the Lommel kernel $`L_{a,b}` at $`\sigma = -1`. -/
private def lommelNumerator (a b z : ℂ) : ℂ :=
  lommelKernel (-1) a b z - (cos (a * π) * besselJ (b - a) z + sin (a * π) * besselY (b - a) z)

/-- The formula as $`2^{\mu-1} \Gamma(a) \Gamma(b) N(a, b, z)`. -/
private theorem lommelCapitalSFormula_eq (μ ν z : ℂ) :
    lommelCapitalSFormula μ ν z = 2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) *
      Gamma ((μ + ν + 1) / 2) * lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z := by
  have hν : (μ + ν + 1) / 2 - (μ - ν + 1) / 2 = ν := by ring
  have he : (μ - ν + 1) / 2 * π = (μ - ν) * π / 2 + π / 2 := by ring
  have hab : (μ - ν + 1) / 2 + (μ + ν + 1) / 2 = μ + 1 := by ring
  have ha : (μ - ν + 1) / 2 + 1 = (μ - ν + 3) / 2 := by ring
  have hb : (μ + ν + 1) / 2 + 1 = (μ + ν + 3) / 2 := by ring
  rw [lommelCapitalSFormula, lommelNumerator, hν, he, cos_add_pi_div_two, sin_add_pi_div_two,
    lommelSmallS_def, lommelKernel_def, hab, ha, hb, neg_one_mul]
  ring

/-- For $`z \ne 0`, the numerator vanishes at $`a = -n`: the series of $`L_{-n,b}` is that of
$`(-1)^n J_{b+n}`. -/
private theorem lommelNumerator_neg_natCast (n : ℕ) (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    lommelNumerator (-n) b z = 0 := by
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h1 : -(n : ℂ) + 1 = 1 - n := by ring
  have h2 : b + 1 + n = b - -n + 1 := by ring
  have hp : (z / 2) ^ (b - -n) = (z / 2) ^ (-n + b) * (z / 2) ^ (2 * n) := by
    rw [← cpow_natCast, ← cpow_add _ _ hz2]
    congr 1
    push_cast
    ring
  have hc : cos (-(n : ℂ) * π) = (-1) ^ n := by
    have h := cos_int_mul_pi n
    push_cast at h
    rw [neg_mul, cos_neg, h, zpow_natCast]
  have hs : sin (-(n : ℂ) * π) = 0 := by rw [neg_mul, sin_neg, sin_nat_mul_pi, neg_zero]
  simp only [lommelNumerator, lommelKernel_def, h1, regularizedHGFun_one_pair_one_sub_natCast,
    h2, hc, hs, besselJ_def]
  rw [hp, neg_one_mul, neg_pow, pow_mul]
  ring

/-- The numerator is symmetric in its parameters, by the connection formulas for $`J_{-\nu}` and
$`Y_{-\nu}`. -/
private theorem lommelNumerator_comm (a b z : ℂ) :
    lommelNumerator a b z = lommelNumerator b a z := by
  have hs : sin (b * π) = sin (a * π + (b - a) * π) := by congr 1; ring
  have hc : cos (b * π) = cos (a * π + (b - a) * π) := by congr 1; ring
  rw [lommelNumerator, lommelNumerator, lommelKernel_comm, show a - b = -(b - a) by ring,
    besselJ_neg_left, besselY_neg_left, hs, hc, sin_add, cos_add]
  linear_combination (cos (a * π) * besselJ (b - a) z + sin (a * π) * besselY (b - a) z) *
    sin_sq_add_cos_sq ((b - a) * π)

/-- The symmetry $`S_{\mu,-\nu} = S_{\mu,\nu}` of the formula DLMF 11.9.5. -/
@[simp]
theorem lommelCapitalSFormula_neg (μ ν z : ℂ) :
    lommelCapitalSFormula μ (-ν) z = lommelCapitalSFormula μ ν z := by
  rw [lommelCapitalSFormula_eq, lommelCapitalSFormula_eq, sub_neg_eq_add, ← sub_eq_add_neg,
    lommelNumerator_comm]
  ring

/-- The symmetry $`S_{\mu,-\nu} = S_{\mu,\nu}` of the Lommel function (DLMF 11.9.6). -/
@[simp]
theorem lommelCapitalS_neg (μ ν z : ℂ) : lommelCapitalS μ (-ν) z = lommelCapitalS μ ν z := by
  unfold lommelCapitalS
  simp only [lommelCapitalSFormula_neg]
  split_ifs with h h' h'
  · rfl
  · refine absurd (h.imp fun n hn => ?_) h'
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at hn
    exact hn.symm
  · refine absurd (h'.imp fun n hn => ?_) h
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    exact hn.symm
  · rfl

/-! ### The order of the poles of $`\Gamma(a) \Gamma(b)` -/

open scoped Classical in
/-- Near any {lean}`μ₀`, $`1/\Gamma(\tfrac{1}{2}(\mu + c))` is $`(\mu - \mu_0)^m q(\mu)` with $`q`
analytic and nonzero at {lean}`μ₀`, where $`m = 1` if $`\tfrac{1}{2}(\mu_0 + c)` is a pole of
$`\Gamma` and $`m = 0` otherwise: the simple zeros of $`1/\Gamma`
({name}`Complex.analyticOrderAt_inv_Gamma_neg_nat`) at $`s = \tfrac{1}{2}(\mu + c)`.
-/
private theorem exists_inv_Gamma_eq_pow_mul (c μ₀ : ℂ) : ∃ q : ℂ → ℂ, AnalyticAt ℂ q μ₀ ∧
    q μ₀ ≠ 0 ∧ ∀ᶠ μ in 𝓝 μ₀, (Gamma ((μ + c) / 2))⁻¹ =
      (μ - μ₀) ^ (if ∃ n : ℕ, (μ₀ + c) / 2 = -n then 1 else 0) * q μ := by
  have ha : AnalyticAt ℂ (fun μ : ℂ => (μ + c) / 2) μ₀ :=
    (analyticAt_id.add analyticAt_const).div_const
  have hi := differentiable_one_div_Gamma.analyticAt ((μ₀ + c) / 2)
  split_ifs with h
  · obtain ⟨n, hn⟩ := h
    have hord : analyticOrderAt (fun s : ℂ => (Gamma s)⁻¹) ((μ₀ + c) / 2) = ↑(1 : ℕ) := by
      rw [hn, Nat.cast_one, analyticOrderAt_inv_Gamma_neg_nat]
    obtain ⟨q, hq, hq0, he⟩ := hi.analyticOrderAt_eq_natCast.mp hord
    refine ⟨fun μ => 2⁻¹ * q ((μ + c) / 2),
      analyticAt_const.mul (hq.comp (f := fun μ : ℂ => (μ + c) / 2) ha),
      mul_ne_zero (by norm_num) hq0, ?_⟩
    filter_upwards [ha.continuousAt.eventually he] with μ hμ
    simp only [pow_one, smul_eq_mul] at hμ ⊢
    rw [hμ]
    ring
  · simp only [not_exists] at h
    exact ⟨fun μ => (Gamma ((μ + c) / 2))⁻¹,
      hi.comp (f := fun μ : ℂ => (μ + c) / 2) ha, inv_ne_zero (Gamma_ne_zero h),
      Eventually.of_forall fun μ => by rw [pow_zero, one_mul]⟩

/-- $`\mu - \nu = -(2n + 1)` exactly when $`a = \tfrac{1}{2}(\mu - \nu + 1) = -n`, and
$`1/\Gamma(a)` vanishes there. -/
private theorem inv_Gamma_eq_zero_of_sub {μ ν : ℂ} {n : ℕ} (h : μ - ν = -(2 * n + 1)) :
    (Gamma ((μ + (1 - ν)) / 2))⁻¹ = 0 := by
  rw [show (μ + (1 - ν)) / 2 = -n by linear_combination h / 2, Gamma_neg_nat_eq_zero, inv_zero]

/-- $`\mu + \nu = -(2n + 1)` exactly when $`b = \tfrac{1}{2}(\mu + \nu + 1) = -n`, and
$`1/\Gamma(b)` vanishes there. -/
private theorem inv_Gamma_eq_zero_of_add {μ ν : ℂ} {n : ℕ} (h : μ + ν = -(2 * n + 1)) :
    (Gamma ((μ + (1 + ν)) / 2))⁻¹ = 0 := by
  rw [show (μ + (1 + ν)) / 2 = -n by linear_combination h / 2, Gamma_neg_nat_eq_zero, inv_zero]

/-- The exceptional parameters are isolated: near any {lean}`μ₀`, every $`\mu \ne \mu_0` is regular.
-/
private theorem eventually_regular (ν μ₀ : ℂ) : ∀ᶠ μ in 𝓝[≠] μ₀,
    (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ + ν ≠ -(2 * n + 1) := by
  obtain ⟨qA, hqA, hqA0, hA⟩ := exists_inv_Gamma_eq_pow_mul (1 - ν) μ₀
  obtain ⟨qB, hqB, hqB0, hB⟩ := exists_inv_Gamma_eq_pow_mul (1 + ν) μ₀
  filter_upwards [nhdsWithin_le_nhds (hqA.continuousAt.eventually_ne hqA0),
    nhdsWithin_le_nhds (hqB.continuousAt.eventually_ne hqB0), self_mem_nhdsWithin,
    nhdsWithin_le_nhds hA, nhdsWithin_le_nhds hB] with μ hμA hμB hμ ha hb
  have hx : ∀ m : ℕ, (μ - μ₀) ^ m ≠ 0 := fun m => pow_ne_zero _ (sub_ne_zero.2 hμ)
  refine ⟨fun n h => ?_, fun n h => ?_⟩
  · exact mul_ne_zero (hx _) hμA (ha.symm.trans (inv_Gamma_eq_zero_of_sub h))
  · exact mul_ne_zero (hx _) hμB (hb.symm.trans (inv_Gamma_eq_zero_of_add h))

/-! ### Joint analyticity of the divided differences of the numerator -/

/-- Along $`a = \tfrac{1}{2}(\mu - \nu + 1)`, $`b = \tfrac{1}{2}(\mu + \nu + 1)`, the numerator is
jointly analytic in $`\mu` and in $`z` in the slit plane. -/
private theorem analyticAt_lommelNumerator_path (ν : ℂ) {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ
      (fun q : ℂ × ℂ => lommelNumerator ((q.1 - ν + 1) / 2) ((q.1 + ν + 1) / 2) q.2) p := by
  have hν : ∀ μ : ℂ, (μ + ν + 1) / 2 - (μ - ν + 1) / 2 = ν := fun μ => by ring
  simp only [lommelNumerator, hν]
  have hfst : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p := analyticAt_fst
  have hL := (analyticAt_uncurry_lommelKernel (-1)
    (p := ((p.1 - ν + 1) / 2, (p.1 + ν + 1) / 2, p.2)) hp).comp
    (f := fun q : ℂ × ℂ => ((q.1 - ν + 1) / 2, (q.1 + ν + 1) / 2, q.2))
    ((((hfst.sub analyticAt_const).add analyticAt_const).div_const).prod
      ((((hfst.add analyticAt_const).add analyticAt_const).div_const).prod analyticAt_snd))
  have hc : AnalyticAt ℂ (fun q : ℂ × ℂ => cos ((q.1 - ν + 1) / 2 * π)) p :=
    (Differentiable.analyticAt (f := fun μ => cos ((μ - ν + 1) / 2 * π)) (by fun_prop) p.1).comp
      analyticAt_fst
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ => sin ((q.1 - ν + 1) / 2 * π)) p :=
    (Differentiable.analyticAt (f := fun μ => sin ((μ - ν + 1) / 2 * π)) (by fun_prop) p.1).comp
      analyticAt_fst
  exact hL.sub ((hc.mul ((analyticAt_besselJ ν hp).comp analyticAt_snd)).add
    (hs.mul ((analyticOnNhd_besselY ν p.2 hp).comp analyticAt_snd)))

/-- For fixed $`z \ne 0`, the numerator is differentiable in $`(a, b)`. -/
private theorem differentiable_lommelNumerator {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun q : ℂ × ℂ => lommelNumerator q.1 q.2 z := by
  have hL : Differentiable ℂ fun q : ℂ × ℂ => lommelKernel (-1) q.1 q.2 z := by
    simp only [lommelKernel_def]
    exact (Differentiable.const_cpow (by fun_prop) (Or.inl (div_ne_zero hz two_ne_zero))).mul
      fun q => ((analyticAt_fst.add analyticAt_const).regularizedHGFun_one_pair
        (analyticAt_snd.add analyticAt_const) analyticAt_const).differentiableAt
  have hJ : Differentiable ℂ fun q : ℂ × ℂ => besselJ (q.2 - q.1) z :=
    (differentiable_besselJ_left hz).comp (by fun_prop)
  have hY : Differentiable ℂ fun q : ℂ × ℂ => besselY (q.2 - q.1) z :=
    (differentiable_besselY_left hz).comp (by fun_prop)
  exact hL.sub ((Differentiable.mul (by fun_prop) hJ).add (Differentiable.mul (by fun_prop) hY))

/-- For $`z \ne 0`, the numerator vanishes when {lean}`a` or {lean}`b` is a pole of $`\Gamma`. -/
private theorem lommelNumerator_eq_zero {a b z : ℂ} (hz : z ≠ 0)
    (h : (∃ n : ℕ, a = -n) ∨ ∃ n : ℕ, b = -n) : lommelNumerator a b z = 0 := by
  rcases h with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact lommelNumerator_neg_natCast n b hz
  · rw [lommelNumerator_comm]
    exact lommelNumerator_neg_natCast n a hz

/-- If both $`a = \tfrac{1}{2}(\mu_0 - \nu + 1)` and $`b = \tfrac{1}{2}(\mu_0 + \nu + 1)` are poles
of $`\Gamma`, the numerator along the path
$`\mu \mapsto (\tfrac{1}{2}(\mu - \nu + 1), \tfrac{1}{2}(\mu + \nu + 1))` has zero derivative at
{lean}`μ₀`: its gradient vanishes. -/
private theorem deriv_lommelNumerator_path_eq_zero {ν μ₀ z : ℂ} (hz : z ≠ 0)
    (ha : ∃ n : ℕ, (μ₀ - ν + 1) / 2 = -n) (hb : ∃ n : ℕ, (μ₀ + ν + 1) / 2 = -n) :
    deriv (fun μ => lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z) μ₀ = 0 := by
  have h := (differentiable_lommelNumerator hz
    ((μ₀ - ν + 1) / 2, (μ₀ + ν + 1) / 2)).hasFDerivAt_zero_of_const_slices
      (.of_forall fun _ => lommelNumerator_eq_zero hz (Or.inr hb))
      (.of_forall fun _ => lommelNumerator_eq_zero hz (Or.inl ha))
  exact (h.comp_hasDerivAt μ₀
    (((((hasDerivAt_id' μ₀).sub_const ν).add_const 1).div_const 2).prodMk
      ((((hasDerivAt_id' μ₀).add_const ν).add_const 1).div_const 2))).deriv

open scoped Classical in
/-- Near {lean}`μ₀`, the numerator along $`a = \tfrac{1}{2}(\mu - \nu + 1)`,
$`b = \tfrac{1}{2}(\mu + \nu + 1)` is $`(\mu - \mu_0)^m D(\mu, z)` for $`z \ne 0`, with $`D` entire
in $`\mu` and jointly analytic for $`z` in the slit plane, where $`m` counts the parameters $`a`,
$`b` that are poles of $`\Gamma` at {lean}`μ₀`: an iterated divided difference in $`\mu`. -/
private theorem exists_lommelNumerator_eq_pow_mul (ν μ₀ : ℂ) : ∃ D : ℂ × ℂ → ℂ,
    (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
    (∀ z ≠ 0, Differentiable ℂ fun μ => D (μ, z)) ∧ ∀ μ, ∀ z ≠ 0,
      lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z =
        (μ - μ₀) ^ ((if ∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n then 1 else 0) +
          (if ∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n then 1 else 0)) * D (μ, z) := by
  rw [show μ₀ + (1 - ν) = μ₀ - ν + 1 by ring, show μ₀ + (1 + ν) = μ₀ + ν + 1 by ring]
  let F := fun q : ℂ × ℂ => lommelNumerator ((q.1 - ν + 1) / 2) ((q.1 + ν + 1) / 2) q.2
  have hFz (μ z : ℂ) : F (μ, z) = lommelNumerator ((μ - ν + 1) / 2) ((μ + ν + 1) / 2) z := rfl
  have hF (q : ℂ × ℂ) (hq : q.2 ∈ slitPlane) : AnalyticAt ℂ F q :=
    analyticAt_lommelNumerator_path ν hq
  have hFd (z : ℂ) (hz : z ≠ 0) : Differentiable ℂ fun μ => F (μ, z) :=
    (differentiable_lommelNumerator hz).comp (f := fun μ => ((μ - ν + 1) / 2, (μ + ν + 1) / 2))
      (by fun_prop)
  -- The divided difference in `μ` at `μ₀` preserves both properties, and divides out a zero.
  let Δ := fun (G : ℂ × ℂ → ℂ) (q : ℂ × ℂ) => dslope (fun w => G (w, q.2)) μ₀ q.1
  have hΔz (G : ℂ × ℂ → ℂ) (μ z : ℂ) : Δ G (μ, z) = dslope (fun w => G (w, z)) μ₀ μ := rfl
  have hΔ (G : ℂ × ℂ → ℂ) (hG : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ G q)
      (q : ℂ × ℂ) (hq : q.2 ∈ slitPlane) : AnalyticAt ℂ (Δ G) q := (hG q hq).dslope_fst (hG _ hq)
  have hΔd (G : ℂ × ℂ → ℂ) (hG : ∀ z ≠ 0, Differentiable ℂ fun μ => G (μ, z)) (z : ℂ)
      (hz : z ≠ 0) : Differentiable ℂ fun μ => Δ G (μ, z) :=
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 (hG z hz).differentiableOn)
  have hsl (G : ℂ × ℂ → ℂ) (z μ : ℂ) (h : G (μ₀, z) = 0) : G (μ, z) = (μ - μ₀) * Δ G (μ, z) := by
    simpa only [smul_eq_mul, h, sub_zero] using (sub_smul_dslope (fun w => G (w, z)) μ₀ μ).symm
  split_ifs with ha hb hb
  · refine ⟨Δ (Δ F), hΔ _ (hΔ F hF), hΔd _ (hΔd F hFd), fun μ z hz => ?_⟩
    have h₁ : Δ F (μ₀, z) = 0 := by
      rw [hΔz, dslope_same]
      exact deriv_lommelNumerator_path_eq_zero hz ha hb
    rw [← hFz μ z, hsl F z μ (lommelNumerator_eq_zero hz (Or.inl ha)), hsl _ z μ h₁]
    ring
  · refine ⟨Δ F, hΔ F hF, hΔd F hFd, fun μ z hz => ?_⟩
    rw [← hFz μ z, hsl F z μ (lommelNumerator_eq_zero hz (Or.inl ha)), add_zero, pow_one]
  · refine ⟨Δ F, hΔ F hF, hΔd F hFd, fun μ z hz => ?_⟩
    rw [← hFz μ z, hsl F z μ (lommelNumerator_eq_zero hz (Or.inr hb)), zero_add, pow_one]
  · exact ⟨F, hF, hFd, fun μ z _ => by rw [hFz, add_zero, pow_zero, one_mul]⟩

open scoped Classical in
/-- Near {lean}`μ₀`, the formula is $`H(\mu) D(\mu, z)` for $`z \ne 0`, with $`H` analytic at
{lean}`μ₀` and $`D` entire in $`\mu` and jointly analytic for $`z` in the slit plane, at every
$`\mu \ne \mu_0`, and also at {lean}`μ₀` itself when {lean}`μ₀` is regular. -/
private theorem exists_lommelCapitalSFormula_eq_mul (ν μ₀ : ℂ) :
    ∃ H : ℂ → ℂ, ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ H μ₀ ∧
      (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
      (∀ z ≠ 0, Differentiable ℂ fun μ => D (μ, z)) ∧
      ∀ᶠ μ in 𝓝 μ₀, (μ ≠ μ₀ ∨ (∀ n : ℕ, μ₀ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ₀ + ν ≠ -(2 * n + 1)) →
        ∀ z ≠ 0, lommelCapitalSFormula μ ν z = H μ * D (μ, z) := by
  obtain ⟨qA, hqA, hqA0, hA⟩ := exists_inv_Gamma_eq_pow_mul (1 - ν) μ₀
  obtain ⟨qB, hqB, hqB0, hB⟩ := exists_inv_Gamma_eq_pow_mul (1 + ν) μ₀
  obtain ⟨D, hD, hDd, hND⟩ := exists_lommelNumerator_eq_pow_mul ν μ₀
  refine ⟨fun μ => 2 ^ (μ - 1) * (qA μ * qB μ)⁻¹, D, ?_, hD, hDd, ?_⟩
  · exact (analyticAt_const.cpow (analyticAt_id.sub analyticAt_const) (by simp)).mul
      ((hqA.mul hqB).inv (mul_ne_zero hqA0 hqB0))
  filter_upwards [hA, hB] with μ ha hb hμ z hz
  set mA := if ∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n then 1 else 0
  set mB := if ∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n then 1 else 0
  have hx : (μ - μ₀) ^ mA * (μ - μ₀) ^ mB ≠ 0 := by
    rw [← pow_add]
    rcases hμ with hμ | ⟨h₁, h₂⟩
    · exact pow_ne_zero _ (sub_ne_zero.2 hμ)
    · have hnA : ¬∃ n : ℕ, (μ₀ + (1 - ν)) / 2 = -n :=
        fun ⟨n, hn⟩ => h₁ n (by linear_combination 2 * hn)
      have hnB : ¬∃ n : ℕ, (μ₀ + (1 + ν)) / 2 = -n :=
        fun ⟨n, hn⟩ => h₂ n (by linear_combination 2 * hn)
      simp [mA, mB, hnA, hnB]
  have hGA : Gamma ((μ - ν + 1) / 2) = ((μ - μ₀) ^ mA * qA μ)⁻¹ := by
    rw [← ha, inv_inv, show (μ + (1 - ν)) / 2 = (μ - ν + 1) / 2 by ring]
  have hGB : Gamma ((μ + ν + 1) / 2) = ((μ - μ₀) ^ mB * qB μ)⁻¹ := by
    rw [← hb, inv_inv, show (μ + (1 + ν)) / 2 = (μ + ν + 1) / 2 by ring]
  rw [lommelCapitalSFormula_eq, hGA, hGB, hND μ z hz, pow_add]
  calc _ = 2 ^ (μ - 1) * (qA μ * qB μ)⁻¹ * D (μ, z) *
        (((μ - μ₀) ^ mA * (μ - μ₀) ^ mB)⁻¹ * ((μ - μ₀) ^ mA * (μ - μ₀) ^ mB)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hx, mul_one]

/-! ### Holomorphy -/

/-- At every $`\mu` near {lean}`μ₀`, regular or exceptional, $`S_{\mu,\nu}(z)` is
$`H(\mu) D(\mu, z)` for $`z \ne 0`, with $`H` analytic at {lean}`μ₀` and $`D` entire in $`\mu` and
jointly analytic for $`z` in the slit plane. -/
private theorem exists_lommelCapitalS_eq_mul (ν μ₀ : ℂ) :
    ∃ H : ℂ → ℂ, ∃ D : ℂ × ℂ → ℂ, AnalyticAt ℂ H μ₀ ∧
      (∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ D q) ∧
      (∀ z ≠ 0, Differentiable ℂ fun μ => D (μ, z)) ∧
      ∀ᶠ μ in 𝓝 μ₀, ∀ z ≠ 0, lommelCapitalS μ ν z = H μ * D (μ, z) := by
  obtain ⟨H, D, hH, hD, hDd, hHD⟩ := exists_lommelCapitalSFormula_eq_mul ν μ₀
  refine ⟨H, D, hH, hD, hDd, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp (eventually_regular ν μ₀), hHD] with μ hμ he z hz
  by_cases hμ₀ : μ ≠ μ₀
  · obtain ⟨h₁, h₂⟩ := hμ hμ₀
    rw [lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂, he (Or.inl hμ₀) z hz]
  obtain rfl : μ = μ₀ := not_not.1 hμ₀
  by_cases hr : (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) ∧ ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)
  · rw [lommelCapitalS_eq_lommelCapitalSFormula hr.1 hr.2, he (Or.inr hr) z hz]
  have hex : ∃ n : ℕ, μ - ν = -(2 * n + 1) ∨ μ + ν = -(2 * n + 1) := by
    by_contra h
    exact hr ⟨fun n hn => h ⟨n, Or.inl hn⟩, fun n hn => h ⟨n, Or.inr hn⟩⟩
  have hc : ContinuousAt (fun μ => H μ * D (μ, z)) μ :=
    hH.continuousAt.mul (hDd z hz).continuous.continuousAt
  rw [lommelCapitalS, ite_eq_left hex]
  refine Tendsto.limUnder_eq ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [nhdsWithin_le_nhds hHD, self_mem_nhdsWithin] with μ' he' hμ'
  exact (he' (Or.inl hμ') z hz).symm

/-- The Lommel function $`S_{\mu,\nu}(z)` is jointly analytic in $`\mu` and in $`z` in the slit
plane. -/
theorem analyticAt_uncurry_lommelCapitalS (ν : ℂ) {p : ℂ × ℂ} (hp : p.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => lommelCapitalS q.1 ν q.2) p := by
  obtain ⟨H, D, hH, hD, -, hS⟩ := exists_lommelCapitalS_eq_mul ν p.1
  refine ((hH.comp analyticAt_fst).mul (hD p hp)).congr ?_
  filter_upwards [(continuous_snd.tendsto p).eventually (isOpen_slitPlane.mem_nhds hp),
    (continuous_fst.tendsto p).eventually hS] with q hq hq'
  exact (hq' q.2 (slitPlane_ne_zero hq)).symm

/-- $`\mu \mapsto S_{\mu,\nu}(z)` is entire, for $`z \ne 0`: the singularities of the formula at the
exceptional parameters are removable. -/
theorem differentiable_lommelCapitalS (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun μ => lommelCapitalS μ ν z := fun μ => by
  obtain ⟨H, D, hH, -, hDd, hS⟩ := exists_lommelCapitalS_eq_mul ν μ
  exact (hH.differentiableAt.mul (hDd z hz μ)).congr_of_eventuallyEq (hS.mono fun _ h => h z hz)

/-- The Lommel function $`S_{\mu,\nu}` is analytic on the slit plane. -/
theorem analyticAt_lommelCapitalS (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelCapitalS μ ν) z :=
  (analyticAt_uncurry_lommelCapitalS ν (p := (μ, z)) hz).curry_right

/-- For $`z \ne 0` and every {lean}`μ`, regular or exceptional, $`S_{\mu,\nu}(z)` is the limit of
the formula DLMF 11.9.5 at the nearby parameters. -/
theorem tendsto_lommelCapitalSFormula (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun μ' => lommelCapitalSFormula μ' ν z) (𝓝[≠] μ) (𝓝 (lommelCapitalS μ ν z)) :=
  (((differentiable_lommelCapitalS ν hz).continuous.tendsto μ).mono_left
    nhdsWithin_le_nhds).congr' ((eventually_regular ν μ).mono fun _ h =>
      lommelCapitalS_eq_lommelCapitalSFormula h.1 h.2 z)

/-! ### Lommel's equation and the recurrence -/

/-- A function continuous at {lean}`μ₀` that vanishes at the regular parameters vanishes at
{lean}`μ₀`. -/
private theorem eq_zero_of_regular {ν μ₀ : ℂ} {g : ℂ → ℂ} (hg : ContinuousAt g μ₀)
    (h : ∀ μ, (∀ n : ℕ, μ - ν ≠ -(2 * n + 1)) → (∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) → g μ = 0) :
    g μ₀ = 0 :=
  tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' ((eventually_regular ν μ₀).mono fun μ hμ => (h μ hμ.1 hμ.2).symm))

/-- Lommel's equation for the formula DLMF 11.9.5, at the regular parameters. -/
private theorem lommelCapitalSFormula_ode {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelCapitalSFormula μ ν) z + deriv (lommelCapitalSFormula μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalSFormula μ ν z = z ^ (μ - 1) := by
  have hz0 := slitPlane_ne_zero hz
  have hF : lommelCapitalSFormula μ ν = fun w => lommelSmallS μ ν w +
      2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) * sin ((μ - ν) * π / 2) *
        besselJ ν w +
      -(2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
        cos ((μ - ν) * π / 2)) * besselY ν w := by
    funext w
    rw [lommelCapitalSFormula]
    ring
  rw [hF, bessel_ode_lhs_add_const_mul
    (f := fun w => lommelSmallS μ ν w +
      2 ^ (μ - 1) * Gamma ((μ - ν + 1) / 2) * Gamma ((μ + ν + 1) / 2) *
        sin ((μ - ν) * π / 2) * besselJ ν w)
    ((analyticAt_lommelSmallS μ ν hz).add (analyticAt_const.mul (analyticAt_besselJ ν hz)))
    (analyticOnNhd_besselY ν z hz),
    bessel_ode_lhs_add_const_mul (analyticAt_lommelSmallS μ ν hz) (analyticAt_besselJ ν hz),
    lommelSmallS_ode h₁ h₂ hz, bessel_ode_div_sq hz0 (besselJ_ode ν hz),
    bessel_ode_div_sq hz0 (besselY_ode ν hz)]
  ring

/-- Lommel's equation (DLMF 11.9.1) for $`S_{\mu,\nu}`, at all parameters: on the slit plane,
$`S_{\mu,\nu}'' + S_{\mu,\nu}'/z + (1 - \nu^2/z^2) S_{\mu,\nu} = z^{\mu-1}`. -/
theorem lommelCapitalS_ode (μ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelCapitalS μ ν) z + deriv (lommelCapitalS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalS μ ν z = z ^ (μ - 1) := by
  set Φ := fun q : ℂ × ℂ => lommelCapitalS q.1 ν q.2
  set Φ₁ := fun q : ℂ × ℂ => fderiv ℂ Φ q (0, 1)
  set Φ₂ := fun q : ℂ × ℂ => fderiv ℂ Φ₁ q (0, 1)
  have hΦ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ q :=
    fun q hq => analyticAt_uncurry_lommelCapitalS ν hq
  have hΦ₁ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ₁ q := fun q hq =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hΦ q hq).fderiv
  have hΦ₂ : ∀ q : ℂ × ℂ, q.2 ∈ slitPlane → AnalyticAt ℂ Φ₂ q := fun q hq =>
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp (hΦ₁ q hq).fderiv
  have hd : ∀ μ, deriv (lommelCapitalS μ ν) =ᶠ[𝓝 z] fun w => Φ₁ (μ, w) := fun μ => by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (TauCeti.hasDerivAt_slice_right (hΦ (μ, w) hw).differentiableAt).deriv
  have hE : ∀ μ, deriv^[2] (lommelCapitalS μ ν) z + deriv (lommelCapitalS μ ν) z / z +
      (1 - ν ^ 2 / z ^ 2) * lommelCapitalS μ ν z =
        Φ₂ (μ, z) + Φ₁ (μ, z) / z + (1 - ν ^ 2 / z ^ 2) * Φ (μ, z) := fun μ => by
    rw [Function.iterate_succ_apply', Function.iterate_one, (hd μ).deriv_eq,
      (hd μ).self_of_nhds]
    rw [(TauCeti.hasDerivAt_slice_right (hΦ₁ (μ, z) hz).differentiableAt).deriv]
  rw [hE μ]
  refine sub_eq_zero.mp (eq_zero_of_regular (ν := ν)
    (g := fun μ => Φ₂ (μ, z) + Φ₁ (μ, z) / z + (1 - ν ^ 2 / z ^ 2) * Φ (μ, z) - z ^ (μ - 1))
    ?_ fun μ' h₁ h₂ => ?_)
  · exact ((((hΦ₂ (μ, z) hz).curry_left.continuousAt).add
      ((hΦ₁ (μ, z) hz).curry_left.continuousAt.div_const z)).add
      (continuousAt_const.mul (hΦ (μ, z) hz).curry_left.continuousAt)).sub
        ((continuous_id.sub continuous_const).const_cpow
          (Or.inl (slitPlane_ne_zero hz))).continuousAt
  · have hS : lommelCapitalS μ' ν = lommelCapitalSFormula μ' ν :=
      funext (lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂)
    rw [← hE μ', hS, lommelCapitalSFormula_ode h₁ h₂ hz, sub_self]

/-- Lommel's recurrence for the formula DLMF 11.9.5, at the regular parameters. -/
private theorem lommelCapitalSFormula_add_two {μ ν : ℂ} (h₁ : ∀ n : ℕ, μ - ν ≠ -(2 * n + 1))
    (h₂ : ∀ n : ℕ, μ + ν ≠ -(2 * n + 1)) {z : ℂ} (hz : z ≠ 0) :
    lommelCapitalSFormula (μ + 2) ν z =
      z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalSFormula μ ν z := by
  have ha : (μ - ν + 1) / 2 ≠ 0 := fun h => h₁ 0 (by push_cast; linear_combination 2 * h)
  have hb : (μ + ν + 1) / 2 ≠ 0 := fun h => h₂ 0 (by push_cast; linear_combination 2 * h)
  have hA : (μ + 2 - ν + 1) / 2 = (μ - ν + 1) / 2 + 1 := by ring
  have hB : (μ + 2 + ν + 1) / 2 = (μ + ν + 1) / 2 + 1 := by ring
  have he : (μ + 2 - ν) * π / 2 = (μ - ν) * π / 2 + π := by ring
  have h2 : (2 : ℂ) ^ (μ + 2 - 1) = 2 ^ (μ - 1) * 4 := by
    rw [show μ + 2 - 1 = μ - 1 + 2 by ring, cpow_add _ _ two_ne_zero, cpow_two]
    norm_num
  rw [lommelCapitalSFormula, lommelCapitalSFormula, lommelSmallS_add_two h₁ h₂ hz, hA, hB,
    Gamma_add_one _ ha, Gamma_add_one _ hb, he, sin_add_pi, cos_add_pi, h2]
  ring

/-- Lommel's recurrence in the first order (Gradshteyn–Ryzhik 8.575) for $`S_{\mu,\nu}`, at all
parameters: $`S_{\mu+2,\nu}(z) = z^{\mu+1} - ((\mu + 1)^2 - \nu^2) S_{\mu,\nu}(z)` for $`z \ne 0`.
-/
theorem lommelCapitalS_add_two (μ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    lommelCapitalS (μ + 2) ν z =
      z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ ν z := by
  have hS := (differentiable_lommelCapitalS ν hz).continuous
  refine sub_eq_zero.mp (eq_zero_of_regular (ν := ν) (g := fun μ => lommelCapitalS (μ + 2) ν z -
    (z ^ (μ + 1) - ((μ + 1) ^ 2 - ν ^ 2) * lommelCapitalS μ ν z)) ?_ fun μ' h₁ h₂ => ?_)
  · have h1 : Continuous fun μ : ℂ => μ + 1 := by fun_prop
    exact ((hS.comp (by fun_prop : Continuous fun μ : ℂ => μ + 2)).sub
      ((h1.const_cpow (Or.inl hz)).sub (((h1.pow 2).sub continuous_const).mul hS))).continuousAt
  · have h₁' : ∀ n : ℕ, μ' + 2 - ν ≠ -(2 * n + 1) :=
      fun n h => h₁ (n + 1) (by push_cast; linear_combination h)
    have h₂' : ∀ n : ℕ, μ' + 2 + ν ≠ -(2 * n + 1) :=
      fun n h => h₂ (n + 1) (by push_cast; linear_combination h)
    rw [lommelCapitalS_eq_lommelCapitalSFormula h₁' h₂',
      lommelCapitalS_eq_lommelCapitalSFormula h₁ h₂, lommelCapitalSFormula_add_two h₁ h₂ hz,
      sub_self]

end Complex
