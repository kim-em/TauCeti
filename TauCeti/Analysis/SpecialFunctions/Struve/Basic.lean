/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.OnePair
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# The Struve functions $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}`

The Struve function $`\mathbf{H}_{\nu}` and the modified Struve function $`\mathbf{L}_{\nu}` are the
particular solutions of the inhomogeneous Bessel equations

$`w'' + w'/z + (1 - \nu^2/z^2) w = (z/2)^{\nu-1} / (\sqrt{\pi} \Gamma(\nu + \tfrac{1}{2}))`,
$`w'' + w'/z - (1 + \nu^2/z^2) w = (z/2)^{\nu-1} / (\sqrt{\pi} \Gamma(\nu + \tfrac{1}{2}))`

given by power series. With the regularized hypergeometric function
$`\mathbf{F}_{12}(b_1, b_2; x) = \sum_k x^k / (\Gamma(b_1 + k) \Gamma(b_2 + k))`, that is
{lean}`fun b₁ b₂ x : ℂ => Complex.regularizedHGFun {1} {b₁, b₂} x`,
which is entire in $`x`, they are

$`\mathbf{H}_{\nu}(z) = (z/2)^{\nu+1} \mathbf{F}_{12}(3/2, \nu + 3/2; -(z/2)^2)`,
$`\mathbf{L}_{\nu}(z) = (z/2)^{\nu+1} \mathbf{F}_{12}(3/2, \nu + 3/2; (z/2)^2)`

(DLMF 11.2.1–11.2.2), with the principal power, so that they are holomorphic on the slit plane.
The reciprocal Gamma factors make the definitions valid for every complex order $`\nu`.

This file defines {forward}`Complex.struveH`, {forward}`Complex.struveL` and
{forward}`Complex.lommelKernel` and proves:

* the power series
  $`\mathbf{H}_{\nu}(z) = \sum_k (-1)^k (z/2)^{2k+\nu+1} / (\Gamma(k + 3/2) \Gamma(k + \nu + 3/2))`
  and the same without $`(-1)^k` for $`\mathbf{L}_{\nu}`, for $`z \ne 0`
  ({forward}`Complex.hasSum_struveH`, {forward}`Complex.hasSum_struveL`), and at order $`0` the
  series $`\mathbf{H}_0(z) = (2/\pi) \sum_k (-1)^k z^{2k+1} / ((2k + 1)!!)^2` and its
  $`\mathbf{L}_0` form for every $`z` (DLMF 11.2.3–11.2.4);
* holomorphy on the slit plane, and in the whole plane for the orders
  $`\nu \in \{-1, 0, 1, \ldots\}`;
* the behaviour at the origin: $`(z/2)^{-\nu-1} \mathbf{H}_{\nu}(z)` is the entire function
  $`\mathbf{F}_{12}(3/2, \nu + 3/2; -(z/2)^2)` for $`z \ne 0` ({forward}`Complex.struveH_div_cpow`),
  with limit $`(\Gamma(3/2) \Gamma(\nu + 3/2))^{-1}` at $`0`
  ({forward}`Complex.tendsto_struveH_div_cpow`), and $`\mathbf{H}_{\nu}(0) = 0` for $`\nu \ne -1` by
  the convention $`0^s = 0` ({forward}`Complex.struveH_zero_right`; a genuine limit for
  $`\operatorname{Re} \nu > -1` and for $`\nu \in \{-3/2, -5/2, \ldots\}`, and no finite limit for
  the other $`\nu` with $`\operatorname{Re} \nu \le -1`), while $`\mathbf{H}_{-1}(0) = 2/\pi`
  ({forward}`Complex.struveH_neg_one_zero_right`), and the same for $`\mathbf{L}_{\nu}`;
* {forward}`Complex.cpow_neg_mul_struveH`, {forward}`Complex.cpow_neg_mul_struveL`: entire
  expressions for the products $`z^{-\nu} \mathbf{H}_{\nu}(z)` and $`z^{-\nu} \mathbf{L}_{\nu}(z)`,
  including at zero, and {forward}`Complex.cpow_neg_mul_struveH_add_one`,
  {forward}`Complex.cpow_neg_mul_struveL_add_one`: the same for $`z^{-\nu} \mathbf{H}_{\nu+1}(z)`
  and $`z^{-\nu} \mathbf{L}_{\nu+1}(z)`;
* the rotation $`\mathbf{L}_{\nu}(z) = -i e^{-i\nu\pi/2} \mathbf{H}_{\nu}(iz)` where
  $`ph(iz) = ph z + \pi/2` ({forward}`Complex.struveL_eq_mul_struveH_I_mul`), and the reality of
  $`\mathbf{H}_{\nu}(x)` and $`\mathbf{L}_{\nu}(x)` for real $`\nu` and $`x \ge 0`;
* the derivative formulas $`\mathbf{H}_{\nu}' = \mathbf{H}_{\nu-1} - (\nu/z) \mathbf{H}_{\nu}` and
  $`\mathbf{H}_{\nu}' = (\nu/z) \mathbf{H}_{\nu} - \mathbf{H}_{\nu+1} + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`,
  and their $`\mathbf{L}_{\nu}` forms, on the slit plane (DLMF 11.4.27–11.4.30, with the products
  differentiated out; the second also as {forward}`Complex.deriv_struveH`,
  {forward}`Complex.deriv_struveL`), and the recurrences that follow from them (DLMF
  11.4.23–11.4.26), such as
  $`\mathbf{H}_{\nu-1} + \mathbf{H}_{\nu+1} = (2\nu/z) \mathbf{H}_{\nu} + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`;
* Struve's equation and the modified Struve equation (DLMF §11.2(ii)) on the slit plane
  ({forward}`Complex.struveH_ode`, {forward}`Complex.struveL_ode`).
* the Lommel kernel $`(z/2)^{a+b} \mathbf{F}_{12}(a + 1, b + 1; \sigma (z/2)^2)` shared with the
  Lommel functions: its holomorphy, also jointly in its parameters and argument
  ({forward}`Complex.analyticAt_uncurry_lommelKernel`), derivatives and inhomogeneous Bessel
  equation ({forward}`Complex.lommelKernel_ode`).

The derivative formulas come from the Lommel kernel
$`L_{a,b}(z) = (z/2)^{a+b} \mathbf{F}_{12}(a + 1, b + 1; \sigma (z/2)^2)`
({forward}`Complex.lommelKernel`), which is $`\mathbf{H}_{\nu}` ($`\sigma = -1`) and
$`\mathbf{L}_{\nu}` ($`\sigma = 1`) at $`a = \tfrac{1}{2}`, $`b = \nu + \tfrac{1}{2}`. Its
derivative lowers either parameter ({forward}`Complex.hasDerivAt_lommelKernel`,
{forward}`Complex.hasDerivAt_lommelKernel'`), by the lowering relation of the regularized
hypergeometric series in a lower parameter
({name}`Complex.sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right`), and lowering both
parameters splits off the forcing term ({forward}`Complex.lommelKernel_sub_one_sub_one`), by the
shift of both lower parameters ({name}`Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`).
Together they give the inhomogeneous Bessel equation of the kernel
({forward}`Complex.lommelKernel_ode`), as Bessel's equation follows from DLMF 10.6.2; the same
kernel at general $`a`, $`b` gives the Lommel functions of
{module -checked}`TauCeti.Analysis.SpecialFunctions.Struve.Lommel.Basic`.

## References

* Prior formalization: [lean-DLMF](https://github.com/bjbraams/lean-DLMF), by Bastiaan J. Braams,
  commit [28bd799902e10f02828e7b59a27fb5d6f5b23c14][leanDLMF-28bd799],
  [DLMF/Struve/SeriesAndEquations.lean][SeriesAndEquations] and
  [DLMF/Struve/Basic/Functions.lean][Functions]. The value-at-zero and reality results here build on
  the author's Struve definitions and series formalization, with AI assistance (Claude).
* _NIST Digital Library of Mathematical Functions_, §§11.2 and 11.4,
  {url}`https://dlmf.nist.gov/11.2`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Ch. 7 §15.1.
* I. S. Gradshteyn and I. M. Ryzhik, _Table of Integrals, Series, and Products_, 7th ed.,
  8.550 and 8.553–8.555.

[leanDLMF-28bd799]: https://github.com/bjbraams/lean-DLMF/tree/28bd799902e10f02828e7b59a27fb5d6f5b23c14
[SeriesAndEquations]: https://github.com/bjbraams/lean-DLMF/blob/28bd799902e10f02828e7b59a27fb5d6f5b23c14/DLMF/Struve/SeriesAndEquations.lean
[Functions]: https://github.com/bjbraams/lean-DLMF/blob/28bd799902e10f02828e7b59a27fb5d6f5b23c14/DLMF/Struve/Basic/Functions.lean
-/

public section

noncomputable section

open scoped Nat Real Topology

namespace Complex

/-- The Struve function
$`\mathbf{H}_{\nu}(z) = (z/2)^{\nu+1} \mathbf{F}_{12}(3/2, \nu + 3/2; -(z/2)^2)` (DLMF 11.2.1), with
$`\mathbf{F}_{12}` the function
{lean}`fun b₁ b₂ x : ℂ => Complex.regularizedHGFun {1} {b₁, b₂} x`. -/
def struveH (ν z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z / 2) ^ 2)

/-- The modified Struve function
$`\mathbf{L}_{\nu}(z) = (z/2)^{\nu+1} \mathbf{F}_{12}(3/2, \nu + 3/2; (z/2)^2)` (DLMF 11.2.2), with
$`\mathbf{F}_{12}` the function
{lean}`fun b₁ b₂ x : ℂ => Complex.regularizedHGFun {1} {b₁, b₂} x`. -/
def struveL (ν z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} ((z / 2) ^ 2)

/-- The defining formula of the Struve function. -/
theorem struveH_def (ν z : ℂ) :
    struveH ν z = (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z / 2) ^ 2) :=
  (rfl)

/-- The defining formula of the modified Struve function. -/
theorem struveL_def (ν z : ℂ) :
    struveL ν z = (z / 2) ^ (ν + 1) * regularizedHGFun {1} {3 / 2, ν + 3 / 2} ((z / 2) ^ 2) :=
  (rfl)

/-! ### The Lommel kernel $`(z/2)^{a+b} \mathbf{F}_{12}(a + 1, b + 1; \sigma (z/2)^2)` -/

/-- The Lommel kernel $`(z/2)^{a+b} \mathbf{F}_{12}(a + 1, b + 1; \sigma (z/2)^2)`, with
$`\mathbf{F}_{12}` the function {lean}`fun b₁ b₂ x : ℂ => Complex.regularizedHGFun {1} {b₁, b₂} x`
and the principal power. At
$`a = \tfrac{1}{2}`, $`b = \nu + \tfrac{1}{2}` it is $`\mathbf{H}_{\nu}` for $`\sigma = -1` and
$`\mathbf{L}_{\nu}` for $`\sigma = 1`. At $`\sigma = -1`, the Lommel function $`s_{\mu,\nu}` is
$`2^{\mu-1} \Gamma(a) \Gamma(b)` times it, for $`a = \tfrac{1}{2}(\mu - \nu + 1)` and
$`b = \tfrac{1}{2}(\mu + \nu + 1)`; this normalization is $`0` when {lean}`a` or {lean}`b` is a pole
of $`\Gamma`, and then $`s_{\mu,\nu}` vanishes identically. -/
def lommelKernel (σ a b z : ℂ) : ℂ :=
  (z / 2) ^ (a + b) * regularizedHGFun {1} {a + 1, b + 1} (σ * (z / 2) ^ 2)

/-- The defining formula of the Lommel kernel. -/
theorem lommelKernel_def (σ a b z : ℂ) :
    lommelKernel σ a b z =
      (z / 2) ^ (a + b) * regularizedHGFun {1} {a + 1, b + 1} (σ * (z / 2) ^ 2) :=
  (rfl)

/-- The Lommel kernel is symmetric in its two parameters. -/
theorem lommelKernel_comm (σ a b : ℂ) : lommelKernel σ a b = lommelKernel σ b a := by
  ext z
  rw [lommelKernel_def, lommelKernel_def, add_comm a b, Multiset.pair_comm]

private theorem card_le_pair (b₁ b₂ : ℂ) :
    Multiset.card ({1} : Multiset ℂ) ≤ Multiset.card ({b₁, b₂} : Multiset ℂ) := by
  simp

/-- The Lommel kernel is analytic on the slit plane. -/
theorem analyticAt_lommelKernel (σ a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ (lommelKernel σ a b) z := by
  have hF : AnalyticAt ℂ
      (fun w => regularizedHGFun {1} {a + 1, b + 1} (σ * (w / 2) ^ 2)) z :=
    (analyticAt_regularizedHGFun_of_card_le (card_le_pair _ _) _).comp (by fun_prop)
  have hp : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ (a + b)) z := by
    fun_prop (disch := exact TauCeti.div_ofReal_mem_slitPlane hz two_pos)
  exact hp.mul hF

/-- The Lommel kernel $`L_{a,b}(z)` is jointly analytic in its parameters $`a`, $`b` and its
argument $`z`, for $`z` in the slit plane. -/
theorem analyticAt_uncurry_lommelKernel (σ : ℂ) {p : ℂ × ℂ × ℂ} (hp : p.2.2 ∈ slitPlane) :
    AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => lommelKernel σ q.1 q.2.1 q.2.2) p := by
  have h2 : p.2.2 / 2 ∈ slitPlane := by simpa using TauCeti.div_ofReal_mem_slitPlane hp two_pos
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.1) p := analyticAt_fst
  have hb : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.1) p := analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℂ (fun q : ℂ × ℂ × ℂ => q.2.2) p := analyticAt_snd.comp analyticAt_snd
  simp only [lommelKernel_def]
  exact (hz.div_const.cpow (ha.add hb) h2).mul
    ((ha.add analyticAt_const).regularizedHGFun_one_pair (hb.add analyticAt_const)
      (analyticAt_const.mul (hz.div_const.pow 2)))

/-- The derivative of the Lommel kernel lowers {lean}`a`: on the slit plane,
$`L_{a,b}'(z) = ((b - a)/z) L_{a,b}(z) + L_{a-1,b}(z)`. -/
theorem hasDerivAt_lommelKernel (σ a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelKernel σ a b)
      ((b - a) / z * lommelKernel σ a b z + lommelKernel σ (a - 1) b z) z := by
  have hs : z / 2 ∈ slitPlane := TauCeti.div_ofReal_mem_slitPlane hz two_pos
  have hs0 : z / 2 ≠ 0 := slitPlane_ne_zero hs
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) z := (hasDerivAt_id' z).div_const 2
  have hpow : HasDerivAt (fun w : ℂ => (w / 2) ^ (a + b))
      ((a + b) * (z / 2) ^ (a + b - 1) * (1 / 2)) z := hd.cpow_const hs
  have hx : HasDerivAt (fun w : ℂ => σ * (w / 2) ^ 2) (σ * (2 * (z / 2) ^ 1 * (1 / 2))) z :=
    (hd.pow 2).const_mul σ
  have hF : HasDerivAt (fun w => regularizedHGFun {1} {a + 1, b + 1} (σ * (w / 2) ^ 2))
      (deriv (regularizedHGFun {1} {a + 1, b + 1}) (σ * (z / 2) ^ 2) *
        (σ * (2 * (z / 2) ^ 1 * (1 / 2)))) z :=
    ((differentiable_regularizedHGFun_of_card_le (card_le_pair _ _) _).hasDerivAt).comp z hx
  refine (hpow.mul hF).congr_deriv ?_
  -- the lowering relation `a 𝐅(a + 1, b + 1; x) + x 𝐅′(a + 1, b + 1; x) = 𝐅(a, b + 1; x)`
  have h := sub_one_mul_regularizedHGFun_add_mul_deriv_of_mem_right (card_le_pair (a + 1) (b + 1))
    (Multiset.mem_cons_self (a + 1) {b + 1}) (σ * (z / 2) ^ 2)
  rw [Multiset.insert_eq_cons, Multiset.erase_cons_head, add_sub_cancel_right] at h
  simp only [← Multiset.insert_eq_cons] at h
  have he : a - 1 + b = a + b - 1 := by ring
  have hp : (z / 2) ^ (a + b) = (z / 2) ^ (a + b - 1) * (z / 2) := by
    rw [← TauCeti.cpow_add_one_of_ne_zero hs0, sub_add_cancel]
  rw [lommelKernel_def, lommelKernel_def, sub_add_cancel, he, hp, ← h]
  field_simp
  ring

/-- The derivative of the Lommel kernel lowers {lean}`b`: on the slit plane,
$`L_{a,b}'(z) = ((a - b)/z) L_{a,b}(z) + L_{a,b-1}(z)`. -/
theorem hasDerivAt_lommelKernel' (σ a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (lommelKernel σ a b)
      ((a - b) / z * lommelKernel σ a b z + lommelKernel σ a (b - 1) z) z := by
  rw [lommelKernel_comm σ a b, lommelKernel_comm σ a (b - 1)]
  exact hasDerivAt_lommelKernel σ b a hz

/-- Lowering both parameters of the Lommel kernel, for $`z \ne 0`:
$`L_{a-1,b-1}(z) = (z/2)^{a+b-2} (\Gamma(a) \Gamma(b))^{-1} + \sigma L_{a,b}(z)`. -/
theorem lommelKernel_sub_one_sub_one (σ a b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    lommelKernel σ (a - 1) (b - 1) z =
      (z / 2) ^ (a + b - 2) * ((Gamma a)⁻¹ * (Gamma b)⁻¹) + σ * lommelKernel σ a b z := by
  have hs0 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have h := regularizedHGFun_one_left_eq_inv_prod_add_mul (b := {a, b}) (by simp)
    (σ * (z / 2) ^ 2)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, mul_inv] at h
  simp only [← Multiset.insert_eq_cons] at h
  have hp : (z / 2) ^ (a + b) = (z / 2) ^ (a + b - 2) * (z / 2) ^ 2 := by
    rw [pow_two, ← mul_assoc, ← TauCeti.cpow_add_one_of_ne_zero hs0,
      ← TauCeti.cpow_add_one_of_ne_zero hs0]
    ring_nf
  have he : a - 1 + (b - 1) = a + b - 2 := by ring
  rw [lommelKernel_def, lommelKernel_def, sub_add_cancel, sub_add_cancel, h, he, hp]
  ring

/-- The inhomogeneous Bessel equation of the Lommel kernel: on the slit plane,
$`L'' + L'/z - (\sigma + (b - a)^2/z^2) L = (z/2)^{a+b-2} (\Gamma(a) \Gamma(b))^{-1}`. -/
theorem lommelKernel_ode (σ a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (lommelKernel σ a b) z + deriv (lommelKernel σ a b) z / z -
      (σ + (b - a) ^ 2 / z ^ 2) * lommelKernel σ a b z =
        (z / 2) ^ (a + b - 2) * ((Gamma a)⁻¹ * (Gamma b)⁻¹) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hd : deriv (lommelKernel σ a b) =ᶠ[𝓝 z] fun w =>
      (b - a) / w * lommelKernel σ a b w + lommelKernel σ (a - 1) b w := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (hasDerivAt_lommelKernel σ a b hw).deriv
  have h2 : HasDerivAt
      (fun w => (b - a) / w * lommelKernel σ a b w + lommelKernel σ (a - 1) b w)
      ((0 * z - (b - a) * 1) / z ^ 2 * lommelKernel σ a b z +
        (b - a) / z * ((b - a) / z * lommelKernel σ a b z + lommelKernel σ (a - 1) b z) +
        ((a - 1 - b) / z * lommelKernel σ (a - 1) b z + lommelKernel σ (a - 1) (b - 1) z)) z :=
    (((hasDerivAt_const z (b - a)).div (hasDerivAt_id' z) hz0).mul
      (hasDerivAt_lommelKernel σ a b hz)).add (hasDerivAt_lommelKernel' σ (a - 1) b hz)
  rw [Function.iterate_succ_apply', Function.iterate_one, hd.deriv_eq, h2.deriv,
    (hasDerivAt_lommelKernel σ a b hz).deriv, lommelKernel_sub_one_sub_one σ a b hz0]
  field_simp
  ring

/-! ### The series $`\mathbf{F}_{12}(3/2, \nu + 3/2; x)` -/

/-- The series `𝐅₁₂(3/2, ν + 3/2; ·)` behind both Struve functions. -/
local notation "𝐅" ν => regularizedHGFun {1} {3 / 2, ν + 3 / 2}

private theorem card_le_struve (ν : ℂ) :
    Multiset.card ({1} : Multiset ℂ) ≤ Multiset.card ({3 / 2, ν + 3 / 2} : Multiset ℂ) := by
  simp

private theorem hasSum_struveSeries (ν x : ℂ) :
    HasSum (fun k : ℕ => (Gamma (3 / 2 + k))⁻¹ * (Gamma (ν + 3 / 2 + k))⁻¹ * x ^ k)
      ((𝐅 ν) x) := by
  simpa using hasSum_regularizedHGFun (card_le_struve ν) x

private theorem differentiable_struveSeries (ν : ℂ) : Differentiable ℂ (𝐅 ν) :=
  differentiable_regularizedHGFun_of_card_le (card_le_struve ν)

/-! ### The common shape of $`\mathbf{H}_{\nu}` and $`\mathbf{L}_{\nu}` -/

/-- The function $`(z/2)^{\nu+1} \mathbf{F}_{12}(3/2, \nu + 3/2; \sigma (z/2)^2)`, which is
$`\mathbf{H}_{\nu}` at $`\sigma = -1` and $`\mathbf{L}_{\nu}` at $`\sigma = 1`. -/
private def struveAux (σ ν z : ℂ) : ℂ := (z / 2) ^ (ν + 1) * (𝐅 ν) (σ * (z / 2) ^ 2)

private theorem struveH_eq_struveAux : struveH = struveAux (-1) := by
  ext ν z
  rw [struveH_def, struveAux, neg_one_mul]

private theorem struveL_eq_struveAux : struveL = struveAux 1 := by
  ext ν z
  rw [struveL_def, struveAux, one_mul]

/-- $`w_{\nu}` is the Lommel kernel at $`a = \tfrac{1}{2}`, $`b = \nu + \tfrac{1}{2}`. -/
private theorem struveAux_eq_lommelKernel (σ ν : ℂ) :
    struveAux σ ν = lommelKernel σ (1 / 2) (ν + 1 / 2) := by
  ext z
  have e₁ : 1 / 2 + (ν + 1 / 2) = ν + 1 := by ring
  have e₂ : (1 / 2 : ℂ) + 1 = 3 / 2 := by norm_num
  have e₃ : ν + 1 / 2 + 1 = ν + 3 / 2 := by ring
  rw [struveAux, lommelKernel_def, e₁, e₂, e₃]

/-- The first derivative formula: $`w_{\nu}'(z) = w_{\nu-1}(z) - (\nu/z) w_{\nu}(z)`, lowering
$`b = \nu + \tfrac{1}{2}` in the Lommel kernel. -/
private theorem hasDerivAt_struveAux' (σ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveAux σ ν) (struveAux σ (ν - 1) z - ν / z * struveAux σ ν z) z := by
  have e : ν - 1 + 1 / 2 = ν + 1 / 2 - 1 := by ring
  simp only [struveAux_eq_lommelKernel, e]
  refine (hasDerivAt_lommelKernel' σ (1 / 2) (ν + 1 / 2) hz).congr_deriv ?_
  ring

/-- The second derivative formula:
$`w_{\nu}'(z) = (\nu/z) w_{\nu}(z) + \sigma w_{\nu+1}(z) + (z/2)^{\nu} (\Gamma(\tfrac{1}{2}) \Gamma(\nu + 3/2))^{-1}`,
lowering $`a = \tfrac{1}{2}` in the Lommel kernel and then raising both parameters. -/
private theorem hasDerivAt_struveAux (σ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveAux σ ν) (ν / z * struveAux σ ν z + σ * struveAux σ (ν + 1) z +
      (z / 2) ^ ν * ((Gamma (1 / 2))⁻¹ * (Gamma (ν + 3 / 2))⁻¹)) z := by
  have h := lommelKernel_sub_one_sub_one σ (1 / 2) (ν + 3 / 2) (slitPlane_ne_zero hz)
  have e₁ : ν + 3 / 2 - 1 = ν + 1 / 2 := by ring
  have e₂ : 1 / 2 + (ν + 3 / 2) - 2 = ν := by ring
  have e₃ : ν + 1 + 1 / 2 = ν + 3 / 2 := by ring
  rw [e₁, e₂] at h
  simp only [struveAux_eq_lommelKernel, e₃]
  refine (hasDerivAt_lommelKernel σ (1 / 2) (ν + 1 / 2) hz).congr_deriv ?_
  rw [h]
  ring

/-- The inhomogeneous Bessel equation of $`w_{\nu} = (z/2)^{\nu+1} F_{\nu}(\sigma (z/2)^2)`. -/
private theorem struveAux_ode (σ ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveAux σ ν) z + deriv (struveAux σ ν) z / z -
      (σ + ν ^ 2 / z ^ 2) * struveAux σ ν z =
        (z / 2) ^ (ν - 1) * ((Gamma (1 / 2))⁻¹ * (Gamma (ν + 1 / 2))⁻¹) := by
  have h := lommelKernel_ode σ (1 / 2) (ν + 1 / 2) hz
  have e₁ : ν + 1 / 2 - 1 / 2 = ν := by ring
  have e₂ : 1 / 2 + (ν + 1 / 2) - 2 = ν - 1 := by ring
  rw [e₁, e₂] at h
  rw [struveAux_eq_lommelKernel, h]

/-! ### The power series -/

/-- $`(z/2)^{\nu+1} (\sigma (z/2)^2)^k = \sigma^k (z/2)^{2k+\nu+1}` for $`z \ne 0`. -/
private theorem cpow_add_one_mul_pow {z : ℂ} (hz : z ≠ 0) (σ ν : ℂ) (k : ℕ) :
    (z / 2) ^ (ν + 1) * (σ * (z / 2) ^ 2) ^ k = σ ^ k * (z / 2) ^ (2 * k + ν + 1) := by
  have hs0 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  rw [show 2 * (k : ℂ) + ν + 1 = ((2 * k : ℕ) : ℂ) + (ν + 1) by push_cast; ring,
    cpow_add (((2 * k : ℕ) : ℂ)) (ν + 1) hs0, cpow_natCast, mul_pow, ← pow_mul]
  ring

private theorem hasSum_struveAux {z : ℂ} (hz : z ≠ 0) (σ ν : ℂ) :
    HasSum (fun k : ℕ => σ ^ k * (z / 2) ^ (2 * k + ν + 1) /
      (Gamma (k + 3 / 2) * Gamma (k + ν + 3 / 2))) (struveAux σ ν z) := by
  refine ((hasSum_struveSeries ν (σ * (z / 2) ^ 2)).mul_left ((z / 2) ^ (ν + 1))).congr_fun
    fun k => ?_
  rw [← cpow_add_one_mul_pow hz, show (k : ℂ) + 3 / 2 = 3 / 2 + k by ring,
    show (k : ℂ) + ν + 3 / 2 = ν + 3 / 2 + k by ring]
  ring

/-- The power series of the Struve function (DLMF 11.2.1):
$`\mathbf{H}_{\nu}(z) = \sum_k (-1)^k (z/2)^{2k+\nu+1} / (\Gamma(k + 3/2) \Gamma(k + \nu + 3/2))`
for $`z \ne 0`, with the principal power $`(z/2)^{2k+\nu+1}`. -/
theorem hasSum_struveH (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k + ν + 1) /
      (Gamma (k + 3 / 2) * Gamma (k + ν + 3 / 2))) (struveH ν z) := by
  rw [struveH_eq_struveAux]
  exact hasSum_struveAux hz (-1) ν

/-- The power series of the modified Struve function (DLMF 11.2.2):
$`\mathbf{L}_{\nu}(z) = \sum_k (z/2)^{2k+\nu+1} / (\Gamma(k + 3/2) \Gamma(k + \nu + 3/2))` for
$`z \ne 0`, with the principal power $`(z/2)^{2k+\nu+1}`. -/
theorem hasSum_struveL (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (z / 2) ^ (2 * k + ν + 1) /
      (Gamma (k + 3 / 2) * Gamma (k + ν + 3 / 2))) (struveL ν z) := by
  rw [struveL_eq_struveAux]
  simpa using hasSum_struveAux hz 1 ν

private theorem hasSum_struveAux_zero (σ z : ℂ) :
    HasSum (fun k : ℕ => 2 / π * (σ ^ k * z ^ (2 * k + 1) / ((2 * k + 1 : ℕ)‼ : ℂ) ^ 2))
      (struveAux σ 0 z) := by
  rw [struveAux, zero_add, cpow_one]
  refine ((hasSum_struveSeries 0 (σ * (z / 2) ^ 2)).mul_left (z / 2)).congr_fun fun k => ?_
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hd : ((2 * k + 1 : ℕ)‼ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hsq : (√π : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hΓ : Gamma (3 / 2 + k) = (2 * k + 1 : ℕ)‼ * √π / 2 ^ (k + 1) := by
    rw [show (3 / 2 : ℂ) + k = k + 1 + 1 / 2 by ring]
    exact Gamma_natCast_add_one_add_half k
  have hx : (σ * (z / 2) ^ 2) ^ k = σ ^ k * z ^ (2 * k) / (2 ^ k) ^ 2 := by
    simp only [mul_pow, div_pow, ← pow_mul]
    ring
  rw [zero_add, hΓ, hx, ← hsq]
  field_simp
  ring

/-- The power series of the Struve function of order $`0` (DLMF 11.2.3), for every {lean}`z`:
$`\mathbf{H}_0(z) = (2/\pi) \sum_k (-1)^k z^{2k+1} / ((2k + 1)!!)^2`. -/
theorem hasSum_struveH_zero_left (z : ℂ) :
    HasSum (fun k : ℕ => 2 / π * ((-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1 : ℕ)‼ : ℂ) ^ 2))
      (struveH 0 z) := by
  rw [struveH_eq_struveAux]
  exact hasSum_struveAux_zero (-1) z

/-- The power series of the modified Struve function of order $`0` (DLMF 11.2.4), for every
{lean}`z`: $`\mathbf{L}_0(z) = (2/\pi) \sum_k z^{2k+1} / ((2k + 1)!!)^2`. -/
theorem hasSum_struveL_zero_left (z : ℂ) :
    HasSum (fun k : ℕ => 2 / π * (z ^ (2 * k + 1) / ((2 * k + 1 : ℕ)‼ : ℂ) ^ 2))
      (struveL 0 z) := by
  rw [struveL_eq_struveAux]
  simpa using hasSum_struveAux_zero 1 z

/-! ### Holomorphy -/

/-- The Struve function $`\mathbf{H}_{\nu}` is analytic on the slit plane. -/
theorem analyticAt_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ (struveH ν) z := by
  rw [struveH_eq_struveAux, struveAux_eq_lommelKernel]
  exact analyticAt_lommelKernel _ _ _ hz

/-- The modified Struve function $`\mathbf{L}_{\nu}` is analytic on the slit plane. -/
theorem analyticAt_struveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) : AnalyticAt ℂ (struveL ν) z := by
  rw [struveL_eq_struveAux, struveAux_eq_lommelKernel]
  exact analyticAt_lommelKernel _ _ _ hz

/-- The Struve function $`\mathbf{H}_{\nu}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_struveH (ν : ℂ) : AnalyticOnNhd ℂ (struveH ν) slitPlane :=
  fun _ hz => analyticAt_struveH ν hz

/-- The modified Struve function $`\mathbf{L}_{\nu}` is holomorphic on the slit plane. -/
theorem analyticOnNhd_struveL (ν : ℂ) : AnalyticOnNhd ℂ (struveL ν) slitPlane :=
  fun _ hz => analyticAt_struveL ν hz

private theorem analyticAt_struveAux_natCast_sub_one (σ : ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (struveAux σ (n - 1)) z := by
  have h : struveAux σ (n - 1) = fun w => (w / 2) ^ n * (𝐅 ((n : ℂ) - 1)) (σ * (w / 2) ^ 2) := by
    ext w
    rw [struveAux, sub_add_cancel, cpow_natCast]
  rw [h]
  exact (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (w / 2) ^ n) z).mul
    ((analyticAt_regularizedHGFun_of_card_le (card_le_struve _) _).comp (by fun_prop))

/-- At the orders $`\nu = n - 1 \in \{-1, 0, 1, \ldots\}` the Struve function $`\mathbf{H}_{\nu}` is
entire. -/
theorem analyticAt_struveH_natCast_sub_one (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (struveH (n - 1)) z := by
  rw [struveH_eq_struveAux]
  exact analyticAt_struveAux_natCast_sub_one _ n z

/-- At the orders $`\nu = n - 1 \in \{-1, 0, 1, \ldots\}` the modified Struve function
$`\mathbf{L}_{\nu}` is entire. -/
theorem analyticAt_struveL_natCast_sub_one (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ (struveL (n - 1)) z := by
  rw [struveL_eq_struveAux]
  exact analyticAt_struveAux_natCast_sub_one _ n z

/-! ### Behaviour at the origin -/

/-- Away from $`0`, $`(z/2)^{-\nu-1} w_{\nu}(z)` is the entire function
$`\mathbf{F}_{12}(3/2, \nu + 3/2; \sigma (z/2)^2)`. -/
private theorem struveAux_div_cpow (σ ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    struveAux σ ν z / (z / 2) ^ (ν + 1) = (𝐅 ν) (σ * (z / 2) ^ 2) :=
  mul_div_cancel_left₀ _ (cpow_ne_zero_iff.2 (Or.inl (div_ne_zero hz two_ne_zero)))

private theorem tendsto_struveAux_div_cpow (σ ν : ℂ) :
    Filter.Tendsto (fun z => struveAux σ ν z / (z / 2) ^ (ν + 1)) (𝓝[≠] 0)
      (𝓝 (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹) := by
  have hc : Continuous fun z : ℂ => (𝐅 ν) (σ * (z / 2) ^ 2) :=
    (differentiable_struveSeries ν).continuous.comp (by fun_prop)
  have h0 : (𝐅 ν) (σ * ((0 : ℂ) / 2) ^ 2) = (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹ := by
    simp [regularizedHGFunCoeff_one_left]
  refine (h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (struveAux_div_cpow σ ν hz).symm

/-- Away from $`0`, $`(z/2)^{-\nu-1} \mathbf{H}_{\nu}(z)` is the entire function
$`\mathbf{F}_{12}(3/2, \nu + 3/2; -(z/2)^2)`. -/
theorem struveH_div_cpow (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    struveH ν z / (z / 2) ^ (ν + 1) = regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z / 2) ^ 2) := by
  rw [struveH_eq_struveAux, struveAux_div_cpow _ ν hz, neg_one_mul]

/-- Away from $`0`, $`(z/2)^{-\nu-1} \mathbf{L}_{\nu}(z)` is the entire function
$`\mathbf{F}_{12}(3/2, \nu + 3/2; (z/2)^2)`. -/
theorem struveL_div_cpow (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    struveL ν z / (z / 2) ^ (ν + 1) = regularizedHGFun {1} {3 / 2, ν + 3 / 2} ((z / 2) ^ 2) := by
  rw [struveL_eq_struveAux, struveAux_div_cpow _ ν hz, one_mul]

/-- The branch powers in $`z^{-\nu} w_{\nu+\delta-1}(z)` cancel, including at zero when
$`\delta \ne 0`. -/
private theorem cpow_neg_mul_struveAux (σ ν δ z : ℂ) (h : z ≠ 0 ∨ δ ≠ 0) :
    z ^ (-ν) * struveAux σ (ν + δ - 1) z =
      z ^ δ / 2 ^ (ν + δ) * (𝐅 (ν + δ - 1)) (σ * (z / 2) ^ 2) := by
  rw [struveAux, sub_add_cancel, ← mul_assoc]
  congr 1
  simpa only [ofReal_ofNat] using cpow_neg_mul_div_ofReal_cpow_add ν δ z zero_le_two h

/-- $`z^{-\nu} w_{\nu}(z)` as an entire function: the case $`\delta = 1` of
{name}`cpow_neg_mul_struveAux`. -/
private theorem cpow_neg_mul_struveAux_self (σ ν z : ℂ) :
    z ^ (-ν) * struveAux σ ν z = z / 2 ^ (ν + 1) * (𝐅 ν) (σ * (z / 2) ^ 2) := by
  simpa only [add_sub_cancel_right, cpow_one] using
    cpow_neg_mul_struveAux σ ν 1 z (Or.inr one_ne_zero)

/-- $`z^{-\nu} w_{\nu+1}(z)` as an entire function: the case $`\delta = 2` of
{name}`cpow_neg_mul_struveAux`. -/
private theorem cpow_neg_mul_struveAux_add_one (σ ν z : ℂ) :
    z ^ (-ν) * struveAux σ (ν + 1) z =
      z ^ 2 / 2 ^ (ν + 2) * regularizedHGFun {1} {3 / 2, ν + 5 / 2} (σ * (z / 2) ^ 2) := by
  have h1 : ν + 2 - 1 = ν + 1 := by ring
  have h2 : ν + 1 + 3 / 2 = ν + 5 / 2 := by ring
  simpa only [h1, h2, cpow_two] using cpow_neg_mul_struveAux σ ν 2 z (Or.inr two_ne_zero)

/-- The branch powers in $`z^{-\nu} \mathbf{H}_{\nu}(z)` cancel, including at zero, giving an entire
function. -/
theorem cpow_neg_mul_struveH (ν z : ℂ) :
    z ^ (-ν) * struveH ν z = z / 2 ^ (ν + 1) *
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} (-(z / 2) ^ 2) := by
  rw [struveH_eq_struveAux, cpow_neg_mul_struveAux_self, neg_one_mul]

/-- The branch powers in $`z^{-\nu} \mathbf{L}_{\nu}(z)` cancel, including at zero, giving an entire
function. -/
theorem cpow_neg_mul_struveL (ν z : ℂ) :
    z ^ (-ν) * struveL ν z = z / 2 ^ (ν + 1) *
      regularizedHGFun {1} {3 / 2, ν + 3 / 2} ((z / 2) ^ 2) := by
  rw [struveL_eq_struveAux, cpow_neg_mul_struveAux_self, one_mul]

/-- The branch powers in $`z^{-\nu} \mathbf{H}_{\nu+1}(z)` cancel, including at zero, giving an
entire function. -/
theorem cpow_neg_mul_struveH_add_one (ν z : ℂ) :
    z ^ (-ν) * struveH (ν + 1) z = z ^ 2 / 2 ^ (ν + 2) *
      regularizedHGFun {1} {3 / 2, ν + 5 / 2} (-(z / 2) ^ 2) := by
  rw [struveH_eq_struveAux, cpow_neg_mul_struveAux_add_one, neg_one_mul]

/-- The branch powers in $`z^{-\nu} \mathbf{L}_{\nu+1}(z)` cancel, including at zero, giving an
entire function. -/
theorem cpow_neg_mul_struveL_add_one (ν z : ℂ) :
    z ^ (-ν) * struveL (ν + 1) z = z ^ 2 / 2 ^ (ν + 2) *
      regularizedHGFun {1} {3 / 2, ν + 5 / 2} ((z / 2) ^ 2) := by
  rw [struveL_eq_struveAux, cpow_neg_mul_struveAux_add_one, one_mul]

/-- The ratio $`\mathbf{H}_{\nu}(z) / (z/2)^{\nu+1}` tends to
$`(\Gamma(3/2) \Gamma(\nu + 3/2))^{-1}` as $`z \to 0`, the leading coefficient of the series. When
$`\nu + 3/2` is not a pole of $`\Gamma` this limit is nonzero, so that
$`\mathbf{H}_{\nu}(z) \sim (z/2)^{\nu+1} / (\Gamma(3/2) \Gamma(\nu + 3/2))`; at the poles it is
$`0`. -/
theorem tendsto_struveH_div_cpow (ν : ℂ) :
    Filter.Tendsto (fun z => struveH ν z / (z / 2) ^ (ν + 1)) (𝓝[≠] 0)
      (𝓝 (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹) := by
  rw [struveH_eq_struveAux]
  exact tendsto_struveAux_div_cpow _ ν

/-- The ratio $`\mathbf{L}_{\nu}(z) / (z/2)^{\nu+1}` tends to
$`(\Gamma(3/2) \Gamma(\nu + 3/2))^{-1}` as $`z \to 0`, the leading coefficient of the series. When
$`\nu + 3/2` is not a pole of $`\Gamma` this limit is nonzero, so that
$`\mathbf{L}_{\nu}(z) \sim (z/2)^{\nu+1} / (\Gamma(3/2) \Gamma(\nu + 3/2))`; at the poles it is
$`0`. -/
theorem tendsto_struveL_div_cpow (ν : ℂ) :
    Filter.Tendsto (fun z => struveL ν z / (z / 2) ^ (ν + 1)) (𝓝[≠] 0)
      (𝓝 (Gamma (3 / 2) * Gamma (ν + 3 / 2))⁻¹) := by
  rw [struveL_eq_struveAux]
  exact tendsto_struveAux_div_cpow _ ν

/-- For $`\nu \ne -1`, the value $`\mathbf{H}_{\nu}(0)` is $`0`, by the convention $`0^s = 0` for
the factor $`(z/2)^{\nu+1}`. This value is the limit of $`\mathbf{H}_{\nu}(z)` as $`z \to 0` for
$`\operatorname{Re} \nu > -1`, and also for $`\nu \in \{-3/2, -5/2, \ldots\}`, where the leading
coefficients $`1/\Gamma(k + \nu + 3/2)` vanish and the first surviving power of $`z` is positive.
For every other $`\nu \ne -1` with $`\operatorname{Re} \nu \le -1` it is not a limit:
$`\mathbf{H}_{\nu}` is unbounded near $`0` when $`\operatorname{Re} \nu < -1` and has no limit there
when $`\operatorname{Re} \nu = -1`. -/
@[simp]
theorem struveH_zero_right {ν : ℂ} (hν : ν + 1 ≠ 0) : struveH ν 0 = 0 := by
  rw [struveH_def, zero_div, zero_cpow hν, zero_mul]

/-- For $`\nu \ne -1`, the value $`\mathbf{L}_{\nu}(0)` is $`0`, by the convention $`0^s = 0` for
the factor $`(z/2)^{\nu+1}`. This value is the limit of $`\mathbf{L}_{\nu}(z)` as $`z \to 0` for
$`\operatorname{Re} \nu > -1`, and also for $`\nu \in \{-3/2, -5/2, \ldots\}`, where the leading
coefficients $`1/\Gamma(k + \nu + 3/2)` vanish and the first surviving power of $`z` is positive.
For every other $`\nu \ne -1` with $`\operatorname{Re} \nu \le -1` it is not a limit:
$`\mathbf{L}_{\nu}` is unbounded near $`0` when $`\operatorname{Re} \nu < -1` and has no limit there
when $`\operatorname{Re} \nu = -1`. -/
theorem struveL_zero_right {ν : ℂ} (hν : ν + 1 ≠ 0) : struveL ν 0 = 0 := by
  rw [struveL_def, zero_div, zero_cpow hν, zero_mul]

/-- The value at $`0` of the common hypergeometric core of the order $`-1` Struve functions. -/
private theorem regularizedHGFun_three_halves_one_half_zero :
    regularizedHGFun {1} {3 / 2, 1 / 2} 0 = 2 / π := by
  have hπ : ((√π : ℝ) : ℂ) ^ 2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  have hΓ : Gamma (3 / 2) * Gamma (1 / 2) = π / 2 := by
    rw [Gamma_three_halves, Gamma_one_half_eq_sqrt, ← hπ]
    ring
  norm_num [regularizedHGFun_zero, regularizedHGFunCoeff_one_pair, ← mul_inv, hΓ, inv_div]

/-- At order $`-1`, where {name}`struveH_zero_right` does not apply, $`\mathbf{H}_{-1}(0) = 2/\pi`;
this is the constant term of its power series and the limit of $`\mathbf{H}_{-1}(z)` as $`z \to 0`,
since $`\mathbf{H}_{-1}` is entire. -/
theorem struveH_neg_one_zero_right : struveH (-1) 0 = 2 / π := by
  rw [struveH_def]
  norm_num only [zero_div, cpow_zero, one_mul, zero_pow, neg_zero,
    regularizedHGFun_three_halves_one_half_zero]

/-- At order $`-1`, where {name}`struveL_zero_right` does not apply, $`\mathbf{L}_{-1}(0) = 2/\pi`;
this is the limit of $`\mathbf{L}_{-1}(z)` as $`z \to 0`, since $`\mathbf{L}_{-1}` is entire. -/
theorem struveL_neg_one_zero_right : struveL (-1) 0 = 2 / π := by
  rw [struveL_def]
  norm_num only [zero_div, cpow_zero, one_mul, zero_pow,
    regularizedHGFun_three_halves_one_half_zero]

/-! ### The rotation $`z \mapsto iz` and reality -/

/-- $`\mathbf{L}_{\nu}(z) = -i e^{-i\nu\pi/2} \mathbf{H}_{\nu}(iz)` (Gradshteyn–Ryzhik 8.550.2), for
{lean}`z` with $`ph(iz) = ph z + \pi/2`, that is, for $`z \ne 0` with $`ph z \le \pi/2`. -/
theorem struveL_eq_mul_struveH_I_mul (ν : ℂ) {z : ℂ} (harg : arg (I * z) = arg z + π / 2) :
    struveL ν z = -I * exp (-I * ν * π / 2) * struveH ν (I * z) := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp only [mul_zero, arg_zero, zero_add] at harg
    exact Real.pi_pos.ne' (by linarith)
  have hs0 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
  have hIs0 : I * z / 2 ≠ 0 := div_ne_zero (mul_ne_zero I_ne_zero hz) two_ne_zero
  -- the principal logarithm turns by `iπ/2`
  have hlog : log (I * z / 2) = log (z / 2) + π / 2 * I := by
    have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
    apply Complex.ext
    · simp [log_re]
    · rw [log_im, add_im, log_im, ← h2, arg_div_ofReal _ two_pos, arg_div_ofReal _ two_pos,
        harg]
      simp
  have hsq : -(I * z / 2) ^ 2 = (z / 2) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, I_sq]
    ring
  rw [struveL_def, struveH_def, hsq, cpow_def_of_ne_zero hIs0, cpow_def_of_ne_zero hs0, hlog,
    ← mul_assoc]
  congr 1
  -- `−i e^{−iνπ/2} e^{(ν+1)(log(z/2) + iπ/2)} = −i e^{iπ/2} e^{(ν+1) log(z/2)}` and `e^{iπ/2} = i`
  rw [mul_assoc, ← exp_add, show -I * ν * π / 2 + (log (z / 2) + π / 2 * I) * (ν + 1) =
    log (z / 2) * (ν + 1) + (π / 2 : ℂ) * I by ring, exp_add, exp_mul_I, cos_pi_div_two,
    sin_pi_div_two]
  linear_combination exp (log (z / 2) * (ν + 1)) * I_sq

/-- At real {lean}`σ`, {lean}`ν` and $`x \ge 0` both factors of $`w_{\nu}(x)` are real: the power
$`(x/2)^{\nu+1}` by {name}`Complex.ofReal_cpow`, and the core by
{name}`Complex.regularizedHGFun_ofReal_im`. -/
private theorem im_struveAux_ofReal (σ ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (struveAux σ ν x).im = 0 := by
  have hF := regularizedHGFun_ofReal_im (a := {1}) (b := {3 / 2, (ν : ℂ) + 3 / 2}) (by simp)
    (by simp) (σ * (x / 2) ^ 2)
  have hp : ((x : ℂ) / 2) ^ ((ν : ℂ) + 1) = (((x / 2) ^ (ν + 1) : ℝ) : ℂ) := by
    simp [ofReal_cpow (by positivity : 0 ≤ x / 2)]
  push_cast at hF
  rw [struveAux, hp, im_ofReal_mul, hF, mul_zero]

/-- The Struve function is real on the nonnegative real axis at real orders. -/
theorem im_struveH_ofReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) : (struveH ν x).im = 0 := by
  rw [struveH_eq_struveAux]
  exact_mod_cast im_struveAux_ofReal (-1) ν hx

/-- The modified Struve function is real on the nonnegative real axis at real orders. -/
theorem im_struveL_ofReal (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) : (struveL ν x).im = 0 := by
  rw [struveL_eq_struveAux]
  exact_mod_cast im_struveAux_ofReal 1 ν hx

/-! ### Derivatives, recurrences and Struve's equations -/

/-- The constant $`(\Gamma(\tfrac{1}{2}) \Gamma(s))^{-1}` of the series identities is
$`1 / (\sqrt{\pi} \Gamma(s))`. -/
private theorem inv_Gamma_one_half_mul_inv_Gamma (s : ℂ) :
    (Gamma (1 / 2))⁻¹ * (Gamma s)⁻¹ = 1 / (√π * Gamma s) := by
  rw [Gamma_one_half_eq_sqrt, one_div, mul_inv]

/-- The derivative of the Struve function on the slit plane, in the form
$`\mathbf{H}_{\nu}'(z) = \mathbf{H}_{\nu-1}(z) - (\nu/z) \mathbf{H}_{\nu}(z)`, equivalent to
$`(z^{\nu} \mathbf{H}_{\nu}(z))' = z^{\nu} \mathbf{H}_{\nu-1}(z)` (DLMF 11.4.27). -/
theorem hasDerivAt_struveH' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveH ν) (struveH (ν - 1) z - ν / z * struveH ν z) z := by
  rw [struveH_eq_struveAux]
  exact hasDerivAt_struveAux' (-1) ν hz

/-- The derivative of the modified Struve function on the slit plane, in the form
$`\mathbf{L}_{\nu}'(z) = \mathbf{L}_{\nu-1}(z) - (\nu/z) \mathbf{L}_{\nu}(z)`, equivalent to
$`(z^{\nu} \mathbf{L}_{\nu}(z))' = z^{\nu} \mathbf{L}_{\nu-1}(z)` (DLMF 11.4.29). -/
theorem hasDerivAt_struveL' (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveL ν) (struveL (ν - 1) z - ν / z * struveL ν z) z := by
  rw [struveL_eq_struveAux]
  exact hasDerivAt_struveAux' 1 ν hz

/-- The derivative of the Struve function on the slit plane, in the form
$`\mathbf{H}_{\nu}'(z) = (\nu/z) \mathbf{H}_{\nu}(z) - \mathbf{H}_{\nu+1}(z) + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`,
equivalent to
$`(z^{-\nu} \mathbf{H}_{\nu}(z))' = 2^{-\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2)) - z^{-\nu} \mathbf{H}_{\nu+1}(z)`
(DLMF 11.4.28). At the poles of $`\Gamma(\nu + 3/2)` the last term is $`0`. -/
theorem hasDerivAt_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveH ν)
      (ν / z * struveH ν z - struveH (ν + 1) z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2))) z := by
  rw [struveH_eq_struveAux]
  refine (hasDerivAt_struveAux (-1) ν hz).congr_deriv ?_
  rw [inv_Gamma_one_half_mul_inv_Gamma]
  ring

/-- The derivative of the modified Struve function on the slit plane, in the form
$`\mathbf{L}_{\nu}'(z) = (\nu/z) \mathbf{L}_{\nu}(z) + \mathbf{L}_{\nu+1}(z) + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`,
equivalent to
$`(z^{-\nu} \mathbf{L}_{\nu}(z))' = 2^{-\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2)) + z^{-\nu} \mathbf{L}_{\nu+1}(z)`
(DLMF 11.4.30). At the poles of $`\Gamma(\nu + 3/2)` the last term is $`0`. -/
theorem hasDerivAt_struveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (struveL ν)
      (ν / z * struveL ν z + struveL (ν + 1) z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2))) z := by
  rw [struveL_eq_struveAux]
  refine (hasDerivAt_struveAux 1 ν hz).congr_deriv ?_
  rw [inv_Gamma_one_half_mul_inv_Gamma]
  ring

/-- The derivative of the Struve function on the slit plane, as a value of {name}`deriv`:
$`\mathbf{H}_{\nu}'(z) = (\nu/z) \mathbf{H}_{\nu}(z) - \mathbf{H}_{\nu+1}(z) + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`
(DLMF 11.4.28). -/
theorem deriv_struveH (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (struveH ν) z =
      ν / z * struveH ν z - struveH (ν + 1) z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) :=
  (hasDerivAt_struveH ν hz).deriv

/-- The derivative of the modified Struve function on the slit plane, as a value of {name}`deriv`:
$`\mathbf{L}_{\nu}'(z) = (\nu/z) \mathbf{L}_{\nu}(z) + \mathbf{L}_{\nu+1}(z) + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`
(DLMF 11.4.30). -/
theorem deriv_struveL (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (struveL ν) z =
      ν / z * struveL ν z + struveL (ν + 1) z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) :=
  (hasDerivAt_struveL ν hz).deriv

/-- The three-term recurrence of the Struve function on the slit plane (DLMF 11.4.23):
$`\mathbf{H}_{\nu-1}(z) + \mathbf{H}_{\nu+1}(z) = (2\nu/z) \mathbf{H}_{\nu}(z) + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`.
-/
theorem struveH_sub_one_add_struveH_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (ν - 1) z + struveH (ν + 1) z =
      2 * ν / z * struveH ν z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have h := (hasDerivAt_struveH' ν hz).unique (hasDerivAt_struveH ν hz)
  linear_combination h

/-- The derivative of the Struve function through its neighbours, on the slit plane (DLMF 11.4.24):
$`\mathbf{H}_{\nu-1}(z) - \mathbf{H}_{\nu+1}(z) = 2 \mathbf{H}_{\nu}'(z) - (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`.
-/
theorem struveH_sub_one_sub_struveH_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveH (ν - 1) z - struveH (ν + 1) z =
      2 * deriv (struveH ν) z - (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  linear_combination -(hasDerivAt_struveH' ν hz).deriv - (hasDerivAt_struveH ν hz).deriv

/-- The three-term recurrence of the modified Struve function on the slit plane (DLMF 11.4.25):
$`\mathbf{L}_{\nu-1}(z) - \mathbf{L}_{\nu+1}(z) = (2\nu/z) \mathbf{L}_{\nu}(z) + (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`.
-/
theorem struveL_sub_one_sub_struveL_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (ν - 1) z - struveL (ν + 1) z =
      2 * ν / z * struveL ν z + (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  have h := (hasDerivAt_struveL' ν hz).unique (hasDerivAt_struveL ν hz)
  linear_combination h

/-- The derivative of the modified Struve function through its neighbours, on the slit plane (DLMF
11.4.26):
$`\mathbf{L}_{\nu-1}(z) + \mathbf{L}_{\nu+1}(z) = 2 \mathbf{L}_{\nu}'(z) - (z/2)^{\nu} / (\sqrt{\pi} \Gamma(\nu + 3/2))`.
-/
theorem struveL_sub_one_add_struveL_add_one (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    struveL (ν - 1) z + struveL (ν + 1) z =
      2 * deriv (struveL ν) z - (z / 2) ^ ν / (√π * Gamma (ν + 3 / 2)) := by
  linear_combination -(hasDerivAt_struveL' ν hz).deriv - (hasDerivAt_struveL ν hz).deriv

/-- *Struve's equation* (DLMF 11.2.7): on the slit plane, for every order {lean}`ν`, the Struve
function $`\mathbf{H}_{\nu}` solves the inhomogeneous Bessel equation
$`w'' + w'/z + (1 - \nu^2/z^2) w = (z/2)^{\nu-1} / (\sqrt{\pi} \Gamma(\nu + \tfrac{1}{2}))`. At
$`\nu \in \{-\tfrac{1}{2}, -3/2, \ldots\}`, the poles of $`\Gamma(\nu + \tfrac{1}{2})`, the right
side is $`0`. -/
theorem struveH_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveH ν) z + deriv (struveH ν) z / z + (1 - ν ^ 2 / z ^ 2) * struveH ν z =
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) := by
  have h := struveAux_ode (-1) ν hz
  rw [← struveH_eq_struveAux, inv_Gamma_one_half_mul_inv_Gamma] at h
  linear_combination h

/-- *The modified Struve equation* (DLMF §11.2(ii)): on the slit plane, for every order {lean}`ν`,
the modified Struve function $`\mathbf{L}_{\nu}` solves
$`w'' + w'/z - (1 + \nu^2/z^2) w = (z/2)^{\nu-1} / (\sqrt{\pi} \Gamma(\nu + \tfrac{1}{2}))`. At
$`\nu \in \{-\tfrac{1}{2}, -3/2, \ldots\}`, the poles of $`\Gamma(\nu + \tfrac{1}{2})`, the right
side is $`0`. -/
theorem struveL_ode (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv^[2] (struveL ν) z + deriv (struveL ν) z / z - (1 + ν ^ 2 / z ^ 2) * struveL ν z =
      (z / 2) ^ (ν - 1) / (√π * Gamma (ν + 1 / 2)) := by
  have h := struveAux_ode 1 ν hz
  rw [← struveL_eq_struveAux, inv_Gamma_one_half_mul_inv_Gamma] at h
  linear_combination h

end Complex
