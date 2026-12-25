/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.MeasureTheory.Measure.Restrict.Basic
import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounded-domain diameter estimates for Riesz potentials and weakly singular integral operators

On a nontrivial space $`E` of finite dimension $`n = \operatorname{finrank}(\mathbb{R}, E)`, for
orders $`0 < \alpha < n` the whole-space Hardy–Littlewood–Sobolev inequality
({name}`TauCeti.exists_eLpNorm_rieszPotential_le`) bounds the Riesz potential
$`\operatorname{rieszPotential}(\mu, \alpha, f, x) = \int^{-} \|x - y\|_e^{\alpha - n} \cdot \|f(y)\|_e \, d\mu(y)`
from $`L^p(E)` to $`L^q(E)` for $`1 < p < n / \alpha` at the scaling exponent
$`1/q = 1/p - \alpha/n` ($`p < q < \infty`), while on measurable sets of finite measure the
rearrangement estimate {name}`TauCeti.eLpNorm_setLIntegral_enorm_sub_rpow_mul_le` covers
$`0 < \alpha \le n` and finite exponents $`1 \le p \le q < \infty` with
$`n \cdot (1/p - 1/q) < \alpha`.

When integration is restricted to a bounded set $`\Omega` ($`\mu|_{\Omega}`), there is no far-field
tail: for every $`x \in \operatorname{closure}(\Omega)` the domain $`\Omega` lies inside
$`\operatorname{closedBall}(x, \operatorname{diam} \Omega)`, where the radial integral of
$`\|x - y\|^s` converges for every $`s > -n`
({name}`TauCeti.setLIntegral_enorm_sub_rpow_le_of_mem_closure`). Consequently,
$`\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha)` satisfies explicit diameter-weighted
estimates across all orders $`\alpha > 0` (including $`\alpha > n`, where the kernel
$`\|x - y\|^{\alpha - n}` grows with distance) and all exponent pairs $`1 \le p \le q \le \infty`
above the scaling threshold (including $`\alpha = n` at $`(p, q) = (1, \infty)`):

* *Pointwise $`L^p \to L^{\infty}` estimates on closed balls and $`\operatorname{closure}(\Omega)`*
  ({forward}`TauCeti.rieszPotential_restrict_le_of_subset_closedBall` and
  {forward}`TauCeti.rieszPotential_restrict_le_of_mem_closure`, Brenner–Scott, Lemma 4.3.1): if
  $`n / p < \alpha`, or $`p = 1` and $`n \le \alpha`, then whenever
  $`\Omega \subseteq \operatorname{closedBall}(x, D)` we have
  $`\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f, x) \le \operatorname{rieszDiamConst}(\mu, \alpha, p, \infty) \cdot D^{\alpha - n / p} \cdot \|f\|_{L^p(\Omega)}`
  (generalizing the $`\alpha = 1`, $`n < p < \infty` estimate
  {name (scope := "TauCeti.Analysis.Sobolev.Morrey.Basic")}`TauCeti.setLIntegral_mul_enorm_sub_rpow_one_sub_finrank_le`),
  and in particular for every $`x \in \operatorname{closure}(\Omega)` one may take
  $`D = \operatorname{diam} \Omega`.
* *Sharpness below the threshold* ({forward}`TauCeti.exists_memLp_rieszPotential_restrict_eq_top`):
  on a nontrivial space, for any $`p : \mathbb{R}\ge0\infty`, if
  $`\alpha < n \cdot \operatorname{toReal}(p)^{-1}` and $`x \in \operatorname{interior}(\Omega)`,
  there exists $`f \in L^p(\Omega)` with
  $`\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f, x) = \infty`.
* *$`L^p \to L^q` and $`L^p \to L^p` norm estimates*
  ({forward}`TauCeti.eLpNorm_rieszPotential_restrict_le_of_le` and
  {forward}`TauCeti.eLpNorm_rieszPotential_restrict_le`, Brenner–Scott, Lemma 4.3.6): if
  $`1 \le p \le q \le \infty` and $`n \cdot (1/p - 1/q) < \alpha` (or $`p = 1`, $`q = \infty`,
  $`n \le \alpha`), then
  $`\|\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f)\|_{L^q(\Omega)}` is bounded by
  $`\operatorname{rieszDiamConst}(\mu, \alpha, p, q) \cdot (\operatorname{diam} \Omega)^{\alpha - n (1/p - 1/q)} \cdot \|f\|_{L^p(\Omega)}`.
  In particular, for $`p = q` ($`1 \le p \le \infty`) and every $`\alpha > 0`, the prefactor is
  $`(n \cdot \mu(\operatorname{ball}(0, 1)) / \alpha) \cdot (\operatorname{diam} \Omega)^{\alpha}`.
* *Operator-valued Bochner kernels dominated by a Riesz kernel*
  ({forward}`TauCeti.norm_setIntegral_apply_le_of_riesz_bound`,
  {forward}`TauCeti.eLpNorm_setIntegral_apply_le_of_riesz_bound`,
  {forward}`TauCeti.lpNorm_setIntegral_apply_le_of_riesz_bound_of_le`,
  {forward}`TauCeti.lpNorm_setIntegral_apply_le_of_riesz_bound`, and
  {forward}`TauCeti.integralOperatorLpOfRieszBound`): on a measurable bounded set $`\Omega`, at a
  fixed point $`x \in \operatorname{closure}(\Omega)`, if $`T`, a map from $`E` to the continuous
  $`\Bbbk`-linear maps from $`G` to $`H`, satisfies $`\|T(y)\| \le C \cdot \|x - y\|^{\alpha - n}`
  for all $`y \in \Omega` with $`x \ne y` and $`u \in L^p(\Omega)` above the scaling threshold, then
  $`\int_{\Omega} T(y)(u(y)) \, d\mu(y)` satisfies the corresponding pointwise norm bound; and if
  $`K`, a map from $`E` to maps from $`E` to the continuous $`\Bbbk`-linear maps from $`G` to $`H`,
  is jointly a.e. strongly measurable on $`\Omega \times \Omega` and satisfies
  $`\|K(x, y)\| \le C \cdot \|x - y\|^{\alpha - n}` off the diagonal on $`\Omega \times \Omega`,
  then $`x \mapsto \int_{\Omega} K(x, y)(u(y)) \, d\mu(y)` satisfies the corresponding
  $`L^p \to L^q` {name (full := MeasureTheory.eLpNorm)}`eLpNorm` and
  {name (full := MeasureTheory.lpNorm)}`lpNorm` bounds (with
  {forward}`TauCeti.lpNorm_setIntegral_apply_le_of_riesz_bound` as the $`L^p \to L^p` real
  {name (full := MeasureTheory.lpNorm)}`lpNorm` specialization) and induces a bundled continuous
  linear operator $`\Bbbk`-linear from $`\operatorname{Lp}(G, p, \mu|_{\Omega})` to
  $`\operatorname{Lp}(H, p, \mu|_{\Omega})`.

The $`\mathbb{R}\ge0\infty` potential estimates require neither measurability of $`\Omega` (since
$`\operatorname{closure}(\Omega)` and $`\operatorname{closedBall}(x, D)` are closed) nor
measurability of $`f`.

## Main declarations

* {forward}`TauCeti.rieszDiamConst`, {forward}`TauCeti.rieszDiamConst_def`: the geometric constant
  in the bounded-domain $`L^p \to L^q` Riesz bound.
* {forward}`TauCeti.rieszPotential_restrict_le_of_subset_closedBall`,
  {forward}`TauCeti.rieszPotential_restrict_le_of_mem_closure`: pointwise $`L^p \to L^{\infty}`
  bounds.
* {forward}`TauCeti.eLpNorm_rieszPotential_restrict_le_of_le`,
  {forward}`TauCeti.eLpNorm_rieszPotential_restrict_le`: $`L^p \to L^q` and $`L^p \to L^p` norm
  bounds on bounded sets.
* {forward}`TauCeti.norm_setIntegral_apply_le_of_riesz_bound`,
  {forward}`TauCeti.eLpNorm_setIntegral_apply_le_of_riesz_bound`,
  {forward}`TauCeti.lpNorm_setIntegral_apply_le_of_riesz_bound_of_le`,
  {forward}`TauCeti.lpNorm_setIntegral_apply_le_of_riesz_bound`,
  {forward}`TauCeti.integralOperatorLpOfRieszBound`: pointwise $`\operatorname{closure}(\Omega)`
  bound, $`L^p \to L^q` {name (full := MeasureTheory.eLpNorm)}`eLpNorm` and
  {name (full := MeasureTheory.lpNorm)}`lpNorm` bounds, $`L^p \to L^p`
  {name (full := MeasureTheory.lpNorm)}`lpNorm` specialization, and bundled operator on
  $`L^p(\Omega)` for Bochner integral operators with Riesz-dominated kernels.
* {forward}`TauCeti.exists_memLp_rieszPotential_restrict_eq_top`: divergence at interior poles when
  $`\alpha < n \cdot \operatorname{toReal}(p)^{-1}`.

## References

* S. C. Brenner, L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd ed.,
  Springer, 2008, Chapter 4, Lemmas 4.3.1 and 4.3.6.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Springer, 2001, §7.8.
-/

public section

noncomputable section

open Function MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti

section DiamConst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The geometric constant in the bounded-domain $`L^p \to L^q` Riesz potential bound of order
{lean}`α` for a measure {lean}`μ` on {lean}`E` of dimension
$`n = \operatorname{finrank}(\mathbb{R}, E)`. Writing
$`\delta = \operatorname{toReal}(p)^{-1} - \operatorname{toReal}(q)^{-1}` and
$`\omega = \mu(\operatorname{ball}(0, 1))`,
$`\operatorname{rieszDiamConst}(\mu, \alpha, p, q) = (n \cdot \omega \cdot (1 - \delta) / (\alpha - n \cdot \delta))^{1 - \delta}`.

For $`p = q` ($`\delta = 0`) this simplifies to $`n \cdot \omega / \alpha`; for
$`(p, q) = (1, \infty)` ($`\delta = 1`) it simplifies to $`1`; and for $`q = \infty`,
$`1 < p < \infty` it gives the Hölder radial constant
$`(n \cdot \omega \cdot (1 - 1/p) / (\alpha - n/p))^{1 - 1/p}`. -/
def rieszDiamConst (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) : ℝ :=
  let δ := p.toReal⁻¹ - q.toReal⁻¹
  ((finrank ℝ E : ℝ) * μ.real (ball 0 1) * (1 - δ) / (α - (finrank ℝ E : ℝ) * δ)) ^ (1 - δ)

/-- Explicit formula for {name}`TauCeti.rieszDiamConst`. -/
theorem rieszDiamConst_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) :
    rieszDiamConst μ α p q =
      ((finrank ℝ E : ℝ) * μ.real (ball 0 1) * (1 - (p.toReal⁻¹ - q.toReal⁻¹)) /
        (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) ^
      (1 - (p.toReal⁻¹ - q.toReal⁻¹)) :=
  (rfl)

/-- At $`p = q`, the bounded-domain Riesz constant is
$`n \cdot \mu(\operatorname{ball}(0, 1)) / \alpha`. -/
@[simp]
theorem rieszDiamConst_self (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) :
    rieszDiamConst μ α p p = (finrank ℝ E : ℝ) * μ.real (ball 0 1) / α := by
  simp [rieszDiamConst]

/-- At $`(p, q) = (1, \infty)`, the bounded-domain Riesz constant is $`1`. -/
@[simp]
theorem rieszDiamConst_one_top (μ : Measure E) (α : ℝ) :
    rieszDiamConst μ α 1 ∞ = 1 := by
  simp [rieszDiamConst]

/-- On a zero-dimensional space, {lean}`rieszDiamConst μ α p q` vanishes whenever
{lean}`p.toReal⁻¹ - q.toReal⁻¹ ≠ 1`. -/
theorem rieszDiamConst_of_subsingleton [Subsingleton E] (μ : Measure E) (α : ℝ) {p q : ℝ≥0∞}
    (hδ : p.toReal⁻¹ - q.toReal⁻¹ ≠ 1) : rieszDiamConst μ α p q = 0 := by
  have h1 : 1 - (p.toReal⁻¹ - q.toReal⁻¹) ≠ 0 := sub_ne_zero.2 hδ.symm
  simp [rieszDiamConst, finrank_zero_of_subsingleton, Real.zero_rpow h1]

/-- The constant {lean}`rieszDiamConst μ α p q` is nonnegative for $`1 \le p` and
$`n \cdot (1/p - 1/q) \le \alpha`. -/
theorem rieszDiamConst_nonneg (μ : Measure E) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) ≤ α) :
    0 ≤ rieszDiamConst μ α p q := by
  apply Real.rpow_nonneg
  exact div_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (sub_nonneg.2 (ENNReal.toReal_inv_sub_toReal_inv_le_one hp q)))
    (sub_nonneg.2 hα)

/-- The constant {lean}`rieszDiamConst μ k p ∞` of the pointwise bound
{forward}`TauCeti.rieszPotential_restrict_natCast_le_of_mem_closure` is nonnegative for $`1 \le p`
and $`n < k p`, or $`p = 1` and $`n \le k`. -/
theorem rieszDiamConst_natCast_top_nonneg (μ : Measure E) {k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hkp : (finrank ℝ E : ℝ≥0∞) < k * p ∨ (p = 1 ∧ finrank ℝ E ≤ k)) :
    0 ≤ rieszDiamConst μ k p ∞ := by
  refine rieszDiamConst_nonneg μ hp ?_
  rw [ENNReal.toReal_top, inv_zero, sub_zero]
  rcases hkp with h | ⟨rfl, h⟩
  · exact ((ENNReal.natCast_lt_natCast_mul_iff (zero_lt_one.trans_le hp).ne').1 h).le
  · simpa using h

/-- On a nontrivial space with an additive Haar measure, {lean}`rieszDiamConst μ α p q` is strictly
positive when $`1 \le p` and $`n \cdot (1/p - 1/q) < \alpha`. -/
theorem rieszDiamConst_pos [Nontrivial E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α) :
    0 < rieszDiamConst μ α p q := by
  rw [rieszDiamConst]
  rcases (ENNReal.toReal_inv_sub_toReal_inv_le_one hp q).eq_or_lt with h1 | hlt
  · simp [h1]
  have hn : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.2 finrank_pos
  have hω : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (mul_pos hn hω) (sub_pos.2 hlt)) (sub_pos.2 hα)) _

end DiamConst

private theorem add_sub_mul_one_sub_inv_eq {n α δ : ℝ} (hδ : δ < 1) :
    n + (α - n) * (1 - δ)⁻¹ = (α - n * δ) / (1 - δ) := by
  have : 1 - δ ≠ 0 := (sub_pos.2 hδ).ne'
  rw [← div_eq_mul_inv]
  field_simp
  ring

private theorem neg_lt_sub_mul_one_sub_inv {n α δ : ℝ} (hδ : δ < 1) (hα : n * δ < α) :
    -n < (α - n) * (1 - δ)⁻¹ := by
  have hpos : 0 < n + (α - n) * (1 - δ)⁻¹ := by
    rw [add_sub_mul_one_sub_inv_eq hδ]
    exact div_pos (sub_pos.2 hα) (sub_pos.2 hδ)
  linarith

section Estimates

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [TopologicalSpace F] [ContinuousENorm F]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Rewriting the $`(1 - \delta)`-th power of the closed-ball kernel integral with exponent
$`s = (\alpha - n) \cdot (1 - \delta)^{-1}` into
$`\operatorname{rieszDiamConst}(\mu, \alpha, p, q) \cdot D^{\alpha - n \cdot \delta}`. -/
private theorem ofReal_kernel_integral_rpow_eq {α D : ℝ} {p q : ℝ≥0∞}
    (hD : 0 ≤ D) (hδ : p.toReal⁻¹ - q.toReal⁻¹ < 1)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α) :
    ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball 0 1) *
        (D ^ ((finrank ℝ E : ℝ) + (α - finrank ℝ E) * (1 - (p.toReal⁻¹ - q.toReal⁻¹))⁻¹) /
          ((finrank ℝ E : ℝ) + (α - finrank ℝ E) * (1 - (p.toReal⁻¹ - q.toReal⁻¹))⁻¹))) ^
      (1 - (p.toReal⁻¹ - q.toReal⁻¹)) =
    ENNReal.ofReal (rieszDiamConst μ α p q *
      D ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) := by
  set n := (finrank ℝ E : ℝ)
  set δ := p.toReal⁻¹ - q.toReal⁻¹
  set s := (α - n) * (1 - δ)⁻¹
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ
  have h1δ_ne : 1 - δ ≠ 0 := h1δ.ne'
  have hαn : 0 < α - n * δ := sub_pos.2 hα
  have hns_eq : n + s = (α - n * δ) / (1 - δ) := add_sub_mul_one_sub_inv_eq hδ
  have hns : 0 < n + s := hns_eq ▸ div_pos hαn h1δ
  have hbase : 0 ≤ n * μ.real (ball 0 1) * (D ^ (n + s) / (n + s)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (div_nonneg (Real.rpow_nonneg hD _) hns.le)
  rw [ENNReal.ofReal_rpow_of_nonneg hbase h1δ.le]
  congr 1
  have hcoeff :
      n * μ.real (ball 0 1) / (n + s) = n * μ.real (ball 0 1) * (1 - δ) / (α - n * δ) := by
    rw [hns_eq]; field_simp
  have hexp : (n + s) * (1 - δ) = α - n * δ := by
    rw [hns_eq, div_mul_cancel₀ _ h1δ_ne]
  calc (n * μ.real (ball 0 1) * (D ^ (n + s) / (n + s))) ^ (1 - δ)
      = (n * μ.real (ball 0 1) / (n + s) * D ^ (n + s)) ^ (1 - δ) := by ring_nf
    _ = (n * μ.real (ball 0 1) / (n + s)) ^ (1 - δ) * (D ^ (n + s)) ^ (1 - δ) :=
        Real.mul_rpow (div_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) hns.le)
          (Real.rpow_nonneg hD _)
    _ = rieszDiamConst μ α p q * D ^ (α - n * δ) := by
        rw [hcoeff, ← Real.rpow_mul hD, hexp, rieszDiamConst]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Endpoint $`p = 1`, $`n \le \alpha` of
{forward}`rieszPotential_restrict_le_of_subset_closedBall`: on {lean}`closedBall x D`,
$`\|x - y\|^{\alpha - n} \le D^{\alpha - n}`. -/
private theorem rieszPotential_restrict_le_one_of_subset_closedBall {Ω : Set E} {x : E} {D α : ℝ}
    (hΩ : Ω ⊆ closedBall x D) (hαn : (finrank ℝ E : ℝ) ≤ α) (f : E → F) :
    rieszPotential (μ.restrict Ω) α f x ≤
      ENNReal.ofReal (D ^ (α - finrank ℝ E)) * eLpNorm f 1 (μ.restrict Ω) := by
  rw [rieszPotential_def]
  calc ∫⁻ y in Ω, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ
      ≤ ∫⁻ y in Ω, ENNReal.ofReal (D ^ (α - finrank ℝ E)) * ‖f y‖ₑ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ
          (ae_restrict_mem measurableSet_closedBall)] with y hy
        have hxy : ‖x - y‖ ≤ D := by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
        gcongr
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (sub_nonneg.2 hαn)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hxy (sub_nonneg.2 hαn))
    _ = ENNReal.ofReal (D ^ (α - finrank ℝ E)) * ∫⁻ y in Ω, ‖f y‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D ^ (α - finrank ℝ E)) * eLpNorm f 1 (μ.restrict Ω) :=
        mul_le_mul_right lintegral_eNorm_le_eLpNorm_one _

/-- Case $`1 < p \le \infty`, $`n \cdot \operatorname{toReal}(p)^{-1} < \alpha` of
{forward}`rieszPotential_restrict_le_of_subset_closedBall`, by Hölder's inequality
({name}`TauCeti.lintegral_mul_le_rpow_mul_eLpNorm`) and the exact closed-ball radial integral
({name}`TauCeti.setLIntegral_closedBall_enorm_sub_rpow`). -/
private theorem rieszPotential_restrict_le_of_one_lt_of_subset_closedBall [Nontrivial E]
    {Ω : Set E} {x : E} {D α : ℝ} {p : ℝ≥0∞} (hΩ : Ω ⊆ closedBall x D) (hD_pos : 0 < D)
    (hp1 : 1 < p) (hαp : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α) (f : E → F) :
    rieszPotential (μ.restrict Ω) α f x ≤
      ENNReal.ofReal (rieszDiamConst μ α p ∞ * D ^ (α - (finrank ℝ E : ℝ) * p.toReal⁻¹)) *
        eLpNorm f p (μ.restrict Ω) := by
  have hp_inv_lt : p.toReal⁻¹ < 1 := ENNReal.toReal_inv_lt_one hp1
  have hC_pos : 0 < rieszDiamConst μ α p ∞ * D ^ (α - (finrank ℝ E : ℝ) * p.toReal⁻¹) :=
    mul_pos (rieszDiamConst_pos μ hp1.le (by simpa using hαp)) (Real.rpow_pos_of_pos hD_pos _)
  rcases eq_or_ne (eLpNorm f p (μ.restrict Ω)) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']; exact le_top
  have hf : AEStronglyMeasurable f (μ.restrict Ω) := aestronglyMeasurable_of_eLpNorm_ne_top hN
  have hk : Measurable fun y : E => ‖x - y‖ₑ ^ (α - finrank ℝ E) := by fun_prop
  set δ := p.toReal⁻¹
  set s := (α - finrank ℝ E) * (1 - δ)⁻¹
  have hs : -(finrank ℝ E : ℝ) < s := neg_lt_sub_mul_one_sub_inv hp_inv_lt hαp
  have hker : ∫⁻ y in Ω, (‖x - y‖ₑ ^ (α - finrank ℝ E)) ^ (1 - p.toReal⁻¹)⁻¹ ∂μ ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball 0 1) *
        (D ^ ((finrank ℝ E : ℝ) + s) / ((finrank ℝ E : ℝ) + s))) := by
    simp_rw [← ENNReal.rpow_mul]
    exact (lintegral_mono_set hΩ).trans (setLIntegral_closedBall_enorm_sub_rpow hs hD_pos.le x).le
  rw [rieszPotential_def]
  calc ∫⁻ y in Ω, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ
      ≤ (∫⁻ y in Ω, (‖x - y‖ₑ ^ (α - finrank ℝ E)) ^ (1 - p.toReal⁻¹)⁻¹ ∂μ) ^ (1 - p.toReal⁻¹) *
          eLpNorm (fun y => ‖f y‖ₑ) p (μ.restrict Ω) :=
        lintegral_mul_le_rpow_mul_eLpNorm hk.aemeasurable hp1
    _ ≤ ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball 0 1) *
            (D ^ ((finrank ℝ E : ℝ) + s) / ((finrank ℝ E : ℝ) + s))) ^ (1 - p.toReal⁻¹) *
          eLpNorm f p (μ.restrict Ω) := by
        rw [eLpNorm_eNorm _ hf]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hker (sub_pos.2 hp_inv_lt).le) _
    _ = _ := by
        have hid := ofReal_kernel_integral_rpow_eq (μ := μ) (α := α) (p := p) (q := ∞) hD_pos.le
          (by simpa using hp_inv_lt) (by simpa using hαp)
        simpa only [ENNReal.toReal_top, inv_zero, sub_zero] using
          congrArg (· * eLpNorm f p (μ.restrict Ω)) hid

/-- *Pointwise $`L^p \to L^{\infty}` bound on a set inside a closed ball.* If
{lean}`Ω ⊆ closedBall x D`, $`1 \le p \le \infty`, and either $`n / p < \alpha` or $`p = 1` and
$`n \le \alpha`, then
$`\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f, x) \le \operatorname{rieszDiamConst}(\mu, \alpha, p, \infty) \cdot D^{\alpha - n / p} \cdot \|f\|_{L^p(\Omega)}`.
Neither measurability of {lean}`Ω` nor measurability of {lean}`f` is required. -/
theorem rieszPotential_restrict_le_of_subset_closedBall {Ω : Set E} {x : E} {D α : ℝ} {p : ℝ≥0∞}
    (hΩ : Ω ⊆ closedBall x D) (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α ∨ (p = 1 ∧ (finrank ℝ E : ℝ) ≤ α)) (f : E → F) :
    rieszPotential (μ.restrict Ω) α f x ≤
      ENNReal.ofReal (rieszDiamConst μ α p ∞ * D ^ (α - (finrank ℝ E : ℝ) * p.toReal⁻¹)) *
        eLpNorm f p (μ.restrict Ω) := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp [rieszPotential_def]
  have hD : 0 ≤ D := dist_nonneg.trans (mem_closedBall.1 (hΩ hy₀))
  rcases eq_or_ne p 1 with rfl | hp_ne_one
  · have hαn : (finrank ℝ E : ℝ) ≤ α :=
      hα.elim (fun h => by simpa using h.le) And.right
    simpa using rieszPotential_restrict_le_one_of_subset_closedBall (μ := μ) hΩ hαn f
  have hαp : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α := hα.resolve_right fun h => hp_ne_one h.1
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (rieszPotential_eq_zero_of_subsingleton _
      (by simpa [finrank_zero_of_subsingleton] using hαp) f).symm ▸ by simp
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hzero : μ.restrict Ω = 0 := Measure.measure_univ_eq_zero.1 <|
      Measure.restrict_apply_univ Ω ▸ measure_mono_null (hΩ.trans (by simp)) (measure_singleton x)
    simp [hzero, rieszPotential_def]
  exact rieszPotential_restrict_le_of_one_lt_of_subset_closedBall hΩ hD_pos
    (hp.lt_of_ne' hp_ne_one) hαp f

/-- Finiteness form of {name}`TauCeti.rieszPotential_restrict_le_of_subset_closedBall`. -/
theorem rieszPotential_restrict_lt_top_of_subset_closedBall {Ω : Set E} {x : E} {D α : ℝ}
    {p : ℝ≥0∞} {f : E → F} (hΩ : Ω ⊆ closedBall x D) (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α ∨ (p = 1 ∧ (finrank ℝ E : ℝ) ≤ α))
    (hf : MemLp f p (μ.restrict Ω)) :
    rieszPotential (μ.restrict Ω) α f x < ∞ :=
  (rieszPotential_restrict_le_of_subset_closedBall hΩ hp hα f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- *Pointwise $`L^p \to L^{\infty}` Riesz potential bound on {lean}`closure Ω`* (Brenner–Scott,
Lemma 4.3.1). For a bounded set {lean}`Ω`, {lean}`x ∈ closure Ω`, $`1 \le p \le \infty`, and
$`n / p < \alpha` (or $`p = 1` and $`n \le \alpha`), {lean}`rieszPotential (μ.restrict Ω) α f x` is
bounded by
$`\operatorname{rieszDiamConst}(\mu, \alpha, p, \infty) \cdot (\operatorname{diam} \Omega)^{\alpha - n / p} \cdot \|f\|_{L^p(\Omega)}`.
-/
theorem rieszPotential_restrict_le_of_mem_closure {Ω : Set E} {x : E} {α : ℝ} {p : ℝ≥0∞}
    (hb : Bornology.IsBounded Ω) (hx : x ∈ closure Ω) (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α ∨ (p = 1 ∧ (finrank ℝ E : ℝ) ≤ α)) (f : E → F) :
    rieszPotential (μ.restrict Ω) α f x ≤
      ENNReal.ofReal (rieszDiamConst μ α p ∞ * diam Ω ^ (α - (finrank ℝ E : ℝ) * p.toReal⁻¹)) *
        eLpNorm f p (μ.restrict Ω) :=
  rieszPotential_restrict_le_of_subset_closedBall
    (fun _ hy => mem_closedBall.2
      ((dist_le_diam_of_mem hb.closure (subset_closure hy) hx).trans_eq (diam_closure Ω)))
    hp hα f

/-- Finiteness of {lean}`rieszPotential (μ.restrict Ω) α f x` at every {lean}`x ∈ closure Ω` when
$`f \in L^p(\Omega)` and $`n / p < \alpha` (or $`p = 1` and $`n \le \alpha`). -/
theorem rieszPotential_restrict_lt_top_of_mem_closure {Ω : Set E} {x : E} {α : ℝ} {p : ℝ≥0∞}
    {f : E → F} (hb : Bornology.IsBounded Ω) (hx : x ∈ closure Ω) (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α ∨ (p = 1 ∧ (finrank ℝ E : ℝ) ≤ α))
    (hf : MemLp f p (μ.restrict Ω)) :
    rieszPotential (μ.restrict Ω) α f x < ∞ :=
  (rieszPotential_restrict_le_of_mem_closure hb hx hp hα f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- Natural-number order specialization of {name}`TauCeti.rieszPotential_restrict_le_of_mem_closure`
written in terms of {lean}`(finrank ℝ E : ℝ≥0∞) < k * p ∨ (p = 1 ∧ finrank ℝ E ≤ k)`. -/
theorem rieszPotential_restrict_natCast_le_of_mem_closure {Ω : Set E} {x : E} {k : ℕ} {p : ℝ≥0∞}
    (hb : Bornology.IsBounded Ω) (hx : x ∈ closure Ω) (hp : 1 ≤ p)
    (hkp : (finrank ℝ E : ℝ≥0∞) < k * p ∨ (p = 1 ∧ finrank ℝ E ≤ k)) (f : E → F) :
    rieszPotential (μ.restrict Ω) k f x ≤
      ENNReal.ofReal
        (rieszDiamConst μ k p ∞ * diam Ω ^ ((k : ℝ) - (finrank ℝ E : ℝ) * p.toReal⁻¹)) *
        eLpNorm f p (μ.restrict Ω) :=
  rieszPotential_restrict_le_of_mem_closure hb hx hp
    (hkp.imp (ENNReal.natCast_lt_natCast_mul_iff (zero_lt_one.trans_le hp).ne').1
      (And.imp_right Nat.cast_le.2)) f

/-- Endpoint $`L^1 \to L^{\infty}` Riesz potential bound for $`(p, q) = (1, \infty)` on a bounded
set. -/
private theorem eLpNorm_top_rieszPotential_restrict_le_one {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {α : ℝ} (hα : (finrank ℝ E : ℝ) ≤ α) (f : E → F) :
    eLpNorm (rieszPotential (μ.restrict Ω) α f) ∞ (μ.restrict Ω) ≤
      ENNReal.ofReal (diam Ω ^ (α - finrank ℝ E)) * eLpNorm f 1 (μ.restrict Ω) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hα_nn : 0 ≤ α := by simpa [finrank_zero_of_subsingleton] using hα
    rcases hα_nn.eq_or_lt with rfl | hα0
    · have hconst : rieszPotential (μ.restrict Ω) 0 f = fun _ => ∫⁻ y in Ω, ‖f y‖ₑ ∂μ := by
        funext x; simp [rieszPotential_def, finrank_zero_of_subsingleton]
      rw [hconst, eLpNorm_exponent_top aestronglyMeasurable_const]
      simp only [finrank_zero_of_subsingleton, Nat.cast_zero, sub_self, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul]
      exact (eLpNormEssSup_le_of_ae_eNorm_bound
        (.of_forall fun _ => by simp)).trans lintegral_eNorm_le_eLpNorm_one
    · simp [rieszPotential_eq_zero_of_subsingleton _ hα0]
  rcases (diam_nonneg (s := Ω)).eq_or_lt with hd0 | hd_pos
  · simp [Measure.restrict_eq_zero_of_diam_eq_zero hb hd0.symm]
  rcases eq_or_ne (eLpNorm f 1 (μ.restrict Ω)) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hd_pos _)).ne']
    exact le_top
  have hf : AEStronglyMeasurable f (μ.restrict Ω) := aestronglyMeasurable_of_eLpNorm_ne_top hN
  have hmeas := (aemeasurable_rieszPotential (α := α) hf.eNorm).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_restrict_mem_closure Ω] with x hx
  rw [eNorm_eq_self]
  simpa using rieszPotential_restrict_le_of_mem_closure hb hx le_rfl (Or.inr ⟨rfl, hα⟩) f

/-- Non-endpoint $`L^p \to L^q` Riesz potential bound ($`1/p - 1/q < 1`) via Young's inequality for
integral kernels ({name}`TauCeti.eLpNorm_lintegral_mul_le_of_le`). -/
private theorem eLpNorm_rieszPotential_restrict_le_of_sub_lt_one {Ω : Set E}
    (hb : Bornology.IsBounded Ω) {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hδ : p.toReal⁻¹ - q.toReal⁻¹ < 1)
    (hα' : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α) (f : E → F) :
    eLpNorm (rieszPotential (μ.restrict Ω) α f) q (μ.restrict Ω) ≤
      ENNReal.ofReal (rieszDiamConst μ α p q *
        diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
        eLpNorm f p (μ.restrict Ω) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (rieszPotential_eq_zero_of_subsingleton _
      (by simpa [finrank_zero_of_subsingleton] using hα') f).symm ▸ by simp
  rcases (diam_nonneg (s := Ω)).eq_or_lt with hd0 | hd_pos
  · simp [Measure.restrict_eq_zero_of_diam_eq_zero hb hd0.symm]
  have hC_pos : 0 < rieszDiamConst μ α p q *
      diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)) :=
    mul_pos (rieszDiamConst_pos μ hp hα') (Real.rpow_pos_of_pos hd_pos _)
  rcases eq_or_ne (eLpNorm f p (μ.restrict Ω)) ∞ with hN | hN
  · rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC_pos).ne']; exact le_top
  have hf : AEStronglyMeasurable f (μ.restrict Ω) := aestronglyMeasurable_of_eLpNorm_ne_top hN
  set δ := p.toReal⁻¹ - q.toReal⁻¹
  set s := (α - finrank ℝ E) * (1 - δ)⁻¹
  have hs : -(finrank ℝ E : ℝ) < s := neg_lt_sub_mul_one_sub_inv hδ hα'
  set A := ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball 0 1) *
    (diam Ω ^ ((finrank ℝ E : ℝ) + s) / ((finrank ℝ E : ℝ) + s)))
  have hrow : ∀ᵐ x ∂μ.restrict Ω,
      ∫⁻ y in Ω, (‖x - y‖ₑ ^ (α - finrank ℝ E)) ^ (1 - δ)⁻¹ ∂μ ≤ A := by
    filter_upwards [ae_restrict_mem_closure Ω] with x hx
    simp_rw [← ENNReal.rpow_mul]
    exact setLIntegral_enorm_sub_rpow_le_of_mem_closure hs hb hx
  have hcol : ∀ᵐ y ∂μ.restrict Ω,
      ∫⁻ x in Ω, (‖x - y‖ₑ ^ (α - finrank ℝ E)) ^ (1 - δ)⁻¹ ∂μ ≤ A := by
    filter_upwards [ae_restrict_mem_closure Ω] with y hy
    simp_rw [← ENNReal.rpow_mul, eNorm_sub_rev]
    exact setLIntegral_enorm_sub_rpow_le_of_mem_closure hs hb hy
  have hk : Measurable (uncurry fun x y : E => ‖x - y‖ₑ ^ (α - finrank ℝ E)) := by fun_prop
  have hexp : (1 - p.toReal⁻¹) + q.toReal⁻¹ = 1 - δ := by dsimp [δ]; ring
  have h1p : 0 ≤ 1 - p.toReal⁻¹ := by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp
  rw [funext (rieszPotential_def (μ.restrict Ω) α f)]
  calc eLpNorm (fun x => ∫⁻ y in Ω, ‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖f y‖ₑ ∂μ) q (μ.restrict Ω)
      ≤ A ^ (1 - p.toReal⁻¹) * A ^ q.toReal⁻¹ *
          eLpNorm (fun y => ‖f y‖ₑ) p (μ.restrict Ω) :=
        eLpNorm_lintegral_mul_le_of_le hk.aemeasurable hf.eNorm hp hpq hδ hrow hcol
    _ = A ^ (1 - δ) * eLpNorm f p (μ.restrict Ω) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ h1p (by positivity), hexp, eLpNorm_eNorm _ hf]
    _ = _ := by rw [ofReal_kernel_integral_rpow_eq diam_nonneg hδ hα']

/-- *$`L^p \to L^q` norm bound for the Riesz potential on a bounded set.* For
$`1 \le p \le q \le \infty` and $`n \cdot (1/p - 1/q) < \alpha` (or $`p = 1`, $`q = \infty`,
$`n \le \alpha`), $`\|\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f)\|_{L^q(\Omega)}` is
bounded by
$`\operatorname{rieszDiamConst}(\mu, \alpha, p, q) \cdot (\operatorname{diam} \Omega)^{\alpha - n (1/p - 1/q)} \cdot \|f\|_{L^p(\Omega)}`.
Neither measurability of {lean}`Ω` nor measurability of {lean}`f` is required. -/
theorem eLpNorm_rieszPotential_restrict_le_of_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α ∨
      (p = 1 ∧ q = ∞ ∧ (finrank ℝ E : ℝ) ≤ α))
    (f : E → F) :
    eLpNorm (rieszPotential (μ.restrict Ω) α f) q (μ.restrict Ω) ≤
      ENNReal.ofReal (rieszDiamConst μ α p q *
        diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
        eLpNorm f p (μ.restrict Ω) := by
  by_cases hp1q : p = 1 ∧ q = ∞
  · rcases hp1q with ⟨rfl, rfl⟩
    have hαn : (finrank ℝ E : ℝ) ≤ α :=
      hα.elim (fun h => by simpa using h.le) fun h => h.2.2
    simpa using eLpNorm_top_rieszPotential_restrict_le_one hb hαn f
  exact eLpNorm_rieszPotential_restrict_le_of_sub_lt_one hb hp hpq
    (ENNReal.toReal_inv_sub_toReal_inv_lt_one hp (zero_lt_one.trans_le (hp.trans hpq)).ne' hp1q)
    (hα.resolve_right fun h => hp1q ⟨h.1, h.2.1⟩) f

/-- *$`L^p \to L^p` diameter bound for the Riesz potential on a bounded set* (Brenner–Scott, Lemma
4.3.6). For every $`1 \le p \le \infty` and every $`0 < \alpha` (including $`\alpha \ge \dim E`),
$`\|\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f)\|_{L^p(\Omega)}` is bounded by
$`(n \cdot \mu(\operatorname{ball}(0, 1)) / \alpha) \cdot (\operatorname{diam} \Omega)^{\alpha} \cdot \|f\|_{L^p(\Omega)}`.
-/
theorem eLpNorm_rieszPotential_restrict_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : E → F) :
    eLpNorm (rieszPotential (μ.restrict Ω) α f) p (μ.restrict Ω) ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball 0 1) / α * diam Ω ^ α) *
        eLpNorm f p (μ.restrict Ω) := by
  simpa using eLpNorm_rieszPotential_restrict_le_of_le hb hp le_rfl (Or.inl (by simpa using hα)) f

/-- {name}`MemLp` form of {name}`TauCeti.eLpNorm_rieszPotential_restrict_le_of_le`. -/
theorem memLp_rieszPotential_restrict_of_le {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {α : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α ∨
      (p = 1 ∧ q = ∞ ∧ (finrank ℝ E : ℝ) ≤ α))
    {f : E → F} (hf : MemLp f p (μ.restrict Ω)) :
    MemLp (rieszPotential (μ.restrict Ω) α f) q (μ.restrict Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le (hp.trans hpq)).ne').2 <|
    (eLpNorm_rieszPotential_restrict_le_of_le hb hp hpq hα f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- {name}`MemLp` form of {name}`TauCeti.eLpNorm_rieszPotential_restrict_le`: for
$`1 \le p \le \infty` and $`0 < \alpha`, $`\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha)`
maps $`L^p(\Omega)` into $`L^p(\Omega)` on every bounded set {lean}`Ω`. -/
theorem memLp_rieszPotential_restrict {Ω : Set E} (hb : Bornology.IsBounded Ω)
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → F}
    (hf : MemLp f p (μ.restrict Ω)) :
    MemLp (rieszPotential (μ.restrict Ω) α f) p (μ.restrict Ω) :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (eLpNorm_rieszPotential_restrict_le hb hα hp f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

end Estimates

section OperatorKernel

variable {E 𝕜 G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- Row operator-norm integral bound for a Riesz-dominated kernel on {lean}`μ.restrict Ω`. -/
private theorem ae_row_lintegral_enorm_le_of_riesz_bound [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {K : E → E → G →L[𝕜] H} {α C : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E)) :
    ∀ᵐ x ∂μ.restrict Ω, ∫⁻ y in Ω, ‖K x y‖ₑ ∂μ ≤
      ((C * ((finrank ℝ E : ℝ) * μ.real (ball 0 1) / α) * diam Ω ^ α).toNNReal : ℝ≥0∞) := by
  have hs : -(finrank ℝ E : ℝ) < α - finrank ℝ E := by linarith
  filter_upwards [ae_restrict_mem hΩ] with x hx
  calc ∫⁻ y in Ω, ‖K x y‖ₑ ∂μ
      ≤ ∫⁻ y in Ω, ENNReal.ofReal C * ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ :=
        lintegral_mono_ae
          (ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le (μ := μ) hΩ hC (hK x hx))
    _ = ENNReal.ofReal C * ∫⁻ y in Ω, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((finrank ℝ E : ℝ) * μ.real (ball 0 1) *
          (diam Ω ^ ((finrank ℝ E : ℝ) + (α - finrank ℝ E)) /
            ((finrank ℝ E : ℝ) + (α - finrank ℝ E)))) :=
        mul_le_mul_right (setLIntegral_enorm_sub_rpow_le_of_mem_closure hs hb (subset_closure hx)) _
    _ = ENNReal.ofReal (C * ((finrank ℝ E : ℝ) * μ.real (ball 0 1) / α) * diam Ω ^ α) := by
        rw [add_sub_cancel, ← ENNReal.ofReal_mul hC]
        congr 1; ring
    _ = _ := (ENNReal.ofNNReal_toNNReal _).symm

/-- Column operator-norm integral bound for a Riesz-dominated kernel on {lean}`μ.restrict Ω`. -/
private theorem ae_col_lintegral_enorm_le_of_riesz_bound [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {K : E → E → G →L[𝕜] H} {α C : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E)) :
    ∀ᵐ y ∂μ.restrict Ω, ∫⁻ x in Ω, ‖K x y‖ₑ ∂μ ≤
      ((C * ((finrank ℝ E : ℝ) * μ.real (ball 0 1) / α) * diam Ω ^ α).toNNReal : ℝ≥0∞) :=
  ae_row_lintegral_enorm_le_of_riesz_bound (K := fun y x => K x y) hΩ hb hα hC
    fun y hy x hx hyx => by rw [norm_sub_rev]; exact hK x hx y hy hyx.symm

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem lintegral_enorm_apply_le_mul_rieszPotential {T : E → G →L[𝕜] H}
    {u : E → G} {x : E} {α : ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hT : ∀ᵐ y ∂μ, ‖T y‖ₑ ≤ c * ‖x - y‖ₑ ^ (α - finrank ℝ E)) :
    ∫⁻ y, ‖T y (u y)‖ₑ ∂μ ≤ c * rieszPotential μ α u x := by
  calc ∫⁻ y, ‖T y (u y)‖ₑ ∂μ
      ≤ ∫⁻ y, c * (‖x - y‖ₑ ^ (α - finrank ℝ E) * ‖u y‖ₑ) ∂μ := by
        refine lintegral_mono_ae (hT.mono fun y hy => (T y).le_opENorm (u y) |>.trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_left hy _
    _ = c * rieszPotential μ α u x := by
        rw [lintegral_const_mul' _ _ hc, rieszPotential_def]

/-- Pointwise Bochner integrability at {lean}`x ∈ closure Ω` for an operator-valued family {lean}`T`
dominated by a Riesz kernel of order {lean}`α` above the critical threshold $`n / p` (or $`p = 1`
and $`n \le \alpha`). -/
theorem integrableOn_apply_of_riesz_bound_of_mem_closure [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {T : E → G →L[𝕜] H} {u : E → G}
    {x : E} (hx : x ∈ closure Ω) (hT_meas : AEStronglyMeasurable T (μ.restrict Ω))
    {α C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ y ∈ Ω, x ≠ y → ‖T y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E))
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α ∨ (p = 1 ∧ (finrank ℝ E : ℝ) ≤ α))
    (hu : MemLp u p (μ.restrict Ω)) :
    IntegrableOn (fun y => T y (u y)) Ω μ :=
  ⟨isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂ hT_meas
    hu.aestronglyMeasurable,
    (lintegral_enorm_apply_le_mul_rieszPotential ENNReal.ofReal_ne_top
      (ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le (μ := μ) hΩ hC hT)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (rieszPotential_restrict_lt_top_of_mem_closure hb hx hp hα hu))⟩

/-- Almost-everywhere Bochner integrability on {lean}`Ω` for $`u \in L^p(\Omega)`
($`1 \le p \le \infty`) against a Riesz-dominated operator kernel of any positive order
$`\alpha > 0`. -/
theorem ae_integrableOn_apply_of_riesz_bound [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {K : E → E → G →L[𝕜] H} {u : E → G}
    (hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω)))
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p (μ.restrict Ω)) :
    ∀ᵐ x ∂μ.restrict Ω, IntegrableOn (fun y => K x y (u y)) Ω μ :=
  ae_integrable_apply_of_memLp hK_meas hu hp
    (ae_row_lintegral_enorm_le_of_riesz_bound hΩ hb hα hC hK)
    (ae_col_lintegral_enorm_le_of_riesz_bound hΩ hb hα hC hK)

variable [NormedSpace ℝ H]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- If an operator-valued family {lean}`T` satisfies
$`\|T(y)\|_e \le c \cdot \|x - y\|_e^{\alpha - n}` a.e. under {lean}`μ` for finite {lean}`c`, then
{lean}`‖∫ y, T y (u y) ∂μ‖ₑ ≤ c * rieszPotential μ α u x`. -/
theorem enorm_integral_apply_le_mul_rieszPotential {T : E → G →L[𝕜] H}
    {u : E → G} {x : E} {α : ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hT : ∀ᵐ y ∂μ, ‖T y‖ₑ ≤ c * ‖x - y‖ₑ ^ (α - finrank ℝ E)) :
    ‖∫ y, T y (u y) ∂μ‖ₑ ≤ c * rieszPotential μ α u x :=
  (eNorm_integral_le_lintegral_eNorm _).trans
    (lintegral_enorm_apply_le_mul_rieszPotential hc hT)

/-- *Pointwise $`L^p \to L^{\infty}` bound for a Riesz-dominated operator kernel on
{lean}`closure Ω`.* If {lean}`Ω` is measurable and bounded,
$`\|T(y)\| \le C \cdot \|x - y\|^{\alpha - n}` for $`y \in \Omega` with $`x \ne y`,
$`u \in L^p(\Omega)`, $`1 \le p \le \infty`, and $`n / p < \alpha` (or $`p = 1` and
$`n \le \alpha`), then at {lean}`x ∈ closure Ω`, {lean}`‖∫ y in Ω, T y (u y) ∂μ‖` is bounded by
$`C \cdot \operatorname{rieszDiamConst}(\mu, \alpha, p, \infty) \cdot (\operatorname{diam} \Omega)^{\alpha - n / p} \cdot \operatorname{lpNorm}(u, p, \mu|_{\Omega})`.
-/
theorem norm_setIntegral_apply_le_of_riesz_bound [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {T : E → G →L[𝕜] H} {u : E → G}
    {x : E} (hx : x ∈ closure Ω) {α C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ y ∈ Ω, x ≠ y → ‖T y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E))
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hα : (finrank ℝ E : ℝ) * p.toReal⁻¹ < α ∨ (p = 1 ∧ (finrank ℝ E : ℝ) ≤ α))
    (hu : MemLp u p (μ.restrict Ω)) :
    ‖∫ y in Ω, T y (u y) ∂μ‖ ≤
      C * rieszDiamConst μ α p ∞ * diam Ω ^ (α - (finrank ℝ E : ℝ) * p.toReal⁻¹) *
        lpNorm u p (μ.restrict Ω) := by
  have hα_le : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - (∞ : ℝ≥0∞).toReal⁻¹) ≤ α := by
    rcases hα with h | ⟨rfl, h⟩ <;> [simpa using h.le; simpa using h]
  have hconst_nn :
      0 ≤ C * rieszDiamConst μ α p ∞ * diam Ω ^ (α - (finrank ℝ E : ℝ) * p.toReal⁻¹) :=
    mul_nonneg (mul_nonneg hC (rieszDiamConst_nonneg μ hp hα_le)) (Real.rpow_nonneg diam_nonneg _)
  rw [← toReal_eLpNorm, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconst_nn ENNReal.toReal_nonneg),
    ofReal_norm, ENNReal.ofReal_mul hconst_nn, ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne,
    mul_assoc C, ENNReal.ofReal_mul hC, mul_assoc]
  exact (enorm_integral_apply_le_mul_rieszPotential ENNReal.ofReal_ne_top
    (ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le (μ := μ) hΩ hC hT)).trans
    (mul_le_mul_right (rieszPotential_restrict_le_of_mem_closure hb hx hp hα u) _)

/-- *$`L^p \to L^q` {name}`eLpNorm` bound for a Riesz-dominated operator kernel on a bounded
measurable set.* -/
theorem eLpNorm_setIntegral_apply_le_of_riesz_bound [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {K : E → E → G →L[𝕜] H} {u : E → G}
    (hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω)))
    {α C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α ∨
      (p = 1 ∧ q = ∞ ∧ (finrank ℝ E : ℝ) ≤ α)) :
    eLpNorm (fun x => ∫ y in Ω, K x y (u y) ∂μ) q (μ.restrict Ω) ≤
      ENNReal.ofReal (C * rieszDiamConst μ α p q *
        diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
        eLpNorm u p (μ.restrict Ω) := by
  rcases eq_or_ne (eLpNorm u p (μ.restrict Ω)) ∞ with hN | hN
  · rcases hC.eq_or_lt with rfl | hC_pos
    · have hzero : (fun x => ∫ y in Ω, K x y (u y) ∂μ) =ᵐ[μ.restrict Ω] 0 := by
        filter_upwards [ae_restrict_mem hΩ] with x hx
        have hdom : ∀ᵐ y ∂μ.restrict Ω, ‖K x y‖ₑ ≤ 0 * ‖x - y‖ₑ ^ (α - finrank ℝ E) := by
          simpa using
            ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le (μ := μ) hΩ le_rfl (hK x hx)
        simpa using enorm_integral_apply_le_mul_rieszPotential (u := u) ENNReal.zero_ne_top hdom
      rw [eLpNorm_congr_ae hzero]
      simp
    · rcases (diam_nonneg (s := Ω)).eq_or_lt with hd0 | hd_pos
      · simp [Measure.restrict_eq_zero_of_diam_eq_zero hb hd0.symm]
      · have hconst_pos : 0 < rieszDiamConst μ α p q := by
          rcases hα with hα' | ⟨rfl, rfl, _⟩
          · exact rieszDiamConst_pos μ hp hα'
          · simp
        have hrhs_pos : 0 < C * rieszDiamConst μ α p q *
            diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)) :=
          mul_pos (mul_pos hC_pos hconst_pos) (Real.rpow_pos_of_pos hd_pos _)
        rw [hN, ENNReal.mul_top (ENNReal.ofReal_pos.2 hrhs_pos).ne']
        exact le_top
  have hu_meas : AEStronglyMeasurable u (μ.restrict Ω) := aestronglyMeasurable_of_eLpNorm_ne_top hN
  have hq0 : 0 < q := zero_lt_one.trans_le (hp.trans hpq)
  have hmeas_int := aestronglyMeasurable_integral_apply hK_meas hu_meas
  have hpoint : ∀ᵐ x ∂μ.restrict Ω,
      ‖∫ y in Ω, K x y (u y) ∂μ‖ₑ ≤
        ‖ENNReal.ofReal C * rieszPotential (μ.restrict Ω) α u x‖ₑ := by
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [eNorm_eq_self]
    exact enorm_integral_apply_le_mul_rieszPotential ENNReal.ofReal_ne_top
      (ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le (μ := μ) hΩ hC (hK x hx))
  calc eLpNorm (fun x => ∫ y in Ω, K x y (u y) ∂μ) q (μ.restrict Ω)
      ≤ eLpNorm (fun x => ENNReal.ofReal C * rieszPotential (μ.restrict Ω) α u x)
          q (μ.restrict Ω) :=
        eLpNorm_mono_eNorm_ae hmeas_int hpoint
    _ = ENNReal.ofReal C * eLpNorm (rieszPotential (μ.restrict Ω) α u) q (μ.restrict Ω) :=
        eLpNorm_const_mul_ennreal_of_pos hq0
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (rieszDiamConst μ α p q *
          diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹))) *
            eLpNorm u p (μ.restrict Ω)) :=
        mul_le_mul_right (eLpNorm_rieszPotential_restrict_le_of_le hb hp hpq hα u) _
    _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC, mul_assoc C]

/-- *Real {name}`lpNorm` $`L^p \to L^q` bound for a Riesz-dominated operator kernel on a bounded
measurable set.* -/
theorem lpNorm_setIntegral_apply_le_of_riesz_bound_of_le [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {K : E → E → G →L[𝕜] H} {u : E → G}
    (hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω)))
    {α C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E))
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hα : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < α ∨
      (p = 1 ∧ q = ∞ ∧ (finrank ℝ E : ℝ) ≤ α))
    (hu : MemLp u p (μ.restrict Ω)) :
    lpNorm (fun x => ∫ y in Ω, K x y (u y) ∂μ) q (μ.restrict Ω) ≤
      C * rieszDiamConst μ α p q *
        diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)) *
        lpNorm u p (μ.restrict Ω) := by
  have hα_le : (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) ≤ α := by
    rcases hα with h | ⟨rfl, rfl, h⟩
    · exact h.le
    · simpa using h
  have hconst_nn : 0 ≤ C * rieszDiamConst μ α p q *
      diam Ω ^ (α - (finrank ℝ E : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)) :=
    mul_nonneg (mul_nonneg hC (rieszDiamConst_nonneg μ hp hα_le)) (Real.rpow_nonneg diam_nonneg _)
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hconst_nn ENNReal.toReal_nonneg) ?_
  rw [ENNReal.ofReal_mul hconst_nn, ENNReal.ofReal_toReal hu.eLpNorm_lt_top.ne]
  exact eLpNorm_setIntegral_apply_le_of_riesz_bound hΩ hb hK_meas hC hK hp hpq hα

/-- Real {name}`lpNorm` $`L^p \to L^p` bound for a Riesz-dominated operator kernel on a bounded
measurable set (the operator-kernel form of Brenner–Scott, Lemma 4.3.6). -/
theorem lpNorm_setIntegral_apply_le_of_riesz_bound [Nontrivial E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {K : E → E → G →L[𝕜] H} {u : E → G}
    (hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω)))
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E))
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hu : MemLp u p (μ.restrict Ω)) :
    lpNorm (fun x => ∫ y in Ω, K x y (u y) ∂μ) p (μ.restrict Ω) ≤
      C * ((finrank ℝ E : ℝ) * μ.real (ball 0 1) / α) * diam Ω ^ α *
        lpNorm u p (μ.restrict Ω) := by
  simpa using lpNorm_setIntegral_apply_le_of_riesz_bound_of_le hΩ hb hK_meas hC hK hp le_rfl
    (Or.inl (by simpa using hα)) hu

variable [SMulCommClass ℝ 𝕜 H]

/-- The integral operator {lean}`fun (u : E → G) ↦ (fun x ↦ ∫ y in Ω, K x y (u y) ∂μ)` on
$`L^p(\Omega)` ($`1 \le p \le \infty`) induced by an a.e. strongly measurable kernel {lean}`K`
satisfying $`\|K(x, y)\| \le C \cdot \|x - y\|^{\alpha - n}` off the diagonal on {lean}`Ω` for
$`\alpha > 0`, constructed via {name}`TauCeti.integralOperatorLp`. -/
def integralOperatorLpOfRieszBound [Nontrivial E] {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (K : E → E → G →L[𝕜] H) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω)))
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E)) :
    Lp G p (μ.restrict Ω) →L[𝕜] Lp H p (μ.restrict Ω) :=
  integralOperatorLp K p hK_meas
    (ae_row_lintegral_enorm_le_of_riesz_bound hΩ hb hα hC hK)
    (ae_col_lintegral_enorm_le_of_riesz_bound hΩ hb hα hC hK)

/-- {name}`TauCeti.integralOperatorLpOfRieszBound` acts almost everywhere on {lean}`Ω` by
$`x \mapsto \int_{\Omega} K(x, y)(u(y)) \, d\mu(y)`. -/
theorem coeFn_integralOperatorLpOfRieszBound [Nontrivial E] {Ω : Set E} {hΩ : MeasurableSet Ω}
    {hb : Bornology.IsBounded Ω} {K : E → E → G →L[𝕜] H} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω))}
    {α C : ℝ} {hα : 0 < α} {hC : 0 ≤ C}
    {hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E)}
    (u : Lp G p (μ.restrict Ω)) :
    integralOperatorLpOfRieszBound hΩ hb K p hK_meas hα hC hK u =ᵐ[μ.restrict Ω]
      fun x => ∫ y in Ω, K x y (u y) ∂μ :=
  coeFn_integralOperatorLp u

/-- An $`L^p(\Omega)` class equal almost everywhere to
$`x \mapsto \int_{\Omega} K(x, y)(u(y)) \, d\mu(y)` is the image of {lean}`u` under
{name}`TauCeti.integralOperatorLpOfRieszBound`. -/
theorem integralOperatorLpOfRieszBound_eq_iff [Nontrivial E] {Ω : Set E} {hΩ : MeasurableSet Ω}
    {hb : Bornology.IsBounded Ω} {K : E → E → G →L[𝕜] H} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω))}
    {α C : ℝ} {hα : 0 < α} {hC : 0 ≤ C}
    {hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E)}
    {u : Lp G p (μ.restrict Ω)} {v : Lp H p (μ.restrict Ω)} :
    integralOperatorLpOfRieszBound hΩ hb K p hK_meas hα hC hK u = v ↔
      (fun x => ∫ y in Ω, K x y (u y) ∂μ) =ᵐ[μ.restrict Ω] v :=
  integralOperatorLp_eq_iff

/-- Operator-norm bound for {name}`TauCeti.integralOperatorLpOfRieszBound`: its norm on
$`L^p(\Omega)` is at most
$`C \cdot (n \cdot \mu(\operatorname{ball}(0, 1)) / \alpha) \cdot (\operatorname{diam} \Omega)^{\alpha}`.
-/
theorem norm_integralOperatorLpOfRieszBound_le [Nontrivial E] {Ω : Set E} {hΩ : MeasurableSet Ω}
    {hb : Bornology.IsBounded Ω} {K : E → E → G →L[𝕜] H} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hK_meas : AEStronglyMeasurable (uncurry K) ((μ.restrict Ω).prod (μ.restrict Ω))}
    {α C : ℝ} {hα : 0 < α} {hC : 0 ≤ C}
    {hK : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → ‖K x y‖ ≤ C * ‖x - y‖ ^ (α - finrank ℝ E)} :
    ‖integralOperatorLpOfRieszBound hΩ hb K p hK_meas hα hC hK‖ ≤
      C * ((finrank ℝ E : ℝ) * μ.real (ball 0 1) / α) * diam Ω ^ α := by
  refine norm_integralOperatorLp_le_max.trans ?_
  rw [max_self, Real.coe_toNNReal _ (by positivity)]

end OperatorKernel

section Sharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *Sharpness of the $`n / p` threshold for pointwise finiteness.* On a nontrivial space, for any
$`p : \mathbb{R}\ge0\infty`, if $`\alpha < n \cdot \operatorname{toReal}(p)^{-1}` and
{lean}`x ∈ interior Ω`, there exists $`f \in L^p(\Omega; \mathbb{R})` whose Riesz potential
$`\operatorname{rieszPotential}(\mu|_{\Omega}, \alpha, f, x)` is infinite. -/
theorem exists_memLp_rieszPotential_restrict_eq_top [Nontrivial E] {Ω : Set E} {x : E}
    (hx : x ∈ interior Ω) {p : ℝ≥0∞} {α : ℝ}
    (hα : α < (finrank ℝ E : ℝ) * p.toReal⁻¹) :
    ∃ f : E → ℝ, MemLp f p (μ.restrict Ω) ∧ rieszPotential (μ.restrict Ω) α f x = ∞ := by
  by_cases hp_ext : p = 0 ∨ p = ∞
  · have hα0 : α < 0 := by rcases hp_ext with rfl | rfl <;> simpa using hα
    rcases hp_ext with rfl | rfl
    · -- For `p = 0` the witness must have support of finite measure: take the indicator of a
      -- small ball around `x` inside `Ω`.
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
      refine ⟨(ball x r).indicator fun _ => (1 : ℝ), ?_, ?_⟩
      · refine memLp_zero_iff.2
          ⟨(aestronglyMeasurable_const.indicator measurableSet_ball), ?_⟩
        have hsub : (support fun y => ‖(ball x r).indicator (fun _ => (1 : ℝ)) y‖ₑ) ⊆
            ball x r :=
          Function.support_subset_iff'.2 fun y hy => by simp [hy]
        refine (measure_mono hsub).trans_lt ?_
        rw [Measure.restrict_apply measurableSet_ball]
        exact (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
      · have hdiv : ∫⁻ y in ball x r, ‖x - y‖ₑ ^ (α - finrank ℝ E) ∂μ = ∞ :=
          setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (by linarith)
            (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)
        rw [rieszPotential_def, ← top_le_iff, ← hdiv]
        refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun y hy => ?_))
          (lintegral_mono_set hball)
        simp [indicator_of_mem hy]
    · refine ⟨fun _ => 1, memLp_top_const 1, ?_⟩
      simpa [rieszPotential_def] using
        setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior (mu := μ)
          (s := α - finrank ℝ E) (by linarith) hx
  obtain ⟨hp0, hp_top⟩ := not_or.1 hp_ext
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hs : -(finrank ℝ E : ℝ) < -α * p.toReal := by
    have : α * p.toReal < finrank ℝ E := by
      calc α * p.toReal < ((finrank ℝ E : ℝ) * p.toReal⁻¹) * p.toReal := by gcongr
        _ = finrank ℝ E := by field_simp
    linarith
  let f : E → ℝ := (ball x r).indicator fun y => ‖x - y‖ ^ (-α)
  have hf_meas : AEStronglyMeasurable f μ :=
    ((by fun_prop : Measurable fun y : E => ‖x - y‖ ^ (-α)).indicator
      measurableSet_ball).aestronglyMeasurable
  have hf_mem : MemLp f p (μ.restrict Ω) := by
    refine MemLp.mono_measure Measure.restrict_le_self ?_
    rw [← integrable_norm_rpow_iff hf_meas hp0 hp_top]
    have heq : (fun y : E => ‖f y‖ ^ p.toReal) =
        (ball x r).indicator fun y => ‖x - y‖ ^ (-α * p.toReal) := by
      funext y
      by_cases hy : y ∈ ball x r
      · simp only [f, indicator_of_mem hy, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _)]
      · simp [f, hy, Real.zero_rpow hp_pos.ne']
    rw [heq, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_norm_sub_rpow_ball hs x
  refine ⟨f, hf_mem, top_unique ?_⟩
  have hdiv : ∫⁻ y in ball x r, ‖x - y‖ₑ ^ (-(finrank ℝ E : ℝ)) ∂μ = ∞ :=
    setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior le_rfl
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)
  rw [← hdiv, rieszPotential_def]
  refine (lintegral_mono_ae ?_).trans (lintegral_mono_set hball)
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := μ) x))] with y hy hyx
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hyx))
  have hpos_e : 0 < ‖x - y‖ₑ := by rw [← ofReal_norm]; exact ENNReal.ofReal_pos.2 hpos
  have htop_e : ‖x - y‖ₑ ≠ ∞ := eNorm_ne_top
  simp only [f, indicator_of_mem hy]
  rw [← ofReal_norm (‖x - y‖ ^ (-α)), Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm,
    ← ENNReal.rpow_add _ _ hpos_e.ne' htop_e]
  ring_nf
  exact le_rfl

end Sharpness

section Examples

-- Concrete 1D sanity check at `(p, q) = (1, ∞)` on `(-1, 1)` with `α = 1` and `f = 1`:
-- at `x = 0`, `rieszPotential` evaluates to `2`, and `rieszDiamConst volume 1 1 ∞ = 1`,
-- `diam (-1, 1) ^ 0 = 1`, `‖1‖_{L¹(-1, 1)} = 2`, so the bound `2 ≤ 1 * 1 * 2` holds with equality.
example : rieszPotential (volume.restrict (Ioo (-1 : ℝ) 1)) 1 (fun _ : ℝ => (1 : ℝ)) 0 ≤
    ENNReal.ofReal (rieszDiamConst (volume : Measure ℝ) 1 1 ∞ *
      diam (Ioo (-1 : ℝ) 1) ^ ((1 : ℝ) - (finrank ℝ ℝ : ℝ) * (1 : ℝ≥0∞).toReal⁻¹)) *
      eLpNorm (fun _ : ℝ => (1 : ℝ)) 1 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  rieszPotential_restrict_le_of_mem_closure (Metric.isBounded_Ioo (-1 : ℝ) 1)
    (subset_closure (by norm_num)) le_rfl (Or.inr ⟨rfl, by simp⟩) _

-- Concrete boundary-point `p = ∞` sanity check at `x = 1 ∈ closure (0, 1)` with integer order `1`.
example : rieszPotential (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℕ) (fun _ : ℝ => (1 : ℝ)) 1 ≤
    ENNReal.ofReal (rieszDiamConst (volume : Measure ℝ) (1 : ℕ) ∞ ∞ *
      diam (Ioo (0 : ℝ) 1) ^ (((1 : ℕ) : ℝ) - (finrank ℝ ℝ : ℝ) * (∞ : ℝ≥0∞).toReal⁻¹)) *
      eLpNorm (fun _ : ℝ => (1 : ℝ)) ∞ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  rieszPotential_restrict_natCast_le_of_mem_closure (Metric.isBounded_Ioo (0 : ℝ) 1)
    (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one) le_top
    (Or.inl (by simp)) _

-- Concrete 1D `Lᵖ → Lᵖ` sanity check on `(0, 1)` with `α = 1` and `f = 1` for every `1 ≤ p ≤ ∞`.
example (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (rieszPotential (volume.restrict (Ioo (0 : ℝ) 1)) 1 (fun _ : ℝ => (1 : ℝ)))
      p (volume.restrict (Ioo (0 : ℝ) 1)) ≤
    ENNReal.ofReal ((finrank ℝ ℝ : ℝ) * volume.real (ball (0 : ℝ) 1) / 1 *
      diam (Ioo (0 : ℝ) 1) ^ (1 : ℝ)) *
      eLpNorm (fun _ : ℝ => (1 : ℝ)) p (volume.restrict (Ioo (0 : ℝ) 1)) :=
  eLpNorm_rieszPotential_restrict_le (Metric.isBounded_Ioo (0 : ℝ) 1) zero_lt_one hp _

end Examples

end TauCeti
