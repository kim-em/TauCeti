/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive
public import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
public import TauCeti.Analysis.PDE.Regularity.Harnack.Inhomogeneous
public import TauCeti.Analysis.PDE.Regularity.LowerOrder.SignChangingMass
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.Regularity.LocalBoundedness.LowerOrder
import TauCeti.Analysis.PDE.Regularity.Supersolution.LowerOrder
import scripts.DocRoles

set_option doc.verso true

/-!
# De Giorgi–Nash–Moser with lower-order terms under inverse-coercive ellipticity

Let $`a` be a measurable coefficient field on an open set $`\Omega \subseteq \mathbb{R}^n` which is
uniformly elliptic in the almost-everywhere inverse-coercive sense
({name}`TauCeti.PDE.IsUniformlyEllipticAE`) with constants $`\lambda, \Lambda`, not necessarily
symmetric, and consider the full divergence-form operator

$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`

with a measurable drift $`\|b\| \le \beta` and a measurable mass coefficient $`|c| \le \gamma` on
$`\Omega`. This file proves the interior regularity theorems for weak solutions, subsolutions and
supersolutions of this operator under the inverse-coercive predicate, with constants depending only
on an upper bound $`\mathrm{ratio}` for the ellipticity ratio $`\Lambda / \lambda`, on a bound
$`\sigma` for the dimensionless sizes $`\beta R/\lambda` and $`\gamma R^2/\lambda` of the
lower-order terms where they enter through a smallness condition, on the exponents and the
dimension, and on the normalization of the Haar measure. All of them are in the
{name}`TauCeti.PDE.IsUniformlyEllipticAE` namespace.

* *Local boundedness (De Giorgi).* Above every level $`k \ge 0` when $`c \ge 0`,
  $`u \le k + D (1 + (\beta R/\lambda)^2)^n R^{-n/2} \|(u - k)^+\|_{L^2(B(x_0, R))}` on
  $`B(x_0, R/2)` for a weak subsolution
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder)}`exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder`)
  and the two-sided bound for a weak solution; for $`c` of either sign, the same at the level $`0`
  with the additional term $`\gamma R^2/\lambda` in the constant
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder)}`exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder`).
  On balls with $`\beta R \le \sigma \lambda` and $`\gamma R^2 \le \sigma \lambda`, a weak
  subsolution with $`c` of either sign satisfies $`u \le D R^{-n/p} \|u^+\|_{L^p(B(x_0, R))}` on
  $`B(x_0, R/2)` for every $`0 < p \le 2`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder)}`exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder`).
* *Moser's lower bound.* On the same balls, a weak supersolution with $`u \ge m > 0` and $`c` of
  either sign satisfies $`u^{-1} \le D R^{-n/p} \|u^{-1}\|_{L^p(B(x_0, R))}` on $`B(x_0, R/2)` for
  every $`p > 0`, with $`D` independent of $`m`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder)}`exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder`).
* *Oscillation decay (De Giorgi).* For $`c = 0` and $`\beta R \le \sigma \lambda`, a weak solution
  with values in $`[m, M]` on $`B(x_0, R)` takes values on $`B(x_0, r)`, $`0 < r \le R`, in an
  interval of length $`C (r/R)^{\alpha} (M - m)`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift)}`exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift`),
  and with no bound on $`u`, for $`0 < r \le R/2`, in one of length
  $`C (r/R)^{\alpha} R^{-n/2} \|u\|_{L^2(B(x_0, R))}` (Gilbarg–Trudinger, Theorem 8.22;
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift)}`exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift`).
* *De Giorgi's theorem.* For $`c \ge 0` and $`\beta R \le \sigma \lambda`, a weak solution has a
  precise representative which is $`\alpha`-Hölder on every set $`K` whose closed $`R`-thickening
  lies in $`\Omega`, with constant
  $`C R^{-\alpha} (1 + \gamma R^2/\lambda) R^{-n/2} \|u\|_{L^2(\Omega)}`
  ({forward}`TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder`),
  and with a right-hand side $`f + \partial_i F^i`, $`f \in L^r`, $`r > 1`, $`r > n/2`,
  $`F \in L^q`, $`q > 2`, $`q > n`, the data enter through $`\|f\|_{L^r} / \lambda` and
  $`\|F\|_{L^q} / \lambda` with their Morrey gains (Gilbarg–Trudinger, Theorem 8.24), for every
  exponent $`\alpha < \alpha_0` at most both gains, where $`\alpha_0` depends neither on $`\sigma`
  nor on $`r` and $`q`.
* *De Giorgi's estimates for a mass coefficient of either sign.* On balls with
  $`\beta R \le \sigma \lambda` and $`\gamma R^2 \le \sigma \lambda`, with no sign condition on $`c`
  and a right-hand side $`f + \partial_i F^i` as above, a weak solution satisfies
  $`|u| \le D (R^{-n/2} \|u\|_{L^2(B(x_0, R))} + (R^{2-n/r} \|f\|_{L^r} + R^{1-n/q} \|F\|_{L^q}) / \lambda)`
  on $`B(x_0, R/2)`, and its precise representative is $`\alpha`-Hölder on every set $`K` whose
  closed $`R`-thickening lies in $`\Omega`, with constant
  $`C R^{-\alpha} (R^{-n/2} \|u\|_{L^2(\Omega)} + (R^{2-n/r} \|f\|_{L^r} + R^{1-n/q} \|F\|_{L^q}) / \lambda)`
  (Gilbarg–Trudinger, Theorems 8.17 and 8.24;
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le)}`exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le)}`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le`,
  and for $`f = 0`, $`F = 0`,
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le)}`exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le`).
  On every compact subset of $`\Omega` the precise representative of a weak solution of the
  homogeneous equation is $`\alpha`-Hölder with $`\alpha` depending only on $`\mathrm{ratio}`, the
  dimension and the Haar normalization, not on $`\beta` or $`\gamma`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder)}`exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder`);
  in particular it is continuous on $`\Omega`
  ({forward}`TauCeti.PDE.IsUniformlyEllipticAE.continuousOn_preciseRepresentative_lowerOrder`).
* *Moser's iteration for small powers.* A weak supersolution with $`u \ge \varepsilon > 0` and $`c`
  of either sign satisfies, on every ball $`B(x_0, R) \subseteq \Omega`,
  $`\left(\frac{1}{|B(x_0, R/2)|}\int_{B(x_0, R/2)} u^s\right)^{1/s} \le D \left(1 + \sqrt{(\beta R/\lambda)^2 + \gamma R^2/\lambda}\right)^e \left(\frac{1}{|B(x_0, R)|}\int_{B(x_0, R)} u^p\right)^{1/p}`
  for $`0 < p \le 2` and $`(n - 2) s < n`, with $`D` and $`e` independent of $`\varepsilon`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder)}`exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder`).
* *Moser's weak Harnack and Harnack inequalities.* On balls with $`\beta r \le \sigma \lambda` and
  $`\gamma r^2 \le \sigma \lambda`, a nonnegative weak supersolution satisfies
  $`\left(\frac{1}{|B(x_0, r)|}\int_{B(x_0, r)} u^s\right)^{1/s} \le C u(x)` for $`(n - 2) s < n`,
  and a nonnegative weak solution satisfies $`u(y) \le C u(x)` for almost every
  $`x, y \in B(x_0, r)`, with no sign condition on $`c` (Gilbarg–Trudinger, Theorems 8.18 and 8.20).
  With a right-hand side $`f + \partial_i F^i`, $`f \in L^p`, $`p > 1`, $`p > n/2`, $`F \in L^q`,
  $`q > 2`, $`q > n`, and $`c \ge 0`, the same holds with $`u(x)` replaced by
  $`u(x) + (r^{2 - n/p} \|f\|_{L^p} + r^{1 - n/q} \|F\|_{L^q}) / \lambda`
  ({forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence)}`exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence`
  and
  {forward (full := TauCeti.PDE.IsUniformlyEllipticAE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence)}`exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence`).
* *The strong maximum principle.* On a connected $`\Omega`, a weak subsolution with $`u \le M` and
  $`c M \ge 0` which attains the essential supremum $`M` near a point, or on a compact subset, is
  constant
  ({forward}`TauCeti.PDE.IsUniformlyEllipticAE.ae_value_eq_of_frequently_sub_lt_lowerOrder`), and
  dually for weak supersolutions (Gilbarg–Trudinger, Theorem 8.19). Taking $`b = 0` and $`c = 0`
  gives the strong maximum principle for $`-\partial_i(a^{ij} \partial_j u)`.

## The argument

Every statement reduces to its counterpart for the pointwise operator-bound predicate
{name}`TauCeti.PDE.UniformlyEllipticOn` with constants $`(1, \mathrm{ratio})`. Dividing all three
coefficients by $`\lambda` multiplies the energy form by $`\lambda^{-1}`, so the weak solutions,
subsolutions and supersolutions of the operators with coefficients $`(a, b, c)` and
$`(\lambda^{-1} a, \lambda^{-1} b, \lambda^{-1} c)` coincide, and changing $`\lambda^{-1} a` on a
null set gives a field satisfying the operator bound everywhere
({name}`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_energyFormH1_eq`). The
lower-order coefficients $`\lambda^{-1} b` and $`\lambda^{-1} c` are bounded by $`\beta / \lambda`
and $`\gamma / \lambda`, and the right-hand sides become $`\lambda^{-1} f` and $`\lambda^{-1} F`, so
the dimensionless quantities $`\beta R/\lambda`, $`\gamma R^2/\lambda`, $`\|f\|/\lambda` and
$`\|F\|/\lambda` in the operator-bound estimates at $`\lambda = 1` are exactly those of the original
equation.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorems 8.17–8.20, 8.22 and 8.24.
-/

public section

open MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-! ### The normalized lower-order coefficients -/

/-- Dividing a coefficient bounded by $`\beta` on {lean}`s` by $`\lambda > 0` gives one bounded by
$`\beta / \lambda`.
-/
private theorem norm_inv_smul_apply_le {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam beta : ℝ} (hlam : 0 < lam) {s : Set X} {b : X → E} (hb : ∀ x ∈ s, ‖b x‖ ≤ beta) :
    ∀ x ∈ s, ‖(lam⁻¹ • b) x‖ ≤ beta / lam := fun x hx =>
  (norm_inv_smul_le_iff hlam).2 (by rw [mul_div_cancel₀ beta hlam.ne']; exact hb x hx)

/-- Dividing a nonnegative mass coefficient by $`\lambda \ge 0` keeps it nonnegative. -/
private theorem inv_smul_apply_nonneg {X : Type*} {lam : ℝ} (hlam : 0 ≤ lam) {s : Set X}
    {c : X → ℝ} (hc : ∀ x ∈ s, 0 ≤ c x) :
    ∀ x ∈ s, 0 ≤ (lam⁻¹ • c) x := fun x hx =>
  smul_nonneg (inv_nonneg.2 hlam) (hc x hx)

/-- Dividing a mass coefficient by $`\lambda \ge 0` keeps the sign condition $`c M \ge 0` of the
strong maximum principle. -/
private theorem ae_inv_smul_apply_mul_nonneg {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {lam M : ℝ} (hlam : 0 ≤ lam) {c : X → ℝ} (hcM : ∀ᵐ x ∂ν, 0 ≤ c x * M) :
    ∀ᵐ x ∂ν, 0 ≤ (lam⁻¹ • c) x * M := by
  filter_upwards [hcM] with x hx
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonneg (inv_nonneg.2 hlam) hx

/-- Dividing a mass coefficient by $`\lambda \ge 0` keeps the sign condition $`c m \le 0` of the
strong minimum principle. -/
private theorem ae_inv_smul_apply_mul_nonpos {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {lam m : ℝ} (hlam : 0 ≤ lam) {c : X → ℝ} (hcm : ∀ᵐ x ∂ν, c x * m ≤ 0) :
    ∀ᵐ x ∂ν, (lam⁻¹ • c) x * m ≤ 0 := by
  filter_upwards [hcm] with x hx
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hlam) hx

/-- A smallness condition $`\beta R \le \sigma \lambda` is the condition
$`(\beta / \lambda) R \le \sigma \cdot 1` at $`\lambda = 1`. -/
private theorem div_mul_le_mul_one {lam beta R σ : ℝ} (hlam : 0 < lam)
    (h : beta * R ≤ σ * lam) : beta / lam * R ≤ σ * 1 := by
  rwa [mul_one, div_mul_eq_mul_div, div_le_iff₀ hlam]

/-- The dimensionless size of a lower-order coefficient at $`\lambda = 1`, after dividing it by
$`\lambda`. -/
private theorem div_mul_div_one (beta lam R : ℝ) : beta / lam * R / 1 = beta * R / lam := by
  rw [div_one, div_mul_eq_mul_div]

namespace IsUniformlyEllipticAE

/-! ### Local boundedness -/

/-- *Local boundedness of weak subsolutions with lower-order terms under inverse-coercive
ellipticity (De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity ratio. In every dimension
$`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`, the dimension and the normalization
of the additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, and let $`b` and $`c` be
measurable with $`\|b\| \le \beta`, $`\|c\| \le \gamma` and $`c \ge 0` on $`\Omega`. Let
$`u \in H^1(\Omega)` be a weak subsolution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`, that is $`a(u, v) \le 0` for
every nonnegative $`v \in H^1_0(\Omega)`. Then for every level $`k \ge 0` and every ball
$`B(x_0, R) \subseteq \Omega`,

$`u \le k + D (1 + (\beta R/\lambda)^2)^n R^{-n/2} \left(\int_{B(x_0, R)} ((u - k)^+)^2\right)^{1/2}`
almost everywhere on $`B(x_0, R/2)`.

The bound $`\gamma` does not enter the constant. -/
theorem exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2} {k : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      0 ≤ k → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ k + D * (1 + (beta * R / lam) ^ 2) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, max (W1p.value u x - k) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_add_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u k x₀ R} h hratio ha hb hc hbb hcb hc0 hu
    hk hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) hu' hk hball
  simpa only [div_mul_div_one] using key

/-- *Local boundedness of weak solutions with lower-order terms under inverse-coercive ellipticity
(De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity ratio. In every dimension $`n \ge 1`
there is $`D > 0`, depending only on {lean}`ratio`, the dimension and the normalization of the
additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, and let $`b` and $`c` be
measurable with $`\|b\| \le \beta`, $`\|c\| \le \gamma` and $`c \ge 0` on $`\Omega`. Let
$`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`. Then for every ball
$`B(x_0, R) \subseteq \Omega`,

$`|u| \le D (1 + (\beta R/\lambda)^2)^n R^{-n/2} \|u\|_{L^2(B(x_0, R))}` almost everywhere on
$`B(x_0, R/2)`. -/
theorem exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder_of_nonneg
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * (1 + (beta * R / lam) ^ 2) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder_of_nonneg
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hc0 hu
    hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) hu' hball
  simpa only [div_mul_div_one] using key

/-- *Local boundedness of weak subsolutions with a mass coefficient of either sign under
inverse-coercive ellipticity (De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity ratio. In
every dimension $`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`, the dimension and the
normalization of the additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, with no
condition on the sign of $`c`. Let $`u \in H^1(\Omega)` be a weak subsolution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`. Then for every ball
$`B(x_0, R) \subseteq \Omega`,

$`u \le D (1 + (\beta R/\lambda)^2 + \gamma R^2/\lambda)^n R^{-n/2} \left(\int_{B(x_0, R)} (u^+)^2\right)^{1/2}`
almost everywhere on $`B(x_0, R/2)`. -/
theorem exists_ae_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ D * (1 + (beta * R / lam) ^ 2 + gamma * R ^ 2 / lam) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, max (W1p.value u x) 0 ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hu
    hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hball
  simpa only [div_mul_div_one] using key

/-- *Local boundedness of weak solutions with a mass coefficient of either sign under
inverse-coercive ellipticity (De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity ratio. In
every dimension $`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`, the dimension and the
normalization of the additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, and let
$`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, with no
condition on the sign of $`c`. Let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`. Then for every ball
$`B(x_0, R) \subseteq \Omega`,

$`|u| \le D (1 + (\beta R/\lambda)^2 + \gamma R^2/\lambda)^n R^{-n/2} \|u\|_{L^2(B(x_0, R))}` almost
everywhere on $`B(x_0, R/2)`. -/
theorem exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
    [Nonempty ι] (ratio : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        |W1p.value u x| ≤ D * (1 + (beta * R / lam) ^ 2 + gamma * R ^ 2 / lam) ^ Fintype.card ι *
          R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_pow_mul_rpow_mul_sqrt_setIntegral_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hu
    hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  have key := hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hball
  simpa only [div_mul_div_one] using key

/-- *Local boundedness in $`L^p` of weak subsolutions with a mass coefficient of either sign under
inverse-coercive ellipticity (De Giorgi).* Fix a bound {lean}`ratio` for the ellipticity ratio, a
bound {lean}`σ` for $`\beta R/\lambda` and $`\gamma R^2/\lambda`, and an exponent $`0 < p \le 2`. In
every dimension $`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`, {lean}`σ`, {lean}`p`,
the dimension and the normalization of the additive Haar measure {lean}`mu`, such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily
symmetric, let $`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on
$`\Omega`, with no condition on the sign of $`c`, and let $`u \in H^1(\Omega)` be a weak subsolution
of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`. Then on every ball
$`B(x_0, R) \subseteq \Omega` with $`\beta R \le \sigma \lambda` and
$`\gamma R^2 \le \sigma \lambda`,

$`u \le D R^{-n/p} (\int_{B(x_0, R)} (u^+)^p)^{1/p}` almost everywhere on $`B(x_0, R/2)`. -/
theorem exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder [Nonempty ι] (ratio σ : ℝ)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        W1p.value u x ≤ D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, max (W1p.value u x) 0 ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ := PDE.exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder
    (mu := mu) (lam := 1) (Lam := ratio) σ hp hp2
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u x₀ R} h hratio ha hb hc hbb hcb hu hball
    hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos hratio ha hu
  exact hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- *Moser's lower bound from negative powers, with lower-order terms, under inverse-coercive
ellipticity.* Fix a bound {lean}`ratio` for the ellipticity ratio, a bound $`\sigma \ge 0` for
$`\beta R/\lambda` and $`\gamma R^2/\lambda`, and an exponent $`p > 0`. In every dimension
$`n \ge 1` there is $`D > 0`, depending only on {lean}`ratio`, {lean}`σ`, {lean}`p`, the dimension
and the normalization of the additive Haar measure {lean}`mu`, such that the following holds. Let
$`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let
$`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let
$`u \in H^1(\Omega)` be a weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0` with $`u \ge m` almost everywhere
for some $`m > 0`. Then on every ball $`B(x_0, R) \subseteq \Omega` with
$`\beta R \le \sigma \lambda` and $`\gamma R^2 \le \sigma \lambda`,

$`u^{-1} \le D R^{-n/p} (\int_{B(x_0, R)} u^{-p})^{1/p}` almost everywhere on $`B(x_0, R/2)`.

The constant does not depend on $`m`, and no sign condition on $`c` is needed. -/
theorem exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder [Nonempty ι]
    (ratio : ℝ) {p σ : ℝ} (hp : 0 < p) (hσ : 0 ≤ σ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2} {m : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) →
      0 < m → (∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)),
        (W1p.value u x)⁻¹ ≤ D * R ^ (-(Fintype.card ι : ℝ) / p) *
          (∫ x in ball x₀ R, (W1p.value u x)⁻¹ ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, hD, hbound⟩ := PDE.exists_ae_inv_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder
    (mu := mu) (lam := 1) (Lam := ratio) hp hσ
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma u m x₀ R} h hratio ha hb hc hbb hcb hu hm hum
    hR hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  exact hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hm hum hR hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-! ### Oscillation decay -/

/-- *Power-law oscillation decay with a drift under inverse-coercive ellipticity (De Giorgi).* Fix a
bound {lean}`ratio` for the ellipticity ratio and a bound {lean}`σ` for $`\beta R/\lambda`. In every
dimension $`n \ge 1` there are $`\alpha \in (0, 1]` and $`C > 0`, depending only on {lean}`ratio`,
{lean}`σ`, the dimension and the normalization of the additive Haar measure {lean}`mu`, such that
the following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` be measurable with
$`\|b\| \le \beta` on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u = 0`. If $`B(x_0, R) \subseteq \Omega`,
$`\beta R \le \sigma \lambda` and $`u \in [m, M]` almost everywhere on $`B(x_0, R)`, then for every
radius $`0 < r \le R`, almost everywhere on $`B(x_0, r)` the function $`u` takes values in an
interval of length $`C (r / R)^{\alpha} (M - m)`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift [Nonempty ι] (ratio σ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R r m M : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b 0 u (v : W1p mu Omega 2) = 0) →
      0 < r → r ≤ R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      (∀ᵐ x ∂mu.restrict (ball x₀ R), W1p.value u x ∈ Icc m M) →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
        W1p.value u x ∈ Icc m' (m' + C * (r / R) ^ α * (M - m)) := by
  obtain ⟨α, C, hα, hα1, hC, hpow⟩ :=
    PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_sub_drift (mu := mu) (lam := 1) (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b beta u x₀ R r m M} h hratio ha hb hbb hu hr
    hrR hball hσ hmM => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero] at hu'
  exact hpow h' ha' (hb.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hbb) hu' hr hrR hball
    (div_mul_le_mul_one h.pos hσ) hmM

/-- *De Giorgi's interior oscillation estimate with a drift under inverse-coercive ellipticity.* Fix
a bound {lean}`ratio` for the ellipticity ratio and a bound {lean}`σ` for $`\beta R/\lambda`. In
every dimension $`n \ge 1` there are $`\alpha \in (0, 1]` and $`C > 0`, depending only on
{lean}`ratio`, {lean}`σ`, the dimension and the normalization of the additive Haar measure
{lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` be measurable with
$`\|b\| \le \beta` on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u = 0`. If $`B(x_0, R) \subseteq \Omega`,
$`\beta R \le \sigma \lambda` and $`0 < r \le R/2`, then almost everywhere on $`B(x_0, r)` the
function $`u` takes values in an interval of length

$`C (r / R)^{\alpha} R^{-n/2} \|u\|_{L^2(B(x_0, R))}`. -/
theorem exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift [Nonempty ι]
    (ratio σ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {beta : ℝ} {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {R r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b 0 u (v : W1p mu Omega 2) = 0) →
      0 < r → r ≤ R / 2 → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam →
      ∃ m' : ℝ, ∀ᵐ x ∂mu.restrict (ball x₀ r),
        W1p.value u x ∈ Icc m' (m' + C * (r / R) ^ α * (R ^ (-(Fintype.card ι : ℝ) / 2) *
          √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu))) := by
  obtain ⟨α, C, hα, hα1, hC, hosc⟩ :=
    PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_rpow_mul_sqrt_setIntegral_drift (mu := mu)
      (lam := 1) (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b beta u x₀ R r} h hratio ha hb hbb hu hr hrR
    hball hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  rw [smul_zero] at hu'
  exact hosc h' ha' (hb.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hbb) hu' hr hrR hball
    (div_mul_le_mul_one h.pos hσ)

/-! ### Hölder continuity -/

/-- *De Giorgi's theorem with lower-order terms under inverse-coercive ellipticity*
(Gilbarg–Trudinger, Theorem 8.24). Fix a bound {lean}`ratio` for the ellipticity ratio and a bound
{lean}`σ` for $`\beta R/\lambda`. There are $`\alpha \in (0, 1]` and $`C > 0`, depending only on
{lean}`ratio`, {lean}`σ`, the dimension and the normalization of the additive Haar measure
{lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`0 \le c \le \gamma` on $`\Omega`, and let
$`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`. If the closed $`R`-thickening of a
set $`K` lies in $`\Omega` and $`\beta R \le \sigma \lambda`, then the precise representative of
$`u` is Hölder continuous on $`K` with exponent $`\alpha` and constant

$`C R^{-\alpha} (1 + \gamma R^2/\lambda) R^{-n/2} \|u\|_{L^2(\Omega)}`.

The precise representative agrees with $`u` almost everywhere on $`\Omega`
({name}`TauCeti.W1p.ae_eq_preciseRepresentative`). -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder
    (ratio σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in Omega, W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder (mu := mu) (lam := 1) (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b c beta gamma u K R} h hratio ha hb hc hbb hcb
    hc0 hu hR hRK hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  have key := hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) hu' hR hRK (div_mul_le_mul_one h.pos hσ)
  simpa only [div_mul_div_one] using key

/-- *Continuity of weak solutions with lower-order terms under inverse-coercive ellipticity.* Let
{lean}`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense, let
{lean}`b` and {lean}`c` be measurable and bounded on $`\Omega`, {lean}`c` of either sign, and let
$`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`. Then the precise representative of
{lean}`u`, which agrees with {lean}`u` almost everywhere on $`\Omega`, is continuous on $`\Omega`.
-/
theorem continuousOn_preciseRepresentative_lowerOrder {lam Lam : ℝ}
    {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
    {u : W1p mu Omega 2}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) :
    ContinuousOn (preciseRepresentative mu (W1p.value u)) Omega := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact PDE.continuousOn_preciseRepresentative_lowerOrder h' ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hu'

/-! ### A right-hand side $`f + \partial_i F^i` -/

/-- *Local boundedness with lower-order terms and a right-hand side under inverse-coercive
ellipticity* (Gilbarg–Trudinger, Theorem 8.17). Let $`n \ge 1` be the dimension, let $`r > 1` with
$`r > n/2`, let $`q > 2` with $`q > n`, and fix a bound {lean}`ratio` for the ellipticity ratio and
a bound {lean}`σ` for $`\beta R/\lambda`. There is $`D > 0`, depending only on {lean}`ratio`,
{lean}`σ`, $`n`, {lean}`r`, {lean}`q` and the normalization of {lean}`mu`, such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily
symmetric, let $`b` and $`c` be measurable with $`\|b\| \le \beta` and $`0 \le c \le \gamma` on
$`\Omega`, and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f + \partial_i F^i` with
$`f \in L^r(B(x_0, R))` and $`F \in L^q(B(x_0, R); \mathbb{R}^n)`. If $`B(x_0, R) \subseteq \Omega`
and $`\beta R \le \sigma \lambda`, then almost everywhere on $`B(x_0, R/2)`

$`|u| \le D (R^{-n/2} \|u\|_{L^2(B(x_0, R))} + (R^{2 - n/r} \|f\|_{L^r(B(x_0, R))} + R^{1 - n/q} \|F\|_{L^q(B(x_0, R))}) / \lambda)`.

The constant does not depend on the bound $`\gamma`. -/
theorem exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hc0 hf
    hF hu hR hball hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  refine (hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hR hball
    (div_mul_le_mul_one h.pos hσ)).mono fun x hx => hx.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- *De Giorgi's theorem with lower-order terms and a right-hand side under inverse-coercive
ellipticity* (Gilbarg–Trudinger, Theorem 8.24). Let $`n \ge 1` be the dimension and fix a bound
{lean}`ratio` for the ellipticity ratio. There is an exponent $`\alpha_0 \in (0, 1]`, depending only
on {lean}`ratio`, $`n` and the normalization of the additive Haar measure {lean}`mu`, with the
following property. Let $`r > 1` with $`r > n/2`, let $`q > 2` with $`q > n`, fix a bound $`\sigma`
for $`\beta R/\lambda`, and let $`0 < \alpha < \alpha_0` with $`\alpha \le 2 - n/r` and
$`\alpha \le 1 - n/q`. There is $`C > 0`, depending only on these quantities, such that the
following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive
sense with constants $`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not
necessarily symmetric, let $`b` and $`c` be measurable with $`\|b\| \le \beta` and
$`0 \le c \le \gamma` on $`\Omega`, let $`f \in L^r(\Omega)` and $`F \in L^q(\Omega; \mathbb{R}^n)`,
and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f + \partial_i F^i`. If the closed
$`R`-thickening of a set $`K` lies in $`\Omega` and $`\beta R \le \sigma \lambda`, then the precise
representative of $`u` is Hölder continuous on $`K` with exponent $`\alpha` and constant

$`C R^{-\alpha} (1 + \gamma R^2/\lambda) (R^{-n/2} \|u\|_{L^2(\Omega)} + (R^{2 - n/r} \|f\|_{L^r(\Omega)} +`
$`R^{1 - n/q} \|F\|_{L^q(\Omega)}) / \lambda)`.

The precise representative agrees with $`u` almost everywhere on $`\Omega`
({name}`TauCeti.W1p.ae_eq_preciseRepresentative`). -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (1 + gamma * R ^ 2 / lam) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence (mu := mu)
      (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn σ hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u K R} h hratio ha hb hc hbb
    hcb hc0 hf hF hu hR hRK hσ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  have key := hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hR hRK
    (div_mul_le_mul_one h.pos hσ)
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-! ### A right-hand side and a mass coefficient of either sign -/

/-- *Local boundedness with a right-hand side and a mass coefficient of either sign under
inverse-coercive ellipticity* (Gilbarg–Trudinger, Theorem 8.17). Let $`n \ge 1` be the dimension,
let $`r > 1` with $`r > n/2`, let $`q > 2` with $`q > n`, and fix a bound {lean}`ratio` for the
ellipticity ratio and a bound {lean}`σ` for $`\beta R/\lambda` and $`\gamma R^2/\lambda`. There is
$`D > 0`, depending only on {lean}`ratio`, {lean}`σ`, $`n`, {lean}`r`, {lean}`q` and the
normalization of {lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly
elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, $`c` of either sign, and let
$`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f + \partial_i F^i` with
$`f \in L^r(B(x_0, R))` and $`F \in L^q(B(x_0, R); \mathbb{R}^n)`. If $`B(x_0, R) \subseteq \Omega`,
$`\beta R \le \sigma \lambda` and $`\gamma R^2 \le \sigma \lambda`, then almost everywhere on
$`B(x_0, R/2)`

$`|u| \le D (R^{-n/2} \|u\|_{L^2(B(x_0, R))} + (R^{2 - n/r} \|f\|_{L^r(B(x_0, R))} + R^{1 - n/q} \|F\|_{L^q(B(x_0, R))}) / \lambda)`.

For $`c \ge 0` the condition on $`\gamma` is not needed and $`D` does not depend on it: see
{name}`exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence` in this namespace. -/
theorem exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict (ball x₀ R)) → MemLp F q (mu.restrict (ball x₀ R)) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ (R / 2)), |W1p.value u x| ≤
        D * (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ x in ball x₀ R, W1p.value u x ^ 2 ∂mu) +
          (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict (ball x₀ R))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ R))).toReal) / lam) := by
  obtain ⟨D, hD, hbound⟩ :=
    PDE.exists_ae_abs_value_le_mul_add_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨D, hD, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hf
    hF hu hR hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  refine (hbound h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hu' hR hball (div_mul_le_mul_one h.pos hβ)
    (div_mul_le_mul_one h.pos hγ)).mono fun x hx => hx.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- *De Giorgi's theorem with a right-hand side and a mass coefficient of either sign under
inverse-coercive ellipticity* (Gilbarg–Trudinger, Theorem 8.24). Let $`n \ge 1` be the dimension and
fix a bound {lean}`ratio` for the ellipticity ratio. There is an exponent $`\alpha_0 \in (0, 1]`,
depending only on {lean}`ratio`, $`n` and the normalization of the additive Haar measure {lean}`mu`,
with the following property. Let $`r > 1` with $`r > n/2`, let $`q > 2` with $`q > n`, fix a bound
$`\sigma` for $`\beta R/\lambda` and $`\gamma R^2/\lambda`, and let $`0 < \alpha < \alpha_0` with
$`\alpha \le 2 - n/r` and $`\alpha \le 1 - n/q`. There is $`C > 0`, depending only on these
quantities, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, $`c` of either sign, let
$`f \in L^r(\Omega)` and $`F \in L^q(\Omega; \mathbb{R}^n)`, and let $`u \in H^1(\Omega)` be a weak
solution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f + \partial_i F^i`. If
the closed $`R`-thickening of a set $`K` lies in $`\Omega`, $`\beta R \le \sigma \lambda` and
$`\gamma R^2 \le \sigma \lambda`, then the precise representative of $`u` is Hölder continuous on
$`K` with exponent $`\alpha` and constant

$`C R^{-\alpha} (R^{-n/2} \|u\|_{L^2(\Omega)} + (R^{2 - n/r} \|f\|_{L^r(\Omega)} + R^{1 - n/q} \|F\|_{L^q(\Omega)}) / \lambda)`.

The precise representative agrees with $`u` almost everywhere on $`\Omega`
({name}`TauCeti.W1p.ae_eq_preciseRepresentative`). For $`c \ge 0` the condition on $`\gamma` is not
needed, at the cost of the factor $`1 + \gamma R^2/\lambda` in the constant: see
{name}`exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence` in this
namespace. -/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
    [Nonempty ι] (ratio : ℝ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ 1 ∧ ∀ {r q : ℝ≥0}, 1 < r → (Fintype.card ι : ℝ) < 2 * r →
    2 < (q : ℝ) → (Fintype.card ι : ℝ) < q → ∀ (σ : ℝ) {α : ℝ≥0}, 0 < α → (α : ℝ) < α₀ →
    (α : ℝ) ≤ 2 - (Fintype.card ι : ℝ) / r → (α : ℝ) ≤ 1 - (Fintype.card ι : ℝ) / q →
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {f : EuclideanSpace ℝ ι → ℝ} {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      MemLp f r (mu.restrict Omega) → MemLp F q (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) *
          (R ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in Omega, W1p.value u y ^ 2 ∂mu) +
            (R ^ (2 - (Fintype.card ι : ℝ) / r) * (eLpNorm f r (mu.restrict Omega)).toReal +
              R ^ (1 - (Fintype.card ι : ℝ) / q) *
                (eLpNorm F q (mu.restrict Omega)).toReal) / lam)).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α₀, hα₀, hα₀1, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_memLp_add_divergence_of_mul_sq_le
      (mu := mu) (lam := 1) (Lam := ratio)
  refine ⟨α₀, hα₀, hα₀1, fun {r q} hr hrn hq hqn σ {α} hα hαα₀ hαr hαq => ?_⟩
  obtain ⟨C, hC, hhol⟩ := hhol hr hrn hq hqn σ hα hαα₀ hαr hαq
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u K R} h hratio ha hb hc hbb
    hcb hf hF hu hR hRK hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  have key := hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) (hf.const_smul lam⁻¹)
    (hF.const_smul lam⁻¹) hu' hR hRK (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le, div_one] at key
  exact key.mono_const (Real.toNNReal_le_toNNReal (le_of_eq (by ring)))

/-- *De Giorgi's theorem with lower-order terms and a mass coefficient of either sign under
inverse-coercive ellipticity.* Fix a bound {lean}`ratio` for the ellipticity ratio and a bound
{lean}`σ` for $`\beta R/\lambda` and $`\gamma R^2/\lambda`. There are $`\alpha \in (0, 1]` and
$`C > 0`, depending only on {lean}`ratio`, {lean}`σ`, the dimension and the normalization of the
additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and
uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, $`c` of either sign, and let
$`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`. If the closed $`R`-thickening of a
set $`K` lies in $`\Omega`, $`\beta R \le \sigma \lambda` and $`\gamma R^2 \le \sigma \lambda`, then
the precise representative of $`u` is Hölder continuous on $`K` with exponent $`\alpha` and constant
$`C R^{-\alpha} R^{-n/2} \|u\|_{L^2(\Omega)}`.

For $`c \ge 0` the condition on $`\gamma` is not needed, at the cost of the factor
$`1 + \gamma R^2/\lambda` in the constant:
{name}`TauCeti.PDE.IsUniformlyEllipticAE.exists_holderOnWith_preciseRepresentative_lowerOrder`.
-/
theorem exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (ratio σ : ℝ) :
    ∃ (α : ℝ≥0) (C : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      0 < R → cthickening R K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) → beta * R ≤ σ * lam →
      gamma * R ^ 2 ≤ σ * lam →
        HolderOnWith (C * R ^ (-(α : ℝ)) * (R ^ (-(Fintype.card ι : ℝ) / 2) *
            √(∫ y in Omega, W1p.value u y ^ 2 ∂mu))).toNNReal α
          (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, C, hα, hα1, hC, hhol⟩ :=
    PDE.exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (mu := mu) (lam := 1)
      (Lam := ratio) σ
  refine ⟨α, C, hα, hα1, hC, fun {lam Lam Omega a b c beta gamma u K R} h hratio ha hb hc hbb hcb
    hu hR hRK hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  exact hhol h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hR hRK
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- *De Giorgi's theorem with lower-order terms on compact sets under inverse-coercive ellipticity.*
Fix a bound {lean}`ratio` for the ellipticity ratio. There is $`\alpha \in (0, 1]`, depending only
on {lean}`ratio`, the dimension and the normalization of the additive Haar measure {lean}`mu`, such
that the following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable and bounded on $`\Omega`, $`c` of either sign, and let $`u \in H^1(\Omega)` be a weak
solution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0`. Then the precise
representative of $`u` is Hölder continuous with exponent $`\alpha` on every compact
$`K \subseteq \Omega`.

The exponent depends neither on $`\lambda` and $`\Lambda` separately nor on the bounds $`\beta` and
$`\gamma` of the lower-order coefficients: around a compact set the radius $`R` of the estimate on
thickenings, in this namespace
{name}`exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le`, can be chosen with
$`\beta R \le \lambda` and $`\gamma R^2 \le \lambda`. The Hölder constant depends on $`K` through
that radius, and no constant independent of the distance from $`K` to $`\partial\Omega` exists
({name (scope := "TauCeti.Analysis.PDE.Regularity.HolderContinuity.Scaling")}`TauCeti.PDE.not_exists_forall_holderOnWith_preciseRepresentative_of_isCompact`).
-/
theorem exists_holderOnWith_preciseRepresentative_of_isCompact_lowerOrder (ratio : ℝ) :
    ∃ α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ {lam Lam : ℝ}
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ}
      {u : W1p mu Omega 2} {K : Set (EuclideanSpace ℝ ι)},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      IsCompact K → K ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
        ∃ C : ℝ≥0, HolderOnWith C α (preciseRepresentative mu (W1p.value u)) K := by
  obtain ⟨α, _, hα, hα1, -, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_lowerOrder_of_mul_sq_le (mu := mu) ratio 1
  refine ⟨α, hα, hα1, fun {lam Lam Omega a b c beta gamma u K} h hratio ha hb hc hbb hcb hu hK
    hKΩ => ?_⟩
  obtain ⟨R, hR, hRK, hβ, hγ⟩ :=
    exists_pos_cthickening_subset_mul_le_of_isCompact beta gamma h.pos hK Omega.isOpen hKΩ
  exact ⟨_, hhol h hratio ha hb hc hbb hcb hu hR hRK (by rwa [one_mul]) (by rwa [one_mul])⟩

/-! ### The Harnack inequalities -/

/-- *Moser's iteration for small positive powers with lower-order terms under inverse-coercive
ellipticity.* Let $`n \ge 1` be the dimension and fix a bound {lean}`ratio` for the ellipticity
ratio. For exponents $`0 < p \le 2` and $`s > 0` with $`(n - 2) s < n` there are $`D > 0` and
$`e \ge 0`, depending only on {lean}`ratio`, {lean}`p`, {lean}`s`, the dimension and the
normalization of the additive Haar measure {lean}`mu`, such that the following holds. Let $`a` be
measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with constants
$`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let
$`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let
$`u \in H^1(\Omega)` be a weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0` with $`u \ge \varepsilon` almost
everywhere for some $`\varepsilon > 0`. Then on every ball $`B(x_0, R) \subseteq \Omega`, $`u^s` is
integrable on $`B(x_0, R/2)` and

$`\left(\frac{1}{|B(x_0, R/2)|}\int_{B(x_0, R/2)} u^s\right)^{1/s} \le D \left(1 + \sqrt{(\beta R/\lambda)^2 + \gamma R^2/\lambda}\right)^e \left(\frac{1}{|B(x_0, R)|}\int_{B(x_0, R)} u^p\right)^{1/p}`.

The constants do not depend on $`\varepsilon`, and no sign condition on $`c` is needed. -/
theorem exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder
    [Nonempty ι] (ratio : ℝ) {p s : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ D e : ℝ, 0 < D ∧ 0 ≤ e ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2} {ε : ℝ}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) →
      0 < ε → (∀ᵐ x ∂mu.restrict Omega, ε ≤ W1p.value u x) →
      ball x₀ R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ (R / 2)) mu ∧
        (⨍ y in ball x₀ (R / 2), W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          D * (1 + √((beta * R / lam) ^ 2 + gamma * R ^ 2 / lam)) ^ e *
            (⨍ y in ball x₀ R, W1p.value u y ^ p ∂mu) ^ p⁻¹ := by
  obtain ⟨D, e, hD, he, hmoser⟩ :=
    PDE.exists_setAverage_rpow_rpow_inv_le_mul_setAverage_rpow_rpow_inv_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio) hp hp2 hs hsn
  refine ⟨D, e, hD, he, fun {lam Lam Omega a b c beta gamma u ε x₀ R} h hratio ha hb hc hbb hcb hu
    hε hεu hball => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  have key := hmoser h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hε hεu hball
  rwa [div_mul_div_one, div_mul_div_one] at key

/-- *Moser's weak Harnack inequality with lower-order terms under inverse-coercive ellipticity.* Let
$`n \ge 1` be the dimension, fix a bound {lean}`ratio` for the ellipticity ratio and a bound
{lean}`σ` for $`\beta r/\lambda` and $`\gamma r^2/\lambda`. For every exponent $`s > 0` with
$`(n - 2) s < n` there is $`C > 0`, depending only on {lean}`ratio`, {lean}`σ`, {lean}`s`, the
dimension and the normalization of the additive Haar measure {lean}`mu`, such that the following
holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the inverse-coercive sense with
constants $`\lambda, \Lambda`, $`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily
symmetric, let $`b` and $`c` be measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on
$`\Omega`, and let $`u \in H^1(\Omega)` be a nonnegative weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0`. Then on every ball with
$`B(x_0, 2r) \subseteq \Omega`, $`\beta r \le \sigma \lambda` and $`\gamma r^2 \le \sigma \lambda`,
$`u^s` is integrable on $`B(x_0, r)` and

$`\left(\frac{1}{|B(x_0, r)|}\int_{B(x_0, r)} u^s\right)^{1/s} \le C u(x)` for almost every
$`x \in B(x_0, r)`.

The constant does not depend on the sign of $`c`. -/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder
    [Nonempty ι] (ratio σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ (2 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * r ≤ σ * lam → gamma * r ^ 2 ≤ σ * lam →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ r) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ r),
        (⨍ y in ball x₀ r, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hweak⟩ :=
    PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_lowerOrder
      (mu := mu) (lam := 1) (Lam := ratio) σ hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma u x₀ r} h hratio ha hb hc hbb hcb hu hu0 hball
    hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg hratio ha hu
  exact hweak h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hu0 hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- *Moser's Harnack inequality with lower-order terms under inverse-coercive ellipticity.* Let
$`n \ge 1` be the dimension, fix a bound {lean}`ratio` for the ellipticity ratio and a bound
{lean}`σ` for $`\beta r/\lambda` and $`\gamma r^2/\lambda`. There is $`C > 0`, depending only on
{lean}`ratio`, {lean}`σ`, the dimension and the normalization of the additive Haar measure
{lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly elliptic on
$`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let $`u \in H^1(\Omega)`
be a weak solution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = 0` with
$`u \ge 0` almost everywhere. Then on every ball with $`B(x_0, 4r) \subseteq \Omega`,
$`\beta r \le \sigma \lambda` and $`\gamma r^2 \le \sigma \lambda`,

$`u(y) \le C u(x)` for almost every $`x, y \in B(x_0, r)`,

that is, $`\operatorname*{ess\,sup}_{B(x_0, r)} u \le C \operatorname*{ess\,inf}_{B(x_0, r)} u`. The
constant does not depend on the sign of $`c`. -/
theorem exists_ae_ae_value_le_mul_value_lowerOrder [Nonempty ι]
    (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ (4 * r) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * r ≤ σ * lam → gamma * r ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ r), ∀ᵐ y ∂mu.restrict (ball x₀ r),
        W1p.value u y ≤ C * W1p.value u x := by
  obtain ⟨C, hC, hH⟩ := PDE.exists_ae_ae_value_le_mul_value_lowerOrder (mu := mu) (lam := 1)
    (Lam := ratio) σ
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma u x₀ r} h hratio ha hb hc hbb hcb hu hu0 hball
    hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_eq_zero hratio ha hu
  exact hH h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb) hu' hu0 hball
    (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)

/-- *Moser's weak Harnack inequality with lower-order terms and a right-hand side under
inverse-coercive ellipticity* (Gilbarg–Trudinger, Theorem 8.18). Let $`n \ge 1` be the dimension,
let $`r > 1` with $`r > n/2`, let $`q > 2` with $`q > n`, let $`s > 0` with $`(n - 2) s < n`, and
fix a bound {lean}`ratio` for the ellipticity ratio and a bound {lean}`σ` for $`\beta R/\lambda` and
$`\gamma R^2/\lambda`. There is $`C > 0`, depending only on {lean}`ratio`, {lean}`σ`, $`n`,
{lean}`r`, {lean}`q`, {lean}`s` and the normalization of the additive Haar measure {lean}`mu`, such
that the following holds. Let $`a` be measurable and uniformly elliptic on $`\Omega` in the
inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`0 \le c \le \gamma` on $`\Omega`, and let
$`u \in H^1(\Omega)` be a weak supersolution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge f + \partial_i F^i`, that is
$`\int_\Omega f v - \int_\Omega \langle F, \nabla v \rangle \le a(u, v)` for every nonnegative
$`v \in H^1_0(\Omega)`. If $`B' = B(x_0, 2R) \subseteq \Omega`, $`f \in L^r(B')`,
$`F \in L^q(B'; \mathbb{R}^n)`, $`u \ge 0` almost everywhere on $`B'`, $`\beta R \le \sigma \lambda`
and $`\gamma R^2 \le \sigma \lambda`, then $`u^s` is integrable on $`B(x_0, R)` and for almost every
$`x \in B(x_0, R)`

$`\left(\frac{1}{|B(x_0, R)|}\int_{B(x_0, R)} u^s\right)^{1/s} \le C (u(x) + (R^{2 - n/r} \|f\|_{L^r(B')} + R^{1 - n/q} \|F\|_{L^q(B')}) / \lambda)`.
-/
theorem exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
    [Nonempty ι] {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r)
    (hq : 2 < (q : ℝ)) (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) {s : ℝ} (hs : 0 < s)
    (hsn : ((Fintype.card ι : ℝ) - 2) * s < Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (2 * R))) →
      MemLp F q (mu.restrict (ball x₀ (2 * R))) →
      (∀ v : W1p0 mu Omega 2,
        (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
            ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu ≤
              energyFormH1 a b c u (v : W1p mu Omega 2)) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (2 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (2 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      IntegrableOn (fun y => W1p.value u y ^ s) (ball x₀ R) mu ∧ ∀ᵐ x ∂mu.restrict (ball x₀ R),
        (⨍ y in ball x₀ R, W1p.value u y ^ s ∂mu) ^ s⁻¹ ≤
          C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
              (eLpNorm f r (mu.restrict (ball x₀ (2 * R)))).toReal +
            R ^ (1 - (Fintype.card ι : ℝ) / q) *
              (eLpNorm F q (mu.restrict (ball x₀ (2 * R)))).toReal) /
            lam) := by
  obtain ⟨C, hC, hweak⟩ :=
    PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value_add_lowerOrder_of_memLp_add_divergence
      (mu := mu) (lam := 1) (Lam := ratio) hr hrn hq hqn σ hs hsn
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hc0 hf
    hF hu hu0 hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_setIntegral_sub_setIntegral_le_energyFormH1 hratio ha hu
  obtain ⟨hint, hae⟩ := hweak h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hu0
    hball (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)
  refine ⟨hint, hae.mono fun x hx => hx.trans_eq ?_⟩
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-- *Moser's Harnack inequality with lower-order terms and a right-hand side under inverse-coercive
ellipticity* (Gilbarg–Trudinger, Theorem 8.20). Let $`n \ge 1` be the dimension, let $`r > 1` with
$`r > n/2`, let $`q > 2` with $`q > n`, and fix a bound {lean}`ratio` for the ellipticity ratio and
a bound {lean}`σ` for $`\beta R/\lambda` and $`\gamma R^2/\lambda`. There is $`C > 0`, depending
only on {lean}`ratio`, {lean}`σ`, $`n`, {lean}`r`, {lean}`q` and the normalization of the additive
Haar measure {lean}`mu`, such that the following holds. Let $`a` be measurable and uniformly
elliptic on $`\Omega` in the inverse-coercive sense with constants $`\lambda, \Lambda`,
$`\Lambda \le \mathrm{ratio} \cdot \lambda`, not necessarily symmetric, let $`b` and $`c` be
measurable with $`\|b\| \le \beta` and $`0 \le c \le \gamma` on $`\Omega`, and let
$`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u = f + \partial_i F^i`. If
$`B' = B(x_0, 4R) \subseteq \Omega`, $`f \in L^r(B')`, $`F \in L^q(B'; \mathbb{R}^n)`, $`u \ge 0`
almost everywhere on $`B'`, $`\beta R \le \sigma \lambda` and $`\gamma R^2 \le \sigma \lambda`, then

$`u(y) \le C (u(x) + (R^{2 - n/r} \|f\|_{L^r(B')} + R^{1 - n/q} \|F\|_{L^q(B')}) / \lambda)`

for almost every $`x, y \in B(x_0, R)`. -/
theorem exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence [Nonempty ι]
    {r q : ℝ≥0} (hr : 1 < r) (hrn : (Fintype.card ι : ℝ) < 2 * r) (hq : 2 < (q : ℝ))
    (hqn : (Fintype.card ι : ℝ) < q) (ratio σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam Lam : ℝ} {Omega : Opens (EuclideanSpace ℝ ι)}
      {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {c : EuclideanSpace ℝ ι → ℝ} {beta gamma : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
      {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : W1p mu Omega 2}
      {x₀ : EuclideanSpace ℝ ι} {R : ℝ},
      IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      AEStronglyMeasurable a (mu.restrict Omega) → AEStronglyMeasurable b (mu.restrict Omega) →
      AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma) →
      (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), 0 ≤ c x) →
      MemLp f r (mu.restrict (ball x₀ (4 * R))) →
      MemLp F q (mu.restrict (ball x₀ (4 * R))) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
        ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu -
          ∫ x in Omega, ⟪F x, W1p.gradient (v : W1p mu Omega 2) x⟫_ℝ ∂mu) →
      (∀ᵐ x ∂mu.restrict (ball x₀ (4 * R)), 0 ≤ W1p.value u x) →
      ball x₀ (4 * R) ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      beta * R ≤ σ * lam → gamma * R ^ 2 ≤ σ * lam →
      ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ᵐ y ∂mu.restrict (ball x₀ R),
        W1p.value u y ≤ C * (W1p.value u x + (R ^ (2 - (Fintype.card ι : ℝ) / r) *
            (eLpNorm f r (mu.restrict (ball x₀ (4 * R)))).toReal +
          R ^ (1 - (Fintype.card ι : ℝ) / q) *
            (eLpNorm F q (mu.restrict (ball x₀ (4 * R)))).toReal) /
          lam) := by
  obtain ⟨C, hC, hH⟩ :=
    PDE.exists_ae_ae_value_le_mul_value_add_lowerOrder_of_memLp_add_divergence (mu := mu)
      (lam := 1) (Lam := ratio) hr hrn hq hqn σ
  refine ⟨C, hC, fun {lam Lam Omega a b c beta gamma f F u x₀ R} h hratio ha hb hc hbb hcb hc0 hf
    hF hu hu0 hball hβ hγ => ?_⟩
  obtain ⟨a', h', ha', hu'⟩ :=
    h.exists_uniformlyEllipticOn_energyFormH1_eq_add_divergence hratio ha hu
  refine (hH h' ha' (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (norm_inv_smul_apply_le h.pos hbb) (norm_inv_smul_apply_le h.pos hcb)
    (inv_smul_apply_nonneg h.pos.le hc0) (hf.const_smul lam⁻¹) (hF.const_smul lam⁻¹) hu' hu0
    hball (div_mul_le_mul_one h.pos hβ) (div_mul_le_mul_one h.pos hγ)).mono
    fun x hx => hx.mono fun y hy => hy.trans_eq ?_
  -- The normalized data `λ⁻¹ f` and `λ⁻¹ F` have norms `‖f‖ / λ` and `‖F‖ / λ`.
  simp only [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, norm_inv,
    Real.norm_of_nonneg h.pos.le]
  ring

/-! ### The strong maximum principle -/

variable {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
  {lam Lam beta gamma : ℝ} {u : W1p mu Omega 2}

/-- *The strong maximum principle for weak subsolutions with lower-order terms under
inverse-coercive ellipticity.* Let {lean}`a` be measurable and uniformly elliptic on a connected
open set $`\Omega` in the inverse-coercive sense, let {lean}`b` and {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak
subsolution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`. Suppose that
$`u \le M` and $`c M \ge 0` almost everywhere on $`\Omega`, and that {lean}`M` is the essential
supremum of {lean}`u` on every ball about a point $`y \in \Omega`: for every ball
$`B(y, \rho) \subseteq \Omega` and every $`\varepsilon > 0`, $`u > M - \varepsilon` on a subset of
$`B(y, \rho)` of positive measure. Then $`u = M` almost everywhere on $`\Omega`. -/
theorem ae_value_eq_of_frequently_sub_lt_lowerOrder [Nonempty ι] {M : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    (hM : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M)
    (hcM : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x * M) {y : EuclideanSpace ℝ ι} (hy : y ∈ Omega)
    (hfreq : ∀ ρ > 0, ball y ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ε > 0, ∃ᵐ x ∂mu.restrict (ball y ρ), M - ε < W1p.value u x) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = M := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_sub_lt_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hM (ae_inv_smul_apply_mul_nonneg h.pos.le hcM)
    hy hfreq

/-- *The strong maximum principle for weak subsolutions with lower-order terms under
inverse-coercive ellipticity, compact form.* Let {lean}`a` be measurable and uniformly elliptic on a
connected open set $`\Omega` in the inverse-coercive sense, let {lean}`b` and {lean}`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let $`u \in H^1(\Omega)`
be a weak subsolution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \le 0`. If
$`u \le M` and $`c M \ge 0` almost everywhere on $`\Omega` and the essential supremum of {lean}`u`
on a compact $`K \subseteq \Omega` is {lean}`M`, that is, $`u > M - \varepsilon` on a subset of
{lean}`K` of positive measure for every $`\varepsilon > 0`, then $`u = M` almost everywhere on
$`\Omega`. -/
theorem ae_value_eq_of_frequently_sub_lt_of_isCompact_lowerOrder [Nonempty ι] {M : ℝ}
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        energyFormH1 a b c u (v : W1p mu Omega 2) ≤ 0)
    (hM : ∀ᵐ x ∂mu.restrict Omega, W1p.value u x ≤ M)
    (hcM : ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c x * M) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hfreq : ∀ ε > 0, ∃ᵐ x ∂mu.restrict K, M - ε < W1p.value u x) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = M := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonpos
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_sub_lt_of_isCompact_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hM (ae_inv_smul_apply_mul_nonneg h.pos.le hcM)
    hK hKΩ hfreq

/-- *The strong minimum principle for weak supersolutions with lower-order terms under
inverse-coercive ellipticity.* Let {lean}`a` be measurable and uniformly elliptic on a connected
open set $`\Omega` in the inverse-coercive sense, let {lean}`b` and {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let $`u \in H^1(\Omega)` be a weak
supersolution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0`. Suppose that
$`m \le u` and $`c m \le 0` almost everywhere on $`\Omega`, and that {lean}`m` is the essential
infimum of {lean}`u` on every ball about a point $`y \in \Omega`: for every ball
$`B(y, \rho) \subseteq \Omega` and every $`\varepsilon > 0`, $`u < m + \varepsilon` on a subset of
$`B(y, \rho)` of positive measure. Then $`u = m` almost everywhere on $`\Omega`. -/
theorem ae_value_eq_of_frequently_lt_add_lowerOrder [Nonempty ι]
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    {m : ℝ} (hm : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    (hcm : ∀ᵐ x ∂mu.restrict Omega, c x * m ≤ 0) {y : EuclideanSpace ℝ ι} (hy : y ∈ Omega)
    (hfreq : ∀ ρ > 0, ball y ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      ∀ ε > 0, ∃ᵐ x ∂mu.restrict (ball y ρ), W1p.value u x < m + ε) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = m := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_lt_add_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hm (ae_inv_smul_apply_mul_nonpos h.pos.le hcm)
    hy hfreq

/-- *The strong minimum principle for weak supersolutions with lower-order terms under
inverse-coercive ellipticity, compact form.* Let {lean}`a` be measurable and uniformly elliptic on a
connected open set $`\Omega` in the inverse-coercive sense, let {lean}`b` and {lean}`c` be
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` on $`\Omega`, and let $`u \in H^1(\Omega)`
be a weak supersolution of $`-\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u \ge 0`. If
$`m \le u` and $`c m \le 0` almost everywhere on $`\Omega` and the essential infimum of {lean}`u` on
a compact $`K \subseteq \Omega` is {lean}`m`, that is, $`u < m + \varepsilon` on a subset of
{lean}`K` of positive measure for every $`\varepsilon > 0`, then $`u = m` almost everywhere on
$`\Omega`. -/
theorem ae_value_eq_of_frequently_lt_add_of_isCompact_lowerOrder [Nonempty ι]
    (h : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : AEStronglyMeasurable b (mu.restrict Omega))
    (hc : AEStronglyMeasurable c (mu.restrict Omega))
    (hb_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta)
    (hc_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c x‖ ≤ gamma)
    (hΩ : IsPreconnected (Omega : Set (EuclideanSpace ℝ ι)))
    (hu : ∀ v : W1p0 mu Omega 2,
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value (v : W1p mu Omega 2) x) →
        0 ≤ energyFormH1 a b c u (v : W1p mu Omega 2))
    {m : ℝ} (hm : ∀ᵐ x ∂mu.restrict Omega, m ≤ W1p.value u x)
    (hcm : ∀ᵐ x ∂mu.restrict Omega, c x * m ≤ 0) {K : Set (EuclideanSpace ℝ ι)}
    (hK : IsCompact K) (hKΩ : K ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hfreq : ∀ ε > 0, ∃ᵐ x ∂mu.restrict K, W1p.value u x < m + ε) :
    ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = m := by
  obtain ⟨a', h', ha', hu'⟩ := h.exists_uniformlyEllipticOn_energyFormH1_nonneg
    (ratio := Lam / lam) (div_mul_cancel₀ _ h.pos.ne').ge ha hu
  exact h'.ae_value_eq_of_frequently_lt_add_of_isCompact_lowerOrder ha' (hb.const_smul lam⁻¹)
    (hc.const_smul lam⁻¹) (norm_inv_smul_apply_le h.pos hb_bound)
    (norm_inv_smul_apply_le h.pos hc_bound) hΩ hu' hm (ae_inv_smul_apply_mul_nonpos h.pos.le hcm)
    hK hKΩ hfreq

end IsUniformlyEllipticAE

end TauCeti.PDE
