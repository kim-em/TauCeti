/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds for the real-valued $`L^p` norm

A pointwise bound $`\|f x\| \le c \|g x\|` almost everywhere bounds the real-valued $`L^p` norm:
$`\operatorname{lpNorm}(f, p, \mu) \le c \cdot \operatorname{lpNorm}(g, p, \mu)`
({forward}`MeasureTheory.lpNorm_le_mul_lpNorm_of_ae_le_mul`). This is the
{name (full := MeasureTheory.lpNorm)}`lpNorm` form of Mathlib's
{name}`MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`. Since
{name (full := MeasureTheory.lpNorm)}`lpNorm` is $`0` off $`L^p`, the hypothesis $`g \in L^p(\mu)`
is needed. It is the estimate for multiplication by a bounded measurable coefficient, as for the
lower-order terms of a differential operator.

A pointwise bound $`\|f(x)\| \le \sum_{i \in s} \|g(i, x)\|` by functions dominated by $`f` bounds
the $`L^p` norm by a sum for $`1 \le p`,
$`\operatorname{lpNorm}(f, p, \mu) \le \sum_{i \in s} \operatorname{lpNorm}(g(i), p, \mu)`
({forward}`MeasureTheory.lpNorm_le_sum_lpNorm_of_ae_le_sum`).

Scaling by a constant $`c \ge 0` multiplies the $`L^p` norm by $`c`
({forward}`MeasureTheory.lpNorm_const_smul_of_nonneg`). More generally, scalar multiplication by a
function bounded by $`c` multiplies the $`L^p` norm by at most $`c`
({forward}`MeasureTheory.lpNorm_smul_le_mul_lpNorm_of_ae_le`), and keeps an $`L^p` function in
$`L^p` when it is measurable ({forward}`MeasureTheory.memLp_smul_and_lpNorm_smul_le_of_ae_le`). For
$`1 \le p`, the lower-order terms $`\langle b, G\rangle + c V` of a second-order operator over
$`\mathbb{R}` or $`\mathbb{C}`, with $`\|b\| \le \beta` and $`\|c\| \le \gamma`, lie in $`L^p` with
norm at most $`\beta \|G\| + \gamma \|V\|`
({forward}`MeasureTheory.memLp_inner_add_mul_and_lpNorm_le`), so they can be moved to the right-hand
side of an equation ({forward}`MeasureTheory.Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq`).

For a natural exponent $`n \ne 0`, the $`n`-th power of the $`L^n` norm of an almost everywhere
strongly measurable function is the integral of $`\|f\|^n`
({forward}`MeasureTheory.lpNorm_natCast_pow_eq_integral_norm_pow`); for $`n = 2` this is the squared
$`L^2` norm as the integral of the squared pointwise norm, the analogue of Mathlib's
{name}`MeasureTheory.lpNorm_one_eq_integral_norm`.

For a right-invariant measure on an additive group, translation does not change the $`L^p` norm
({forward}`MeasureTheory.lpNorm_comp_sub_right`).

On a finite type with measurable singletons and a finite measure, the $`L^p` norm for
$`0 < p < \infty` is the finite sum $`\left(\sum_x \mu(\{x\}) \|f(x)\|^p\right)^{1/p}`
({forward}`MeasureTheory.lpNorm_eq_sum_norm_rpow_toReal`). For a probability measure,
$`\operatorname{lpNorm}(f, p, \mu)` is monotone in $`p` up to any exponent at which $`f` is in
$`L^p` ({forward}`MeasureTheory.lpNorm_le_lpNorm_of_exponent_le`).

Additional helpers convert {name (full := MeasureTheory.eLpNorm)}`eLpNorm` estimates into bounds for
the Bochner $`L^1` integral $`\int \|f(x)\| \, d\mu`:
* {forward}`MeasureTheory.Integrable.integral_norm_le_integral_norm_of_eLpNorm_one_le` — transfers
  $`\operatorname{eLpNorm}(f, 1, \mu) \le \operatorname{eLpNorm}(g, 1, \mu)` to
  $`\int \|f(x)\| \, d\mu \le \int \|g(x)\| \, d\mu` when $`g` is integrable.
* {forward}`MeasureTheory.integral_norm_lt_of_eLpNorm_one_lt_ofReal` — transfers
  $`\operatorname{eLpNorm}(f, 1, \mu) < \operatorname{ofReal}(\eta)` to
  $`\int \|f(x)\| \, d\mu < \eta` with no extra hypotheses.

Convergence of scalar integrals of powers of pointwise norms gives convergence of the $`L^p`
norm of scalar multiples of composed functions
({forward}`MeasureTheory.tendsto_lpNorm_smul_comp_of_tendsto_integral`). This applies to arbitrary
measures and index filters and requires only eventual strong measurability of the products.

An almost everywhere bound $`\|g x\| \le \beta` bounds the real $`L^{\infty}` norm,
$`\operatorname{toReal}(\operatorname{eLpNorm}(g, \top, \mu)) \le \max(\beta, 0)`
({forward}`MeasureTheory.toReal_eLpNorm_top_le_max_of_ae_bound`).
-/

public section

open Filter
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory

variable {α F G : Type*} {m : MeasurableSpace α} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {p : ℝ≥0∞} {μ : Measure α}

/-- *A pointwise bound bounds {name}`lpNorm`.* If $`g \in L^p(\mu)` and $`\|f x\| \le c \|g x\|` for
almost every $`x`, then {lean}`lpNorm f p μ ≤ c * lpNorm g p μ`. -/
theorem lpNorm_le_mul_lpNorm_of_ae_le_mul {f : α → F} {g : α → G} {c : ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g p μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    lpNorm f p μ ≤ c * lpNorm g p μ := by
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0` the bound forces `f = 0` and `g = 0` almost everywhere.
    obtain ⟨hf0, hg0⟩ := eLpNorm_eq_zero_and_zero_of_ae_le_mul_neg h hc p
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, hf0, hg0, ENNReal.toReal_zero, mul_zero]
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_ofReal hc, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf h p)

/-- *A pointwise bound by a sum bounds {name}`lpNorm` by a sum.* For $`1 \le p`, if
$`\|f(x)\| \le \sum_{i \in s} \|g(i, x)\|` and each $`g(i)` is almost everywhere strongly measurable
with $`\|g i x\| \le \|f x\|`, both for almost every $`x`, then
{lean}`lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ`. No integrability is assumed: if {lean}`f` is not
in $`L^p(\mu)`, its norm is $`0`. -/
theorem lpNorm_le_sum_lpNorm_of_ae_le_sum (hp : 1 ≤ p) {ι : Type*} {s : Finset ι} {f : α → F}
    {g : ι → α → G} (hg : ∀ i ∈ s, AEStronglyMeasurable (g i) μ)
    (hgf : ∀ i ∈ s, ∀ᵐ x ∂μ, ‖g i x‖ ≤ ‖f x‖) (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    lpNorm f p μ ≤ ∑ i ∈ s, lpNorm (g i) p μ := by
  by_cases hf : MemLp f p μ
  · have hgm (i : ι) (hi : i ∈ s) : MemLp (g i) p μ := hf.of_le (hg i hi) (hgf i hi)
    calc lpNorm f p μ ≤ 1 * lpNorm (∑ i ∈ s, fun x ↦ ‖g i x‖) p μ :=
          lpNorm_le_mul_lpNorm_of_ae_le_mul hf.aestronglyMeasurable
            (memLp_finsetSum' _ fun i hi ↦ (hgm i hi).norm) <| hfg.mono fun x hx ↦ by
              rwa [one_mul, Finset.sum_apply,
                Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      _ ≤ ∑ i ∈ s, lpNorm (fun x ↦ ‖g i x‖) p μ := by
          rw [one_mul]
          exact lpNorm_sum_le (fun i hi ↦ (hgm i hi).norm) hp
      _ = ∑ i ∈ s, lpNorm (g i) p μ :=
          Finset.sum_congr rfl fun i hi ↦ lpNorm_norm (hgm i hi).aestronglyMeasurable p
  · rw [lpNorm_of_not_memLp hf]
    exact Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg

/-- If {lean}`g` is integrable and {lean}`eLpNorm f 1 μ ≤ eLpNorm g 1 μ`, then
{lean}`∫ x, ‖f x‖ ∂μ ≤ ∫ x, ‖g x‖ ∂μ`. No measurability hypothesis on {lean}`f` is needed:
finiteness of {lean}`eLpNorm f 1 μ` follows from the inequality. -/
theorem Integrable.integral_norm_le_integral_norm_of_eLpNorm_one_le {f : α → F} {g : α → G}
    (hg : Integrable g μ) (h : eLpNorm f 1 μ ≤ eLpNorm g 1 μ) :
    ∫ x, ‖f x‖ ∂μ ≤ ∫ x, ‖g x‖ ∂μ := by
  have hg1 : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_le_ne_top hg1.eLpNorm_ne_top h)
  rw [← lpNorm_one_eq_integral_norm hf, ← lpNorm_one_eq_integral_norm hg.aestronglyMeasurable,
    ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg1.eLpNorm_ne_top h

/-- If {lean}`eLpNorm f 1 μ < ENNReal.ofReal η`, then {lean}`∫ x, ‖f x‖ ∂μ < η`. Neither
integrability of {lean}`f` nor $`0 \le \eta` is needed: both follow from the strict inequality. -/
theorem integral_norm_lt_of_eLpNorm_one_lt_ofReal {f : α → F} {η : ℝ}
    (h : eLpNorm f 1 μ < ENNReal.ofReal η) :
    ∫ x, ‖f x‖ ∂μ < η := by
  have hf : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_eLpNorm_ne_top (ne_top_of_lt h)
  rw [← lpNorm_one_eq_integral_norm hf, ← toReal_eLpNorm]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- An almost everywhere bound $`\|g x\| \le \beta` bounds the real $`L^{\infty}` norm of {lean}`g`
by {lean}`max β 0`. The {name}`max` is needed because {lean}`β` may be negative, which forces
$`\mu = 0`. -/
theorem toReal_eLpNorm_top_le_max_of_ae_bound {g : α → F} (hg : AEStronglyMeasurable g μ)
    {β : ℝ} (hgβ : ∀ᵐ x ∂μ, ‖g x‖ ≤ β) : (eLpNorm g ⊤ μ).toReal ≤ max β 0 := by
  rw [eLpNorm_exponent_top hg]
  exact ENNReal.toReal_le_of_le_ofReal (le_max_right _ _)
    ((eLpNormEssSup_le_of_ae_bound hgβ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- Scaling by a nonnegative real {lean}`c` multiplies {name}`lpNorm` by {lean}`c`: the form of
Mathlib's {name}`MeasureTheory.lpNorm_const_smul` without the norm of the scalar. -/
theorem lpNorm_const_smul_of_nonneg [Module ℝ F] [NormSMulClass ℝ F] {c : ℝ} (hc : 0 ≤ c)
    (f : α → F) : lpNorm (c • f) p μ = c * lpNorm f p μ := by
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

/-- *Multiplying by a bounded function.* If $`f \in L^p(\mu)` and $`\|\psi x\| \le c` for almost
every $`x`, then {lean}`lpNorm (ψ • f) p μ ≤ c * lpNorm f p μ`. -/
theorem lpNorm_smul_le_mul_lpNorm_of_ae_le {𝕜 : Type*} [NormedAddCommGroup 𝕜] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] {ψ : α → 𝕜} {f : α → F} {c : ℝ} (hf : MemLp f p μ)
    (h : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ c) : lpNorm (fun x => ψ x • f x) p μ ≤ c * lpNorm f p μ := by
  rcases lt_or_ge c 0 with hc | hc
  · -- For `c < 0` the bound `‖ψ x‖ ≤ c` forces `μ = 0`.
    obtain rfl : μ = 0 := ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1
      (h.mono fun x hx => (norm_nonneg (ψ x)).not_gt (hx.trans_lt hc)))
    simp
  by_cases hm : AEStronglyMeasurable (fun x => ψ x • f x) μ
  · exact lpNorm_le_mul_lpNorm_of_ae_le_mul hm hf (h.mono fun _ hx =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
  rw [lpNorm_of_not_aestronglyMeasurable hm]
  exact mul_nonneg hc lpNorm_nonneg

/-- *Multiplying by a bounded measurable function stays in $`L^p`.* If $`f \in L^p(\mu)` and
{lean}`ψ` is almost everywhere strongly measurable with $`\|\psi x\| \le c` for almost every $`x`,
then $`\psi \cdot f \in L^p(\mu)` and {lean}`lpNorm (ψ • f) p μ ≤ c * lpNorm f p μ`. -/
theorem memLp_smul_and_lpNorm_smul_le_of_ae_le {𝕜 : Type*} [NormedAddCommGroup 𝕜]
    [SMulZeroClass 𝕜 F] [IsBoundedSMul 𝕜 F] {ψ : α → 𝕜} {f : α → F} {c : ℝ} (hf : MemLp f p μ)
    (hψ : AEStronglyMeasurable ψ μ) (h : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ c) :
    MemLp (fun x => ψ x • f x) p μ ∧ lpNorm (fun x => ψ x • f x) p μ ≤ c * lpNorm f p μ :=
  ⟨hf.of_le_mul (hψ.smul hf.aestronglyMeasurable) (h.mono fun _ hx =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))),
    lpNorm_smul_le_mul_lpNorm_of_ae_le hf h⟩

/-- *The lower-order terms lie in $`L^p`.* For $`1 \le p`, let $`G \in L^p(\mu)` take values in an
inner product space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` and $`V \in L^p(\mu)` be
{lean}`𝕜`-valued, and let {lean}`b` and {lean}`c` be measurable with $`\|b\| \le \beta` and
$`\|c\| \le \gamma` almost everywhere. Then $`\langle b, G\rangle + c V` lies in $`L^p(\mu)`, with
$`L^p` norm at most $`\beta \|G\| + \gamma \|V\|`. -/
theorem memLp_inner_add_mul_and_lpNorm_le {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (hp : 1 ≤ p) {b G : α → E} {c V : α → 𝕜} {β γ : ℝ}
    (hb : AEStronglyMeasurable b μ) (hbβ : ∀ᵐ x ∂μ, ‖b x‖ ≤ β) (hc : AEStronglyMeasurable c μ)
    (hcγ : ∀ᵐ x ∂μ, ‖c x‖ ≤ γ) (hG : MemLp G p μ) (hV : MemLp V p μ) :
    MemLp (fun x => ⟪b x, G x⟫_𝕜 + c x * V x) p μ ∧
      lpNorm (fun x => ⟪b x, G x⟫_𝕜 + c x * V x) p μ ≤ β * lpNorm G p μ + γ * lpNorm V p μ := by
  have hdm : AEStronglyMeasurable (fun x => ⟪b x, G x⟫_𝕜) μ := hb.inner hG.aestronglyMeasurable
  have hdle : ∀ᵐ x ∂μ, ‖⟪b x, G x⟫_𝕜‖ ≤ β * ‖G x‖ := hbβ.mono fun x hx =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hzle : ∀ᵐ x ∂μ, ‖c x * V x‖ ≤ γ * ‖V x‖ := hcγ.mono fun x hx =>
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hd : MemLp (fun x => ⟪b x, G x⟫_𝕜) p μ := hG.of_le_mul hdm hdle
  refine ⟨hd.add (hV.of_le_mul (hc.mul hV.aestronglyMeasurable) hzle),
    (lpNorm_add_le hd hp).trans ?_⟩
  refine add_le_add (lpNorm_le_mul_lpNorm_of_ae_le_mul hdm hG hdle) ?_
  simpa only [smul_eq_mul] using lpNorm_smul_le_mul_lpNorm_of_ae_le hV hcγ

/-- *Moving the lower-order terms to the right-hand side.* For $`1 \le p` and
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, if $`P + \langle b, G\rangle + c V = f` almost
everywhere, where {lean}`f`, {lean}`G` and {lean}`V` lie in $`L^p(\mu)` and $`\|b\| \le \beta`,
$`\|c\| \le \gamma` almost everywhere, then {lean}`P` agrees almost everywhere with some
$`g \in L^p(\mu)` with $`\|g\| \le \|f\| + \beta \|G\| + \gamma \|V\|`. -/
theorem Lp.exists_ae_eq_norm_le_of_add_inner_add_mul_ae_eq {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fact (1 ≤ p)] {P : α → 𝕜} {b : α → E}
    {c : α → 𝕜} {β γ : ℝ} (hb : AEStronglyMeasurable b μ) (hbβ : ∀ᵐ x ∂μ, ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c μ) (hcγ : ∀ᵐ x ∂μ, ‖c x‖ ≤ γ) (G : Lp E p μ) (V : Lp 𝕜 p μ)
    (f : Lp 𝕜 p μ) (heq : ∀ᵐ x ∂μ, P x + ⟪b x, G x⟫_𝕜 + c x * V x = f x) :
    ∃ g : Lp 𝕜 p μ, P =ᵐ[μ] g ∧ ‖g‖ ≤ ‖f‖ + β * ‖G‖ + γ * ‖V‖ := by
  obtain ⟨hL, hLle⟩ :=
    memLp_inner_add_mul_and_lpNorm_le Fact.out hb hbβ hc hcγ (Lp.memLp G) (Lp.memLp V)
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hL.coeFn_toLp, ← Lp.norm_eq_lpNorm_of_ae_eq (f := G) .rfl,
    ← Lp.norm_eq_lpNorm_of_ae_eq (f := V) .rfl] at hLle
  refine ⟨f - hL.toLp _, ?_, by linarith [norm_sub_le f (hL.toLp _)]⟩
  filter_upwards [heq, Lp.coeFn_sub f (hL.toLp _), hL.coeFn_toLp] with x hx h1 h2
  rw [h1, Pi.sub_apply, h2, ← hx]
  ring

/-- *The {lean}`n`-th power of the $`L^n` norm as an integral.* For a natural exponent $`n \ne 0`,
the {lean}`n`-th power of the $`L^n` norm of an almost everywhere strongly measurable function is
the integral of the {lean}`n`-th power of its pointwise norm. -/
theorem lpNorm_natCast_pow_eq_integral_norm_pow {f : α → F} (hf : AEStronglyMeasurable f μ)
    {n : ℕ} (hn : n ≠ 0) : lpNorm f n μ ^ n = ∫ x, ‖f x‖ ^ n ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (Nat.cast_ne_zero.2 hn) (ENNReal.natCast_ne_top n) hf,
    ENNReal.toReal_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), Real.rpow_one]
  simp only [Real.rpow_natCast]

/-- *The $`L^2` norm as the square root of the integral.* -/
theorem lpNorm_two_eq_sqrt_integral_norm_sq {f : α → F} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  norm_num

/-- *Cauchy–Schwarz for pointwise norms.* The integral of the product of the norms of two
square-integrable functions is bounded by the product of their $`L^2` norms. -/
theorem MemLp.integral_norm_mul_norm_le_lpNorm_mul_lpNorm {f : α → F} {g : α → G}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have h := Lp.integral_norm_mul_norm_le (hf.toLp f) (hg.toLp g)
  rw [Lp.norm_toLp, Lp.norm_toLp, toReal_eLpNorm, toReal_eLpNorm] at h
  refine le_of_eq_of_le (integral_congr_ae ?_) h
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

/-- *The $`L^2` Minkowski triangle inequality* in square-root-of-integral form. -/
theorem MemLp.sqrt_integral_norm_add_sq_le {f g : α → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ x, ‖(f + g) x‖ ^ 2 ∂μ) ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) + √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  have h := lpNorm_add_le hf one_le_two (g := g)
  rwa [lpNorm_two_eq_sqrt_integral_norm_sq (hf.add hg).aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral_norm_sq hf.aestronglyMeasurable,
    lpNorm_two_eq_sqrt_integral_norm_sq hg.aestronglyMeasurable] at h

/-- *Translation invariance of {name}`lpNorm`.* For a right-invariant measure on an additive group,
translating a function does not change its $`L^p` norm: $`\|u (\cdot - c)\|_p = \|u\|_p`. -/
theorem lpNorm_comp_sub_right [AddGroup α] [MeasurableAdd α] [μ.IsAddRightInvariant] (u : α → F)
    (c : α) : lpNorm (fun x ↦ u (x - c)) p μ = lpNorm u p μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  conv_rhs => rw [← (measurePreserving_sub_right μ c).map_eq]
  rw [(measurableEmbedding_subRight c).eLpNorm_map_measure, Function.comp_def]

/-- *{name}`lpNorm` on a finite space.* On a finite type with measurable singletons and a finite
measure, the $`L^p` norm for $`0 < p < \infty` is the finite sum
$`\left(\sum_x \mu(\{x\}) \|f(x)\|^p\right)^{1/p}`. -/
theorem lpNorm_eq_sum_norm_rpow_toReal [Fintype α] [MeasurableSingletonClass α]
    [IsFiniteMeasure μ] (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : α → F) :
    lpNorm f p μ = (∑ x, μ.real {x} * ‖f x‖ ^ p.toReal) ^ p.toReal⁻¹ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp .of_discrete, integral_fintype .of_finite]
  simp only [smul_eq_mul]

/-- For a probability measure, {lean}`lpNorm f p μ` is monotone in the exponent {lean}`p` up to an
exponent {lean}`q` with $`f \in L^q(\mu)`: the real-valued form of
{name}`MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`. The hypothesis $`f \in L^q(\mu)` is needed
because {lean}`lpNorm f q μ` is $`0` off $`L^q`. -/
theorem lpNorm_le_lpNorm_of_exponent_le [IsProbabilityMeasure μ] {f : α → F} {q : ℝ≥0∞}
    (hpq : p ≤ q) (hf : MemLp f q μ) : lpNorm f p μ ≤ lpNorm f q μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- Convergence of scalar norm-power integrals to the product of the factor integrals gives
convergence of the $`L^p` norm of a scalar multiple of a composed function to the product of the
factor norms. Only eventual strong measurability of the products is required. -/
theorem tendsto_lpNorm_smul_comp_of_tendsto_integral {α β ι 𝕜 X : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedField 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {μ : Measure α} {ν : Measure β} {l : Filter ι}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {w : α → 𝕜} {f : β → X} {φ : ι → α → β}
    (hw : AEStronglyMeasurable w μ) (hf : AEStronglyMeasurable f ν)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ w x • f (φ i x)) μ)
    (hlim : Tendsto (fun i ↦ ∫ x, ‖w x‖ ^ p.toReal * ‖f (φ i x)‖ ^ p.toReal ∂μ) l
      (𝓝 ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ))) :
    Tendsto (fun i ↦ lpNorm (fun x ↦ w x • f (φ i x)) p μ) l
      (𝓝 (lpNorm w p μ * lpNorm f p ν)) := by
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ) |>.comp hlim
  have hvalue : ((∫ z, ‖f z‖ ^ p.toReal ∂ν) * ∫ x, ‖w x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹ =
      lpNorm w p μ * lpNorm f p ν := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hw,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf,
      Real.mul_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_comm _ _
  rw [hvalue] at hroot
  apply hroot.congr'
  filter_upwards [hm] with i hi
  simp only [Function.comp_apply]
  rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hi]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [norm_smul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)])

end MeasureTheory
