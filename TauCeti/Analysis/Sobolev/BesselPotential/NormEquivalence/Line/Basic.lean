/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.BesselPotential.Kernel
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import scripts.DocRoles

set_option doc.verso true

/-!
# Derivatives on the Bessel-potential scale of the line

On the real line, with values in any complex Banach space $`G` and for every exponent
$`1 \le p \le \infty`, a directional derivative and a second derivative both map Mathlib's
Bessel-potential space $`H^{s,p}(\mathbb{R}, G)` to $`H^{s-2,p}(\mathbb{R}, G)`. Consequently
$`n \le 2\mathcal{l}` derivatives map $`H^{s+2\mathcal{l},p}(\mathbb{R}, G)` to
$`H^{s,p}(\mathbb{R}, G)`, and at $`s = 0` every derivative of order at most $`2\mathcal{l}` of an
element of $`H^{2\mathcal{l},p}(\mathbb{R}, G)` is an $`L^p` function, with norm bounded by a
constant times the $`H^{2\mathcal{l},p}` norm. This is the analytic content of the inclusion of the
Bessel-potential space $`H^{2\mathcal{l},p}` in the Sobolev space $`W^{2\mathcal{l},p}` on the line;
the derivatives here are derivatives of tempered distributions, and this file does not restate the
result for {name (scope := "TauCeti.Analysis.Sobolev.GraphStep.Iterated")}`TauCeti.MemWkp`. No
geometric assumption on $`G` (such as UMD) and no restriction $`1 < p < \infty` is needed, in
contrast with the first-order statement
{name}`TemperedDistribution.MemSobolev.lineDerivOp_of_one_lt`, which needs a complex Hilbert space
target and $`1 < p < \infty`. In higher dimensions the second-order step is not available for
general $`G`: there it is the boundedness of products of two Riesz transforms.

## The argument

Write $`J^s` for the Bessel potential of order $`s`, the Fourier multiplier with symbol
$`(1 + \xi^2)^{s/2}` in Mathlib's normalization
$`\mathcal{F} f(\xi) = \int e^{-2\pi i x\xi} f(x)\, dx`.

* *One derivative.* The resolvent $`J^{-2}` is convolution with the Bessel kernel
  $`G_2(x) = \pi e^{-2\pi|x|}` ({name}`TauCeti.besselKernel_two_eq_pi_mul_exp`). Its derivative
  $`\partial_m J^{-2}`, the multiplier with symbol $`2\pi i m \xi / (1 + \xi^2)`, is convolution
  with the integrable kernel {forward_lean}`TauCeti.lineDerivBesselKernelTwo m`,
  $`x \mapsto -2\pi^2 m \operatorname{sign}(x) e^{-2\pi|x|}`, whose Fourier transform is computed by
  {name (scope := "TauCeti.Analysis.Fourier.ExpNegAbs")}`TauCeti.fourier_sign_mul_exp_neg_mul_abs`.
  Its $`L^1` norm, at most $`2\pi |m|`, bounds the operator on every Bochner $`L^p` by Young's
  inequality
  ({forward}`TemperedDistribution.exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le`). The
  construction follows the one for $`J^{-\delta}` itself,
  {name}`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`.
* *Two derivatives.* On the line $`\partial_m \partial_w = 4\pi^2 m w (1 - J^2)`, since the symbol
  of $`J^2` is $`1 + \xi^2`. Both $`1` and $`J^2` map $`H^{s,p}` to $`H^{s-2,p}` contractively, so
  no kernel is needed
  ({name}`TemperedDistribution.lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two`).
* *Iteration.* Write $`n \le 2\mathcal{l}` derivatives as $`\mathcal{l}` blocks of at most two
  derivatives and apply the two previous steps block by block.

## Main declarations

* {forward}`TemperedDistribution.exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le`: for
  $`f \in L^p(\mathbb{R}, G)`, $`\partial_m J^{-2} f` is the $`L^p` function $`K_m \star f`, of norm
  at most $`2\pi |m| \|f\|_p`.
* {forward}`TemperedDistribution.MemSobolev.lineDerivOp_sub_two`,
  {forward}`TemperedDistribution.MemSobolev.lineDerivOp_lineDerivOp_sub_two`: one or two derivatives
  map $`H^{s,p}(\mathbb{R}, G)` to $`H^{s-2,p}(\mathbb{R}, G)`.
* {forward}`TemperedDistribution.MemSobolev.iteratedLineDerivOp_sub_two_mul`: $`n \le 2\mathcal{l}`
  derivatives map $`H^{s,p}(\mathbb{R}, G)` to $`H^{s-2\mathcal{l},p}(\mathbb{R}, G)`.
* {forward}`BesselPotentialSpace.norm_le_of_toDistr_eq_lineDerivOp`,
  {forward}`BesselPotentialSpace.norm_le_of_toDistr_eq_lineDerivOp_lineDerivOp`: the explicit bounds
  $`\|\partial_m u\|_{H^{s-2,p}} \le 2\pi |m| \|u\|_{H^{s,p}}` and
  $`\|\partial_m \partial_w u\|_{H^{s-2,p}} \le 8\pi^2 |m w| \|u\|_{H^{s,p}}`.
* {forward}`BesselPotentialSpace.iteratedLineDerivCLM`: $`\partial^v` for
  $`v : \operatorname{Fin}(n) \to \mathbb{R}` with $`n \le 2\mathcal{l}`, as a bounded operator a
  continuous $`\mathbb{C}`-linear map from $`H^{s+2\mathcal{l},p}(\mathbb{R}, G)` to
  $`H^{s,p}(\mathbb{R}, G)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Section 5.6, pp. 452–457.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V,
  §3.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace Convolution LineDeriv Real

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace TemperedDistribution

open TauCeti

omit [CompleteSpace G] in
/-- Young's inequality for the kernel of $`\partial_m J^{-2}`: convolution with it has norm at most
$`2\pi |m|` on every $`L^p`. -/
private theorem eLpNorm_lineDerivBesselKernelTwo_convolution_le (m : ℝ)
    (f : Lp G p (volume : Measure ℝ)) :
    eLpNorm (lineDerivBesselKernelTwo m ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : ℝ → G)) p volume ≤
      ENNReal.ofReal (2 * π * |m|) * eLpNorm f p volume := by
  calc _ ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := G)‖ₑ * eLpNorm _ 1 volume * eLpNorm f p volume :=
        eLpNorm_convolution_le _ (integrable_lineDerivBesselKernelTwo m).aestronglyMeasurable
          (Lp.aestronglyMeasurable f) Fact.out
    _ ≤ 1 * ENNReal.ofReal (2 * π * |m|) * eLpNorm f p volume :=
        mul_le_mul_left (mul_le_mul' ContinuousLinearMap.opENorm_lsmul_le
          (eLpNorm_lineDerivBesselKernelTwo_one_le m)) _
    _ = ENNReal.ofReal (2 * π * |m|) * eLpNorm f p volume := by rw [one_mul]

/-- *The derivative of the resolvent on the line is convolution with an integrable kernel.* For
$`f \in L^p(\mathbb{R}, G)`, $`1 \le p \le \infty`, and a direction $`m : \mathbb{R}`, the tempered
distribution $`\partial_m J^{-2} f` is the $`L^p` function $`K_m \star f` with
$`K_m(y) = -2\pi^2 m \operatorname{sign}(y) e^{-2\pi|y|}`
({name}`TauCeti.lineDerivBesselKernelTwo`), the derivative of the Bessel kernel
$`G_2(y) = \pi e^{-2\pi|y|}` of $`J^{-2}` ({name}`TauCeti.besselKernel_two_eq_pi_mul_exp`); its norm
is at most $`2\pi |m| \|f\|_p`. The construction follows
{name}`TemperedDistribution.exists_besselPotential_neg_eq_and_norm_le_norm`, with the kernel of
$`\partial_m J^{-2}` in place of the Bessel kernel. -/
theorem exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le (m : ℝ)
    (f : Lp G p (volume : Measure ℝ)) :
    ∃ g : Lp G p (volume : Measure ℝ),
      ∂_{m} (besselPotential ℝ G (-2) (f : 𝓢'(ℝ, G))) = g ∧
      g =ᵐ[volume] lineDerivBesselKernelTwo m ⋆[ContinuousLinearMap.lsmul ℂ ℂ] (f : ℝ → G) ∧
      ‖g‖ ≤ 2 * π * |m| * ‖f‖ := by
  have hb : (fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ _)
  have hi : (fun x : ℝ ↦ ((inner ℝ x m : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hσ : ((2 * π * Complex.I) • ((fun x : ℝ ↦ (((1 + ‖x‖ ^ 2) ^ ((-2 : ℝ) / 2) : ℝ) : ℂ)) *
      fun x : ℝ ↦ ((inner ℝ x m : ℝ) : ℂ))).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (2 * π * Complex.I)).smul (hb.mul hi)
  obtain ⟨g, hg, hgK, hgf⟩ := exists_fourierMultiplierCLM_toTemperedDistribution_eq_of_eLpNorm_le
    (integrable_lineDerivBesselKernelTwo m) hσ (fourier_lineDerivBesselKernelTwo m) f
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_lt_top f).ne)
    (eLpNorm_lineDerivBesselKernelTwo_convolution_le m f)
  refine ⟨g, ?_, hgK, ?_⟩
  · rw [← hg, lineDeriv_eq_fourierMultiplierCLM, besselPotential,
      fourierMultiplierCLM_fourierMultiplierCLM_apply hb hi, fourierMultiplierCLM_smul (hb.mul hi),
      smul_apply]
  · rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← Lp.norm_def] at hgf

/-- *One derivative costs two orders on the line.* For every complex Banach space {lean}`G` and
$`1 \le p \le \infty`, a directional derivative maps $`H^{s,p}(\mathbb{R}, G)` to
$`H^{s-2,p}(\mathbb{R}, G)`: the operator $`\partial_m J^{-2}` is convolution with an integrable
kernel ({name}`TemperedDistribution.exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le`). -/
theorem MemSobolev.lineDerivOp_sub_two {s : ℝ} {f : 𝓢'(ℝ, G)} (hf : MemSobolev s p f) {m : ℝ} :
    MemSobolev (s - 2) p (∂_{m} f) := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨g, hg, -, -⟩ := exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le m F
  refine ⟨g, ?_⟩
  rw [← lineDerivOp_besselPotential, ← hg, ← hF, besselPotential_besselPotential_apply,
    sub_eq_add_neg]

/-- *Two derivatives cost two orders on the line.* For every complex Banach space {lean}`G` and
$`1 \le p \le \infty`, $`\partial_m \partial_w` maps $`H^{s,p}(\mathbb{R}, G)` to
$`H^{s-2,p}(\mathbb{R}, G)`: it is $`4\pi^2 m w (1 - J^2)`
({name}`TemperedDistribution.lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two`). -/
theorem MemSobolev.lineDerivOp_lineDerivOp_sub_two {s : ℝ} {f : 𝓢'(ℝ, G)}
    (hf : MemSobolev s p f) {m w : ℝ} : MemSobolev (s - 2) p (∂_{m} (∂_{w} f)) := by
  rw [lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two]
  refine ((hf.of_le (by linarith)).sub ?_).smul _
  rwa [memSobolev_besselPotential_iff, add_sub_cancel]

/-- *$`2\mathcal{l}` derivatives cost $`2\mathcal{l}` orders on the line.* For every complex Banach
space {lean}`G`, $`1 \le p \le \infty` and directions {lean}`v : Fin n → ℝ` with
$`n \le 2\mathcal{l}`, the iterated derivative $`\partial^v` maps $`H^{s,p}(\mathbb{R}, G)` to
$`H^{s-2\mathcal{l},p}(\mathbb{R}, G)`. At $`s = 2\mathcal{l}` every derivative of order at most
$`2\mathcal{l}` of an element of $`H^{2\mathcal{l},p}(\mathbb{R}, G)` lies in $`H^{0,p} = L^p`. -/
theorem MemSobolev.iteratedLineDerivOp_sub_two_mul {s : ℝ} {f : 𝓢'(ℝ, G)}
    (hf : MemSobolev s p f) {n ℓ : ℕ} (hn : n ≤ 2 * ℓ) (v : Fin n → ℝ) :
    MemSobolev (s - 2 * ℓ) p (∂^{v} f) := by
  induction ℓ generalizing n s f with
  | zero =>
    obtain rfl : n = 0 := by omega
    simpa using hf
  | succ ℓ ih =>
    match n, hn, v with
    | 0, _, v => simpa using hf.of_le (by linarith)
    | 1, _, v =>
      rw [LineDeriv.iteratedLineDerivOp_one]
      exact (hf.lineDerivOp_sub_two (m := v 0)).of_le (by push_cast; linarith)
    | n + 2, hn, v =>
      rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left]
      have h := (ih hf (n := n) (by omega) (Fin.tail (Fin.tail v))).lineDerivOp_lineDerivOp_sub_two
        (m := v 0) (w := Fin.tail v 0)
      convert h using 1
      push_cast
      ring

end TemperedDistribution

namespace BesselPotentialSpace

variable {s : ℝ}

/-- *The bound for one derivative on the line.* If $`v \in H^{s-2,p}(\mathbb{R}, G)` is the
derivative $`\partial_m u` of $`u \in H^{s,p}(\mathbb{R}, G)`, then $`\|v\| \le 2\pi |m| \|u\|`, for
every $`1 \le p \le \infty`. -/
theorem norm_le_of_toDistr_eq_lineDerivOp {m : ℝ} {u : H^{s, p}(ℝ, G)}
    {v : H^{s - 2, p}(ℝ, G)} (huv : v.toDistr = ∂_{m} u.toDistr) :
    ‖v‖ ≤ 2 * π * |m| * ‖u‖ := by
  obtain ⟨g, hg, -, hgu⟩ :=
    exists_lineDerivOp_besselPotential_neg_two_eq_and_norm_le m u.toLp
  have hv : v.toLp = g := Lp.toTemperedDistribution_injective <| by
    -- `simp only` beta-reduces the injectivity goal to an equation of tempered distributions.
    simp only
    rw [← v.bessel_toDistr_eq_toLp, huv, ← lineDerivOp_besselPotential, ← hg,
      ← u.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, sub_eq_add_neg]
  rw [← norm_toLp_eq v, hv, ← norm_toLp_eq u]
  exact hgu

/-- *The bound for two derivatives on the line.* If $`v \in H^{s-2,p}(\mathbb{R}, G)` is the
derivative $`\partial_m \partial_w u` of $`u \in H^{s,p}(\mathbb{R}, G)`, then
$`\|v\| \le 8\pi^2 |m w| \|u\|`, for every $`1 \le p \le \infty`. -/
theorem norm_le_of_toDistr_eq_lineDerivOp_lineDerivOp {m w : ℝ} {u : H^{s, p}(ℝ, G)}
    {v : H^{s - 2, p}(ℝ, G)} (huv : v.toDistr = ∂_{m} (∂_{w} u.toDistr)) :
    ‖v‖ ≤ 8 * π ^ 2 * |m * w| * ‖u‖ := by
  -- `v = 4π² m w (ι u - J² u)`, with `ι` the inclusion `H^{s,p} ⊆ H^{s-2,p}` and `J² u` the
  -- element of `H^{s-2,p}` with the same `Lᵖ` function as `u`.
  set Ju : H^{s - 2, p}(ℝ, G) := ofLp (s - 2) u.toLp
  have hJu : Ju.toDistr = besselPotential ℝ G 2 u.toDistr := by
    have hs : -(s - 2) = -s + 2 := by ring
    rw [toDistr_ofLp, ← u.besselPotential_neg_toLp_eq, besselPotential_besselPotential_apply, hs]
  have hv : v = ((4 * π ^ 2 * m * w : ℝ) : ℂ) • (inclusion (by linarith) u - Ju) := ext <| by
    rw [toDistr_smul, toDistr_sub, toDistr_inclusion, hJu, huv,
      lineDerivOp_lineDerivOp_eq_smul_sub_besselPotential_two]
  have hJu_norm : ‖Ju‖ = ‖u‖ := by rw [← norm_toLp_eq Ju, ← norm_toLp_eq u, toLp_ofLp]
  rw [hv, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_assoc (4 * π ^ 2) m w, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * π ^ 2)]
  calc 4 * π ^ 2 * |m * w| * ‖inclusion _ u - Ju‖
      ≤ 4 * π ^ 2 * |m * w| * (‖u‖ + ‖u‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_inclusion_apply_le _ u) hJu_norm.le)
    _ = 8 * π ^ 2 * |m * w| * ‖u‖ := by ring

/-- *Derivatives on the Bessel-potential scale of the line.* For directions {lean}`v : Fin n → ℝ`
with $`n \le 2\mathcal{l}`, the iterated derivative $`\partial^v` as a bounded operator a continuous
$`\mathbb{C}`-linear map from $`H^{s+2\mathcal{l},p}(\mathbb{R}, G)` to $`H^{s,p}(\mathbb{R}, G)`,
for every complex Banach space {lean}`G` and $`1 \le p \le \infty`
({name}`TemperedDistribution.MemSobolev.iteratedLineDerivOp_sub_two_mul`). At $`s = 0` its values
are $`L^p` functions through {name}`BesselPotentialSpace.inclusionLp`: every derivative of order at
most $`2\mathcal{l}` of an element of $`H^{2\mathcal{l},p}(\mathbb{R}, G)` lies in
$`L^p(\mathbb{R}, G)`, with norm bounded by a constant times the $`H^{2\mathcal{l},p}` norm.
-/
def iteratedLineDerivCLM {n ℓ : ℕ} (hn : n ≤ 2 * ℓ) (v : Fin n → ℝ) :
    H^{s + 2 * ℓ, p}(ℝ, G) →L[ℂ] H^{s, p}(ℝ, G) :=
  mapCLM (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢'(ℝ, G) v) fun u ↦ by
    simpa using u.memSobolev_toDistr.iteratedLineDerivOp_sub_two_mul hn v

/-- {lean}`(iteratedLineDerivCLM hn v : H^{s + 2 * ℓ, p}(ℝ, G) →L[ℂ] H^{s, p}(ℝ, G))` acts on the
underlying tempered distributions by $`\partial^v`. -/
@[simp]
theorem toDistr_iteratedLineDerivCLM {n ℓ : ℕ} (hn : n ≤ 2 * ℓ) (v : Fin n → ℝ)
    (u : H^{s + 2 * ℓ, p}(ℝ, G)) :
    (iteratedLineDerivCLM hn v u).toDistr = ∂^{v} u.toDistr := by
  simp [iteratedLineDerivCLM]

end BesselPotentialSpace
