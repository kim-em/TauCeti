/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Embedding
public import TauCeti.Analysis.Holder.Iterated
public import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Convolution.Holder
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LineDeriv
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hölder–Zygmund spaces of non-integer order are the bounded Hölder spaces

The Hölder–Zygmund space $`\mathcal{C}^s = B^s_{\infty,\infty}` consists of the tempered
distributions $`u` whose Littlewood–Paley blocks are bounded functions with
$`\|\Delta_j u\|_{\infty} \le 2^{-js} \|u\|`. For non-integer $`s = k + \alpha`, with
$`k : \mathbb{N}` and $`0 < \alpha < 1`, every such $`u` is a bounded $`C^k` function $`f` whose
derivatives through order $`k` are bounded and whose $`k`-th derivative is $`\alpha`-Hölder:

$`\|D^i f\|_{\infty} \le C \|u\|` for $`i \le k` and
$`\|D^k f(x) - D^k f(y)\| \le C \|u\| \|x - y\|^{\alpha}`,

where $`C` does not depend on $`u`; it is built from $`k`, $`\alpha` and the kernel of the bump
function $`\varphi` of the partition. This is the inclusion
$`\mathcal{C}^{k+\alpha} \subseteq C_b^{k,\alpha}` of the identification of the Hölder–Zygmund scale
with the classical Hölder spaces at non-integer order; it is the form in which $`\mathcal{C}^s`
regularity of a distribution yields pointwise bounds on its derivatives. For $`k = 0` it is the
inclusion $`\mathcal{C}^{\alpha} \subseteq C^{0,\alpha}` into the bounded Hölder functions.

Conversely, for every $`\alpha \ge 0` a bounded $`C^k` function $`f` whose derivatives through order
$`k` are bounded by $`M` and whose $`k`-th derivative is $`\alpha`-Hölder with constant $`H` lies in
$`\mathcal{C}^{k+\alpha}`, with norm at most $`C(M + H)`. For $`0 < \alpha < 1` the two inclusions
are inverse to each other, so $`\mathcal{C}^{k+\alpha}` and $`C_b^{k,\alpha}` are isomorphic Banach
spaces ({forward}`TauCeti.BesovSpace.ckHolderSpaceEquiv`): the Hölder–Zygmund scale is the scale of
the classical Hölder spaces at non-integer order.

Each block $`\Delta_j u` has spectrum in the ball of radius $`2^j \varphi.\mathrm{rOut}`, so it is
reproduced by the low-pass multiplier $`\varphi (2^{-(j + n_0)} \cdot)`, which equals one there once
the outer radius {name}`ContDiffBump.rOut` of $`\varphi` is at most $`2^{n_0}` times its inner
radius {name}`ContDiffBump.rIn`. That multiplier is convolution with the $`L^1`-normalised dilate
$`K_j = 2^{(j + n_0) n} K (2^{j + n_0} \cdot)` of the Schwartz kernel $`K = \mathcal{F}^- \varphi`,
so $`G_j = K_j \star \Delta_j u` is a smooth, everywhere-defined representative of the block. Its
derivatives are convolutions of $`\Delta_j u` with the derivatives of $`K_j`, and
$`\|D^m K_j\|_1 = 2^{(j + n_0) m} \|D^m K\|_1`, so

$`\|D^m G_j\|_{\infty} \le 2^{(j + n_0) m} \|D^m K\|_1 \|\Delta_j u\|_{\infty} \le C_m 2^{j (m - k - \alpha)} \|u\|`.

For $`m \le k` these bounds are summable in $`j`, so $`f = \sum_j G_j` is $`C^k` with
$`D^m f = \sum_j D^m G_j`. For the $`k`-th derivatives, the sup bounds $`O(2^{-j\alpha})` together
with the Lipschitz bounds $`O(2^{j (1 - \alpha)})` coming from $`m = k + 1` give the Hölder bound
({name (full := TauCeti.exists_holderWith_tsum_of_rpow_mul_le)}`exists_holderWith_tsum_of_rpow_mul_le`).
The partial sums of the blocks converge to $`f` in $`L^{\infty}` and to $`u` in $`\mathcal{S}'`, so
$`f` represents $`u`.

For the converse, the kernel $`\kappa = \mathcal{F}^- \psi_{j+1}` of a block $`\Delta_{j+1}` has
integral $`\psi_{j+1}(0) = 0`
({name}`ContDiffBump.integral_fourierInv_inhomogeneousLittlewoodPaley_succ`), and it is even, since
the bump function is. Averaging $`\Delta_{j+1} f(x) = \int \kappa(t) f(x - t) \, dt` with its
reflection $`\int \kappa(t) f(x + t) \, dt` gives

$`2 \Delta_{j+1} f(x) = \int \kappa(t) (f(x + t) + f(x - t) - 2 f(x)) \, dt`,

so a bounded function whose second differences satisfy
$`\|f(x + h) + f(x - h) - 2 f(x)\| \le H \|h\|^s` has
$`\|\Delta_{j+1} f\|_{\infty} \le H \int \|t\|^s \|\kappa(t)\| \, dt`, which is $`O(H 2^{-js})`
since $`\kappa` is an $`L^1`-normalised dilate at scale $`2^j`. Hence $`f \in \mathcal{C}^s` for
every $`s \ge 0`. For $`s = 1` this is Zygmund's condition: the Zygmund class lies in
$`\mathcal{C}^1`. The second differences of an $`\alpha`-Hölder function are at most
$`2 H \|h\|^{\alpha}`, which gives $`C^{0,\alpha} \subseteq \mathcal{C}^{\alpha}`, the case
$`k = 0`. For $`k \ge 1`, the first derivatives $`\partial_{b_i} f` along an orthonormal basis are
bounded $`C^{k-1,\alpha}` functions, hence lie in $`\mathcal{C}^{k-1+\alpha}` by induction, and an
$`L^{\infty}` function whose first derivatives lie in $`\mathcal{C}^{k-1+\alpha}` lies in
$`\mathcal{C}^{k+\alpha}`
({name}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_lineDerivOp_eq`).

## Main declarations

* {forward}`TauCeti.BesovSpace.exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith`:
  every $`u \in \mathcal{C}^{k+\alpha}`, $`0 < \alpha < 1`, is the tempered distribution of a
  bounded $`C^k` function $`f` whose derivatives through order $`k` are bounded by $`C \|u\|` and
  whose $`k`-th derivative is $`\alpha`-Hölder with constant $`C \|u\|`.
* {forward}`TauCeti.BesovSpace.toCkHolderSpace`: the inclusion
  $`\mathcal{C}^{k+\alpha} \to C_b^{k,\alpha}` as a continuous linear map, characterised by
  {forward}`TauCeti.BesovSpace.toCkHolderSpace_eq_iff`,
  {forward}`TauCeti.BesovSpace.toLpTop_toCkHolderSpace` and
  {forward}`TauCeti.BesovSpace.coe_toCkHolderSpace_eq_of_toDistr_eq`.
* {forward}`TauCeti.BesovSpace.exists_toLpTop_eq_and_norm_le_and_holderWith`: the case $`k = 0`,
  every $`u \in \mathcal{C}^{\alpha}` is a bounded continuous $`\alpha`-Hölder function.
* {forward}`TauCeti.BesovSpace.toHolderSpace`: the inclusion
  $`\mathcal{C}^{\alpha} \to C^{0,\alpha}` as a continuous linear map into the Hölder space with
  norm $`\|f\|_{\infty} + [f]_{\alpha}`, characterised by
  {forward}`TauCeti.BesovSpace.toHolderSpace_eq_iff`,
  {forward}`TauCeti.BesovSpace.toLpTop_toHolderSpace` and
  {forward}`TauCeti.BesovSpace.coe_toHolderSpace_eq_of_toDistr_eq`, matching the order-zero
  {forward_lean (ns := TauCeti.BesovSpace)}`CkHolderSpace` representative via
  {forward}`TauCeti.BesovSpace.coe_toCkHolderSpace_zero_inclusion`.
* {forward}`TauCeti.exists_rpow_mul_norm_littlewoodPaleyBlock_succ_le_of_norm_add_add_sub_two_nsmul_le`:
  the blocks of a bounded function whose second differences are at most $`H \|h\|^s` satisfy
  $`2^{(j+1)s} \|\Delta_{j+1} f\|_{\infty} \le C H`.
* {forward}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_norm_add_add_sub_two_nsmul_le`: such
  a function lies in $`\mathcal{C}^s`, with a norm bound; for $`s = 1` the Zygmund class lies in
  $`\mathcal{C}^1`.
* {forward}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_holderWith` and
  {forward}`TauCeti.BesovSpace.exists_toDistr_eq_and_norm_le_of_contDiff_of_holderWith`: the
  converse inclusions $`C^{0,\alpha} \subseteq \mathcal{C}^{\alpha}` and
  $`C_b^{k,\alpha} \subseteq \mathcal{C}^{k+\alpha}`, for every $`\alpha \ge 0`, with norm bounds.
* {forward}`TauCeti.BesovSpace.ofCkHolderSpace`: the inclusion
  $`C_b^{k,\alpha} \to \mathcal{C}^{k+\alpha}` as a continuous linear map, characterised by
  {forward}`TauCeti.BesovSpace.toDistr_ofCkHolderSpace`.
* {forward}`TauCeti.BesovSpace.ofHolderSpace` and {forward}`TauCeti.BesovSpace.holderSpaceEquiv`:
  the inclusion $`C^{0,\alpha} \to \mathcal{C}^{\alpha}` as a continuous linear map and, for
  $`0 < \alpha < 1`, the isomorphism $`\mathcal{C}^{\alpha} \simeq C^{0,\alpha}`.
* {forward}`TauCeti.BesovSpace.ckHolderSpaceEquiv`: for $`0 < \alpha < 1`, the isomorphism
  $`\mathcal{C}^{k+\alpha} \simeq C_b^{k,\alpha}` given by
  {forward (full := TauCeti.BesovSpace.toCkHolderSpace)}`toCkHolderSpace` and
  {forward (full := TauCeti.BesovSpace.ofCkHolderSpace)}`ofCkHolderSpace`, which are mutually
  inverse ({forward}`TauCeti.BesovSpace.toCkHolderSpace_ofCkHolderSpace` and
  {forward}`TauCeti.BesovSpace.ofCkHolderSpace_toCkHolderSpace`).
* {forward}`TemperedDistribution.memBesov_iff_exists_holderSpace` and
  {forward}`TemperedDistribution.memBesov_iff_exists_ckHolderSpace`: unbundled identifications
  $`\mathcal{C}^{\alpha} = C^{0,\alpha}` and $`\mathcal{C}^{k+\alpha} = C_b^{k,\alpha}` for
  $`0 < \alpha < 1`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.7.
* H. Triebel, _Theory of Function Spaces_, Section 2.5.7.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution ContinuousLinearMap Module Filter
open scoped ENNReal NNReal SchwartzMap Convolution Topology LineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti

section Kernel

variable (φ : ContDiffBump (0 : E))

/-- The Schwartz kernel $`\mathcal{F}^- (\varphi (2^{-N} \cdot))` of the low-pass multiplier at
scale $`2^N`. -/
private def kernel (N : ℕ) : 𝓢(E, ℂ) :=
  𝓕⁻ (φ.lowPassSchwartz (pow_ne_zero N two_ne_zero))

private theorem coe_kernel (N : ℕ) :
    ⇑(kernel φ N) = 𝓕⁻ (⇑(φ.lowPassSchwartz (pow_ne_zero N two_ne_zero))) :=
  SchwartzMap.fourierInv_coe _

/-- The derivatives of the kernel at scale $`2^N`:
$`\|D^m K_N(y)\| = 2^{N n} 2^{N m} \|D^m K_0(2^N y)\|`. -/
private theorem norm_iteratedFDeriv_kernel (N m : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ m (kernel φ N) y‖ = ((2 : ℝ) ^ N) ^ finrank ℝ E *
      (((2 : ℝ) ^ N) ^ m * ‖iteratedFDeriv ℝ m (kernel φ 0) (((2 : ℝ) ^ N) • y)‖) := by
  have hK : ContDiff ℝ m (kernel φ 0) := ((kernel φ 0).smooth ⊤).of_le (by exact_mod_cast le_top)
  have hdil : ⇑(kernel φ N) =
      fun y ↦ (((2 : ℝ) ^ N) ^ finrank ℝ E) • kernel φ 0 (((2 : ℝ) ^ N) • y) := by
    funext y
    rw [coe_kernel, φ.fourierInv_lowPassSchwartz_apply (pow_pos two_pos N), coe_kernel]
    simp only [pow_zero]
  rw [hdil, iteratedFDeriv_const_smul_apply' (f := fun y ↦ kernel φ 0 (((2 : ℝ) ^ N) • y))
      (hK.comp (contDiff_const_smul _)).contDiffAt,
    iteratedFDeriv_comp_const_smul _ hK, norm_smul, norm_smul, norm_pow, norm_pow,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- $`\|D^m K_N\|_1 = 2^{N m} \|D^m K_0\|_1`. -/
private theorem integral_norm_iteratedFDeriv_kernel (N m : ℕ) :
    ∫ y, ‖iteratedFDeriv ℝ m (kernel φ N) y‖ =
      ((2 : ℝ) ^ N) ^ m * ∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖ := by
  simp_rw [norm_iteratedFDeriv_kernel φ N m]
  rw [integral_const_mul, integral_const_mul,
    Measure.integral_comp_smul volume (fun z ↦ ‖iteratedFDeriv ℝ m (kernel φ 0) z‖), smul_eq_mul,
    abs_of_pos (by positivity)]
  field_simp

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the support of $`\psi_j` the low-pass symbol at scale $`2^{j + n_0}` equals one, once the
outer radius {name}`ContDiffBump.rOut` of $`\varphi` is at most $`2^{n_0}` times its inner radius
{name}`ContDiffBump.rIn`. -/
private theorem inhomogeneousLittlewoodPaley_mul_lowPass {n₀ : ℕ}
    (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) (j : ℕ) :
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) *
        ⇑(φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero)) =
      fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := by
  refine φ.mul_lowPassSchwartz_of_support_subset (by positivity) <| (subset_tsupport _).trans <|
    (tsupport_comp_subset Complex.ofReal_zero _).trans <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall j).trans <|
        Metric.closedBall_subset_closedBall ?_
  rw [pow_add, mul_assoc]
  gcongr

/-- The smoothing $`K_j \star g` of an $`L^{\infty}` function by the kernel
$`K_j = \mathcal{F}^- (\varphi (2^{-(j + n_0)} \cdot))`, an everywhere-defined function. -/
private def smoothBlock (n₀ j : ℕ) (g : Lp F ∞ (volume : Measure E)) : E → F :=
  ⇑(kernel φ (j + n₀)) ⋆[lsmul ℝ ℂ] (g : E → F)

omit [CompleteSpace F] in
/-- The smoothing of an $`L^{\infty}` function is smooth. -/
private theorem contDiff_smoothBlock (n₀ j : ℕ) (g : Lp F ∞ (volume : Measure E)) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBlock φ n₀ j g) :=
  contDiff_convolution_left_of_dominated _ ((kernel φ (j + n₀)).smooth ⊤)
    (fun n _ ↦ (kernel φ (j + n₀)).exists_integrable_norm_iteratedFDeriv_add_le n)
    (Lp.aestronglyMeasurable g) (Lp.ae_norm_le_norm_top g)

omit [CompleteSpace F] in
/-- The derivatives of the smoothing of {lean}`g` at scale $`2^{j + n_0}`:
$`\|D^m (K_j \star g)\| \le \|D^m K_0\|_1 2^{(j + n_0) m} \|g\|_{\infty}`. -/
private theorem norm_iteratedFDeriv_smoothBlock_le (n₀ j m : ℕ)
    (g : Lp F ∞ (volume : Measure E)) (x : E) :
    ‖iteratedFDeriv ℝ m (smoothBlock φ n₀ j g) x‖ ≤
      (∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖) * ((2 : ℝ) ^ (j + n₀)) ^ m * ‖g‖ := by
  -- The bilinear map of the differentiated convolution, `(A, b) ↦ (v ↦ A v • b)`, is bounded by
  -- the product of the norms.
  set L := ((compContinuousMultilinearMapL ℝ (fun _ : Fin m ↦ E) ℂ F).comp
    (lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip).flip
  have hL : ∀ A b, ‖L A b‖ ≤ ‖A‖ * ‖b‖ := fun A b ↦ by
    simp only [L, flip_apply, comp_apply, compContinuousMultilinearMapL_apply]
    calc ‖((lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip b).compContinuousMultilinearMap A‖
        ≤ ‖(lsmul ℝ ℂ : ℂ →L[ℝ] F →L[ℝ] F).flip b‖ * ‖A‖ :=
          norm_compContinuousMultilinearMap_le _ _
      _ ≤ ‖b‖ * ‖A‖ := by
          gcongr
          exact opNorm_le_bound _ (norm_nonneg b) fun a ↦ by
            rw [flip_apply, lsmul_apply, norm_smul, mul_comm]
      _ = ‖A‖ * ‖b‖ := mul_comm _ _
  have hK : Integrable (iteratedFDeriv ℝ m (kernel φ (j + n₀))) :=
    (integrable_norm_iff (((kernel φ (j + n₀)).smooth ⊤).continuous_iteratedFDeriv
      (by exact_mod_cast le_top)).aestronglyMeasurable).1
      ((kernel φ (j + n₀)).integrable_norm_iteratedFDeriv m)
  rw [smoothBlock, iteratedFDeriv_convolution_left_of_dominated _ ((kernel φ (j + n₀)).smooth ⊤)
    (fun n _ ↦ (kernel φ (j + n₀)).exists_integrable_norm_iteratedFDeriv_add_le n)
    (Lp.aestronglyMeasurable g) (Lp.ae_norm_le_norm_top g) (by exact_mod_cast le_top),
    mul_comm (∫ y, _), ← integral_norm_iteratedFDeriv_kernel]
  refine (norm_convolution_le_integral_norm_mul_norm L hK g x).trans ?_
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity)
    (opNorm_le_bound₂ L zero_le_one fun A b ↦ by rw [one_mul]; exact hL A b)

/-- The constant $`2^{n_0 m} \|D^m K_0\|_1`, which bounds the {lean}`m`-th derivatives of the
smoothing of a block $`\Delta_j u` at scale $`2^{j + n_0}` by $`2^{jm} \|\Delta_j u\|_{\infty}`
times itself. -/
private def blockConst (n₀ m : ℕ) : ℝ :=
  (∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖) * ((2 : ℝ) ^ n₀) ^ m

private theorem blockConst_nonneg (n₀ m : ℕ) : 0 ≤ blockConst φ n₀ m :=
  mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)

/-- *Reproducing a block.* An $`L^{\infty}` Littlewood–Paley block $`g = \Delta_j v` is almost
everywhere its own smoothing at scale $`2^{j + n_0}`, once the outer radius
{name}`ContDiffBump.rOut` of $`\varphi` is at most $`2^{n_0}` times its inner radius
{name}`ContDiffBump.rIn`. -/
private theorem ae_eq_smoothBlock {n₀ : ℕ} (hn₀ : φ.rOut ≤ 2 ^ n₀ * φ.rIn) {j : ℕ}
    {v : 𝓢'(E, F)} {g : Lp F ∞ (volume : Measure E)} (hg : littlewoodPaleyBlock F φ j v = g) :
    g =ᵐ[volume] smoothBlock φ n₀ j g := by
  have hrep : fourierMultiplierCLM F (φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero))
      (g : 𝓢'(E, F)) = g := by
    rw [← hg, littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
      (φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero)).hasTemperateGrowth,
      inhomogeneousLittlewoodPaley_mul_lowPass φ hn₀]
  have hconv : 𝓕⁻ (⇑(φ.lowPassSchwartz (pow_ne_zero (j + n₀) two_ne_zero))) ⋆[lsmul ℂ ℂ]
      (g : E → F) = smoothBlock φ n₀ j g := by
    ext x
    simp only [smoothBlock, coe_kernel, convolution_def, lsmul_apply]
  exact hconv ▸ ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hrep

end Kernel

section SecondDifference

open BoundedContinuousFunction

variable (φ : ContDiffBump (0 : E))

/-- *The blocks of a function with bounded second differences.* Let $`s \ge 0`. There is {name}`C`,
depending only on {lean}`φ` and {lean}`s`, with the following property. Let $`f` be a bounded
continuous function whose second differences satisfy
$`\|f (x + h) + f (x - h) - 2 f x\| \le H \|h\|^s`. Then for every $`j` the $`L^{\infty}` function
$`\Delta_{j+1} f` satisfies $`2^{(j+1)s} \|\Delta_{j+1} f\|_{\infty} \le C H`. For $`s = 1` the
hypothesis is Zygmund's condition. -/
theorem exists_rpow_mul_norm_littlewoodPaleyBlock_succ_le_of_norm_add_add_sub_two_nsmul_le
    (s : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E →ᵇ F) {H : ℝ≥0},
      (∀ x h, ‖f (x + h) + f (x - h) - 2 • f x‖ ≤ H * ‖h‖ ^ (s : ℝ)) →
      ∀ (j : ℕ) (g : Lp F ∞ (volume : Measure E)),
      littlewoodPaleyBlock F φ (j + 1) (toLpTop volume ℂ f : 𝓢'(E, F)) = g →
      2 ^ ((s : ℝ) * ((j + 1 : ℕ) : ℝ)) * ‖g‖ ≤ C * H := by
  obtain ⟨C, hC, hm⟩ :=
    φ.exists_integrable_and_integral_norm_rpow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le
      s.coe_nonneg
  refine ⟨C, hC, fun f H hf j g hg ↦ ?_⟩
  -- The block `Δ_{j+1} f` is the convolution `κ ⋆ f` with the kernel `κ = 𝓕⁻ ψ_{j+1}`, which is
  -- even and has vanishing integral; hence
  -- `2 (κ ⋆ f)(x) = ∫ κ(t) (f(x + t) + f(x - t) - 2 f(x)) dt` is at most
  -- `H ∫ ‖t‖^s ‖κ t‖ dt`, the `s`-th moment of `κ` times `H`.
  set κ : E → ℂ := 𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ))
  have hκi : Integrable κ := by
    simpa only [φ.coe_fourierInv_inhomogeneousLittlewoodPaleySchwartz] using
      (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz (j + 1))).integrable
  obtain ⟨hmi, hmb⟩ := hm (j + 1)
  have hconv : (g : E → F) =ᵐ[volume] κ ⋆[lsmul ℂ ℂ] (f : E → F) := by
    refine (ae_eq_convolution_of_littlewoodPaleyBlock_eq φ (j + 1) hg).trans ?_
    rw [convolution_congr (lsmul ℂ ℂ) (Filter.EventuallyEq.refl _ κ) (coeFn_toLpTop volume f)]
  have hpt (x : E) : ‖(κ ⋆[lsmul ℂ ℂ] (f : E → F)) x‖ ≤ H * ∫ t, ‖t‖ ^ (s : ℝ) * ‖κ t‖ := by
    simp only [convolution_def, lsmul_apply]
    exact norm_integral_kernel_smul_sub_le_of_norm_add_add_sub_two_nsmul_le hκi
      (φ.fourierInv_inhomogeneousLittlewoodPaley_neg (j + 1) ·)
      (φ.integral_fourierInv_inhomogeneousLittlewoodPaley_succ j) hf hmi
      (integrable_kernel_smul_sub hκi f.continuous (f.norm_coe_le_norm ·) x)
  have hnorm : ‖g‖ ≤ H * (((2 : ℝ) ^ ((s : ℝ) * ((j + 1 : ℕ) : ℝ)))⁻¹ * C) := by
    refine Lp.norm_le_of_ae_bound_top (by positivity) ?_
    filter_upwards [hconv] with x hx
    rw [hx]
    exact (hpt x).trans (by gcongr)
  calc 2 ^ ((s : ℝ) * ((j + 1 : ℕ) : ℝ)) * ‖g‖
      ≤ 2 ^ ((s : ℝ) * ((j + 1 : ℕ) : ℝ)) *
          (H * (((2 : ℝ) ^ ((s : ℝ) * ((j + 1 : ℕ) : ℝ)))⁻¹ * C)) := by gcongr
    _ = C * H := by field_simp

end SecondDifference

namespace BesovSpace

open BoundedContinuousFunction

variable (φ : ContDiffBump (0 : E)) {α : ℝ≥0}

/-- *Representing a distribution by a uniform limit.* If the $`L^{\infty}` blocks of {lean}`u` have
everywhere-defined representatives $`G_j` whose partial sums converge uniformly to a bounded
continuous {lean}`f`, then {lean}`f` is the tempered distribution {lean}`u`: the partial sums of the
blocks converge to {lean}`f` in $`L^{\infty}` and to {lean}`u` in $`\mathcal{S}'`. -/
private theorem toLpTop_eq_toDistr_of_tendsto {s : ℝ} {q : ℝ≥0∞} {u : BesovSpace F φ s ∞ q}
    {G : ℕ → E → F} (hG : ∀ j, (u.block j : E → F) =ᵐ[volume] G j) {f : E →ᵇ F} {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (htail : ∀ N x, ‖∑ j ∈ Finset.range N, G j x - f x‖ ≤ ε N) :
    (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr := by
  have hL : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, u.block j) atTop
      (𝓝 (toLpTop volume ℂ f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hε
    refine Lp.norm_le_of_ae_bound_top ((norm_nonneg _).trans (htail N 0)) ?_
    filter_upwards [Lp.coeFn_sub (∑ j ∈ Finset.range N, u.block j) (toLpTop volume ℂ f),
      Lp.coeFn_finsetSum (Finset.range N) u.block, coeFn_toLpTop (𝕜 := ℂ) volume f,
      ae_all_iff.2 hG] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, Finset.sum_apply]
    simp_rw [h₄]
    exact htail N x
  refine tendsto_nhds_unique (((Lp.toTemperedDistributionCLM F volume ∞).continuous.tendsto _).comp
    hL) ?_
  simpa [Function.comp_def, map_sum] using tendsto_sum_littlewoodPaleyBlock φ u.toDistr


/-- *The derivatives of the smoothed blocks.* For $`u \in \mathcal{C}^{k+\alpha}`, the smoothing
$`G_j` of the block $`\Delta_j u` at scale $`2^{j + n_0}` satisfies
$`2^{jk} 2^{j\alpha} \|D^m G_j\| \le 2^{jm} 2^{n_0 m} \|D^m K_0\|_1 \|u\|`. -/
private theorem pow_mul_rpow_mul_norm_iteratedFDeriv_smoothBlock_le {k : ℕ} (n₀ m j : ℕ)
    (u : BesovSpace F φ (k + α) ∞ ∞) (x : E) :
    ((2 : ℝ) ^ j) ^ k * (2 ^ ((α : ℝ) * j) *
        ‖iteratedFDeriv ℝ m (smoothBlock φ n₀ j (u.block j)) x‖) ≤
      ((2 : ℝ) ^ j) ^ m * (blockConst φ n₀ m * ‖u‖) := by
  have hsplit : (2 : ℝ) ^ (((k : ℝ) + α) * j) = ((2 : ℝ) ^ j) ^ k * 2 ^ ((α : ℝ) * j) := by
    rw [add_mul, Real.rpow_add two_pos, mul_comm (k : ℝ), Real.rpow_mul_natCast zero_le_two,
      Real.rpow_natCast]
  calc ((2 : ℝ) ^ j) ^ k * (2 ^ ((α : ℝ) * j) *
        ‖iteratedFDeriv ℝ m (smoothBlock φ n₀ j (u.block j)) x‖)
      ≤ 2 ^ (((k : ℝ) + α) * j) * ((∫ y, ‖iteratedFDeriv ℝ m (kernel φ 0) y‖) *
          ((2 : ℝ) ^ (j + n₀)) ^ m * ‖u.block j‖) := by
        rw [hsplit, mul_assoc]
        gcongr
        exact norm_iteratedFDeriv_smoothBlock_le φ n₀ j m _ x
    _ = ((2 : ℝ) ^ j) ^ m * blockConst φ n₀ m * (2 ^ (((k : ℝ) + α) * j) * ‖u.block j‖) := by
        rw [blockConst, pow_add, mul_pow]
        ring
    _ ≤ ((2 : ℝ) ^ j) ^ m * blockConst φ n₀ m * ‖u‖ := mul_le_mul_of_nonneg_left
        (u.rpow_mul_norm_block_le j) (mul_nonneg (by positivity) (blockConst_nonneg φ n₀ m))
    _ = _ := mul_assoc _ _ _

/-- Through order {lean}`k`, the smoothed blocks of $`u \in \mathcal{C}^{k+\alpha}` satisfy
$`2^{j\alpha} \|D^m G_j\| \le 2^{n_0 m} \|D^m K_0\|_1 \|u\|`. -/
private theorem rpow_mul_norm_iteratedFDeriv_smoothBlock_le {k m : ℕ} (hm : m ≤ k) (n₀ j : ℕ)
    (u : BesovSpace F φ (k + α) ∞ ∞) (x : E) :
    2 ^ ((α : ℝ) * j) * ‖iteratedFDeriv ℝ m (smoothBlock φ n₀ j (u.block j)) x‖ ≤
      blockConst φ n₀ m * ‖u‖ :=
  le_of_mul_le_mul_left ((pow_mul_rpow_mul_norm_iteratedFDeriv_smoothBlock_le φ n₀ m j u x).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hm)
      (mul_nonneg (blockConst_nonneg φ n₀ m) (norm_nonneg u)))) (by positivity)

/-- The {lean}`k`-th derivatives of the smoothed blocks of $`u \in \mathcal{C}^{k+\alpha}` are
Lipschitz, by the bound of order $`k + 1`:
$`2^{j\alpha} \|D^k G_j(x) - D^k G_j(y)\| \le 2^j 2^{n_0 (k + 1)} \|D^{k+1} K_0\|_1 \|u\| \|x - y\|`.
-/
private theorem rpow_mul_dist_iteratedFDeriv_smoothBlock_le {k : ℕ} (n₀ j : ℕ)
    (u : BesovSpace F φ (k + α) ∞ ∞) (x y : E) :
    2 ^ ((α : ℝ) * j) * dist (iteratedFDeriv ℝ k (smoothBlock φ n₀ j (u.block j)) x)
        (iteratedFDeriv ℝ k (smoothBlock φ n₀ j (u.block j)) y) ≤
      blockConst φ n₀ (k + 1) * ‖u‖ * 2 ^ j * dist x y := by
  set G := smoothBlock φ n₀ j (u.block j)
  have hpos : (0 : ℝ) < 2 ^ ((α : ℝ) * j) := by positivity
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ k G) :=
    (contDiff_smoothBlock φ n₀ j _).differentiable_iteratedFDeriv
      (by exact_mod_cast ENat.natCast_lt_top k)
  have hM : ∀ z, ‖fderiv ℝ (iteratedFDeriv ℝ k G) z‖ ≤
      blockConst φ n₀ (k + 1) * ‖u‖ * 2 ^ j / 2 ^ ((α : ℝ) * j) := fun z ↦ by
    rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hpos, mul_comm]
    exact le_of_mul_le_mul_left
      ((pow_mul_rpow_mul_norm_iteratedFDeriv_smoothBlock_le φ n₀ (k + 1) j u z).trans_eq
        (by ring)) (by positivity : (0 : ℝ) < ((2 : ℝ) ^ j) ^ k)
  have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
    (fun z _ ↦ hM z) (Set.mem_univ y) (Set.mem_univ x)
  rw [dist_eq_norm, dist_eq_norm]
  calc 2 ^ ((α : ℝ) * j) * ‖iteratedFDeriv ℝ k G x - iteratedFDeriv ℝ k G y‖
      ≤ 2 ^ ((α : ℝ) * j) *
          (blockConst φ n₀ (k + 1) * ‖u‖ * 2 ^ j / 2 ^ ((α : ℝ) * j) * ‖x - y‖) := by
        gcongr
    _ = blockConst φ n₀ (k + 1) * ‖u‖ * 2 ^ j * ‖x - y‖ := by field_simp

/-- *Hölder–Zygmund distributions of non-integer order are $`C^{k,\alpha}` functions.* Let
$`k : \mathbb{N}` and $`0 < \alpha < 1`. There is a constant {name}`C` such that every
$`u \in \mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}` is the tempered distribution of a
bounded continuous $`C^k` function $`f` whose derivatives through order {lean}`k` are bounded by
$`C \|u\|` and whose {lean}`k`-th derivative is {lean}`α`-Hölder with constant $`C \|u\|`. -/
theorem exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith (k : ℕ)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ u : BesovSpace F φ (k + α) ∞ ∞, ∃ f : E →ᵇ F,
      (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr ∧ ContDiff ℝ k f ∧
        (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C * ‖u‖) ∧
          HolderWith (C * ‖u‖₊) α (iteratedFDeriv ℝ k f) := by
  obtain ⟨n₀, hn₀⟩ := φ.exists_rOut_lt_two_pow_mul_rIn
  replace hn₀ := hn₀.le
  obtain ⟨C₀, hC₀⟩ := exists_holderWith_tsum_of_rpow_mul_le (X := E) (Y := E [×k]→L[ℝ] F) hα0 hα1
  -- `B m = 2^{n₀ m} ‖D^m K₀‖₁` bounds the `m`-th derivatives of the smoothed blocks, and
  -- `q = 2^{-α}` is the ratio of the geometric series they form.
  set B : ℕ → ℝ := blockConst φ n₀
  set q : ℝ := ((2 : ℝ) ^ (α : ℝ))⁻¹ with hq_def
  have hB : ∀ m, 0 ≤ B m := blockConst_nonneg φ n₀
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hα0)
  have hq1' : 0 < 1 - q := sub_pos.2 hq1
  set D : ℝ := (∑ i ∈ Finset.range (k + 1), B i) * (1 - q)⁻¹
  have hD : 0 ≤ D := mul_nonneg (Finset.sum_nonneg fun i _ ↦ hB i) (inv_nonneg.2 hq1'.le)
  set C : ℝ≥0 := C₀ * ((B k).toNNReal + (B (k + 1)).toNNReal) + D.toNNReal
  refine ⟨C, fun u ↦ ?_⟩
  -- The smoothed blocks `Gⱼ` represent the blocks `Δⱼ u`.
  set G : ℕ → E → F := fun j ↦ smoothBlock φ n₀ j (u.block j)
  have hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j) := fun j ↦ contDiff_smoothBlock φ n₀ j _
  have hgeom : ∀ m ≤ k, ∀ (j : ℕ) (x : E), ‖iteratedFDeriv ℝ m (G j) x‖ ≤ B m * ‖u‖ * q ^ j := by
    intro m hm j x
    have h := rpow_mul_norm_iteratedFDeriv_smoothBlock_le φ hm n₀ j u x
    rw [Real.rpow_mul_natCast zero_le_two, ← inv_inv ((2 : ℝ) ^ (α : ℝ)), ← hq_def, inv_pow,
      inv_mul_le_iff₀ (by positivity)] at h
    exact h.trans_eq (mul_comm _ _)
  -- The sum `f = ∑ⱼ Gⱼ` is `C^k`, and its derivatives are the sums of the derivatives.
  set f₀ : E → F := fun x ↦ ∑' j, G j x
  have hGk : ∀ j, ContDiff ℝ k (G j) := fun j ↦ (hG j).of_le (by exact_mod_cast le_top)
  have hf₀ : ContDiff ℝ k f₀ :=
    contDiff_tsum_of_norm_iteratedFDeriv_le_geometric hGk hq0 hq1 hgeom
  have hDf₀ : ∀ i ≤ k, iteratedFDeriv ℝ i f₀ = fun x ↦ ∑' j, iteratedFDeriv ℝ i (G j) x :=
    fun i hi ↦ iteratedFDeriv_tsum_of_norm_iteratedFDeriv_le_geometric hGk hq0 hq1 hgeom hi
  have hDf₀_le : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f₀ x‖ ≤ D * ‖u‖ := fun i hi x ↦ by
    refine (norm_iteratedFDeriv_tsum_le_of_geometric hGk hq0 hq1 hgeom hi x).trans ?_
    rw [mul_right_comm]
    gcongr
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hB i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) (inv_nonneg.2 hq1'.le)
  -- The `k`-th derivative is `α`-Hölder: the sup bounds of order `k` and the Lipschitz bounds
  -- coming from order `k + 1`.
  have ha : ∀ (j : ℕ) x, 2 ^ ((α : ℝ) * j) * ‖iteratedFDeriv ℝ k (G j) x‖ ≤
      (((B k).toNNReal * ‖u‖₊ : ℝ≥0) : ℝ) := fun j x ↦ by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hB k), coe_nnNorm]
    exact rpow_mul_norm_iteratedFDeriv_smoothBlock_le φ le_rfl n₀ j u x
  have hb : ∀ (j : ℕ) x y, 2 ^ ((α : ℝ) * j) *
      dist (iteratedFDeriv ℝ k (G j) x) (iteratedFDeriv ℝ k (G j) y) ≤
        (((B (k + 1)).toNNReal * ‖u‖₊ : ℝ≥0) : ℝ) * 2 ^ j * dist x y := fun j x y ↦ by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (hB _), coe_nnNorm]
    exact rpow_mul_dist_iteratedFDeriv_smoothBlock_le φ n₀ j u x y
  have hH : HolderWith (C * ‖u‖₊) α (iteratedFDeriv ℝ k f₀) := by
    rw [hDf₀ k le_rfl]
    refine (hC₀ (fun j ↦ iteratedFDeriv ℝ k (G j)) _ _ ha hb).mono ?_
    rw [← add_mul, ← mul_assoc]
    gcongr
    exact le_self_add
  -- `f` is bounded, and represents `u`.
  have hbound : ∀ x, ‖f₀ x‖ ≤ D * ‖u‖ := fun x ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hDf₀_le 0 (Nat.zero_le k) x
  have hsum : ∀ x, HasSum (fun j ↦ G j x) (f₀ x) := fun x ↦
    (Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left (B 0 * ‖u‖))
      fun j ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hgeom 0 (Nat.zero_le k) j x).hasSum
  have htail : ∀ (N : ℕ) x, ‖∑ j ∈ Finset.range N, G j x - f₀ x‖ ≤
      B 0 * ‖u‖ * q ^ N / (1 - q) := fun N x ↦
    norm_sub_le_of_geometric_bound_of_hasSum hq1 (fun j ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hgeom 0 (Nat.zero_le k) j x) (hsum x) N
  have hDC : D ≤ C :=
    calc D = (D.toNNReal : ℝ) := (Real.coe_toNNReal _ hD).symm
      _ ≤ C := by exact_mod_cast le_add_self
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f₀ hf₀.continuous _ hbound, ?_, hf₀,
    fun i hi x ↦ (hDf₀_le i hi x).trans (by gcongr), hH⟩
  refine toLpTop_eq_toDistr_of_tendsto φ
    (fun j ↦ ae_eq_smoothBlock φ hn₀ (u.coe_block j).symm) ?_ (fun N x ↦ htail N x)
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (B 0 * ‖u‖)).div_const
    (1 - q)

/-- *Hölder–Zygmund distributions of order $`0 < \alpha < 1` are Hölder functions.* There is a
constant {name}`C` such that every $`u \in \mathcal{C}^{\alpha} = B^{\alpha}_{\infty,\infty}` is the
tempered distribution of a bounded continuous function $`f` with $`\|f\|_{\infty} \le C \|u\|` which
is {lean}`α`-Hölder with constant $`C \|u\|`. -/
theorem exists_toLpTop_eq_and_norm_le_and_holderWith (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ≥0, ∀ u : BesovSpace F φ α ∞ ∞, ∃ f : E →ᵇ F,
      (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr ∧ ‖f‖ ≤ C * ‖u‖ ∧
        HolderWith (C * ‖u‖₊) α f := by
  obtain ⟨C, hC⟩ :=
    exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith (F := F) φ 0 hα0 hα1
  rw [Nat.cast_zero, zero_add] at hC
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨f, hf, -, hbound, hH⟩ := hC u
  refine ⟨f, hf, (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 le_rfl x, ?_⟩
  -- The `0`-th derivative is `f` up to the isometry `F ≃ (E [×0]→L[ℝ] F)`.
  refine fun x y ↦ ?_
  have h := hH x y
  rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
    LinearIsometryEquiv.edist_map] at h

/-- A bounded continuous function representing {lean}`u` is the value at {lean}`u` of any map
{lean}`R` choosing a representative of every element. -/
private theorem repr_eq {s : ℝ} {R : BesovSpace F φ s ∞ ∞ → E →ᵇ F}
    (hR : ∀ u, (toLpTop volume ℂ (R u) : 𝓢'(E, F)) = u.toDistr) {u : BesovSpace F φ s ∞ ∞}
    {f : E →ᵇ F} (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) :
    R u = f :=
  toTemperedDistribution_toLpTop_injective (μ := volume) <| by
    dsimp only
    rw [hR, hf]

/-- A map choosing a bounded continuous representative of every element is additive. -/
private theorem repr_add {s : ℝ} {R : BesovSpace F φ s ∞ ∞ → E →ᵇ F}
    (hR : ∀ u, (toLpTop volume ℂ (R u) : 𝓢'(E, F)) = u.toDistr) (u v : BesovSpace F φ s ∞ ∞) :
    R (u + v) = R u + R v :=
  repr_eq φ hR <| by rw [map_add, Lp.toTemperedDistribution_add, hR, hR, toDistr_add]

/-- A map choosing a bounded continuous representative of every element is homogeneous. -/
private theorem repr_smul {s : ℝ} {R : BesovSpace F φ s ∞ ∞ → E →ᵇ F}
    (hR : ∀ u, (toLpTop volume ℂ (R u) : 𝓢'(E, F)) = u.toDistr) (c : ℝ)
    (u : BesovSpace F φ s ∞ ∞) :
    R (c • u) = c • R u :=
  repr_eq φ hR <| by
    rw [← Complex.coe_smul c (R u), map_smul, Lp.toTemperedDistribution_smul, hR,
      ← Complex.coe_smul c u, toDistr_smul]

/-- The constant of {name}`exists_toLpTop_eq_and_norm_le_and_holderWith`. -/
private def holderConst (hα0 : 0 < α) (hα1 : α < 1) : ℝ≥0 :=
  (exists_toLpTop_eq_and_norm_le_and_holderWith (F := F) φ hα0 hα1).choose

/-- The bounded continuous {lean}`α`-Hölder function representing {lean}`u`. -/
private def holderRepr (hα0 : 0 < α) (hα1 : α < 1) (u : BesovSpace F φ α ∞ ∞) :
    E →ᵇ F :=
  ((exists_toLpTop_eq_and_norm_le_and_holderWith (F := F) φ hα0 hα1).choose_spec u).choose

private theorem holderRepr_spec (hα0 : 0 < α) (hα1 : α < 1) (u : BesovSpace F φ α ∞ ∞) :
    (toLpTop volume ℂ (holderRepr φ hα0 hα1 u) : 𝓢'(E, F)) = u.toDistr ∧
      ‖holderRepr φ hα0 hα1 u‖ ≤ holderConst (F := F) φ hα0 hα1 * ‖u‖ ∧
        HolderWith (holderConst (F := F) φ hα0 hα1 * ‖u‖₊) α (holderRepr φ hα0 hα1 u) :=
  ((exists_toLpTop_eq_and_norm_le_and_holderWith (F := F) φ hα0 hα1).choose_spec u).choose_spec

variable (F) in
/-- *The inclusion $`\mathcal{C}^{\alpha} \subseteq C^{0,\alpha}`* for $`0 < \alpha < 1`: an element
of the Hölder–Zygmund space $`B^{\alpha}_{\infty,\infty}`, as the bounded continuous
{lean}`α`-Hölder function representing it. -/
def toHolderSpace (hα0 : 0 < α) (hα1 : α < 1) :
    BesovSpace F φ α ∞ ∞ →L[ℝ] HolderSpace α E F :=
  LinearMap.mkContinuous
    { toFun u := HolderSpace.ofBoundedContinuousFunction (holderRepr φ hα0 hα1 u)
        (holderRepr_spec φ hα0 hα1 u).2.2.memHolder
      map_add' u v := HolderSpace.toBoundedContinuousFunction_injective <| by
        rw [HolderSpace.toBoundedContinuousFunction_add,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
        exact repr_add φ (fun u ↦ (holderRepr_spec φ hα0 hα1 u).1) u v
      map_smul' c u := HolderSpace.toBoundedContinuousFunction_injective <| by
        rw [RingHom.id_apply, HolderSpace.toBoundedContinuousFunction_smul,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
          HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]
        exact repr_smul φ (fun u ↦ (holderRepr_spec φ hα0 hα1 u).1) c u }
    (2 * holderConst (F := F) φ hα0 hα1) fun u ↦ by
      obtain ⟨-, hnorm, hH⟩ := holderRepr_spec φ hα0 hα1 u
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hcoe : ⇑(HolderSpace.ofBoundedContinuousFunction (holderRepr φ hα0 hα1 u)
          (holderRepr_spec φ hα0 hα1 u).2.2.memHolder) = holderRepr φ hα0 hα1 u :=
        funext (HolderSpace.ofBoundedContinuousFunction_apply _ _)
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith
        (mul_nonneg (holderConst (F := F) φ hα0 hα1).coe_nonneg (norm_nonneg u))
        (fun x ↦ ?_) (hcoe ▸ hH)).trans ?_
      · rw [hcoe]
        exact ((holderRepr φ hα0 hα1 u).norm_coe_le_norm x).trans hnorm
      · push_cast
        linarith

private theorem toHolderSpace_apply (hα0 : 0 < α) (hα1 : α < 1) (u : BesovSpace F φ α ∞ ∞) :
    toHolderSpace F φ hα0 hα1 u = HolderSpace.ofBoundedContinuousFunction
      (holderRepr φ hα0 hα1 u) (holderRepr_spec φ hα0 hα1 u).2.2.memHolder :=
  (rfl)

private theorem toBoundedContinuousFunction_toHolderSpace (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ α ∞ ∞) :
    (toHolderSpace F φ hα0 hα1 u).toBoundedContinuousFunction = holderRepr φ hα0 hα1 u := by
  rw [toHolderSpace_apply, HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction]

/-- The Hölder function {lean}`toHolderSpace F φ hα0 hα1 u` represents {lean}`u`: its tempered
distribution is {lean}`u`. -/
@[simp]
theorem toLpTop_toHolderSpace (hα0 : 0 < α) (hα1 : α < 1) (u : BesovSpace F φ α ∞ ∞) :
    (toLpTop volume ℂ (toHolderSpace F φ hα0 hα1 u).toBoundedContinuousFunction : 𝓢'(E, F)) =
      u.toDistr := by
  rw [toBoundedContinuousFunction_toHolderSpace]
  exact (holderRepr_spec φ hα0 hα1 u).1

/-- {lean}`toHolderSpace F φ hα0 hα1 u` is the only Hölder function representing {lean}`u`. -/
theorem toHolderSpace_eq_iff (hα0 : 0 < α) (hα1 : α < 1) {u : BesovSpace F φ α ∞ ∞}
    {f : HolderSpace α E F} :
    toHolderSpace F φ hα0 hα1 u = f ↔
      (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u.toDistr := by
  refine ⟨fun h ↦ h ▸ toLpTop_toHolderSpace φ hα0 hα1 u, fun h ↦ ?_⟩
  refine HolderSpace.toBoundedContinuousFunction_injective ?_
  rw [toBoundedContinuousFunction_toHolderSpace]
  exact repr_eq φ (fun u ↦ (holderRepr_spec φ hα0 hα1 u).1) h

/-- Any bounded continuous function whose tempered distribution equals {lean}`u` has the same
underlying function as {lean}`toHolderSpace F φ hα0 hα1 u`. -/
theorem coe_toHolderSpace_eq_of_toDistr_eq (hα0 : 0 < α) (hα1 : α < 1)
    {u : BesovSpace F φ α ∞ ∞} {f : E →ᵇ F} (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) :
    ⇑(toHolderSpace F φ hα0 hα1 u) = ⇑f := by
  rw [← HolderSpace.coe_toBoundedContinuousFunction, toBoundedContinuousFunction_toHolderSpace,
    repr_eq φ (fun v ↦ (holderRepr_spec φ hα0 hα1 v).1) hf]

/-- The constant of
{name}`exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith`. -/
private def ckConst (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) : ℝ≥0 :=
  (exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith (F := F) φ k hα0
    hα1).choose

/-- The bounded continuous $`C^k` function representing {lean}`u`. -/
private def ckRepr (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) (u : BesovSpace F φ (k + α) ∞ ∞) :
    E →ᵇ F :=
  ((exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith (F := F) φ k hα0
    hα1).choose_spec u).choose

private theorem ckRepr_spec (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ (k + α) ∞ ∞) :
    (toLpTop volume ℂ (ckRepr φ k hα0 hα1 u) : 𝓢'(E, F)) = u.toDistr ∧
      ContDiff ℝ k (ckRepr φ k hα0 hα1 u) ∧
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i (ckRepr φ k hα0 hα1 u) x‖ ≤
        ckConst (F := F) φ k hα0 hα1 * ‖u‖) ∧
      HolderWith (ckConst (F := F) φ k hα0 hα1 * ‖u‖₊) α
        (iteratedFDeriv ℝ k (ckRepr φ k hα0 hα1 u)) :=
  ((exists_toLpTop_eq_and_contDiff_and_norm_iteratedFDeriv_le_and_holderWith (F := F) φ k hα0
    hα1).choose_spec u).choose_spec

/-- The bounded $`C^{k,\alpha}` map representing {lean}`u`. -/
private def ckHolderRepr (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) (u : BesovSpace F φ (k + α) ∞ ∞) :
    CkHolderSpace k α E F :=
  CkHolderSpace.ofContDiff (ckRepr φ k hα0 hα1 u) (ckRepr_spec φ k hα0 hα1 u).2.1
    (fun i hi ↦ ⟨_, (ckRepr_spec φ k hα0 hα1 u).2.2.1 i hi⟩)
    (ckRepr_spec φ k hα0 hα1 u).2.2.2.memHolder

private theorem coe_ckHolderRepr (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ (k + α) ∞ ∞) :
    ⇑(ckHolderRepr φ k hα0 hα1 u) = ckRepr φ k hα0 hα1 u :=
  CkHolderSpace.coe_ofContDiff _ _ _ _

variable (F) in
/-- *The inclusion $`\mathcal{C}^{k+\alpha} \subseteq C_b^{k,\alpha}`* for $`0 < \alpha < 1`: an
element of the Hölder–Zygmund space $`B^{k+\alpha}_{\infty,\infty}`, as the bounded $`C^k` map with
bounded derivatives through order {lean}`k` and {lean}`α`-Hölder {lean}`k`-th derivative
representing it. -/
def toCkHolderSpace (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) :
    BesovSpace F φ (k + α) ∞ ∞ →L[ℝ] CkHolderSpace k α E F :=
  LinearMap.mkContinuous
    { toFun := ckHolderRepr φ k hα0 hα1
      map_add' u v := CkHolderSpace.ext fun x ↦ by
        simp only [CkHolderSpace.coe_add, Pi.add_apply, coe_ckHolderRepr,
          repr_add φ (fun u ↦ (ckRepr_spec φ k hα0 hα1 u).1), FunLike.coe_add]
      map_smul' c u := CkHolderSpace.ext fun x ↦ by
        simp only [RingHom.id_apply, CkHolderSpace.coe_smul, Pi.smul_apply, coe_ckHolderRepr,
          repr_smul φ (fun u ↦ (ckRepr_spec φ k hα0 hα1 u).1), FunLike.coe_smul] }
    ((k + 2) * ckConst (F := F) φ k hα0 hα1) fun u ↦ by
      obtain ⟨-, -, hbd, hH⟩ := ckRepr_spec φ k hα0 hα1 u
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      refine (CkHolderSpace.norm_le_of_norm_iteratedFDeriv_le_of_holderWith
        (M := ckConst (F := F) φ k hα0 hα1 * ‖u‖) (fun i hi x ↦ ?_)
        (by rw [coe_ckHolderRepr]; exact hH)).trans (le_of_eq ?_)
      · rw [coe_ckHolderRepr]
        exact hbd i hi x
      · push_cast
        ring

private theorem toCkHolderSpace_apply (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ (k + α) ∞ ∞) :
    toCkHolderSpace F φ k hα0 hα1 u = ckHolderRepr φ k hα0 hα1 u :=
  (rfl)

private theorem toBoundedContinuousFunction_toCkHolderSpace (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ (k + α) ∞ ∞) :
    (toCkHolderSpace F φ k hα0 hα1 u).toBoundedContinuousFunction = ckRepr φ k hα0 hα1 u := by
  ext x
  rw [CkHolderSpace.coe_toBoundedContinuousFunction, toCkHolderSpace_apply, coe_ckHolderRepr]

/-- The $`C^{k,\alpha}` map {lean}`toCkHolderSpace F φ k hα0 hα1 u` represents {lean}`u`: its
tempered distribution is {lean}`u`. -/
@[simp]
theorem toLpTop_toCkHolderSpace (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ (k + α) ∞ ∞) :
    (toLpTop volume ℂ (toCkHolderSpace F φ k hα0 hα1 u).toBoundedContinuousFunction :
      𝓢'(E, F)) = u.toDistr := by
  rw [toBoundedContinuousFunction_toCkHolderSpace]
  exact (ckRepr_spec φ k hα0 hα1 u).1

/-- {lean}`toCkHolderSpace F φ k hα0 hα1 u` is the only $`C^{k,\alpha}` map representing {lean}`u`.
-/
theorem toCkHolderSpace_eq_iff (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    {u : BesovSpace F φ (k + α) ∞ ∞} {f : CkHolderSpace k α E F} :
    toCkHolderSpace F φ k hα0 hα1 u = f ↔
      (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) = u.toDistr := by
  refine ⟨fun h ↦ h ▸ toLpTop_toCkHolderSpace φ k hα0 hα1 u, fun h ↦ CkHolderSpace.ext fun x ↦ ?_⟩
  rw [toCkHolderSpace_apply, coe_ckHolderRepr, repr_eq φ (fun u ↦ (ckRepr_spec φ k hα0 hα1 u).1) h,
    CkHolderSpace.coe_toBoundedContinuousFunction]

/-- Any bounded continuous function whose tempered distribution equals {lean}`u` has the same
underlying function as {lean}`toCkHolderSpace F φ k hα0 hα1 u`. -/
theorem coe_toCkHolderSpace_eq_of_toDistr_eq {k : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : BesovSpace F φ (k + α) ∞ ∞} {f : E →ᵇ F}
    (hf : (toLpTop volume ℂ f : 𝓢'(E, F)) = u.toDistr) :
    ⇑(toCkHolderSpace F φ k hα0 hα1 u) = ⇑f := by
  rw [← CkHolderSpace.coe_toBoundedContinuousFunction,
    toBoundedContinuousFunction_toCkHolderSpace,
    repr_eq φ (fun v ↦ (ckRepr_spec φ k hα0 hα1 v).1) hf]

/-- The order-zero {name}`CkHolderSpace` representative of $`u \in \mathcal{C}^{\alpha}` (viewed in
$`\mathcal{C}^{0+\alpha}`) has the same underlying function as {lean}`toHolderSpace F φ hα0 hα1 u`.
-/
theorem coe_toCkHolderSpace_zero_inclusion (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ α ∞ ∞) :
    ⇑(toCkHolderSpace F φ 0 hα0 hα1 (inclusion F φ ∞ (by simp) le_rfl u)) =
      ⇑(toHolderSpace F φ hα0 hα1 u) :=
  (coe_toCkHolderSpace_eq_of_toDistr_eq φ hα0 hα1
    ((toLpTop_toHolderSpace φ hα0 hα1 u).trans
      (toDistr_inclusion (by simp) le_rfl u).symm)).trans
    (funext (HolderSpace.toBoundedContinuousFunction_apply _))

/-! ### The converse inclusion $`C_b^{k,\alpha} \subseteq \mathcal{C}^{k+\alpha}` -/

/-- *Functions with bounded second differences are Hölder–Zygmund distributions.* Let $`s \ge 0`.
There is {name}`C`, depending only on {lean}`φ` and {lean}`s`, such that every bounded continuous
function $`f` whose second differences satisfy $`\|f (x + h) + f (x - h) - 2 f x\| \le H \|h\|^s` is
an element of $`\mathcal{C}^s = B^s_{\infty,\infty}` of norm at most $`C (\|f\| + H)`. For $`s = 1`
the hypothesis is Zygmund's condition, which a Lipschitz function satisfies but which does not imply
the Lipschitz condition. -/
theorem exists_toDistr_eq_and_norm_le_of_norm_add_add_sub_two_nsmul_le (s : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E →ᵇ F) {H : ℝ≥0},
      (∀ x h, ‖f (x + h) + f (x - h) - 2 • f x‖ ≤ H * ‖h‖ ^ (s : ℝ)) →
      ∃ w : BesovSpace F φ s ∞ ∞, w.toDistr = toLpTop volume ℂ f ∧ ‖w‖ ≤ C * (‖f‖ + H) := by
  obtain ⟨CΔ, hΔ⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨Cm, hCm, hblock⟩ :=
    exists_rpow_mul_norm_littlewoodPaleyBlock_succ_le_of_norm_add_add_sub_two_nsmul_le
      (F := F) φ s
  refine ⟨max CΔ 0 + Cm, by positivity, fun f H hf ↦ ?_⟩
  -- The blocks `Δⱼ f` are `L^∞` functions `gⱼ`, and the weighted blocks are bounded by
  -- `c = max CΔ 0 ‖f‖ + Cm H`: the low-frequency block by `‖f‖`, the others by `H`.
  choose g hg hgn using fun j ↦ hΔ j (toLpTop volume ℂ f)
  obtain ⟨w, hw, hwn⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le
    (s := s) g (c := max CΔ 0 * ‖f‖ + Cm * H) hg fun j ↦ by
      rcases j with _ | j
      · rw [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
        refine ((hgn 0).trans ?_).trans (le_add_of_nonneg_right (by positivity))
        rw [norm_toLpTop]
        gcongr
        exact le_max_left _ _
      · exact (hblock f hf j (g (j + 1)) (hg (j + 1))).trans
          (le_add_of_nonneg_left (by positivity))
  refine ⟨w, hw, hwn.trans ?_⟩
  have := le_max_right CΔ 0
  nlinarith [norm_nonneg f, H.coe_nonneg]

/-- *Hölder functions are Hölder–Zygmund distributions.* Let $`\alpha \ge 0`. There is {name}`C`,
depending only on {lean}`φ` and {lean}`α`, such that every bounded continuous {lean}`α`-Hölder
function $`f` with constant $`H` is an element of
$`\mathcal{C}^{\alpha} = B^{\alpha}_{\infty,\infty}` of norm at most $`C (\|f\| + H)`. -/
theorem exists_toDistr_eq_and_norm_le_of_holderWith (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E →ᵇ F) {H : ℝ≥0}, HolderWith H α f →
      ∃ w : BesovSpace F φ α ∞ ∞, w.toDistr = toLpTop volume ℂ f ∧ ‖w‖ ≤ C * (‖f‖ + H) := by
  obtain ⟨C, hC, h⟩ := exists_toDistr_eq_and_norm_le_of_norm_add_add_sub_two_nsmul_le (F := F) φ α
  refine ⟨2 * C, by positivity, fun f H hf ↦ ?_⟩
  obtain ⟨w, hw, hwn⟩ := h f (H := 2 * H) fun x h ↦ by
    simpa using hf.norm_add_add_sub_two_nsmul_le x h
  refine ⟨w, hw, hwn.trans ?_⟩
  push_cast
  nlinarith [norm_nonneg f, H.coe_nonneg]

/-- *The inductive step from order {lean}`k` to order $`k + 1`.* If bounded $`C^{k,\alpha}`
functions lie in $`\mathcal{C}^{k+\alpha}` with norm bounds, then bounded $`C^{k+1,\alpha}`
functions lie in $`\mathcal{C}^{k+1+\alpha}`: their first derivatives lie in
$`\mathcal{C}^{k+\alpha}`, by {name}`exists_toDistr_eq_and_norm_le_of_lineDerivOp_eq`. -/
private theorem exists_toDistr_eq_and_norm_le_of_contDiff_of_holderWith_succ {k : ℕ} {α : ℝ≥0}
    (hk : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E →ᵇ F), ContDiff ℝ k f → ∀ {M : ℝ} {H : ℝ≥0},
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M) → HolderWith H α (iteratedFDeriv ℝ k f) →
      ∃ w : BesovSpace F φ (k + α) ∞ ∞, w.toDistr = toLpTop volume ℂ f ∧ ‖w‖ ≤ C * (M + H)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E →ᵇ F), ContDiff ℝ (k + 1 : ℕ) f → ∀ {M : ℝ} {H : ℝ≥0},
      (∀ i ≤ k + 1, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M) →
      HolderWith H α (iteratedFDeriv ℝ (k + 1) f) →
      ∃ w : BesovSpace F φ ((k + 1 : ℕ) + α) ∞ ∞,
        w.toDistr = toLpTop volume ℂ f ∧ ‖w‖ ≤ C * (M + H) := by
  obtain ⟨Ck, hCk, hk⟩ := hk
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨CA, hCA, hA⟩ := exists_toDistr_eq_and_norm_le_of_lineDerivOp_eq (F := F) φ b
  refine ⟨CA * (1 + finrank ℝ E * Ck), by positivity, fun f hf M H hM hH ↦ ?_⟩
  have hb (i : Fin (finrank ℝ E)) : ‖b i‖ = 1 := b.orthonormal.1 i
  -- The directional derivatives `∂_{bᵢ} f` are `C^k`, with derivatives through order `k`
  -- bounded by `M` and `α`-Hölder `k`-th derivative with constant `H`.
  have hDbd (i : Fin (finrank ℝ E)) :
      ∀ n ≤ k, ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ f y (b i)) x‖ ≤ M := by
    simpa [hb] using hf.norm_iteratedFDeriv_fderiv_apply_le_of_forall_le
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast le_rfl) hM (b i)
  have hDc (i : Fin (finrank ℝ E)) : ContDiff ℝ k fun y ↦ fderiv ℝ f y (b i) :=
    (hf.fderiv_right (m := k) (by push_cast; exact le_rfl)).clm_apply contDiff_const
  have hDH (i : Fin (finrank ℝ E)) :
      HolderWith H α (iteratedFDeriv ℝ k fun y ↦ fderiv ℝ f y (b i)) := by
    simpa [hb] using
      (ContDiff.holderWith_iteratedFDeriv_fderiv_apply (by exact_mod_cast hf) hH (b i))
  let g (i : Fin (finrank ℝ E)) : E →ᵇ F :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ fderiv ℝ f y (b i))
      (hDc i).continuous M fun x ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hDbd i 0 k.zero_le x
  choose v hv hvn using fun i ↦ hk (g i) (hDc i) (hDbd i) (hDH i)
  -- The classical derivatives `∂_{bᵢ} f` are the distributional ones.
  have hder (i : Fin (finrank ℝ E)) :
      ∂_{b i} ((toLpTop volume ℂ f : Lp F ∞ volume) : 𝓢'(E, F)) = (v i).toDistr := by
    rw [hv i]
    exact lineDerivOp_toTemperedDistribution_eq_of_contDiff
      (hf.of_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.succ_ne_zero))
      (coeFn_toLpTop volume f) (coeFn_toLpTop volume (g i))
  obtain ⟨w, hw, hwn⟩ := hA (toLpTop volume ℂ f) v hder
  have hs : ((k + 1 : ℕ) : ℝ) + α = (k + α : ℝ) + 1 := by push_cast; ring
  rw [hs]
  refine ⟨w, hw, hwn.trans ?_⟩
  obtain ⟨hM0, hfM⟩ := nonneg_and_norm_le_of_norm_iteratedFDeriv_le hM
  have hfM : ‖f‖ ≤ M := (BoundedContinuousFunction.norm_le hM0).2 hfM
  calc CA * (‖toLpTop volume ℂ f‖ + ∑ i, ‖v i‖)
      ≤ CA * (M + ∑ _i : Fin (finrank ℝ E), Ck * (M + H)) := by
        rw [norm_toLpTop]
        gcongr with i
        exact hvn i
    _ ≤ CA * (1 + finrank ℝ E * Ck) * (M + H) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        gcongr
        nlinarith [H.coe_nonneg, mul_nonneg hCk (add_nonneg hM0 H.coe_nonneg)]

/-- *Bounded $`C^{k,\alpha}` functions are Hölder–Zygmund distributions of order $`k + \alpha`.* Let
$`k : \mathbb{N}` and $`\alpha \ge 0`. There is {name}`C`, depending only on {lean}`φ`, {lean}`k`
and {lean}`α`, with the following property. Let $`f` be a bounded continuous $`C^k` function whose
derivatives through order {lean}`k` are bounded by $`M` and whose {lean}`k`-th derivative is
{lean}`α`-Hölder with constant $`H`. Then
$`f \in \mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}`, with norm at most $`C(M + H)`. -/
theorem exists_toDistr_eq_and_norm_le_of_contDiff_of_holderWith (k : ℕ) (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E →ᵇ F), ContDiff ℝ k f → ∀ {M : ℝ} {H : ℝ≥0},
      (∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M) → HolderWith H α (iteratedFDeriv ℝ k f) →
      ∃ w : BesovSpace F φ (k + α) ∞ ∞, w.toDistr = toLpTop volume ℂ f ∧ ‖w‖ ≤ C * (M + H) := by
  induction k with
  | zero =>
    -- The order-zero case is `exists_toDistr_eq_and_norm_le_of_holderWith`.
    obtain ⟨C, hC, h⟩ := exists_toDistr_eq_and_norm_le_of_holderWith (F := F) φ α
    refine ⟨C, hC, fun f _ M H hM hH ↦ ?_⟩
    have hf : HolderWith H α f :=
      holderOnWith_univ.1 (holderOnWith_iteratedFDeriv_zero_iff.1 (holderOnWith_univ.2 hH))
    rw [Nat.cast_zero, zero_add]
    obtain ⟨w, hw, hwn⟩ := h f hf
    have hM' := nonneg_and_norm_le_of_norm_iteratedFDeriv_le hM
    exact ⟨w, hw, hwn.trans (by gcongr; exact (BoundedContinuousFunction.norm_le hM'.1).2 hM'.2)⟩
  | succ k ih => exact exists_toDistr_eq_and_norm_le_of_contDiff_of_holderWith_succ φ ih

/-- The norm of a bounded $`C^{k,\alpha}` map bounds its norm in
$`\mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}`. -/
private theorem exists_toDistr_eq_and_norm_le_of_ckHolderSpace (k : ℕ) (α : ℝ≥0) :
    ∃ C : ℝ, ∀ f : CkHolderSpace k α E F, ∃ w : BesovSpace F φ (k + α) ∞ ∞,
      w.toDistr = toLpTop volume ℂ f.toBoundedContinuousFunction ∧ ‖w‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_toDistr_eq_and_norm_le_of_contDiff_of_holderWith (F := F) φ k α
  refine ⟨2 * C, fun f ↦ ?_⟩
  have hcoe := f.coe_toBoundedContinuousFunction
  obtain ⟨w, hw, hwn⟩ := hC f.toBoundedContinuousFunction (by rw [hcoe]; exact f.contDiff)
    (M := ‖f‖) (by rw [hcoe]; exact fun i hi x ↦ f.norm_iteratedFDeriv_apply_le hi x)
    (by rw [hcoe]; exact f.memHolder_iteratedFDeriv.holderWith)
  refine ⟨w, hw, hwn.trans ?_⟩
  have := f.nnHolderNorm_iteratedFDeriv_le
  nlinarith

/-- A bounded $`C^{k,\alpha}` map, as a tempered distribution, lies in
$`\mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}`. -/
private theorem memBesov_toLpTop (k : ℕ) (f : CkHolderSpace k α E F) :
    (toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)).MemBesov φ (k + α) ∞ ∞ := by
  obtain ⟨w, hw, -⟩ := (exists_toDistr_eq_and_norm_le_of_ckHolderSpace (F := F) φ k α).choose_spec f
  exact hw ▸ w.memBesov_toDistr

variable (F) in
/-- *The inclusion $`C_b^{k,\alpha} \subseteq \mathcal{C}^{k+\alpha}`*: a bounded $`C^k` map with
bounded derivatives through order {lean}`k` and {lean}`α`-Hölder {lean}`k`-th derivative, as an
element of the Hölder–Zygmund space $`B^{k+\alpha}_{\infty,\infty}`. For $`0 < \alpha < 1` it
inverts {name}`TauCeti.BesovSpace.toCkHolderSpace`
({forward}`TauCeti.BesovSpace.ckHolderSpaceEquiv`). -/
def ofCkHolderSpace (k : ℕ) (α : ℝ≥0) : CkHolderSpace k α E F →L[ℝ] BesovSpace F φ (k + α) ∞ ∞ :=
  LinearMap.mkContinuousOfExistsBound
    { toFun f := (memBesov_toLpTop φ k f).toBesovSpace
      map_add' f g := ext <| by
        simp only [MemBesov.toDistr_toBesovSpace, toDistr_add,
          CkHolderSpace.toBoundedContinuousFunction_add,
          map_add, Lp.toTemperedDistribution_add]
      map_smul' c f := ext <| by
        simp only [MemBesov.toDistr_toBesovSpace, RingHom.id_apply, toDistr_smul,
          CkHolderSpace.toBoundedContinuousFunction_smul, map_smul,
          Lp.toTemperedDistribution_smul, ← Complex.coe_smul] } <| by
    obtain ⟨C, hC⟩ := exists_toDistr_eq_and_norm_le_of_ckHolderSpace (F := F) φ k α
    refine ⟨C, fun f ↦ ?_⟩
    obtain ⟨w, hw, hwn⟩ := hC f
    have hwf : (memBesov_toLpTop φ k f).toBesovSpace = w := ext <| by
      rw [MemBesov.toDistr_toBesovSpace, hw]
    simpa only [LinearMap.coe_mk, AddHom.coe_mk, hwf] using hwn

@[simp]
theorem toDistr_ofCkHolderSpace (k : ℕ) (f : CkHolderSpace k α E F) :
    (ofCkHolderSpace F φ k α f).toDistr = toLpTop volume ℂ f.toBoundedContinuousFunction :=
  MemBesov.toDistr_toBesovSpace _

/-- {name}`TauCeti.BesovSpace.toCkHolderSpace` is a left inverse of
{name}`TauCeti.BesovSpace.ofCkHolderSpace`. -/
@[simp]
theorem toCkHolderSpace_ofCkHolderSpace (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (f : CkHolderSpace k α E F) :
    toCkHolderSpace F φ k hα0 hα1 (ofCkHolderSpace F φ k α f) = f :=
  (toCkHolderSpace_eq_iff φ k hα0 hα1).2 (toDistr_ofCkHolderSpace φ k f).symm

/-- {name}`TauCeti.BesovSpace.ofCkHolderSpace` is a left inverse of
{name}`TauCeti.BesovSpace.toCkHolderSpace`. -/
@[simp]
theorem ofCkHolderSpace_toCkHolderSpace (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ (k + α) ∞ ∞) :
    ofCkHolderSpace F φ k α (toCkHolderSpace F φ k hα0 hα1 u) = u :=
  ext <| by rw [toDistr_ofCkHolderSpace, toLpTop_toCkHolderSpace]

variable (F) in
/-- *The Hölder–Zygmund space of non-integer order is the bounded Hölder space.* For
$`k : \mathbb{N}` and $`0 < \alpha < 1`, the Hölder–Zygmund space
$`\mathcal{C}^{k+\alpha} = B^{k+\alpha}_{\infty,\infty}` and the space $`C_b^{k,\alpha}` of bounded
$`C^k` maps with bounded derivatives through order {lean}`k` and {lean}`α`-Hölder {lean}`k`-th
derivative are isomorphic Banach spaces: a tempered distribution lies in $`\mathcal{C}^{k+\alpha}`
exactly when it is (the distribution of) such a map. The isomorphism is
{name}`TauCeti.BesovSpace.toCkHolderSpace`, with inverse {name}`TauCeti.BesovSpace.ofCkHolderSpace`.
-/
def ckHolderSpaceEquiv (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) :
    BesovSpace F φ (k + α) ∞ ∞ ≃L[ℝ] CkHolderSpace k α E F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (toCkHolderSpace F φ k hα0 hα1)
    (ofCkHolderSpace F φ k α)
    (ContinuousLinearMap.ext (toCkHolderSpace_ofCkHolderSpace φ k hα0 hα1))
    (ContinuousLinearMap.ext (ofCkHolderSpace_toCkHolderSpace φ k hα0 hα1))

@[simp]
theorem coe_ckHolderSpaceEquiv (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) :
    ⇑(ckHolderSpaceEquiv F φ k hα0 hα1) = toCkHolderSpace F φ k hα0 hα1 :=
  (rfl)

@[simp]
theorem coe_ckHolderSpaceEquiv_symm (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) :
    ⇑(ckHolderSpaceEquiv F φ k hα0 hα1).symm = ofCkHolderSpace F φ k α :=
  (rfl)

/-! ### The case $`k = 0`: $`\mathcal{C}^{\alpha} = C^{0,\alpha}` -/

/-- The constant of {name}`exists_toDistr_eq_and_norm_le_of_holderWith`. -/
private def ofHolderConst (α : ℝ≥0) : ℝ :=
  (exists_toDistr_eq_and_norm_le_of_holderWith (F := F) φ α).choose

/-- The element of $`\mathcal{C}^{\alpha}` represented by a bounded {lean}`α`-Hölder function, with
the norm bound. -/
private theorem exists_toDistr_eq_holderSpace {α : ℝ≥0} (f : HolderSpace α E F) :
    ∃ u : BesovSpace F φ α ∞ ∞, u.toDistr = toLpTop volume ℂ f.toBoundedContinuousFunction ∧
      ‖u‖ ≤ 2 * ofHolderConst (F := F) φ α * ‖f‖ := by
  obtain ⟨hC, h⟩ := (exists_toDistr_eq_and_norm_le_of_holderWith (F := F) φ α).choose_spec
  obtain ⟨u, hu, hun⟩ := h f.toBoundedContinuousFunction (H := ‖f‖₊)
    (by simpa using f.holderWith_nnnorm)
  refine ⟨u, hu, hun.trans ?_⟩
  have hf : ‖f.toBoundedContinuousFunction‖ + (‖f‖₊ : ℝ) ≤ 2 * ‖f‖ := by
    rw [coe_nnNorm]
    linarith [f.norm_toBoundedContinuousFunction_le]
  calc ofHolderConst (F := F) φ α * (‖f.toBoundedContinuousFunction‖ + (‖f‖₊ : ℝ))
      ≤ ofHolderConst (F := F) φ α * (2 * ‖f‖) := mul_le_mul_of_nonneg_left hf hC
    _ = 2 * ofHolderConst (F := F) φ α * ‖f‖ := by ring

/-- The element of $`\mathcal{C}^{\alpha}` represented by a bounded {lean}`α`-Hölder function. -/
private def holderBesovRepr {α : ℝ≥0} (f : HolderSpace α E F) : BesovSpace F φ α ∞ ∞ :=
  (exists_toDistr_eq_holderSpace φ f).choose

private theorem toDistr_holderBesovRepr {α : ℝ≥0} (f : HolderSpace α E F) :
    (holderBesovRepr φ f).toDistr = toLpTop volume ℂ f.toBoundedContinuousFunction :=
  (exists_toDistr_eq_holderSpace φ f).choose_spec.1

variable (F) in
/-- *The inclusion $`C^{0,\alpha} \subseteq \mathcal{C}^{\alpha}`*: a bounded {lean}`α`-Hölder
function, as an element of the Hölder–Zygmund space $`B^{\alpha}_{\infty,\infty}`. -/
def ofHolderSpace (α : ℝ≥0) : HolderSpace α E F →L[ℝ] BesovSpace F φ α ∞ ∞ :=
  LinearMap.mkContinuous
    { toFun := holderBesovRepr φ
      map_add' f g := ext <| by
        simp only [toDistr_add, toDistr_holderBesovRepr,
          HolderSpace.toBoundedContinuousFunction_add, map_add, Lp.toTemperedDistribution_add]
      -- A real scalar acts as its complex coercion, for which every map in the chain is linear.
      map_smul' c f := ext <| by
        simp only [RingHom.id_apply, ← Complex.coe_smul, toDistr_smul, toDistr_holderBesovRepr,
          HolderSpace.toBoundedContinuousFunction_smul, map_smul,
          Lp.toTemperedDistribution_smul] }
    (2 * ofHolderConst (F := F) φ α) fun f ↦ (exists_toDistr_eq_holderSpace φ f).choose_spec.2

/-- The element {lean}`ofHolderSpace F φ α f` of $`\mathcal{C}^{\alpha}` is the tempered
distribution of {lean}`f`. -/
@[simp]
theorem toDistr_ofHolderSpace {α : ℝ≥0} (f : HolderSpace α E F) :
    (ofHolderSpace F φ α f).toDistr = toLpTop volume ℂ f.toBoundedContinuousFunction :=
  toDistr_holderBesovRepr φ f

/-- {name}`ofHolderSpace` is a left inverse of {name}`toHolderSpace`. -/
@[simp]
theorem ofHolderSpace_toHolderSpace {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ α ∞ ∞) :
    ofHolderSpace F φ α (toHolderSpace F φ hα0 hα1 u) = u :=
  ext <| by rw [toDistr_ofHolderSpace, toLpTop_toHolderSpace]

/-- {name}`ofHolderSpace` is a right inverse of {name}`toHolderSpace`. -/
@[simp]
theorem toHolderSpace_ofHolderSpace {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (f : HolderSpace α E F) :
    toHolderSpace F φ hα0 hα1 (ofHolderSpace F φ α f) = f :=
  (toHolderSpace_eq_iff φ hα0 hα1).2 (toDistr_ofHolderSpace φ f).symm

variable (F) in
/-- *$`\mathcal{C}^{\alpha} = C^{0,\alpha}` with equivalent norms* for $`0 < \alpha < 1`: the
Hölder–Zygmund space $`B^{\alpha}_{\infty,\infty}` and the space of bounded {lean}`α`-Hölder
functions are isomorphic Banach spaces, through {name}`toHolderSpace` and its inverse
{name}`ofHolderSpace`. -/
def holderSpaceEquiv {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    BesovSpace F φ α ∞ ∞ ≃L[ℝ] HolderSpace α E F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (toHolderSpace F φ hα0 hα1) (ofHolderSpace F φ α)
    (ContinuousLinearMap.ext (toHolderSpace_ofHolderSpace φ hα0 hα1))
    (ContinuousLinearMap.ext (ofHolderSpace_toHolderSpace φ hα0 hα1))

/-- {name}`holderSpaceEquiv` acts as {name}`toHolderSpace`. -/
@[simp]
theorem holderSpaceEquiv_apply {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (u : BesovSpace F φ α ∞ ∞) :
    holderSpaceEquiv F φ hα0 hα1 u = toHolderSpace F φ hα0 hα1 u :=
  (rfl)

/-- The inverse of {name}`holderSpaceEquiv` acts as {name}`ofHolderSpace`. -/
@[simp]
theorem holderSpaceEquiv_symm_apply {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (f : HolderSpace α E F) :
    (holderSpaceEquiv F φ hα0 hα1).symm f = ofHolderSpace F φ α f :=
  (rfl)

end BesovSpace

end TauCeti

namespace TemperedDistribution

variable (φ : ContDiffBump (0 : E)) {α : ℝ≥0}

/-- *Unbundled identification $`\mathcal{C}^{\alpha} = C^{0,\alpha}`* for $`0 < \alpha < 1`: a
tempered distribution lies in $`B^{\alpha}_{\infty,\infty}` exactly when it is the tempered
distribution of a bounded {lean}`α`-Hölder function. -/
theorem memBesov_iff_exists_holderSpace (hα0 : 0 < α) (hα1 : α < 1) {u : 𝓢'(E, F)} :
    u.MemBesov φ α ∞ ∞ ↔
      ∃ f : TauCeti.HolderSpace α E F,
        (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) =
          u :=
  ⟨fun hu ↦ ⟨TauCeti.BesovSpace.toHolderSpace F φ hα0 hα1 hu.toBesovSpace, by simp⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ by
      simpa only [TauCeti.BesovSpace.toDistr_ofHolderSpace] using
        (TauCeti.BesovSpace.ofHolderSpace F φ α f).memBesov_toDistr⟩

/-- *Unbundled identification $`\mathcal{C}^{k+\alpha} = C_b^{k,\alpha}`* for $`k : \mathbb{N}` and
$`0 < \alpha < 1`: a tempered distribution lies in $`B^{k+\alpha}_{\infty,\infty}` exactly when it
is the tempered distribution of a bounded $`C^{k,\alpha}` map. -/
theorem memBesov_iff_exists_ckHolderSpace (k : ℕ) (hα0 : 0 < α) (hα1 : α < 1) {u : 𝓢'(E, F)} :
    u.MemBesov φ (k + α) ∞ ∞ ↔
      ∃ f : TauCeti.CkHolderSpace k α E F,
        (BoundedContinuousFunction.toLpTop volume ℂ f.toBoundedContinuousFunction : 𝓢'(E, F)) =
          u :=
  ⟨fun hu ↦ ⟨TauCeti.BesovSpace.toCkHolderSpace F φ k hα0 hα1 hu.toBesovSpace, by simp⟩,
    fun ⟨f, hf⟩ ↦ hf ▸ by
      simpa only [TauCeti.BesovSpace.toDistr_ofCkHolderSpace] using
        (TauCeti.BesovSpace.ofCkHolderSpace F φ k α f).memBesov_toDistr⟩

end TemperedDistribution
