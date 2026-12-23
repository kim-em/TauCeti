/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
public import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
public import TauCeti.Analysis.Distribution.TemperedDistribution.ChangeOfVariables
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Distribution.TemperedDistribution.Translation
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Data.Nat.Interval
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import scripts.DocRoles

set_option doc.verso true

/-!
# The inhomogeneous Littlewood–Paley decomposition of a tempered distribution

Let $`\varphi : E \to \mathbb{R}` be a smooth bump function on a finite-dimensional real inner
product space and let $`\psi_0 = \varphi`,
$`\psi_j = \varphi (2^{-j} \cdot) - \varphi (2^{1-j} \cdot)` ($`j \ge 1`) be the inhomogeneous
Littlewood–Paley partition built from it ({name}`ContDiffBump.inhomogeneousLittlewoodPaley`). The
*Littlewood–Paley blocks* of a tempered distribution $`u` are the Fourier multipliers

$`\Delta_j u = \mathcal{F}^- (\psi_j \cdot \mathcal{F} u)`,

so that $`\Delta_0 u` carries the frequencies of $`u` in the ball of radius
$`\operatorname{rOut}(\varphi)` and $`\Delta_j u` those in the annulus
$`2^{j-1} \operatorname{rIn}(\varphi) \le \|\xi\| \le 2^j \operatorname{rOut}(\varphi)`. Their
partial sums are the low-pass truncations
$`\sum_{j \le N} \Delta_j u = \mathcal{F}^- (\varphi (2^{-N} \cdot) \cdot \mathcal{F} u)`, and these
converge to $`u`: every tempered distribution is reconstructed from its Littlewood–Paley blocks,
$`u = \sum_j \Delta_j u` in $`\mathcal{S}'(E, F)`. This is deduced, by duality, from the convergence
of the truncations $`\varphi (R^{-1} \cdot) \cdot f \to f` of Schwartz functions as $`R \to \infty`
({name}`SchwartzMap.tendsto_smulLeftCLM_contDiffBump`).

The blocks are almost orthogonal: there is $`L`, depending only on $`\varphi`, with
$`\Delta_j \Delta_k = 0` whenever $`|j - k| \ge L`. The same holds between the blocks $`\Delta_j`
and $`\Delta'_k` built from two bump functions $`\varphi` and $`\varphi'`, and so, applying
$`\Delta'_j` to the reconstruction of $`u`, each block of $`\varphi'` is a sum of boundedly many
blocks of $`\varphi` composed with it:
$`\Delta'_j u = \sum_{j - L \le k < j + L} \Delta'_j \Delta_k u`. This is how a dyadic description
of a function space is shown not to depend on the bump function. When
$`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi)`, as for a bump function equal to
$`1` on the ball of radius $`1` and supported in the ball of radius $`2`, one can take $`L = 2` for
a single partition, and then the neighbouring blocks reproduce each block,
$`(\Delta_{j-1} + \Delta_j + \Delta_{j+1}) \Delta_j = \Delta_j`. Blocks far from the spectrum of
$`u` vanish: if $`\mathcal{F} u` vanishes outside the closed ball of radius $`2^j R`, then
$`\Delta_k u = 0` for $`k \ge j + L`, and if it vanishes on the open ball of radius $`2^j a`,
$`a > 0`, then $`\Delta_k u = 0` for $`k + L \le j`, with $`L` depending only on $`\varphi` and
$`R`, respectively $`a`. So a distribution whose spectrum lies in the dyadic annulus
$`2^j a \le \|\xi\| \le 2^j R` is the sum of its boundedly many blocks of index near $`j`. Being
Fourier multipliers, the blocks commute with every Fourier multiplier of temperate growth, in
particular with the Bessel potentials $`J^s` of Mathlib's Bessel-potential spaces.

The blocks are bounded on every $`L^p`, $`1 \le p \le \infty`, uniformly in $`j`: there is $`C`,
depending only on $`\varphi`, with $`\|\Delta_j f\|_p \le C \|f\|_p` for every $`f \in L^p`. The
kernel $`\mathcal{F}^- \psi_j` of $`\Delta_j` is a Schwartz function, and for $`j \ge 1` it is the
$`L^1`-normalised dilate $`2^{(j-1)n} \mathcal{F}^- \psi_1 (2^{j-1} \cdot)` of the first dyadic
kernel, since $`\psi_{j+1} = \psi_1 (2^{-j} \cdot)`; so all the kernels have $`L^1` norm at most
$`\max(\|\mathcal{F}^- \psi_0\|_1, \|\mathcal{F}^- \psi_1\|_1)`, and Young's inequality bounds the
blocks.

The same dilation makes the $`k`-th moment $`\int \|x\|^k \|\mathcal{F}^- \psi_j(x)\|` of the kernel
$`O(2^{-jk})`: the kernel lives at the spatial scale $`2^{-j}`. Hence, by the first moment bound,
the commutator of $`\Delta_j` with multiplication by a $`K`-Lipschitz function $`f` gains one
derivative, $`\|\Delta_j (f \cdot g) - f \cdot \Delta_j g\|_p \le C 2^{-j} K \|g\|_p` for
$`1 \le p \le \infty`, with $`C` depending only on $`\varphi`: the commutator gains the factor
$`2^{-j}` over the uniform bound $`\|\Delta_j g\|_p \le C \|g\|_p`, and the estimate involves only
the Lipschitz constant of $`f`, not its size. This is the commutator estimate used for paraproducts
and transport equations (Bahouri–Chemin–Danchin, Lemma 2.97).

In $`L^2` the blocks are Fourier multipliers by the real symbols $`\psi_j`. The blocks of an $`L^2`
function are square summable, $`\sum_j \|\Delta_j f\|_2^2 \le C \|f\|_2^2`, by the $`L^2`
Littlewood–Paley inequality {name}`TauCeti.exists_sum_norm_fourierMultiplierCLM_sq_le`. Conversely,
if the blocks $`g_j = \Delta_j v` of a tempered distribution are $`L^2` functions, each $`g_j` is
fixed by the multiplier by the enlarged cutoff $`\Psi_j`
({name}`ContDiffBump.enlargedLittlewoodPaley`), which annihilates $`g_k` for $`k` far above $`j`.
That multiplier is self-adjoint, so $`g_j` and $`g_k` are orthogonal, and when
$`\sum_j \|g_j\|_2^2 < \infty` the series $`\sum_j g_j` converges in $`L^2`; by reconstruction its
sum is $`v`.

This decomposition underlies the dyadic description of Besov spaces and of the Bessel-potential
spaces $`H^{s,p}`: the Besov norm of $`u` is a weighted sequence norm of the $`L^p` norms of the
blocks $`\Delta_j u`.

## Main declarations

* {forward}`TemperedDistribution.littlewoodPaleyBlock`: the Littlewood–Paley block $`\Delta_j`.
* {forward}`TemperedDistribution.littlewoodPaleyLowPass`: the low-frequency truncation
  $`S_j = \sum_{k < j} \Delta_k`, the Fourier multiplier by $`\varphi (2^{1-j} \cdot)` for
  $`j \ge 1`
  ({forward (full := TemperedDistribution.littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM)}`littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM`),
  with its expression as an average against the dilates of the kernel $`\mathcal{F}^- \varphi`
  ({forward (full := TemperedDistribution.ae_eq_integral_of_littlewoodPaleyLowPass_succ_eq)}`ae_eq_integral_of_littlewoodPaleyLowPass_succ_eq`),
  whose integral is $`1` ({name}`ContDiffBump.integral_fourierInv`).
* {forward}`TemperedDistribution.tendsto_fourierMultiplierCLM_contDiffBump`: the low-pass
  truncations $`\mathcal{F}^- (\varphi (R^{-1} \cdot) \cdot \mathcal{F} u)` converge to $`u` as
  $`R \to \infty`.
* {forward}`TemperedDistribution.tendsto_sum_littlewoodPaleyBlock`: $`u = \sum_j \Delta_j u` in
  $`\mathcal{S}'(E, F)`; in particular $`u` is determined by its blocks
  ({forward (full := TemperedDistribution.eq_of_forall_littlewoodPaleyBlock_eq)}`eq_of_forall_littlewoodPaleyBlock_eq`).
* {forward}`TemperedDistribution.tendsto_sum_littlewoodPaleyBlock_apply`: its tested form
  $`u(f) = \sum_j (\Delta_j u)(f)` for scalar Schwartz functions $`f`.
* {forward}`TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock`: the Fourier transform
  of $`\Delta_j u` vanishes outside the ball of radius $`2^j \operatorname{rOut}(\varphi)`, and for
  $`j \ge 1` also inside the ball of radius $`2^{j-1} \operatorname{rIn}(\varphi)`
  ({forward (full := TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock_succ)}`isVanishingOn_fourier_littlewoodPaleyBlock_succ`);
  the Fourier transform of a sum of blocks of index at most $`n` vanishes outside the ball of radius
  $`2^n \operatorname{rOut}(\varphi)`
  ({forward (full := TemperedDistribution.isVanishingOn_fourier_sum_littlewoodPaleyBlock)}`isVanishingOn_fourier_sum_littlewoodPaleyBlock`).
* {forward}`TemperedDistribution.littlewoodPaleyBlock_lineDerivOp`,
  {forward}`TemperedDistribution.littlewoodPaleyBlock_iteratedLineDerivOp`: the blocks commute with
  derivatives.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn`,
  {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall`,
  {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball`,
  {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`: the
  blocks away from the spectrum vanish, and
  {forward}`TemperedDistribution.littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm`:
  for a spectrum in the closed annulus
  $`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+n} \operatorname{rIn}(\varphi)`, every
  block outside the explicit window $`\Delta_{j+1}, \ldots, \Delta_{j+n}` vanishes;
  {forward}`TemperedDistribution.littlewoodPaleyBlock_eq_ite_of_isVanishingOn`: a spectrum in the
  closed ball of radius $`\operatorname{rIn}(\varphi)` gives $`\Delta_0 u = u` and no other block;
  {forward}`TemperedDistribution.sum_littlewoodPaleyBlock_eq_self`: a distribution with finitely
  many nonzero blocks is their sum.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_eq_sum_Ico_of_hasSum`: the block $`\Delta_k`
  of a series whose terms have $`\Delta_k u_j = 0` unless $`k - L \le j < k + L` is the finite sum
  over that window.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero`:
  blocks whose pieces have disjoint supports compose to zero.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_le_two_mul`:
  almost orthogonality with width two between the blocks of $`\varphi` and $`\varphi'` when
  $`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi')`, and, when
  $`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi)`,
  {forward (full := TemperedDistribution.littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le)}`littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le`
  and {forward}`TemperedDistribution.sum_Icc_littlewoodPaleyBlock_compL_littlewoodPaleyBlock`:
  $`\Delta_j \Delta_k = 0` for $`|j - k| \ge 2`, and the three neighbouring blocks reproducing
  $`\Delta_j`.
* {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_compL_eq_zero`: almost orthogonality,
  also between the blocks of two bump functions, and
  {forward}`TemperedDistribution.exists_sum_littlewoodPaleyBlock_littlewoodPaleyBlock`,
  {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_sub_sum_range_eq`: its forms for the
  low-pass truncations and their remainders.
* {forward}`TemperedDistribution.enlargedLittlewoodPaleyBlock`: the enlarged multiplier $`\Delta'_j`
  by the cutoff {name}`ContDiffBump.enlargedLittlewoodPaley` of $`\varphi`, $`L` and $`j`, equal to
  $`\sum_{j + 1 - L \le m < j + L} \Delta_m`
  ({forward}`TemperedDistribution.enlargedLittlewoodPaleyBlock_eq_sum_Ico`), fixing $`\Delta_j`
  ({forward}`TemperedDistribution.enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`) and
  annihilated by distant blocks
  ({forward}`TemperedDistribution.littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`).
* {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_sum_Ico`: each block of one bump
  function is a sum of boundedly many blocks of another, composed with it.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_besselPotential_comm`,
  {forward}`TemperedDistribution.littlewoodPaleyBlock_postcomp`,
  {forward}`TemperedDistribution.littlewoodPaleyBlock_postcomp_eq_compLp`: the blocks commute with
  the Bessel potentials and with post-composition by continuous linear maps on the fiber.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_compCLM_addRight`: the blocks commute with
  translations.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_apply_apply`: the blocks are symmetric for the
  pairing with Schwartz functions, $`(\Delta_j u)(f) = u(\Delta_j f)`.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite`: a Schwartz
  function whose Fourier transform is carried by the region where $`\psi_j = 1` is its own $`j`-th
  block and has no other block.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_delta_zero`,
  {forward}`TemperedDistribution.littlewoodPaleyBlock_delta_zero_eq_toLp`,
  {forward}`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta`,
  {forward}`TemperedDistribution.littlewoodPaleyBlock_fourierInv_delta_of_norm_le`, and
  {forward}`TemperedDistribution.littlewoodPaleyBlock_toTemperedDistribution_volume`: the blocks of
  the Dirac mass $`\delta_0` are the kernels $`\mathcal{F}^- \psi_j`, the blocks of low-frequency
  plane waves $`\mathcal{F}^- \delta_{\xi}` ($`\|\xi\| \le \operatorname{rIn}(\varphi)`), and the
  constant $`1` has only the $`\Delta_0` block.
* {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le` and
  {forward}`TemperedDistribution.exists_enlargedLittlewoodPaleyBlock_eq_and_norm_le`: the blocks and
  enlarged blocks are bounded on $`L^p`, $`1 \le p \le \infty`, uniformly in $`j`; and so are the
  low-pass truncations $`\mathcal{F}^- (\varphi (R^{-1} \cdot) \cdot \mathcal{F} \cdot)`, uniformly
  in the scale $`R \ne 0`, by $`\|\mathcal{F}^- \varphi\|_1`
  ({forward}`TemperedDistribution.exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le`), in
  particular the truncations $`S_{N+1} = \sum_{j \le N} \Delta_j`
  ({forward}`TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_and_norm_le`).
* {forward}`SchwartzMap.littlewoodPaleyBlock` and {forward}`SchwartzMap.littlewoodPaleyLowPass`: the
  blocks $`\Delta_j` and truncations $`S_j` on Schwartz functions, which extend to the operators on
  tempered distributions ({forward}`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass`),
  have spectra in balls ({forward}`SchwartzMap.isVanishingOn_fourier_littlewoodPaleyLowPass`), and
  are bounded on $`L^p` uniformly in $`j`
  ({forward}`SchwartzMap.eLpNorm_littlewoodPaleyLowPass_le`).
* {forward}`TemperedDistribution.littlewoodPaleyBlockLp` and
  {forward}`TemperedDistribution.toTemperedDistribution_littlewoodPaleyBlockLp`: the blocks as
  bounded operators on $`L^p`, $`1 \le p \le \infty`.
* {forward}`TemperedDistribution.littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM`: on a function
  in $`L^p \cap L^2`, the block in $`L^p` agrees almost everywhere with the $`L^2` Fourier
  multiplier with symbol $`\psi_j`.
* {forward}`TemperedDistribution.littlewoodPaleyBlock_mem_closure_range_schwartz_toLp`: the blocks
  preserve the $`L^p` closure of the Schwartz functions.
* {forward}`TemperedDistribution.ae_eq_convolution_of_littlewoodPaleyBlock_eq`: on $`L^p`, the block
  $`\Delta_j` is convolution with $`\mathcal{F}^- \psi_j`.
* {forward}`TemperedDistribution.exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le`: the
  commutator of $`\Delta_j` with a Lipschitz function is $`O(2^{-j})` on $`L^p`.
* {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le_of_le`: Bernstein's
  inequality $`\|\Delta_j u\|_r \le C 2^{j n (1/p - 1/r)} \|\Delta_j u\|_p` for $`p \le r`.
* {forward}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_sum_norm_sq_le`: the blocks of
  an $`L^2` function are square summable in $`L^2`.
* {forward}`TemperedDistribution.exists_inner_eq_zero_of_littlewoodPaleyBlock_eq`: $`L^2` blocks
  with indices far apart are orthogonal, also for blocks of two distributions built from two bump
  functions.
* {forward}`TemperedDistribution.exists_eq_and_norm_sq_le_of_littlewoodPaleyBlock_eq`: a tempered
  distribution whose blocks are square-summable $`L^2` functions is an $`L^2` function.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Section 6.2.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Section 2.2 and Lemma 2.97 (the commutator estimate).
-/

public section

open Filter Topology
open FourierTransform
open scoped SchwartzMap LineDeriv

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace TemperedDistribution

variable (F) in
/-- The *Littlewood–Paley block* $`\Delta_j u = \mathcal{F}^- (\psi_j \cdot \mathcal{F} u)` of a
tempered distribution, the Fourier multiplier by the {lean}`j`-th piece $`\psi_j` of the
inhomogeneous Littlewood–Paley partition built from {lean}`φ`. -/
noncomputable def littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)

variable (φ : ContDiffBump (0 : E))

/-- Unfolding {name}`TemperedDistribution.littlewoodPaleyBlock`. -/
theorem littlewoodPaleyBlock_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyBlock F φ j =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :=
  (rfl)

/-- Unfolding {name}`TemperedDistribution.littlewoodPaleyBlock` on a tempered distribution. -/
theorem littlewoodPaleyBlock_apply (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) u :=
  (rfl)

/-- *The Littlewood–Paley blocks are symmetric.* For a tempered distribution {lean}`u` and a
Schwartz function {lean}`f`, $`(\Delta_j u)(f) = u(\Delta_j f)`, where on the right $`\Delta_j` is
the Fourier multiplier by $`\psi_j` on Schwartz functions. This holds because $`\psi_j` is even
({name}`ContDiffBump.inhomogeneousLittlewoodPaley_neg`). -/
theorem littlewoodPaleyBlock_apply_apply (j : ℕ) (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    littlewoodPaleyBlock F φ j u f =
      u (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f) :=
  fourierMultiplierCLM_apply_apply_of_even
    (fun ξ ↦ by simp only [φ.inhomogeneousLittlewoodPaley_neg]) u f

variable (F) in
/-- The *low-frequency truncation* $`S_j = \sum_{k < j} \Delta_k`, the sum of the Littlewood–Paley
blocks of index below {lean}`j`. For $`j \ge 1` it is the Fourier multiplier by
$`\varphi (2^{1-j} \cdot)`
({forward}`TemperedDistribution.littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM`), and
$`S_0 = 0`. These are the truncations from which Bony's paraproducts are built. -/
noncomputable def littlewoodPaleyLowPass (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k

theorem littlewoodPaleyLowPass_def (j : ℕ) :
    littlewoodPaleyLowPass F φ j = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k :=
  (rfl)

/-- $`S_j u` is the sum $`\sum_{k < j} \Delta_k u` of the Littlewood–Paley blocks of {lean}`u`. -/
theorem littlewoodPaleyLowPass_apply (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyLowPass F φ j u = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k u := by
  rw [littlewoodPaleyLowPass_def, _root_.sum_apply]

@[simp]
theorem littlewoodPaleyLowPass_zero : littlewoodPaleyLowPass F φ 0 = 0 := by
  simp [littlewoodPaleyLowPass_def]

theorem littlewoodPaleyLowPass_succ (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      littlewoodPaleyLowPass F φ j + littlewoodPaleyBlock F φ j := by
  simp only [littlewoodPaleyLowPass_def, Finset.sum_range_succ]

/-- $`S_{j+1} = \sum_{k \le j} \Delta_k` is the Fourier multiplier by $`\varphi (2^{-j} \cdot)`. -/
theorem littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      fourierMultiplierCLM F fun ξ ↦ (φ (((2 : ℝ) ^ j)⁻¹ • ξ) : ℂ) := by
  simp_rw [littlewoodPaleyLowPass_def, littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [← fourierMultiplierCLM_sum F
    fun k _ ↦ φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k]
  simp_rw [← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]

/-- *Convergence of the low-pass truncations.* For every tempered distribution {lean}`u`, the
truncations $`\mathcal{F}^- (\varphi (R^{-1} \cdot) \cdot \mathcal{F} u)` converge to {lean}`u`
along any family of scales $`R \to \infty`. -/
theorem tendsto_fourierMultiplierCLM_contDiffBump {α : Type*} {l : Filter α} {R : α → ℝ}
    (hR : Tendsto R l atTop) (u : 𝓢'(E, F)) :
    Tendsto (fun a ↦ fourierMultiplierCLM F (fun ξ ↦ (φ ((R a)⁻¹ • ξ) : ℂ)) u) l (𝓝 u) := by
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 fun f ↦ ?_
  simp only [fourierMultiplierCLM_apply_apply]
  have h := ((map_continuous u).tendsto _).comp <|
    ((fourierCLM ℂ 𝓢(E, ℂ)).continuous.tendsto _).comp
      (SchwartzMap.tendsto_smulLeftCLM_contDiffBump hR φ (𝓕⁻ f))
  rwa [fourierCLM_apply, FourierTransform.fourier_fourierInv_eq] at h

/-- *Littlewood–Paley reconstruction.* Every tempered distribution is the limit in
$`\mathcal{S}'(E, F)` of the partial sums of its Littlewood–Paley blocks: $`u = \sum_j \Delta_j u`.
-/
theorem tendsto_sum_littlewoodPaleyBlock (u : 𝓢'(E, F)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) atTop (𝓝 u) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp_rw [← _root_.sum_apply, ← littlewoodPaleyLowPass_def,
    littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM]
  exact tendsto_fourierMultiplierCLM_contDiffBump φ
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) u

/-- *Littlewood–Paley reconstruction, tested.* For every scalar Schwartz function {lean}`f`, the
series $`\sum_j (\Delta_j u)(f)` converges to {lean}`u f`. -/
theorem tendsto_sum_littlewoodPaleyBlock_apply (u : 𝓢'(E, F)) (f : 𝓢(E, ℂ)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u f) atTop (𝓝 (u f)) := by
  simpa only [sum_apply] using PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.1
    (tendsto_sum_littlewoodPaleyBlock φ u) f

/-- A tempered distribution is determined by its Littlewood–Paley blocks. -/
theorem eq_of_forall_littlewoodPaleyBlock_eq {u v : 𝓢'(E, F)}
    (h : ∀ j, littlewoodPaleyBlock F φ j u = littlewoodPaleyBlock F φ j v) : u = v :=
  tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ u) <| by
    simpa only [h] using tendsto_sum_littlewoodPaleyBlock φ v

open Distribution in
/-- *The spectrum of a block.* The Fourier transform of $`\Delta_j u` vanishes outside the closed
ball of radius $`2^j \operatorname{rOut}(\varphi)`, which carries the piece $`\psi_j`. -/
theorem isVanishingOn_fourier_littlewoodPaleyBlock (j : ℕ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyBlock F φ j u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [littlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm
    (not_le.1 (mt mem_closedBall_zero_iff.2 hξ)).le, Complex.ofReal_zero]

open Distribution in
/-- *The spectrum of a dyadic block.* The Fourier transform of $`\Delta_{j+1} u` vanishes outside
the annulus $`2^j \operatorname{rIn}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rOut}(\varphi)`,
which carries the piece $`\psi_{j+1}`. -/
theorem isVanishingOn_fourier_littlewoodPaleyBlock_succ (j : ℕ) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyBlock F φ (j + 1) u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ (j + 1) * φ.rOut) \ Metric.ball 0 (2 ^ j * φ.rIn))ᶜ := by
  rw [littlewoodPaleyBlock_apply]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ ?_) u
  simp only [Set.mem_compl_iff, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff,
    not_and_or, not_le, not_not] at hξ
  rcases hξ with hξ | hξ
  · rw [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hξ.le, Complex.ofReal_zero]
  · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hξ.le, Complex.ofReal_zero]

open Distribution in
/-- *The spectrum of a sum of blocks.* If every index in {lean}`s` is at most {lean}`n`, the Fourier
transform of $`\sum_{k \in s} \Delta_k u` vanishes outside the closed ball of radius
$`2^n \operatorname{rOut}(\varphi)`.
-/
theorem isVanishingOn_fourier_sum_littlewoodPaleyBlock {s : Finset ℕ} {n : ℕ}
    (hs : ∀ k ∈ s, k ≤ n) (u : 𝓢'(E, F)) :
    IsVanishingOn (𝓕 (∑ k ∈ s, littlewoodPaleyBlock F φ k u) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ n * φ.rOut))ᶜ := by
  simp_rw [littlewoodPaleyBlock_apply, ← _root_.sum_apply,
    ← fourierMultiplierCLM_sum F fun k _ ↦
      φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k]
  refine isVanishingOn_fourier_fourierMultiplierCLM (fun ξ hξ ↦ Finset.sum_eq_zero fun k hk ↦ ?_) u
  rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
  have hkn : (2 : ℝ) ^ k * φ.rOut ≤ 2 ^ n * φ.rOut :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (hs k hk)) φ.rOut_pos.le
  simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (hkn.trans hξ.le)]

/-- The Littlewood–Paley blocks commute with directional derivatives. -/
theorem littlewoodPaleyBlock_lineDerivOp (j : ℕ) (m : E) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (∂_{m} u) = ∂_{m} (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply, lineDerivOp_fourierMultiplierCLM
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)]

/-- The Littlewood–Paley blocks commute with iterated directional derivatives. -/
theorem littlewoodPaleyBlock_iteratedLineDerivOp (j : ℕ) {k : ℕ} (m : Fin k → E)
    (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (∂^{m} u) = ∂^{m} (littlewoodPaleyBlock F φ j u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      littlewoodPaleyBlock_lineDerivOp, ih]

/-- A tempered distribution whose blocks vanish outside a finite set of indices is the sum of
its blocks over that set. -/
theorem sum_littlewoodPaleyBlock_eq_self {u : 𝓢'(E, F)} (s : Finset ℕ)
    (hs : ∀ k ∉ s, littlewoodPaleyBlock F φ k u = 0) :
    ∑ k ∈ s, littlewoodPaleyBlock F φ k u = u := by
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (tendsto_sum_littlewoodPaleyBlock φ u)
  filter_upwards [eventually_ge_atTop (s.sup id + 1)] with N hN
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 ?_) fun k _ hk ↦ hs k hk
  exact (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le hN

/-- The block $`\Delta_k` of a series of tempered distributions $`u_j` with $`\Delta_k u_j = 0`
unless $`k - L \le j < k + L` is the finite sum of the $`\Delta_k u_j` over that window. -/
theorem littlewoodPaleyBlock_eq_sum_Ico_of_hasSum {u : ℕ → 𝓢'(E, F)} {U : 𝓢'(E, F)}
    (hU : HasSum u U) {L : ℕ}
    (hL : ∀ j k, k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k (u j) = 0) (k : ℕ) :
    littlewoodPaleyBlock F φ k U =
      ∑ j ∈ Finset.Ico (k - L) (k + L), littlewoodPaleyBlock F φ k (u j) := by
  refine (hU.map (littlewoodPaleyBlock F φ k) (map_continuous _)).unique
    (hasSum_sum_of_ne_finset_zero fun j hj ↦ hL j k ?_)
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
  omega

open Distribution in
/-- *Blocks off the spectrum vanish.* If the Fourier transform of {lean}`u` vanishes on a set
containing the support of the piece $`\psi_k`, then $`\Delta_k u = 0`. -/
theorem littlewoodPaleyBlock_eq_zero_of_isVanishingOn {u : 𝓢'(E, F)} {s : Set E}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) s) {k : ℕ}
    (hk : tsupport (φ.inhomogeneousLittlewoodPaley k) ⊆ s) : littlewoodPaleyBlock F φ k u = 0 :=
  fourierMultiplierCLM_eq_zero_of_isVanishingOn hu <|
    (tsupport_comp_subset Complex.ofReal_zero _).trans hk

open Distribution in
/-- *Blocks far above the spectrum vanish.* For every {lean}`R` there is $`L`, depending only on
{lean}`φ` and {lean}`R`, such that if the Fourier transform of $`u` vanishes outside the closed ball
of radius $`2^j R`, then $`\Delta_k u = 0` for every $`k \ge j + L`. -/
theorem exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (R : ℝ) :
    ∃ L : ℕ, ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 (2 ^ j * R))ᶜ →
        j + L ≤ k → littlewoodPaleyBlock F φ k u = 0 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (R / φ.rIn) one_lt_two
  rw [div_lt_iff₀ φ.rIn_pos] at hN
  refine ⟨N + 1, fun j k u hu hjk ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  -- The piece `ψ_{k+1}` lives where `2^k φ.rIn ≤ ‖ξ‖`, beyond the radius `2^j R`.
  refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu <|
    (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k).trans fun ξ hξ ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  calc 2 ^ j * R < 2 ^ j * (2 ^ N * φ.rIn) := by gcongr
    _ = 2 ^ (j + N) * φ.rIn := by ring
    _ ≤ 2 ^ k * φ.rIn :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le
    _ ≤ ‖ξ‖ := hξ.1

open Distribution in
/-- *Blocks far below the spectrum vanish.* For every $`a > 0` there is $`L`, depending only on
{lean}`φ` and {lean}`a`, such that if the Fourier transform of $`u` vanishes on the open ball of
radius $`2^j a`, then $`\Delta_k u = 0` for every $`k` with $`k + L \le j`. -/
theorem exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball {a : ℝ} (ha : 0 < a) :
    ∃ L : ℕ, ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * a)) →
        k + L ≤ j → littlewoodPaleyBlock F φ k u = 0 := by
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (φ.rOut / a) one_lt_two
  rw [div_lt_iff₀ ha] at hL
  refine ⟨L, fun j k u hu hkj ↦ ?_⟩
  -- The piece `ψₖ` lives in the closed ball of radius `2^k φ.rOut`, inside the radius `2^j a`.
  refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu <|
    (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans
      (Metric.closedBall_subset_ball ?_)
  calc 2 ^ k * φ.rOut < 2 ^ k * (2 ^ L * a) := by gcongr
    _ = 2 ^ (k + L) * a := by ring
    _ ≤ 2 ^ j * a := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkj) ha.le

open Distribution in
/-- *Blocks away from a dyadic annulus vanish.* For $`a > 0` and every {lean}`b` there is $`L`,
depending only on {lean}`φ`, {lean}`a` and {lean}`b`, with the following property. If the Fourier
transform of $`u` vanishes outside the closed ball of radius $`2^j b` and, when $`j > 0`, on the
open ball of radius $`2^j a`, then $`\Delta_k u = 0` whenever $`k + L \le j` or $`j + L \le k`. -/
theorem exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    ∃ L : ℕ, ∀ (j k : ℕ) (u : 𝓢'(E, F)),
      IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 (2 ^ j * b))ᶜ →
        (0 < j → IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 (2 ^ j * a))) →
          k + L ≤ j ∨ j + L ≤ k → littlewoodPaleyBlock F φ k u = 0 := by
  obtain ⟨L₁, hL₁⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_ball (F := F) φ ha
  obtain ⟨L₂, hL₂⟩ :=
    exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_compl_closedBall (F := F) φ b
  refine ⟨max L₁ L₂ + 1, fun j k u hb ha hjk ↦ ?_⟩
  rcases hjk with hjk | hjk
  · exact hL₁ j k u (ha (by omega)) (by omega)
  · exact hL₂ j k u hb (by omega)

open Distribution in
/-- *Blocks off a dyadic annulus vanish, with an explicit window.* If the Fourier transform of
{lean}`u` vanishes where $`\|\xi\| < 2^j \operatorname{rOut}(\varphi)` and where
$`2^{j+n} \operatorname{rIn}(\varphi) < \|\xi\|`, so that it is carried by the closed annulus
$`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+n} \operatorname{rIn}(\varphi)`, then
$`\Delta_k u = 0` unless $`j < k \le j + n`: the other pieces meet the annulus only on its boundary
spheres. -/
theorem littlewoodPaleyBlock_eq_zero_of_isVanishingOn_norm_lt_or_lt_norm {u : 𝓢'(E, F)}
    {j n k : ℕ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F))
      {ξ | ‖ξ‖ < 2 ^ j * φ.rOut ∨ 2 ^ (j + n) * φ.rIn < ‖ξ‖})
    (hk : k ≤ j ∨ j + n < k) : littlewoodPaleyBlock F φ k u = 0 := by
  rcases hk with hk | hk
  · -- The piece `ψₖ` lives in the closed ball of radius `2^k φ.rOut ≤ 2^j φ.rOut`.
    refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ
      (TemperedDistribution.isVanishingOn_closedBall_of_isVanishingOn_ball
        (mul_pos (pow_pos two_pos _) φ.rOut_pos)
        (hu.mono fun _ h ↦ Or.inl (mem_ball_zero_iff.1 h))) <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_subset_closedBall k).trans <|
        Metric.closedBall_subset_closedBall ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) φ.rOut_pos.le
  · -- The piece `ψ_{k+1}` lives where `2^{j+n} φ.rIn ≤ 2^k φ.rIn ≤ ‖ξ‖`.
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ
      (TemperedDistribution.isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall
        (mul_pos (pow_pos two_pos _) φ.rIn_pos) (hu.mono fun _ h ↦ Or.inr <| by simpa using h)) <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset k).trans fun ξ hξ ↦ ?_
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt]
    refine le_trans ?_ hξ.1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) φ.rIn_pos.le

open Distribution in
/-- *The blocks of a distribution with only low frequencies.* If the Fourier transform of {lean}`u`
vanishes outside the closed ball of radius {lean}`ρ ≤ φ.rIn`, then {lean}`u` is its own
low-frequency block, $`\Delta_0 u = u`, and all its other blocks vanish. -/
theorem littlewoodPaleyBlock_eq_ite_of_isVanishingOn {u : 𝓢'(E, F)} {ρ : ℝ}
    (hu : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.closedBall 0 ρ)ᶜ) (hρ : ρ ≤ φ.rIn) (j : ℕ) :
    littlewoodPaleyBlock F φ j u = if j = 0 then u else 0 := by
  -- The Fourier transform of `u` vanishes off the open ball of radius `φ.rIn`.
  have hu' : IsVanishingOn (𝓕 u : 𝓢'(E, F)) (Metric.ball 0 φ.rIn)ᶜ :=
    TemperedDistribution.isVanishingOn_compl_ball_of_isVanishingOn_compl_closedBall φ.rIn_pos
      (hu.mono (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hρ)))
  rcases j with _ | j
  · -- The piece `ψ₀ = φ` is `1` on the open ball of radius `φ.rIn`.
    rw [ite_eq_left rfl, littlewoodPaleyBlock_apply]
    refine fourierMultiplierCLM_eq_self_of_isVanishingOn hu'
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley 0) <|
        closure_minimal (fun ξ hξ hmem ↦ hξ ?_) Metric.isOpen_ball.isClosed_compl
    rw [Pi.sub_apply, Pi.one_apply, φ.inhomogeneousLittlewoodPaley_zero,
      φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hmem), Complex.ofReal_one, sub_self]
  · -- The piece `ψ_{j+1}` lives where `φ.rIn ≤ 2^j φ.rIn ≤ ‖ξ‖`.
    rw [ite_eq_right j.succ_ne_zero]
    refine littlewoodPaleyBlock_eq_zero_of_isVanishingOn φ hu' <|
      (φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j).trans fun ξ hξ ↦ ?_
    rw [Set.mem_compl_iff, mem_ball_zero_iff, not_lt]
    exact (le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)).trans hξ.1

/-- The composition of the Littlewood–Paley blocks of two bump functions is the Fourier
multiplier by the product of the two pieces. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock (φ' : ContDiffBump (0 : E)) (j k : ℕ) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k =
      fourierMultiplierCLM F fun ξ ↦
        ((φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ : ℝ) : ℂ) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM, littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ'.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)]
  congr 1
  funext ξ
  simp [mul_comm]

/-- *Disjoint pieces give orthogonal blocks.* If the piece $`\psi_j` of {lean}`φ` and the piece
$`\psi'_k` of {lean}`φ'` have disjoint supports, then
$`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0`, where $`\Delta` and $`\Delta'` are the blocks built
from {lean}`φ` and {lean}`φ'`. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero
    (φ' : ContDiffBump (0 : E)) {j k : ℕ}
    (h : ∀ ξ, φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k = 0 ∧
      littlewoodPaleyBlock F φ' k ∘L littlewoodPaleyBlock F φ j = 0 := by
  refine ⟨?_, ?_⟩
  · simp_rw [littlewoodPaleyBlock_compL_littlewoodPaleyBlock, h, Complex.ofReal_zero,
      fourierMultiplierCLM_const, zero_smul]
  · simp_rw [littlewoodPaleyBlock_compL_littlewoodPaleyBlock,
      mul_comm _ (φ.inhomogeneousLittlewoodPaley j _), h, Complex.ofReal_zero,
      fourierMultiplierCLM_const, zero_smul]

/-- *Almost orthogonality of the Littlewood–Paley blocks.* For two bump functions {lean}`φ` and
{lean}`φ'`, there is $`L` such that $`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0` whenever
$`j + L \le k`, where $`\Delta` and $`\Delta'` are the blocks built from {lean}`φ` and {lean}`φ'`.
For $`\varphi' = \varphi` this is the almost orthogonality of the blocks of a single partition. -/
theorem exists_littlewoodPaleyBlock_compL_eq_zero (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k →
      littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k = 0 ∧
        littlewoodPaleyBlock F φ' k ∘L littlewoodPaleyBlock F φ j = 0 :=
  let ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  ⟨L, fun j k hjk ↦
    littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ' (hL j k hjk)⟩

/-- *Almost orthogonality with width two.* If
$`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi')`, then
$`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0` whenever $`j + 2 \le k`, where $`\Delta` and
$`\Delta'` are the blocks built from {lean}`φ` and {lean}`φ'`. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_le_two_mul
    (φ' : ContDiffBump (0 : E)) (h : φ.rOut ≤ 2 * φ'.rIn) {j k : ℕ} (hjk : j + 2 ≤ k) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ' k = 0 ∧
      littlewoodPaleyBlock F φ' k ∘L littlewoodPaleyBlock F φ j = 0 :=
  littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ'
    (φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ' h hjk)

/-- *Almost orthogonality of a single partition with width two.* If
$`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi)`, as for a bump function equal to
$`1` on the ball of radius $`1` and supported in the ball of radius $`2`, then
$`\Delta_j \Delta_k = 0` whenever $`|j - k| \ge 2`. -/
theorem littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le
    (hφ : φ.rOut ≤ 2 * φ.rIn) {j k : ℕ} (hjk : j + 2 ≤ k ∨ k + 2 ≤ j) :
    littlewoodPaleyBlock F φ j ∘L littlewoodPaleyBlock F φ k = 0 :=
  (littlewoodPaleyBlock_compL_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ
    (φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_add_two_le_or_add_two_le hφ hjk)).1

variable (F) in
/-- The *enlarged Littlewood–Paley block*
$`\Delta'_j u = \mathcal{F}^- (\Psi_j \cdot \mathcal{F} u)` of width {lean}`L`, the Fourier
multiplier by the enlarged cutoff {name}`ContDiffBump.enlargedLittlewoodPaley` of $`\varphi`, $`L`
and $`j`, i.e., the sum $`\sum_{j + 1 - L \le m < j + L} \Delta_m`
({forward}`enlargedLittlewoodPaleyBlock_eq_sum_Ico`). When pieces of {lean}`φ` at index distance at
least {lean}`L` have disjoint supports (for instance {lean}`L = φ.littlewoodPaleyOverlap φ`), it
fixes $`\Delta_j` ({forward}`enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`) and is
annihilated by distant blocks
({forward}`littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`). -/
noncomputable def enlargedLittlewoodPaleyBlock (L j : ℕ) : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)

/-- Unfolding {name}`TemperedDistribution.enlargedLittlewoodPaleyBlock`. -/
theorem enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM (L j : ℕ) :
    enlargedLittlewoodPaleyBlock F φ L j =
      fourierMultiplierCLM F fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ) :=
  (rfl)

/-- Unfolding {name}`TemperedDistribution.enlargedLittlewoodPaleyBlock` on a tempered distribution.
-/
theorem enlargedLittlewoodPaleyBlock_apply (L j : ℕ) (u : 𝓢'(E, F)) :
    enlargedLittlewoodPaleyBlock F φ L j u =
      fourierMultiplierCLM F (fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)) u :=
  (rfl)

/-- The enlarged Littlewood–Paley block is the finite sum of the blocks of index in
$`[j + 1 - L, j + L)`. -/
theorem enlargedLittlewoodPaleyBlock_eq_sum_Ico (L j : ℕ) :
    enlargedLittlewoodPaleyBlock F φ L j =
      ∑ m ∈ Finset.Ico (j + 1 - L) (j + L), littlewoodPaleyBlock F φ m := by
  rw [enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM]
  simp_rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  rw [← fourierMultiplierCLM_sum F
    fun m _ ↦ φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley m]
  congr 1
  funext ξ
  rw [φ.enlargedLittlewoodPaley_apply, Complex.ofReal_sum]

/-- *The enlarged block fixes the corresponding Littlewood–Paley block.* If pieces of {lean}`φ`
whose indices differ by at least {lean}`L` have disjoint supports (for instance
{lean}`L = φ.littlewoodPaleyOverlap φ` via
{name}`ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero`), then
$`\Delta'_j \circ \Delta_j = \Delta_j`. -/
theorem enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) :
    enlargedLittlewoodPaleyBlock F φ L j ∘L littlewoodPaleyBlock F φ j =
      littlewoodPaleyBlock F φ j := by
  rw [enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)
      (φ.hasTemperateGrowth_ofReal_enlargedLittlewoodPaley L j)]
  congr 1
  funext ξ
  rw [Pi.mul_apply, ← Complex.ofReal_mul, mul_comm,
    φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]

/-- Applied form of {name}`enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock`:
$`\Delta'_j (\Delta_j u) = \Delta_j u`. -/
theorem enlargedLittlewoodPaleyBlock_littlewoodPaleyBlock {L : ℕ}
    (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) (u : 𝓢'(E, F)) :
    enlargedLittlewoodPaleyBlock F φ L j (littlewoodPaleyBlock F φ j u) =
      littlewoodPaleyBlock F φ j u :=
  congr($(enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock (F := F) φ hL j) u)

/-- *The neighbouring blocks reproduce $`\Delta_j`.* If
$`\operatorname{rOut}(\varphi) \le 2 \operatorname{rIn}(\varphi)`, then
$`(\Delta_{j-1} + \Delta_j + \Delta_{j+1}) \Delta_j = \Delta_j`, the term $`\Delta_{j-1}` being
absent for $`j = 0`. -/
theorem sum_Icc_littlewoodPaleyBlock_compL_littlewoodPaleyBlock (hφ : φ.rOut ≤ 2 * φ.rIn)
    (j : ℕ) :
    ∑ k ∈ Finset.Icc (j - 1) (j + 1), littlewoodPaleyBlock F φ k ∘L littlewoodPaleyBlock F φ j =
      littlewoodPaleyBlock F φ j := by
  have hW : Finset.Icc (j - 1) (j + 1) = Finset.Ico (j + 1 - 2) (j + 2) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have h := enlargedLittlewoodPaleyBlock_compL_littlewoodPaleyBlock (F := F) φ (L := 2)
    (fun _ _ ↦ φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ hφ) j
  rw [enlargedLittlewoodPaleyBlock_eq_sum_Ico, ← hW] at h
  refine Eq.trans ?_ h
  ext1 u
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]

/-- *Almost orthogonality of single and enlarged blocks.* If pieces of {lean}`φ` whose indices
differ by at least {lean}`L'` have disjoint supports (for instance
{lean}`L' = φ.littlewoodPaleyOverlap φ`), then $`\Delta_k \circ \Delta'_j = 0` whenever
$`|k - j| \ge L + L'`, where $`\Delta'_j` has width {lean}`L`. -/
theorem littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero {L L' : ℕ}
    (hL' : ∀ j k : ℕ, j + L' ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    {j k : ℕ} (hjk : k + (L + L') ≤ j ∨ j + (L + L') ≤ k) :
    littlewoodPaleyBlock F φ k ∘L enlargedLittlewoodPaleyBlock F φ L j = 0 := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    enlargedLittlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_enlargedLittlewoodPaley L j)
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)]
  have hfn : ((fun ξ ↦ (φ.enlargedLittlewoodPaley L j ξ : ℂ)) *
      fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) = fun _ ↦ 0 := by
    funext ξ
    rw [Pi.mul_apply, ← Complex.ofReal_mul, φ.enlargedLittlewoodPaley_apply, Finset.sum_mul,
      Finset.sum_eq_zero fun m hm ↦ ?_, Complex.ofReal_zero]
    rw [Finset.mem_Ico] at hm
    rcases hjk with hjk | hjk
    · rw [mul_comm]
      exact hL' k m (by omega) ξ
    · exact hL' m k (by omega) ξ
  rw [hfn, fourierMultiplierCLM_const, zero_smul]

/-- Applied form of {name}`littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero`:
$`\Delta_k (\Delta'_j u) = 0` whenever $`|k - j| \ge L + L'`. -/
theorem littlewoodPaleyBlock_enlargedLittlewoodPaleyBlock_eq_zero {L L' : ℕ}
    (hL' : ∀ j k : ℕ, j + L' ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    {j k : ℕ} (hjk : k + (L + L') ≤ j ∨ j + (L + L') ≤ k) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ k (enlargedLittlewoodPaleyBlock F φ L j u) = 0 :=
  congr($(littlewoodPaleyBlock_compL_enlargedLittlewoodPaleyBlock_eq_zero (F := F) φ hL' hjk) u)

/-- *Change of bump function.* The blocks $`\Delta_j` and $`\Delta'_k` built from two bump functions
{lean}`φ` and {lean}`φ'` interact only at nearby indices: there is $`L`, depending only on {lean}`φ`
and {lean}`φ'`, such that $`\Delta'_j u = \sum_{j - L \le k < j + L} \Delta'_j \Delta_k u` for every
$`j` and every tempered distribution $`u`. -/
theorem exists_littlewoodPaleyBlock_eq_sum_Ico (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ (j : ℕ) (u : 𝓢'(E, F)), littlewoodPaleyBlock F φ' j u =
      ∑ k ∈ Finset.Ico (j - L) (j + L),
        littlewoodPaleyBlock F φ' j (littlewoodPaleyBlock F φ k u) := by
  obtain ⟨L₁, hL₁⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ'
  obtain ⟨L₂, hL₂⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ' φ
  refine ⟨max L₁ L₂, fun j u ↦ ?_⟩
  -- Apply `Δ'ⱼ` to the reconstruction `u = ∑ₖ Δₖ u`: the partial sums are eventually constant.
  have h := ((map_continuous (littlewoodPaleyBlock F φ' j)).tendsto u).comp
    (tendsto_sum_littlewoodPaleyBlock φ u)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (j + max L₁ L₂)] with N hN
  simp only [Function.comp_apply, map_sum]
  refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hk).2.trans_le hN))
    fun k _ hk ↦ ?_
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
  rcases hk with hk | hk
  · exact congr($((hL₁ k j (by omega)).2) u)
  · exact congr($((hL₂ j k (by omega)).1) u)

/-- *Low-pass truncations against single blocks.* There is $`L`, depending only on {lean}`φ`, such
that the low-pass truncation $`S_N = \sum_{j \le N} \Delta_j` fixes the block $`\Delta_k u` when
$`k + L \le N`, and the block $`\Delta_k` annihilates $`S_N u` when $`N + L \le k`. -/
theorem exists_sum_littlewoodPaleyBlock_littlewoodPaleyBlock :
    ∃ L : ℕ, ∀ k N : ℕ,
      (k + L ≤ N → ∀ u : 𝓢'(E, F),
        ∑ j ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u) =
          littlewoodPaleyBlock F φ k u) ∧
      (N + L ≤ k → ∀ u : 𝓢'(E, F),
        littlewoodPaleyBlock F φ k (∑ j ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ j u) =
          0) := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  refine ⟨L, fun k N ↦ ⟨fun hkN u ↦ ?_, fun hNk u ↦ ?_⟩⟩
  · refine sum_littlewoodPaleyBlock_eq_self φ _ fun j hj ↦ ?_
    have hkj : k + L ≤ j := by
      have := Finset.mem_range.not.1 hj
      omega
    simpa using DFunLike.congr_fun (hL k j hkj).2 u
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j + L ≤ k := by
      have := Finset.mem_range.1 hj
      omega
    simpa using DFunLike.congr_fun (hL j k hjk).2 u

/-- *Window-sum formula for low-pass truncation remainders.* There is $`L`, depending only on
{lean}`φ`, such that for every $`k` and $`N`, the block $`\Delta_k (u - \sum_{j < N} \Delta_j u)` is
the finite window sum of $`\Delta_k \Delta_j u` over $`k - L \le j < k + L` with $`N \le j`. -/
theorem exists_littlewoodPaleyBlock_sub_sum_range_eq :
    ∃ L : ℕ, ∀ (N k : ℕ) (u : 𝓢'(E, F)),
      littlewoodPaleyBlock F φ k (u - ∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) =
        ∑ j ∈ Finset.Ico (k - L) (k + L),
          if N ≤ j then littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) else 0 := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  refine ⟨L, fun N k u ↦ ?_⟩
  have hvanish {j : ℕ} (hj : j ∉ Finset.Ico (k - L) (k + L)) :
      littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) = 0 := by
    rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hj
    rcases hj with hj | hj
    · exact congr($((hL j k (by omega)).2) u)
    · exact congr($((hL k j (by omega)).1) u)
  have hfull : littlewoodPaleyBlock F φ k u =
      ∑ j ∈ Finset.Ico (k - L) (k + L),
        littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) := by
    refine tendsto_nhds_unique
      (((map_continuous (littlewoodPaleyBlock F φ k)).tendsto u).comp
        (tendsto_sum_littlewoodPaleyBlock φ u))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (k + L)] with M hM
    simp only [Function.comp_apply, map_sum]
    exact Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 ((Finset.mem_Ico.1 hj).2.trans_le hM))
      fun j _ hj ↦ hvanish hj
  have hpart : littlewoodPaleyBlock F φ k (∑ j ∈ Finset.range N, littlewoodPaleyBlock F φ j u) =
      ∑ j ∈ Finset.Ico (k - L) (k + L),
        if j < N then littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) else 0 := by
    rw [map_sum, ← Finset.sum_filter]
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
      fun j hj hj' ↦ hvanish fun hIco ↦
        hj' (Finset.mem_filter.2 ⟨hIco, Finset.mem_range.1 hj⟩)).symm
  rw [map_sub, hfull, hpart, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_or_ge j N with hj | hj
  · simp [hj, not_le.2 hj]
  · simp [hj, not_lt.2 hj]

/-- The Littlewood–Paley blocks commute with every Fourier multiplier of temperate growth. -/
theorem littlewoodPaleyBlock_fourierMultiplierCLM_comm {g : E → ℂ} (hg : g.HasTemperateGrowth)
    (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (fourierMultiplierCLM F g u) =
      fourierMultiplierCLM F g (littlewoodPaleyBlock F φ j u) := by
  rw [littlewoodPaleyBlock_apply, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply hg
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
    fourierMultiplierCLM_fourierMultiplierCLM_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hg, mul_comm]

/-- *The Littlewood–Paley blocks commute with translations*:
$`\Delta_j (T (\cdot + a)) = (\Delta_j T) (\cdot + a)`. -/
theorem littlewoodPaleyBlock_compCLM_addRight (j : ℕ) (a : E)
    (hφ : (Equiv.addRight a : E → E).HasTemperateGrowth)
    (hψ : ((Equiv.addRight a).symm : E → E).HasTemperateGrowth) (T : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (compCLM F (Equiv.addRight a) hφ hψ T) =
      compCLM F (Equiv.addRight a) hφ hψ (littlewoodPaleyBlock F φ j T) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  exact fourierMultiplierCLM_compCLM_addRight _ a hφ hψ T

/-- The Littlewood–Paley blocks commute with each other. -/
theorem littlewoodPaleyBlock_comm (j k : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u) =
      littlewoodPaleyBlock F φ k (littlewoodPaleyBlock F φ j u) := by
  simp only [littlewoodPaleyBlock_apply φ k]
  exact littlewoodPaleyBlock_fourierMultiplierCLM_comm φ
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k) j u

/-- The Littlewood–Paley blocks commute with the Bessel potentials $`J^s`. -/
theorem littlewoodPaleyBlock_besselPotential_comm (s : ℝ) (j : ℕ) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock F φ j (besselPotential E F s u) =
      besselPotential E F s (littlewoodPaleyBlock F φ j u) := by
  simp only [besselPotential]
  exact littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (by fun_prop) j u

/-- Littlewood–Paley blocks commute with post-composition by a continuous linear map on the fiber:
$`\Delta_j` acts on test functions, whereas {lean}`L` acts on values. -/
theorem littlewoodPaleyBlock_postcomp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (j : ℕ) (L : F →L[ℂ] G) (u : 𝓢'(E, F)) :
    littlewoodPaleyBlock G φ j (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u) =
      PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L (littlewoodPaleyBlock F φ j u) := by
  ext ψ
  simp only [littlewoodPaleyBlock_apply, PointwiseConvergenceCLM.postcomp_apply_apply,
    fourierMultiplierCLM_apply_apply]

/-- On a Schwartz function, the Littlewood–Paley block is the Schwartz Fourier multiplier
by $`\psi_j`. -/
theorem littlewoodPaleyBlock_toTemperedDistributionCLM_eq [CompleteSpace F] (j : ℕ)
    (f : 𝓢(E, F)) :
    littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) =
      (SchwartzMap.fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) f :
        𝓢'(E, F)) := by
  rw [littlewoodPaleyBlock_apply]
  exact fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) f

/-- *A Schwartz function carried by one block.* If on the support of the Fourier transform of a
Schwartz function {lean}`f` the piece $`\psi_j` equals $`1` and every other piece $`\psi_k`
vanishes, then $`\Delta_j f = f` and $`\Delta_k f = 0` for $`k \ne j`. -/
theorem littlewoodPaleyBlock_toTemperedDistributionCLM_eq_ite [CompleteSpace F] {j : ℕ}
    {f : 𝓢(E, F)}
    (hf : ∀ k ξ, 𝓕 f ξ ≠ 0 → φ.inhomogeneousLittlewoodPaley k ξ = if k = j then 1 else 0)
    (k : ℕ) :
    littlewoodPaleyBlock F φ k (f : 𝓢'(E, F)) = if k = j then (f : 𝓢'(E, F)) else 0 := by
  have h : SchwartzMap.smulLeftCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley k ξ : ℂ)) (𝓕 f) =
      if k = j then 𝓕 f else 0 := by
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k)]
    by_cases hξ : 𝓕 f ξ = 0
    · split_ifs <;> simp [hξ]
    · rw [hf k ξ hξ]
      split_ifs <;> simp
  rw [littlewoodPaleyBlock_toTemperedDistributionCLM_eq, SchwartzMap.fourierMultiplierCLM_apply, h]
  split_ifs
  · rw [FourierTransform.fourierInv_fourier_eq]
  · simp

/-- *The blocks of the Dirac mass are the Littlewood–Paley kernels.* The block $`\Delta_j \delta_0`
is the Schwartz function $`\mathcal{F}^- \psi_j`, since the Fourier transform of $`\delta_0` is
$`1`. -/
@[simp]
theorem littlewoodPaleyBlock_delta_zero (j : ℕ) :
    littlewoodPaleyBlock ℂ φ j (delta 0) =
      (𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j) : 𝓢(E, ℂ)) := by
  rw [← fourierInv_toTemperedDistributionCLM_eq, littlewoodPaleyBlock_apply,
    fourierMultiplierCLM_apply, fourier_delta_zero]
  congr 1
  ext u
  simp [φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j, mul_comm]

/-- *The Littlewood–Paley blocks of a plane wave.* The block $`\Delta_j` multiplies the plane wave
$`\mathcal{F}^- \delta_{\xi}` by the value $`\psi_j(\xi)` of the {lean}`j`-th piece of the
partition. -/
@[simp]
theorem littlewoodPaleyBlock_fourierInv_delta (j : ℕ) (ξ : E) :
    littlewoodPaleyBlock ℂ φ j (𝓕⁻ (delta ξ)) =
      (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) • 𝓕⁻ (delta ξ) := by
  rw [littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierInv_delta
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j)]

/-- *A plane wave of low frequency is its own low-frequency block.* If {lean}`‖ξ‖ ≤ φ.rIn`, then the
plane wave $`\mathcal{F}^- \delta_{\xi}` is its block $`\Delta_0`, and all its other blocks vanish.
-/
theorem littlewoodPaleyBlock_fourierInv_delta_of_norm_le {ξ : E} (h : ‖ξ‖ ≤ φ.rIn) (k : ℕ) :
    littlewoodPaleyBlock ℂ φ k (𝓕⁻ (delta ξ)) = if k = 0 then 𝓕⁻ (delta ξ) else 0 := by
  rw [littlewoodPaleyBlock_fourierInv_delta]
  rcases k with _ | k
  · rw [φ.inhomogeneousLittlewoodPaley_zero,
      φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h)]
    simp
  · rw [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le
      (h.trans (le_mul_of_one_le_left φ.rIn_pos.le (one_le_pow₀ one_le_two)))]
    simp

section Lp

open MeasureTheory
open scoped ENNReal NNReal

/-- For every $`1 \le p \le \infty`, the block $`\Delta_j \delta_0` is the $`L^p` function
$`\mathcal{F}^- \psi_j`. -/
theorem littlewoodPaleyBlock_delta_zero_eq_toLp (j : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    littlewoodPaleyBlock ℂ φ j (delta 0) =
      ((𝓕⁻ (φ.inhomogeneousLittlewoodPaleySchwartz j)).toLp p (volume : Measure E) :
        𝓢'(E, ℂ)) := by
  rw [Lp.toTemperedDistribution_toLp_eq, littlewoodPaleyBlock_delta_zero]

/-- *The Littlewood–Paley blocks of the constant $`1`.* The constant function $`1`, the tempered
distribution {lean}`(volume : Measure E).toTemperedDistribution`, is its own low-frequency block
$`\Delta_0`, and its blocks $`\Delta_j`, $`j \ge 1`, vanish. -/
@[simp]
theorem littlewoodPaleyBlock_toTemperedDistribution_volume (k : ℕ) :
    littlewoodPaleyBlock ℂ φ k (volume : Measure E).toTemperedDistribution =
      if k = 0 then (volume : Measure E).toTemperedDistribution else 0 := by
  rw [← fourierInv_delta_zero]
  exact littlewoodPaleyBlock_fourierInv_delta_of_norm_le φ (by simpa using φ.rIn_pos.le) k

variable {φ} in
/-- If the {lean}`j`-th Littlewood–Paley block of {lean}`u` is the $`L^p` function {lean}`f`, then
the {lean}`j`-th block of $`L \circ u` is {lean}`L.compLp f`. -/
theorem littlewoodPaleyBlock_postcomp_eq_compLp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace F] [CompleteSpace G] {j : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : F →L[ℂ] G) {u : 𝓢'(E, F)} {f : Lp F p (volume : Measure E)}
    (hf : littlewoodPaleyBlock F φ j u = f) :
    littlewoodPaleyBlock G φ j (PointwiseConvergenceCLM.postcomp 𝓢(E, ℂ) L u) =
      (L.compLp f : 𝓢'(E, G)) := by
  rw [littlewoodPaleyBlock_postcomp, hf]
  ext ψ
  rw [PointwiseConvergenceCLM.postcomp_apply_apply, Lp.toTemperedDistribution_compLp_apply]

/-- *The Littlewood–Paley blocks are bounded on $`L^p` uniformly in $`j`.* There is $`C`, depending
only on {lean}`φ`, such that for every $`1 \le p \le \infty`, every $`j` and every $`f \in L^p`, the
block $`\Delta_j f` is a function in $`L^p` with $`\|\Delta_j f\|_p \le C \|f\|_p`. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F] :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  -- The kernels `𝓕⁻ ψⱼ` are bounded in `L¹`: this is the zeroth moment bound.
  obtain ⟨C, hC⟩ := φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 0
  refine ⟨C, fun {p} _ j f ↦ ?_⟩
  have hK : ∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖ ≤ C := by
    simpa using hC j
  obtain ⟨g, hg, hgf⟩ :=
    exists_fourierMultiplierCLM_eq_and_norm_le (φ.inhomogeneousLittlewoodPaleySchwartz j) f
  rw [φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hg hgf
  exact ⟨g, hg, hgf.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg f))⟩

/-- *The enlarged Littlewood–Paley blocks are bounded on $`L^p` uniformly in $`j` and $`p`.* For
every width {lean}`L`, there is $`C \ge 0`, depending only on {lean}`φ` and {lean}`L`, such that for
every $`1 \le p \le \infty`, every $`j`, and every $`f \in L^p`, the enlarged block $`\Delta'_j f`
is a function in $`L^p` with $`\|\Delta'_j f\|_p \le C \|f\|_p`. -/
theorem exists_enlargedLittlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F] (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        enlargedLittlewoodPaleyBlock F φ L j (f : 𝓢'(E, F)) = g ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨2 * L * max C₀ 0, by positivity, fun {p} _ j f ↦ ?_⟩
  choose g hg hgC using fun m ↦ hC₀ (p := p) m f
  refine ⟨∑ m ∈ Finset.Ico (j + 1 - L) (j + L), g m, ?_, ?_⟩
  · rw [enlargedLittlewoodPaleyBlock_eq_sum_Ico, _root_.sum_apply, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hg m
  · calc ‖∑ m ∈ Finset.Ico (j + 1 - L) (j + L), g m‖
        ≤ ∑ _ ∈ Finset.Ico (j + 1 - L) (j + L), max C₀ 0 * ‖f‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
            (hgC m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)))
      _ = (Finset.Ico (j + 1 - L) (j + L)).card * (max C₀ 0 * ‖f‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L * (max C₀ 0 * ‖f‖) := by
          gcongr
          exact_mod_cast Nat.card_Ico_add_le_two_mul_of_sub_le j L
            (Nat.sub_le_sub_right (Nat.le_add_right j 1) L)
      _ = 2 * L * max C₀ 0 * ‖f‖ := by ring

variable (F) in
/-- The {lean}`j`-th Littlewood–Paley block as a bounded operator on $`L^p`, for
$`1 \le p \le \infty`. -/
noncomputable def littlewoodPaleyBlockLp [CompleteSpace F] (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) :
    Lp F p (volume : Measure E) →L[ℂ] Lp F p (volume : Measure E) :=
  let hC := (exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ).choose_spec
  let i : Lp F p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, F) :=
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap
  let B : Lp F p (volume : Measure E) →ₗ[ℂ] 𝓢'(E, F) :=
    (littlewoodPaleyBlock F φ j).toLinearMap ∘ₗ i
  have hmem : ∀ u, B u ∈ LinearMap.range i :=
    fun u ↦ let ⟨g, hg, _⟩ := hC j u; ⟨g, hg.symm⟩
  let T₀ := LinearMap.codRestrictOfInjective B i Lp.toTemperedDistribution_injective hmem
  T₀.mkContinuous (exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ).choose fun u ↦ by
    obtain ⟨g, hg, hgn⟩ := hC j u
    have hT₀ : (T₀ u : 𝓢'(E, F)) = littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) :=
      LinearMap.codRestrictOfInjective_comp_apply B i Lp.toTemperedDistribution_injective hmem u
    have hug : T₀ u = g := Lp.toTemperedDistribution_injective (hT₀.trans hg)
    simpa only [hug] using hgn

/-- The tempered distribution of {lean}`littlewoodPaleyBlockLp F φ p j u` is
{lean}`littlewoodPaleyBlock F φ j (u : 𝓢'(E, F))`. -/
@[simp]
theorem toTemperedDistribution_littlewoodPaleyBlockLp [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) (u : Lp F p (volume : Measure E)) :
    (littlewoodPaleyBlockLp F φ p j u : 𝓢'(E, F)) =
      littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) := by
  dsimp only [littlewoodPaleyBlockLp]
  exact LinearMap.codRestrictOfInjective_comp_apply _
    (Lp.toTemperedDistributionCLM F volume p).toLinearMap Lp.toTemperedDistribution_injective _ u

/-- *Littlewood–Paley blocks preserve the $`L^p` closure of Schwartz functions.* If $`f \in L^p`
lies in the $`L^p` closure of the Schwartz functions and its block $`\Delta_j f` is represented by
$`v \in L^p`, then {lean}`v` also lies in the $`L^p` closure of the Schwartz functions. -/
theorem littlewoodPaleyBlock_mem_closure_range_schwartz_toLp [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : Lp F p (volume : Measure E)}
    (hf : f ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p)) {j : ℕ}
    {v : Lp F p (volume : Measure E)}
    (hv : littlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = v) :
    v ∈ closure (Set.range fun g : 𝓢(E, F) ↦ g.toLp p) := by
  have hvT : v = littlewoodPaleyBlockLp F φ p j f :=
    Lp.toTemperedDistribution_injective
      (hv.symm.trans (toTemperedDistribution_littlewoodPaleyBlockLp φ j f).symm)
  rw [hvT]
  refine map_mem_closure (littlewoodPaleyBlockLp F φ p j).continuous hf fun _ ⟨g, hg⟩ ↦ ?_
  refine ⟨SchwartzMap.fourierMultiplierCLM F
    (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) g,
    Lp.toTemperedDistribution_injective ?_⟩
  dsimp only
  rw [← hg, toTemperedDistribution_littlewoodPaleyBlockLp, Lp.toTemperedDistribution_toLp_eq,
    Lp.toTemperedDistribution_toLp_eq, littlewoodPaleyBlock_toTemperedDistributionCLM_eq]

/-- *The low-pass truncations are bounded on $`L^p` uniformly in the scale.* For every
$`1 \le p \le \infty`, every $`R \ne 0` and every $`f \in L^p`, the truncation
$`\mathcal{F}^- (\varphi (R^{-1} \cdot) \cdot \mathcal{F} f)` is a function in $`L^p` with norm at
most $`\|\mathcal{F}^- \varphi\|_1 \|f\|_p`: its kernel is an $`L^1`-normalised dilate of
$`\mathcal{F}^- \varphi`. -/
theorem exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {R : ℝ} (hR : R ≠ 0) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      fourierMultiplierCLM F (fun ξ ↦ (φ (R⁻¹ • ξ) : ℂ)) (f : 𝓢'(E, F)) = g ∧
        ‖g‖ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ := by
  obtain ⟨g, hg, hgf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le (φ.lowPassSchwartz hR) f
  rw [φ.coe_lowPassSchwartz, TauCeti.integral_norm_fourierInv_comp_smul (fun ξ ↦ (φ ξ : ℂ))
    (inv_ne_zero hR)] at hgf
  exact ⟨g, by rw [← hg, φ.coe_lowPassSchwartz], hgf⟩

/-- *The low-frequency truncations are bounded on $`L^p` uniformly in {lean}`N`.* For every
$`1 \le p \le \infty`, every {lean}`N` and every $`f \in L^p`, the truncation
$`S_{N+1} f = \sum_{j \le N} \Delta_j f` is a function in $`L^p` with
$`\|S_{N+1} f\|_p \le \|\mathcal{F}^- \varphi\|_1 \|f\|_p`. -/
theorem exists_littlewoodPaleyLowPass_succ_eq_and_norm_le [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (N : ℕ) (f : Lp F p (volume : Measure E)) :
    ∃ g : Lp F p (volume : Measure E),
      littlewoodPaleyLowPass F φ (N + 1) (f : 𝓢'(E, F)) = g ∧
        ‖g‖ ≤ (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * ‖f‖ := by
  rw [littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM]
  exact exists_fourierMultiplierCLM_inv_smul_eq_and_norm_le φ (by positivity) f

/-- If the blocks $`\Delta_k u` of an $`L^p` function {lean}`u` are the $`L^p` functions $`z_k`,
then the truncation $`S_N u` is the $`L^p` function $`\sum_{k < N} z_k`. -/
theorem littlewoodPaleyLowPass_eq_sum [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Lp F p (volume : Measure E)} {z : ℕ → Lp F p (volume : Measure E)}
    (hz : ∀ k, littlewoodPaleyBlock F φ k (u : 𝓢'(E, F)) = z k) (N : ℕ) :
    littlewoodPaleyLowPass F φ N (u : 𝓢'(E, F)) =
      ((∑ k ∈ Finset.range N, z k : Lp F p volume) : 𝓢'(E, F)) := by
  rw [littlewoodPaleyLowPass_def, _root_.sum_apply, Lp.toTemperedDistribution_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hz k

open ContinuousLinearMap in
open scoped Convolution in
/-- *The blocks of an $`L^p` function are convolutions.* For $`1 \le p, q \le \infty` and
$`h \in L^p`, if the block $`\Delta_j h` is an $`L^q` function {lean}`v` (as it is for $`q = p`, by
{name}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le`), then {lean}`v` is almost
everywhere the convolution $`\mathcal{F}^- \psi_j \star h` of {lean}`h` with the kernel of
$`\Delta_j`. -/
theorem ae_eq_convolution_of_littlewoodPaleyBlock_eq [CompleteSpace F] (j : ℕ) {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {h : Lp F p (volume : Measure E)}
    {v : Lp F q (volume : Measure E)} (hv : littlewoodPaleyBlock F φ j (h : 𝓢'(E, F)) = v) :
    (v : E → F) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) ⋆[lsmul ℂ ℂ] (h : E → F) := by
  rw [littlewoodPaleyBlock_apply, ← φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hv
  rw [← φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  exact ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hv

open ContinuousLinearMap in
open scoped Convolution in
/-- *The commutator of a Littlewood–Paley block with a Lipschitz function gains one derivative.*
There is $`C`, depending only on {lean}`φ`, with the following property. Let
$`1 \le p, q, r, s \le \infty`, let $`f : E \to \mathbb{C}` be $`K`-Lipschitz, and let $`g \in L^p`
be such that $`f \cdot g` is in $`L^q`, represented by $`\mathit{fg}`. If $`u \in L^r` and
$`w \in L^s` are the functions $`\Delta_j g` and $`\Delta_j (f \cdot g)` (for instance with $`r = p`
and $`s = q`, by {name}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le`), then the
commutator satisfies

$`\|\Delta_j (f \cdot g) - f \cdot \Delta_j g\|_p \le C 2^{-j} K \|g\|_p`.

Compared with the uniform bound $`\|\Delta_j g\|_p \le C \|g\|_p`, the commutator gains the factor
$`2^{-j}`, one derivative at the frequency scale $`2^j` of the block. The bound does not involve the
size of $`f`, which may be unbounded, only its Lipschitz constant. -/
theorem exists_eLpNorm_littlewoodPaleyBlock_smul_sub_smul_le [CompleteSpace F] :
    ∃ C : ℝ≥0, ∀ {p q r s : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
      (j : ℕ) {f : E → ℂ} {K : ℝ≥0}, LipschitzWith K f →
      ∀ (g : Lp F p (volume : Measure E)) (fg : Lp F q (volume : Measure E))
        (u : Lp F r (volume : Measure E)) (w : Lp F s (volume : Measure E)),
        fg =ᵐ[volume] (fun x ↦ f x • g x) →
        littlewoodPaleyBlock F φ j (g : 𝓢'(E, F)) = u →
        littlewoodPaleyBlock F φ j (fg : 𝓢'(E, F)) = w →
        eLpNorm (fun x ↦ w x - f x • u x) p volume ≤
          C * (2 ^ j)⁻¹ * K * eLpNorm g p volume := by
  obtain ⟨C, hC⟩ := φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 1
  simp only [pow_one] at hC
  refine ⟨C, fun {p q r s} _ _ _ _ j f K hf g fg u w hfg hu hw ↦ ?_⟩
  rw [littlewoodPaleyBlock_apply, ← φ.coe_inhomogeneousLittlewoodPaleySchwartz] at hu hw
  refine (eLpNorm_sub_smul_le_of_fourierMultiplierCLM_eq hf hfg hu hw).trans ?_
  -- The first moment of the kernel of `Δⱼ` is at most `2^{-j} C`.
  rw [φ.coe_inhomogeneousLittlewoodPaleySchwartz]
  calc K * ENNReal.ofReal (∫ x, ‖x‖ *
        ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖) * eLpNorm g p volume
      ≤ K * ENNReal.ofReal ((2 ^ j)⁻¹ * C) * eLpNorm g p volume := by
        gcongr
        exact hC j
    _ = C * (2 ^ j)⁻¹ * K * eLpNorm g p volume := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
        ring

/-- *Bernstein's inequality for the Littlewood–Paley blocks.* For $`1 \le p \le r \le \infty` there
is $`C`, depending only on {lean}`E`, {lean}`F`, {lean}`p`, {lean}`r` and {lean}`φ`, with the
following property. If the block $`\Delta_j u` of a tempered distribution is an $`L^p` function
$`f`, then it is also an $`L^r` function $`g`, with

$`\|g\|_r \le C 2^{j n (1/p - 1/r)} \|f\|_p`,

where $`n` is the dimension of {lean}`E` and $`1/\infty = 0`. The Fourier transform of the block is
carried by the ball of radius $`2^j \operatorname{rOut}(\varphi)`, so this is Bernstein's inequality
at that radius. -/
theorem exists_littlewoodPaleyBlock_eq_and_norm_le_of_le [CompleteSpace F] {p r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] (hpr : p ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (u : 𝓢'(E, F)) (f : Lp F p (volume : Measure E)),
      littlewoodPaleyBlock F φ j u = f → ∃ g : Lp F r (volume : Measure E),
        littlewoodPaleyBlock F φ j u = g ∧
          ‖g‖ ≤ C * 2 ^ (Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹) * j) * ‖f‖ := by
  obtain ⟨C, hC, hB⟩ :=
    TauCeti.exists_eq_and_norm_le_of_isVanishingOn_fourier (E := E) (F := F) hpr
  set a : ℝ := Module.finrank ℝ E * (p.toReal⁻¹ - r.toReal⁻¹)
  refine ⟨C * φ.rOut ^ a, mul_nonneg hC (Real.rpow_nonneg φ.rOut_pos.le a), fun j u f hf ↦ ?_⟩
  -- Bernstein's inequality without derivatives, at the radius `2^j φ.rOut` carrying `Δⱼ u`.
  obtain ⟨g, hg, hgf⟩ := hB (mul_pos (pow_pos two_pos j) φ.rOut_pos) f
    (hf ▸ isVanishingOn_fourier_littlewoodPaleyBlock φ j u)
  refine ⟨g, hf.trans hg, hgf.trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) φ.rOut_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) a]
  ring

/-- *$`S_{j+1}` averages against the dilates of $`\mathcal{F}^- \varphi`.* If $`f \in L^p` and the
truncation $`S_{j+1} f` is the $`L^p` function {lean}`g`, then almost everywhere

$`g(x) = \int \mathcal{F}^- \varphi(s) \cdot f(x - 2^{-j} s) \, ds`.

Since $`\int \mathcal{F}^- \varphi = \varphi(0) = 1`, this exhibits $`S_{j+1}` as an approximate
identity. -/
theorem ae_eq_integral_of_littlewoodPaleyLowPass_succ_eq [CompleteSpace F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (j : ℕ) {f g : Lp F p (volume : Measure E)}
    (hg : littlewoodPaleyLowPass F φ (j + 1) (f : 𝓢'(E, F)) = g) :
    g =ᵐ[volume] fun x ↦ ∫ s, 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) s • f (x - ((2 : ℝ) ^ j)⁻¹ • s) := by
  rw [littlewoodPaleyLowPass_succ_eq_fourierMultiplierCLM,
    ← φ.coe_lowPassSchwartz (pow_ne_zero j two_ne_zero)] at hg
  refine (ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq hg).trans
    (Eventually.of_forall fun x ↦ ?_)
  -- The kernel is `2^{jn} 𝓕⁻ φ (2^j ·)`; substitute `t = 2^{-j} s` in the convolution integral.
  have h0 : 𝓕⁻ ⇑(φ.lowPassSchwartz one_ne_zero) = 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) := by
    simp [φ.coe_lowPassSchwartz]
  simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply,
    φ.fourierInv_lowPassSchwartz_apply (pow_pos two_pos j), h0, smul_assoc]
  have h := Measure.integral_comp_smul volume
    (fun t ↦ 𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) (((2 : ℝ) ^ j) • t) • f (x - t)) ((2 : ℝ) ^ j)⁻¹
  simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero j (two_ne_zero : (2 : ℝ) ≠ 0)), one_smul] at h
  rw [integral_smul, h, inv_pow, abs_of_pos (by positivity), inv_inv]

section L2

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- *The $`L^p` and the $`L^2` Littlewood–Paley blocks agree.* If $`f \in L^p` and $`f' \in L^2` are
almost everywhere equal, then the block $`\Delta_j f` in $`L^p` is almost everywhere equal to the
$`L^2` Fourier multiplier with symbol $`\psi_j` applied to {lean}`f'`. The symbol enters as any
element of $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem littlewoodPaleyBlockLp_ae_eq_fourierMultiplierCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ))
    {f : Lp H p (volume : Measure E)} {f' : Lp H 2 (volume : Measure E)}
    (hf : f =ᵐ[volume] f') :
    littlewoodPaleyBlockLp H φ p j f =ᵐ[volume] Lp.fourierMultiplierCLM H m f' := by
  have hψ := φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j volume
  have hm' : m = hψ.toLp _ := Lp.ext (hm.trans hψ.coeFn_toLp.symm)
  refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
  rw [toTemperedDistribution_littlewoodPaleyBlockLp,
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf, littlewoodPaleyBlock_apply,
    Lp.fourierMultiplierCLM_toTemperedDistribution_eq f'
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hψ, ← hm']

/-- *The Littlewood–Paley blocks of an $`L^2` function are square summable.* There is $`C \ge 0`,
depending only on {lean}`φ`, such that the blocks $`\Delta_j f` of every $`f \in L^2` are $`L^2`
functions with $`\sum_j \|\Delta_j f\|^2 \le C \|f\|^2`. -/
theorem exists_littlewoodPaleyBlock_eq_and_sum_norm_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Lp H 2 (volume : Measure E), ∃ g : ℕ → Lp H 2 (volume : Measure E),
      (∀ j, littlewoodPaleyBlock H φ j (f : 𝓢'(E, H)) = g j) ∧
        ∀ t : Finset ℕ, ∑ j ∈ t, ‖g j‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := TauCeti.exists_sum_norm_fourierMultiplierCLM_sq_le (F := H) φ
  have hm := fun j ↦ φ.memLp_top_ofReal_inhomogeneousLittlewoodPaley j (volume : Measure E)
  refine ⟨C, hC0, fun f ↦ ⟨fun j ↦ Lp.fourierMultiplierCLM H ((hm j).toLp _) f, fun j ↦ ?_,
    hC _ (fun j ↦ (hm j).coeFn_toLp) f⟩⟩
  rw [littlewoodPaleyBlock_apply]
  exact Lp.fourierMultiplierCLM_toTemperedDistribution_eq f
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (hm j)

/-- *Almost orthogonality of $`L^2` blocks.* Let $`\Delta` and $`\Delta'` be the Littlewood–Paley
blocks built from {lean}`φ` and {lean}`φ'`. There is $`L`, depending only on {lean}`φ` and
{lean}`φ'`, such that if the block $`\Delta_i u` of a tempered distribution $`u` is an $`L^2`
function $`f` and the block $`\Delta'_k v` of a tempered distribution $`v` is an $`L^2` function
$`g`, then $`\langle f, g \rangle = 0` whenever $`i + L \le k`. -/
theorem exists_inner_eq_zero_of_littlewoodPaleyBlock_eq (φ' : ContDiffBump (0 : E)) :
    ∃ L : ℕ, ∀ {u v : 𝓢'(E, H)} {i k : ℕ} {f g : Lp H 2 (volume : Measure E)},
      littlewoodPaleyBlock H φ i u = f → littlewoodPaleyBlock H φ' k v = g → i + L ≤ k →
        ⟪f, g⟫_ℂ = 0 := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  obtain ⟨L', hL'⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  refine ⟨L + L', fun {u v i k f g} hf hg hik ↦ ?_⟩
  -- The enlarged cutoff `Ψᵢ` is `1` on the support of `ψᵢ` and vanishes on the support of `ψ'ₖ`
  -- for `k ≥ i + L + L'`.
  have hΨ : ∀ ξ, φ.enlargedLittlewoodPaley L i ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0 := by
    intro ξ
    rw [φ.enlargedLittlewoodPaley_apply, Finset.sum_mul]
    exact Finset.sum_eq_zero fun l hl ↦ hL' l k (by rw [Finset.mem_Ico] at hl; omega) ξ
  have hgrowth : (fun ξ ↦ (φ.enlargedLittlewoodPaley L i ξ : ℂ)).HasTemperateGrowth :=
    ((φ.hasCompactSupport_enlargedLittlewoodPaley L i).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
        (Complex.ofRealCLM.contDiff.comp (φ.contDiff_enlargedLittlewoodPaley L i))
  have hM : MemLp (fun ξ ↦ (φ.enlargedLittlewoodPaley L i ξ : ℂ)) ∞ (volume : Measure E) :=
    ((φ.contDiff_enlargedLittlewoodPaley L i (n := 0)).continuous.memLp_top_of_hasCompactSupport
      (φ.hasCompactSupport_enlargedLittlewoodPaley L i) volume).ofReal
  set T : Lp H 2 (volume : Measure E) →L[ℂ] Lp H 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM H (hM.toLp _)
  -- `Ψᵢ` is real, so `T` is self-adjoint.
  have hTs : IsSelfAdjoint T :=
    Lp.isSelfAdjoint_fourierMultiplierCLM (Lp.star_eq_self_of_ae_eq_ofReal hM.coeFn_toLp)
  -- `T` applied to the `L²` block `Δ''ₖ w = h` is the multiplier by `ψ''ₖ Ψᵢ` applied to `w`.
  have hT : ∀ (φ'' : ContDiffBump (0 : E)) (k : ℕ) (w : 𝓢'(E, H)) (h : Lp H 2 (volume : Measure E)),
      littlewoodPaleyBlock H φ'' k w = h → (T h : 𝓢'(E, H)) = fourierMultiplierCLM H (fun ξ ↦
        ((φ''.inhomogeneousLittlewoodPaley k ξ * φ.enlargedLittlewoodPaley L i ξ : ℝ) : ℂ)) w := by
    intro φ'' k w h hh
    rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq _ hgrowth hM, ← hh,
      littlewoodPaleyBlock_apply, fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ''.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k) hgrowth]
    congr 2
    funext ξ
    simp
  have hTf : T f = f := Lp.toTemperedDistribution_injective <| by
    simp only [hT φ i u f hf, ← hf, littlewoodPaleyBlock_apply]
    congr 2
    funext ξ
    rw [mul_comm, φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]
  have hTg : T g = 0 := Lp.toTemperedDistribution_injective <| by
    simp only [hT φ' k v g hg, mul_comm _ (φ.enlargedLittlewoodPaley L i _), hΨ,
      Complex.ofReal_zero, Lp.toTemperedDistribution_zero]
    simp [fourierMultiplierCLM_const]
  rw [← hTf, ← hTs.adjoint_eq, ContinuousLinearMap.adjoint_inner_left, hTg, inner_zero_right]

/-- *A tempered distribution with square-summable $`L^2` blocks is an $`L^2` function.* There is
$`C`, depending only on {lean}`φ`, such that if every block $`\Delta_j v` of $`v \in \mathcal{S}'`
is an $`L^2` function $`g_j` with $`\sum_j \|g_j\|^2 < \infty`, then $`v = \sum_j g_j` is an $`L^2`
function $`f` with $`\|f\|^2 \le C \sum_j \|g_j\|^2`. -/
theorem exists_eq_and_norm_sq_le_of_littlewoodPaleyBlock_eq :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : 𝓢'(E, H)) (g : ℕ → Lp H 2 (volume : Measure E)),
      (∀ j, littlewoodPaleyBlock H φ j v = g j) → Summable (fun j ↦ ‖g j‖ ^ 2) →
        ∃ f : Lp H 2 (volume : Measure E), v = f ∧ ‖f‖ ^ 2 ≤ C * ∑' j, ‖g j‖ ^ 2 := by
  obtain ⟨L, hL⟩ := exists_inner_eq_zero_of_littlewoodPaleyBlock_eq (H := H) φ φ
  refine ⟨L, by positivity, fun v g hg hsq ↦ ?_⟩
  have hv : ∀ i j, i + L ≤ j → ⟪g i, g j⟫_ℂ = 0 := fun i j ↦ hL (hg i) (hg j)
  refine ⟨∑' j, g j, ?_, TauCeti.norm_tsum_sq_le_mul_tsum_norm_sq_of_inner_eq_zero_nat hv hsq⟩
  -- In `𝓢'`, the partial sums `∑_{j < N} gⱼ` tend both to `v` and to `∑' j, gⱼ`.
  have h1 := tendsto_sum_littlewoodPaleyBlock φ v
  simp_rw [hg] at h1
  refine tendsto_nhds_unique h1 ?_
  have h2 := ((Lp.toTemperedDistributionCLM H (volume : Measure E) 2).continuous.tendsto _).comp
    (TauCeti.summable_of_inner_eq_zero_nat hv hsq).hasSum.tendsto_sum_nat
  simpa [Function.comp_def, map_sum] using h2

end L2

end Lp

end TemperedDistribution

namespace SchwartzMap

open MeasureTheory
open scoped ENNReal

variable (F) in
/-- The *Littlewood–Paley block* $`\Delta_j f = \mathcal{F}^- (\psi_j \cdot \mathcal{F} f)` of a
Schwartz function, the Fourier multiplier by the {lean}`j`-th piece $`\psi_j` of the inhomogeneous
Littlewood–Paley partition built from {lean}`φ`. On tempered distributions it is
{name}`TemperedDistribution.littlewoodPaleyBlock`
({forward}`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyBlock`). -/
noncomputable def littlewoodPaleyBlock (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  fourierMultiplierCLM F fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)

variable (F) in
/-- The *low-frequency truncation* $`S_j = \sum_{k < j} \Delta_k` of Schwartz functions, the sum of
the Littlewood–Paley blocks of index below {lean}`j`. On tempered distributions it is
{name}`TemperedDistribution.littlewoodPaleyLowPass`
({forward}`SchwartzMap.toTemperedDistributionCLM_littlewoodPaleyLowPass`). -/
noncomputable def littlewoodPaleyLowPass (φ : ContDiffBump (0 : E)) (j : ℕ) :
    𝓢(E, F) →L[ℂ] 𝓢(E, F) :=
  ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k

variable (φ : ContDiffBump (0 : E))

/-- Unfolding {name}`SchwartzMap.littlewoodPaleyBlock`. -/
theorem littlewoodPaleyBlock_eq_fourierMultiplierCLM (j : ℕ) :
    littlewoodPaleyBlock F φ j =
      fourierMultiplierCLM F (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) :=
  (rfl)

/-- Unfolding {name}`SchwartzMap.littlewoodPaleyLowPass`. -/
theorem littlewoodPaleyLowPass_def (j : ℕ) :
    littlewoodPaleyLowPass F φ j = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k :=
  (rfl)

/-- $`S_j u` is the sum $`\sum_{k < j} \Delta_k u` of the Littlewood–Paley blocks of {lean}`u`. -/
theorem littlewoodPaleyLowPass_apply (j : ℕ) (u : 𝓢(E, F)) :
    littlewoodPaleyLowPass F φ j u = ∑ k ∈ Finset.range j, littlewoodPaleyBlock F φ k u := by
  rw [littlewoodPaleyLowPass_def, _root_.sum_apply]

/-- $`S_0 = 0`: the empty sum of blocks. -/
@[simp]
theorem littlewoodPaleyLowPass_zero : littlewoodPaleyLowPass F φ 0 = 0 := by
  simp [littlewoodPaleyLowPass_def]

/-- $`S_{j+1} = S_j + \Delta_j`. -/
theorem littlewoodPaleyLowPass_succ (j : ℕ) :
    littlewoodPaleyLowPass F φ (j + 1) =
      littlewoodPaleyLowPass F φ j + littlewoodPaleyBlock F φ j := by
  simp only [littlewoodPaleyLowPass_def, Finset.sum_range_succ]

variable [CompleteSpace F]

/-- The tempered distribution of the block $`\Delta_j u` of a Schwartz function is the block of the
tempered distribution of {lean}`u`. -/
@[simp]
theorem toTemperedDistributionCLM_littlewoodPaleyBlock (j : ℕ) (u : 𝓢(E, F)) :
    (littlewoodPaleyBlock F φ j u : 𝓢'(E, F)) =
      TemperedDistribution.littlewoodPaleyBlock F φ j (u : 𝓢'(E, F)) :=
  (TemperedDistribution.littlewoodPaleyBlock_toTemperedDistributionCLM_eq φ j u).symm

/-- The tempered distribution of the truncation $`S_j u` of a Schwartz function is the truncation of
the tempered distribution of {lean}`u`. -/
@[simp]
theorem toTemperedDistributionCLM_littlewoodPaleyLowPass (j : ℕ) (u : 𝓢(E, F)) :
    (littlewoodPaleyLowPass F φ j u : 𝓢'(E, F)) =
      TemperedDistribution.littlewoodPaleyLowPass F φ j (u : 𝓢'(E, F)) := by
  simp [littlewoodPaleyLowPass_apply, TemperedDistribution.littlewoodPaleyLowPass_apply]

open Distribution in
/-- *The spectrum of a block.* The Fourier transform of $`\Delta_j u` vanishes outside the closed
ball of radius $`2^j \operatorname{rOut}(\varphi)`. -/
theorem isVanishingOn_fourier_littlewoodPaleyBlock (j : ℕ) (u : 𝓢(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyBlock F φ j u : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ j * φ.rOut))ᶜ := by
  rw [toTemperedDistributionCLM_littlewoodPaleyBlock]
  exact TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock φ j _

open Distribution in
/-- *The spectrum of a truncation.* If $`j \le n + 1`, the Fourier transform of $`S_j u` vanishes
outside the closed ball of radius $`2^n \operatorname{rOut}(\varphi)`. -/
theorem isVanishingOn_fourier_littlewoodPaleyLowPass {j n : ℕ} (hjn : j ≤ n + 1) (u : 𝓢(E, F)) :
    IsVanishingOn (𝓕 (littlewoodPaleyLowPass F φ j u : 𝓢'(E, F)) : 𝓢'(E, F))
      (Metric.closedBall 0 (2 ^ n * φ.rOut))ᶜ := by
  rw [toTemperedDistributionCLM_littlewoodPaleyLowPass,
    TemperedDistribution.littlewoodPaleyLowPass_apply]
  exact TemperedDistribution.isVanishingOn_fourier_sum_littlewoodPaleyBlock φ
    (fun k hk ↦ by have := Finset.mem_range.1 hk; omega) _

/-- *The truncations are bounded on $`L^p` uniformly in {lean}`j`.* For $`1 \le p \le \infty`,
$`\|S_j u\|_p \le \|\mathcal{F}^- \varphi\|_1 \|u\|_p`. -/
theorem eLpNorm_littlewoodPaleyLowPass_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (u : 𝓢(E, F)) :
    eLpNorm (littlewoodPaleyLowPass F φ j u) p volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm u p volume := by
  rcases j with _ | N
  · simp
  obtain ⟨g, hg, hgn⟩ :=
    TemperedDistribution.exists_littlewoodPaleyLowPass_succ_eq_and_norm_le φ N (u.toLp p volume)
  rw [Lp.toTemperedDistribution_toLp_eq, ← toTemperedDistributionCLM_littlewoodPaleyLowPass,
    ← Lp.toTemperedDistribution_toLp_eq (p := p) (μ := volume)] at hg
  rw [← Lp.toTemperedDistribution_injective hg, norm_toLp, norm_toLp] at hgn
  rw [← ENNReal.ofReal_toReal (eLpNorm_lt_top _ p volume).ne,
    ← ENNReal.ofReal_toReal (eLpNorm_lt_top u p volume).ne,
    ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hgn

end SchwartzMap
