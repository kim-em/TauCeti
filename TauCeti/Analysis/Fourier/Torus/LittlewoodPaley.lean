/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Inhomogeneous
public import TauCeti.Analysis.Fourier.Torus.Multiplier
public import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley.Enlarged
import TauCeti.Analysis.Fourier.LittlewoodPaley.Kernel
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Normed.Module.Ball
import scripts.DocRoles

set_option doc.verso true

/-!
# The periodic Littlewood–Paley decomposition of the torus

Let $`\varphi` be a smooth bump function on {forward_lean}`EuclideanSpace ℝ d` and let
$`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` be the inhomogeneous Littlewood–Paley partition of unity
built from it ({name}`ContDiffBump.inhomogeneousLittlewoodPaley`), so that $`\psi_0` is supported in
the ball of radius $`R` and $`\psi_j`, $`j \ge 1`, in the annulus
$`2^{j-1} r \le \|\xi\| \le 2^j R`, with $`r` and $`R` the radii {name}`ContDiffBump.rIn` and
{name}`ContDiffBump.rOut` of $`\varphi`. On the torus $`\mathbb{T}^d` =
{forward_lean}`UnitAddTorus d` the frequencies are the lattice points $`n \in \mathbb{Z}^d`, and the
*periodic Littlewood–Paley blocks* are the Fourier multipliers

$`(\Delta_j f)^n = \psi_j(n) \hat{f}(n)`

on $`L^2(\mathbb{T}^d)` ({forward}`TauCeti.UnitAddTorus.littlewoodPaleyBlock`). This is the periodic
counterpart of the decomposition of tempered distributions on $`\mathbb{R}^d` into the blocks
{name (scope := "TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley")}`TemperedDistribution.littlewoodPaleyBlock`,
with the Fourier transform replaced by Fourier series.

The blocks have the following properties.

* *Spectral localization.* $`\Delta_j f` has no Fourier coefficients outside the support of
  $`\psi_j`. Only finitely many lattice points lie in a ball, so $`\Delta_j f` is a trigonometric
  polynomial, with frequencies in a finite set depending only on $`j` and $`\varphi`
  ({forward}`TauCeti.UnitAddTorus.exists_finset_littlewoodPaleyBlock_eq_sum`).
* *Reconstruction.* The partial sums $`\sum_{j \le N} \Delta_j` are the Fourier multipliers with the
  low-pass symbols $`n \mapsto \varphi(2^{-N} n)`, and $`\sum_j \Delta_j f = f` in
  $`L^2(\mathbb{T}^d)` ({forward}`TauCeti.UnitAddTorus.tendsto_sum_littlewoodPaleyBlock`).
* *Almost orthogonality.* There is $`L`, depending only on $`\varphi`, with $`\Delta_j \Delta_k = 0`
  whenever $`|j - k| \ge L`; more generally the blocks $`\Delta_j` of $`\varphi` and $`\Delta'_k` of
  a second bump function $`\varphi'` satisfy $`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0` whenever
  $`j + L \le k`, for some $`L` depending on $`\varphi` and $`\varphi'`
  ({forward}`TauCeti.UnitAddTorus.exists_littlewoodPaleyBlock_comp_eq_zero`).
* *The $`L^2` square function.* By Parseval's identity,
  $`\sum_j \|\Delta_j f\|^2 = \sum_n \left(\sum_j \psi_j(n)^2\right) \|\hat{f}(n)\|^2`
  ({forward}`TauCeti.UnitAddTorus.hasSum_norm_sq_littlewoodPaleyBlock`), and the weight
  $`\sum_j \psi_j(n)^2` is bounded above and below by positive constants depending only on
  $`\varphi`. Hence the square function $`\left(\sum_j \|\Delta_j f\|^2\right)^{1/2}` is equivalent
  to $`\|f\|` on $`L^2(\mathbb{T}^d)`. The weight need not be identically $`1`, since the $`\psi_j`
  form a partition of unity rather than a partition of unity of squares.
* *Uniform $`L^p` bounds.* For $`1 \le p \le \infty`,
  $`\|\Delta_j f\|_p \le \|\mathcal{F}^- \psi_j\|_{L^1(\mathbb{R}^d)} \|f\|_p`
  ({forward}`TauCeti.UnitAddTorus.eLpNorm_littlewoodPaleyBlock_le`), the bound of the corresponding
  block on $`L^p(\mathbb{R}^d)`. The kernels $`\mathcal{F}^- \psi_j`, $`j \ge 1`, are
  $`L^1`-normalised dilates of one another, so the blocks are bounded on $`L^p` uniformly in $`j`
  ({forward}`TauCeti.UnitAddTorus.exists_eLpNorm_littlewoodPaleyBlock_le`), and the low-pass partial
  sums $`\sum_{j \le N} \Delta_j` uniformly in $`N`, by
  $`\|\mathcal{F}^- \varphi\|_{L^1(\mathbb{R}^d)}`
  ({forward}`TauCeti.UnitAddTorus.eLpNorm_sum_littlewoodPaleyBlock_range_le`).

As in Mathlib's {name}`UnitAddTorus.mFourierBasis`, $`L^2(\mathbb{T}^d)` is taken for the product of
the Haar probability measures on the circle factors.

## Main declarations

* {forward}`TauCeti.UnitAddTorus.littlewoodPaleySymbol`,
  {forward}`TauCeti.UnitAddTorus.littlewoodPaleyBlock`: the symbol $`n \mapsto \psi_j(n)` and the
  block $`\Delta_j`.
* {forward}`TauCeti.UnitAddTorus.mFourierCoeff_littlewoodPaleyBlock`:
  $`(\Delta_j f)^n = \psi_j(n) \hat{f}(n)`.
* {forward}`TauCeti.UnitAddTorus.isSelfAdjoint_littlewoodPaleyBlock`: the blocks are self-adjoint.
* {forward}`TauCeti.UnitAddTorus.exists_finset_littlewoodPaleyBlock_eq_sum`: the blocks are
  trigonometric polynomials of bounded degree.
* {forward}`TauCeti.UnitAddTorus.mFourierCoeff_sum_littlewoodPaleyBlock_range` and
  {forward}`TauCeti.UnitAddTorus.tendsto_sum_littlewoodPaleyBlock`: the low-pass partial sums and
  $`\sum_j \Delta_j f = f`.
* {forward}`TauCeti.UnitAddTorus.mFourierCoeff_sum_littlewoodPaleyBlock_range_eq_zero`: the low-pass
  partial sums are trigonometric polynomials.
* {forward}`TauCeti.UnitAddTorus.littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero`:
  blocks whose pieces have disjoint supports compose to zero, so
  {forward}`TauCeti.UnitAddTorus.exists_littlewoodPaleyBlock_comp_eq_zero`: almost orthogonality,
  and
  {forward}`TauCeti.UnitAddTorus.littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_le_two_mul`:
  with width two between the blocks of $`\varphi` and $`\varphi'` when the radius
  {name}`ContDiffBump.rOut` of $`\varphi` is at most twice the radius {name}`ContDiffBump.rIn` of
  $`\varphi'`;
  {forward (full := TauCeti.UnitAddTorus.littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le)}`littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le`:
  the single-family form $`\Delta_j \Delta_k = 0` for $`|j - k| \ge 2` when $`R \le 2r`.
* {forward}`TauCeti.UnitAddTorus.sum_littlewoodPaleyBlock_littlewoodPaleyBlock`: the blocks of
  nearby index reproduce $`\Delta_j`; when $`R \le 2r` the three blocks
  $`\Delta_{j-1}, \Delta_j, \Delta_{j+1}` suffice, by
  {name}`ContDiffBump.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul`.
* {forward}`TauCeti.UnitAddTorus.hasSum_norm_sq_littlewoodPaleyBlock`,
  {forward}`TauCeti.UnitAddTorus.summable_tsum_inhomogeneousLittlewoodPaley_sq_mul_norm_sq_mFourierCoeff`,
  {forward}`TauCeti.UnitAddTorus.exists_tsum_norm_sq_littlewoodPaleyBlock_le` and
  {forward}`TauCeti.UnitAddTorus.exists_norm_sq_le_mul_tsum_norm_sq_littlewoodPaleyBlock`: the
  $`L^2` square function.
* {forward}`TauCeti.UnitAddTorus.eLpNorm_littlewoodPaleyBlock_le`,
  {forward}`TauCeti.UnitAddTorus.exists_eLpNorm_littlewoodPaleyBlock_le` and
  {forward}`TauCeti.UnitAddTorus.eLpNorm_sum_littlewoodPaleyBlock_range_le`: the uniform $`L^p`
  bounds.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.2.
* L. Grafakos, _Classical Fourier Analysis_, third edition, Graduate Texts in Mathematics 249,
  Springer, 2014, Section 6.1 (Littlewood–Paley theory) and Section 4.3 (multipliers on the
  torus).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped lp ENNReal NNReal FourierTransform SchwartzMap

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- Mathlib's Fourier basis `mFourierBasis` lives on `L²` for the product of the Haar probability
-- measures on the circle factors, given by this instance; use it here so that the blocks act on
-- that same space.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

local notation "L²(" α ")" => Lp ℂ 2 (volume : Measure α)

variable (φ : ContDiffBump (0 : EuclideanSpace ℝ d))

/-! ### The blocks -/

/-- The symbol of the {lean}`j`-th periodic Littlewood–Paley block: the piece $`\psi_j` of the
inhomogeneous Littlewood–Paley partition built from {lean}`φ`, evaluated at the frequencies
$`n \in \mathbb{Z}^d`. -/
def littlewoodPaleySymbol (j : ℕ) : ℓ^∞(d → ℤ, ℂ) :=
  ⟨fun n ↦ (φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    simpa using φ.abs_inhomogeneousLittlewoodPaley_le_one j (latticePoint n)⟩⟩

@[simp]
theorem littlewoodPaleySymbol_apply (j : ℕ) (n : d → ℤ) :
    littlewoodPaleySymbol φ j n = (φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) :=
  (rfl)

/-- The symbol of every periodic Littlewood–Paley block is bounded by $`1`. -/
theorem norm_littlewoodPaleySymbol_le (j : ℕ) : ‖littlewoodPaleySymbol φ j‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun n ↦ by
    simpa using φ.abs_inhomogeneousLittlewoodPaley_le_one j (latticePoint n)

/-- The {lean}`j`-th *periodic Littlewood–Paley block* $`\Delta_j` on $`L^2(\mathbb{T}^d)`: the
Fourier multiplier multiplying the $`n`-th Fourier coefficient by $`\psi_j(n)`, where
$`\psi_0 = \varphi, \psi_1, \psi_2, \ldots` is the inhomogeneous Littlewood–Paley partition built
from {lean}`φ`. -/
def littlewoodPaleyBlock (j : ℕ) : L²(UnitAddTorus d) →L[ℂ] L²(UnitAddTorus d) :=
  fourierMultiplier (littlewoodPaleySymbol φ j)

/-- A periodic Littlewood–Paley block is the Fourier multiplier with symbol
{lean}`TauCeti.UnitAddTorus.littlewoodPaleySymbol φ j`. -/
theorem littlewoodPaleyBlock_eq_fourierMultiplier (j : ℕ) :
    littlewoodPaleyBlock φ j = fourierMultiplier (littlewoodPaleySymbol φ j) :=
  (rfl)

/-- The Fourier coefficients of a periodic Littlewood–Paley block:
$`(\Delta_j f)^n = \psi_j(n) \hat{f}(n)`. -/
@[simp]
theorem mFourierCoeff_littlewoodPaleyBlock (j : ℕ) (f : L²(UnitAddTorus d)) (n : d → ℤ) :
    mFourierCoeff (littlewoodPaleyBlock φ j f) n =
      φ.inhomogeneousLittlewoodPaley j (latticePoint n) * mFourierCoeff f n := by
  simp [littlewoodPaleyBlock_eq_fourierMultiplier]

/-- A periodic Littlewood–Paley block multiplies the Fourier mode $`e_n` by $`\psi_j(n)`. -/
@[simp]
theorem littlewoodPaleyBlock_mFourierLp (j : ℕ) (n : d → ℤ) :
    littlewoodPaleyBlock φ j (mFourierLp 2 n) =
      (φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) • mFourierLp 2 n := by
  simp [littlewoodPaleyBlock_eq_fourierMultiplier]

/-- Every periodic Littlewood–Paley block has operator norm at most $`1`. -/
theorem norm_littlewoodPaleyBlock_le (j : ℕ) : ‖littlewoodPaleyBlock φ j‖ ≤ 1 := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplier, norm_fourierMultiplier]
  exact norm_littlewoodPaleySymbol_le φ j

/-- The periodic Littlewood–Paley blocks are self-adjoint, since their symbols are real:
$`\langle \Delta_j a, b \rangle = \langle a, \Delta_j b \rangle`. -/
theorem isSelfAdjoint_littlewoodPaleyBlock (j : ℕ) : IsSelfAdjoint (littlewoodPaleyBlock φ j) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplier]
  exact isSelfAdjoint_fourierMultiplier <| lp.ext <| funext fun n ↦ by
    simp [lp.star_apply, littlewoodPaleySymbol_apply]

/-! ### Spectral localization -/

/-- $`\Delta_j f` has no Fourier coefficients at frequencies of norm at least
{lean}`2 ^ j * φ.rOut`. -/
theorem mFourierCoeff_littlewoodPaleyBlock_eq_zero_of_le_norm {j : ℕ} {n : d → ℤ}
    (hn : 2 ^ j * φ.rOut ≤ ‖latticePoint n‖) (f : L²(UnitAddTorus d)) :
    mFourierCoeff (littlewoodPaleyBlock φ j f) n = 0 := by
  simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hn]

/-- For every {lean}`j`, $`\Delta_{j+1} f` has no Fourier coefficients at frequencies of norm at
most {lean}`2 ^ j * φ.rIn`. -/
theorem mFourierCoeff_littlewoodPaleyBlock_succ_eq_zero_of_norm_le {j : ℕ} {n : d → ℤ}
    (hn : ‖latticePoint n‖ ≤ 2 ^ j * φ.rIn) (f : L²(UnitAddTorus d)) :
    mFourierCoeff (littlewoodPaleyBlock φ (j + 1) f) n = 0 := by
  simp [φ.inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le hn]

/-- *The blocks are trigonometric polynomials.* There is a finite set $`s` of frequencies, depending
only on {lean}`φ` and {lean}`j`, such that $`\Delta_j f = \sum_{n \in s} \psi_j(n) \hat{f}(n) e_n`
for every $`f`. -/
theorem exists_finset_littlewoodPaleyBlock_eq_sum (j : ℕ) :
    ∃ s : Finset (d → ℤ), ∀ f : L²(UnitAddTorus d),
      littlewoodPaleyBlock φ j f =
        ∑ n ∈ s, (φ.inhomogeneousLittlewoodPaley j (latticePoint n) * mFourierCoeff f n) •
          mFourierLp 2 n := by
  set s := (finite_setOf_norm_latticePoint_le (ι := d) (2 ^ j * φ.rOut)).toFinset
  refine ⟨s, fun f ↦ ?_⟩
  have h : HasSum (fun n ↦
      (φ.inhomogeneousLittlewoodPaley j (latticePoint n) * mFourierCoeff f n) • mFourierLp 2 n)
      (∑ n ∈ s, (φ.inhomogeneousLittlewoodPaley j (latticePoint n) * mFourierCoeff f n) •
        mFourierLp 2 n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      simp only [s, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
      simp [φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hn.le]
  rw [littlewoodPaleyBlock_eq_fourierMultiplier]
  exact (hasSum_fourierMultiplier _ f).unique (by simpa using h)

/-! ### Reconstruction -/

/-- The partial sums of the periodic Littlewood–Paley blocks are the low-pass multipliers:
$`(\sum_{j \le N} \Delta_j f)^n = \varphi(2^{-N} n) \hat{f}(n)`. -/
theorem mFourierCoeff_sum_littlewoodPaleyBlock_range (N : ℕ) (f : L²(UnitAddTorus d))
    (n : d → ℤ) :
    mFourierCoeff ((∑ j ∈ Finset.range (N + 1), littlewoodPaleyBlock φ j) f) n =
      φ (((2 : ℝ) ^ N)⁻¹ • latticePoint n) * mFourierCoeff f n := by
  simp only [littlewoodPaleyBlock_eq_fourierMultiplier, ← map_sum,
    mFourierCoeff_fourierMultiplier, FunLike.coe_sum, Finset.sum_apply, littlewoodPaleySymbol_apply]
  rw [← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]

/-- The low-pass truncation $`\sum_{k \le M} \Delta_k f` has no Fourier coefficients at frequencies
of norm greater than {lean}`2 ^ M * φ.rOut`. -/
theorem mFourierCoeff_sum_littlewoodPaleyBlock_range_eq_zero (M : ℕ) (f : L²(UnitAddTorus d)) :
    ∀ n ∉ (finite_setOf_norm_latticePoint_le (ι := d) (2 ^ M * φ.rOut)).toFinset,
      mFourierCoeff ((∑ k ∈ Finset.range (M + 1), littlewoodPaleyBlock φ k) f) n = 0 := by
  intro n hn
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
  rw [mFourierCoeff_sum_littlewoodPaleyBlock_range, φ.zero_of_le_dist, Complex.ofReal_zero,
    zero_mul]
  rw [dist_zero_right, norm_inv_smul_of_nonneg (by positivity), le_div_iff₀ (by positivity),
    mul_comm]
  exact hn.le

/-- *Littlewood–Paley reconstruction on the torus.* For every $`f \in L^2(\mathbb{T}^d)`, the
partial sums $`\sum_{j < N} \Delta_j f` converge to {lean}`f` in $`L^2(\mathbb{T}^d)`. -/
theorem tendsto_sum_littlewoodPaleyBlock (f : L²(UnitAddTorus d)) :
    Tendsto (fun N ↦ ∑ j ∈ Finset.range N, littlewoodPaleyBlock φ j f) atTop (𝓝 f) := by
  have hsum : ∀ N, ∑ j ∈ Finset.range N, littlewoodPaleyBlock φ j f =
      fourierMultiplier (∑ j ∈ Finset.range N, littlewoodPaleySymbol φ j) f := fun N ↦ by
    simp [littlewoodPaleyBlock_eq_fourierMultiplier, map_sum]
  have hbound : ∀ N, ‖∑ j ∈ Finset.range N, littlewoodPaleySymbol φ j‖ ≤ 1 := fun N ↦ by
    refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
    rcases N with _ | N
    · simp
    · simp only [FunLike.coe_sum, Finset.sum_apply, littlewoodPaleySymbol_apply,
        ← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (φ.nonneg)]
      exact φ.le_one
  simp_rw [hsum]
  simpa using tendsto_fourierMultiplier_apply (m₀ := 1) (Eventually.of_forall hbound)
    (fun n ↦ ((Complex.continuous_ofReal.tendsto 1).comp
        (φ.hasSum_inhomogeneousLittlewoodPaley (latticePoint n)).tendsto_sum_nat).congr fun N ↦ by
      rw [FunLike.coe_sum, Finset.sum_apply]
      simp) f

/-! ### Almost orthogonality -/

/-- *Disjoint pieces give orthogonal blocks.* If the piece $`\psi_j` of {lean}`φ` and the piece
$`\psi'_k` of {lean}`φ'` have disjoint supports, then
$`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0`, where $`\Delta_j` are the blocks of {lean}`φ` and
$`\Delta'_k` those of {lean}`φ'`. -/
theorem littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero
    (φ' : ContDiffBump (0 : EuclideanSpace ℝ d)) {j k : ℕ}
    (h : ∀ ξ, φ.inhomogeneousLittlewoodPaley j ξ * φ'.inhomogeneousLittlewoodPaley k ξ = 0) :
    littlewoodPaleyBlock φ j ∘L littlewoodPaleyBlock φ' k = 0 ∧
      littlewoodPaleyBlock φ' k ∘L littlewoodPaleyBlock φ j = 0 := by
  have hsym : littlewoodPaleySymbol φ j * littlewoodPaleySymbol φ' k = 0 := by
    ext n
    simp [← Complex.ofReal_mul, h]
  simp only [littlewoodPaleyBlock_eq_fourierMultiplier, ← ContinuousLinearMap.mul_def, ← map_mul,
    hsym, mul_comm (littlewoodPaleySymbol φ' k), map_zero, and_self]

/-- *Almost orthogonality.* For two bump functions {lean}`φ` and {lean}`φ'` there is $`L` with
$`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0` whenever $`j + L \le k`, where $`\Delta_j` are the
blocks of {lean}`φ` and $`\Delta'_k` those of {lean}`φ'`. For $`\varphi' = \varphi` this is the
almost orthogonality of a single family of blocks. -/
theorem exists_littlewoodPaleyBlock_comp_eq_zero (φ' : ContDiffBump (0 : EuclideanSpace ℝ d)) :
    ∃ L : ℕ, ∀ j k : ℕ, j + L ≤ k →
      littlewoodPaleyBlock φ j ∘L littlewoodPaleyBlock φ' k = 0 ∧
        littlewoodPaleyBlock φ' k ∘L littlewoodPaleyBlock φ j = 0 :=
  let ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ'
  ⟨L, fun j k hjk ↦
    littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ' (hL j k hjk)⟩

/-- *Almost orthogonality with width two.* If the radius {name}`ContDiffBump.rOut` of $`\varphi` is
at most twice the radius {name}`ContDiffBump.rIn` of $`\varphi'`, then
$`\Delta_j \Delta'_k = \Delta'_k \Delta_j = 0` whenever $`j + 2 \le k`, where $`\Delta_j` are the
blocks of {lean}`φ` and $`\Delta'_k` those of {lean}`φ'`. -/
theorem littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_le_two_mul
    (φ' : ContDiffBump (0 : EuclideanSpace ℝ d)) (h : φ.rOut ≤ 2 * φ'.rIn) {j k : ℕ}
    (hjk : j + 2 ≤ k) :
    littlewoodPaleyBlock φ j ∘L littlewoodPaleyBlock φ' k = 0 ∧
      littlewoodPaleyBlock φ' k ∘L littlewoodPaleyBlock φ j = 0 :=
  littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ'
    (φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_le_two_mul φ' h hjk)

/-- *Almost orthogonality of a single family of blocks with width two.* If the radius
{name}`ContDiffBump.rOut` of $`\varphi` is at most twice its radius {name}`ContDiffBump.rIn`, as for
a bump function equal to $`1` on the ball of radius $`1` and supported in the ball of radius $`2`,
then $`\Delta_j \Delta_k = 0` whenever $`|j - k| \ge 2`. -/
theorem littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_add_two_le_or_add_two_le
    (hφ : φ.rOut ≤ 2 * φ.rIn) {j k : ℕ} (hjk : j + 2 ≤ k ∨ k + 2 ≤ j) :
    littlewoodPaleyBlock φ j ∘L littlewoodPaleyBlock φ k = 0 :=
  (littlewoodPaleyBlock_comp_littlewoodPaleyBlock_eq_zero_of_mul_eq_zero φ φ
    (φ.inhomogeneousLittlewoodPaley_mul_eq_zero_of_add_two_le_or_add_two_le hφ hjk)).1

/-- *The blocks of nearby index reproduce $`\Delta_j`.* If $`\psi_j \psi_k = 0` whenever
$`j + L \le k`, then $`\sum_{k \in [j + 1 - L, j + L)} \Delta_k \Delta_j f = \Delta_j f`. -/
theorem sum_littlewoodPaleyBlock_littlewoodPaleyBlock
    {L : ℕ} (hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : EuclideanSpace ℝ d,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0)
    (j : ℕ) (f : L²(UnitAddTorus d)) :
    ∑ k ∈ Finset.Ico (j + 1 - L) (j + L), littlewoodPaleyBlock φ k (littlewoodPaleyBlock φ j f) =
      littlewoodPaleyBlock φ j f := by
  have hsym : (∑ k ∈ Finset.Ico (j + 1 - L) (j + L), littlewoodPaleySymbol φ k) *
      littlewoodPaleySymbol φ j = littlewoodPaleySymbol φ j := by
    ext n
    simp only [FunLike.coe_mul, Pi.mul_apply, FunLike.coe_sum, Finset.sum_apply,
      littlewoodPaleySymbol_apply, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      ← φ.enlargedLittlewoodPaley_apply,
      φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]
  conv_rhs => rw [littlewoodPaleyBlock_eq_fourierMultiplier, ← hsym, map_mul, map_sum]
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, littlewoodPaleyBlock_eq_fourierMultiplier]

/-! ### The $`L^2` square function -/

/-- *The $`L^2` square function on the torus.* The squared norms of the periodic Littlewood–Paley
blocks of {lean}`f` sum to $`\sum_n \left(\sum_j \psi_j(n)^2\right) \|\hat{f}(n)\|^2`. -/
theorem hasSum_norm_sq_littlewoodPaleyBlock (f : L²(UnitAddTorus d)) :
    HasSum (fun j ↦ ‖littlewoodPaleyBlock φ j f‖ ^ 2)
      (∑' n, (∑' j, φ.inhomogeneousLittlewoodPaley j (latticePoint n) ^ 2) *
        ‖mFourierCoeff f n‖ ^ 2) := by
  obtain ⟨L, hL⟩ := φ.exists_sum_sq_inhomogeneousLittlewoodPaley_le
  set b : ℕ → (d → ℤ) → ℝ := fun j n ↦
    φ.inhomogeneousLittlewoodPaley j (latticePoint n) ^ 2 * ‖mFourierCoeff f n‖ ^ 2
  have hb0 : 0 ≤ Function.uncurry b := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hparseval := hasSum_norm_sq_mFourierCoeff f
  -- Parseval's identity for each block.
  have hrow : ∀ j, HasSum (b j) (‖littlewoodPaleyBlock φ j f‖ ^ 2) := fun j ↦ by
    simpa [b, mul_pow] using hasSum_norm_sq_mFourierCoeff (littlewoodPaleyBlock φ j f)
  -- The partial sums over the blocks are bounded by `L ‖f‖²`.
  have hcol : Summable fun j ↦ ‖littlewoodPaleyBlock φ j f‖ ^ 2 := by
    refine summable_of_sum_le (c := L * ‖f‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
    rw [← hparseval.tsum_eq, ← tsum_mul_left]
    calc ∑ j ∈ s, ‖littlewoodPaleyBlock φ j f‖ ^ 2 = ∑ j ∈ s, ∑' n, b j n :=
          Finset.sum_congr rfl fun j _ ↦ (hrow j).tsum_eq.symm
      _ = ∑' n, ∑ j ∈ s, b j n := (Summable.tsum_finsetSum fun j _ ↦ (hrow j).summable).symm
      _ ≤ ∑' n, (L : ℝ) * ‖mFourierCoeff f n‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            (summable_sum fun j _ ↦ (hrow j).summable) (hparseval.summable.mul_left _)
          simp only [b, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hL s _) (sq_nonneg _)
  have hprod : Summable (Function.uncurry b) :=
    (summable_prod_of_nonneg hb0).2 ⟨fun j ↦ (hrow j).summable,
      hcol.congr fun j ↦ (hrow j).tsum_eq.symm⟩
  have hswap := Summable.tsum_comm' hprod (fun j ↦ (hrow j).summable) fun n ↦
    hprod.prod_symm.prod_factor n
  convert hcol.hasSum using 1
  simp_rw [← tsum_mul_right]
  exact hswap.trans (tsum_congr fun j ↦ (hrow j).tsum_eq)

/-- The frequency series $`\sum_n \left(\sum_j \psi_j(n)^2\right) \|\hat{f}(n)\|^2` of the $`L^2`
square function converges: its weight is bounded uniformly in $`n`. -/
theorem summable_tsum_inhomogeneousLittlewoodPaley_sq_mul_norm_sq_mFourierCoeff
    (f : L²(UnitAddTorus d)) :
    Summable fun n ↦ (∑' j, φ.inhomogeneousLittlewoodPaley j (latticePoint n) ^ 2) *
      ‖mFourierCoeff f n‖ ^ 2 := by
  obtain ⟨L, hL⟩ := φ.exists_tsum_inhomogeneousLittlewoodPaley_sq_le
  exact ((hasSum_norm_sq_mFourierCoeff f).summable.mul_left (L : ℝ)).of_nonneg_of_le
    (fun n ↦ mul_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    fun n ↦ mul_le_mul_of_nonneg_right (hL _) (sq_nonneg _)

/-- *The $`L^2` square function is bounded.* There is $`C`, depending only on {lean}`φ`, with
$`\sum_j \|\Delta_j f\|^2 \le C \|f\|^2` for every $`f \in L^2(\mathbb{T}^d)`. -/
theorem exists_tsum_norm_sq_littlewoodPaleyBlock_le :
    ∃ C : ℝ, ∀ f : L²(UnitAddTorus d),
      ∑' j, ‖littlewoodPaleyBlock φ j f‖ ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨L, hL⟩ := φ.exists_tsum_inhomogeneousLittlewoodPaley_sq_le
  refine ⟨L, fun f ↦ ?_⟩
  have hparseval := hasSum_norm_sq_mFourierCoeff f
  rw [(hasSum_norm_sq_littlewoodPaleyBlock φ f).tsum_eq, ← hparseval.tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hL _) (sq_nonneg _))
    (summable_tsum_inhomogeneousLittlewoodPaley_sq_mul_norm_sq_mFourierCoeff φ f)
    (hparseval.summable.mul_left _)

/-- *The $`L^2` square function is bounded below.* There is $`C`, depending only on {lean}`φ`, with
$`\|f\|^2 \le C \sum_j \|\Delta_j f\|^2` for every $`f \in L^2(\mathbb{T}^d)`. -/
theorem exists_norm_sq_le_mul_tsum_norm_sq_littlewoodPaleyBlock :
    ∃ C : ℝ, ∀ f : L²(UnitAddTorus d),
      ‖f‖ ^ 2 ≤ C * ∑' j, ‖littlewoodPaleyBlock φ j f‖ ^ 2 := by
  obtain ⟨L, -, hL⟩ := φ.exists_one_le_mul_sum_sq_inhomogeneousLittlewoodPaley
  refine ⟨L, fun f ↦ ?_⟩
  have hparseval := hasSum_norm_sq_mFourierCoeff f
  rw [(hasSum_norm_sq_littlewoodPaleyBlock φ f).tsum_eq, ← hparseval.tsum_eq, ← tsum_mul_left]
  -- At each frequency `n`, the weight `∑ⱼ ψⱼ(n)²` is at least `1 / L`.
  have hw : ∀ n, 1 ≤ L * ∑' j, φ.inhomogeneousLittlewoodPaley j (latticePoint n) ^ 2 := fun n ↦ by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (‖latticePoint n‖ / φ.rIn) (one_lt_two (α := ℝ))
    refine (hL N _ ((div_lt_iff₀ φ.rIn_pos).1 hN).le).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((φ.summable_inhomogeneousLittlewoodPaley_sq _).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg L)
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hparseval.summable ?_
  · calc ‖mFourierCoeff f n‖ ^ 2 ≤ (L * ∑' j, φ.inhomogeneousLittlewoodPaley j
          (latticePoint n) ^ 2) * ‖mFourierCoeff f n‖ ^ 2 :=
          le_mul_of_one_le_left (sq_nonneg _) (hw n)
      _ = L * ((∑' j, φ.inhomogeneousLittlewoodPaley j (latticePoint n) ^ 2) *
          ‖mFourierCoeff f n‖ ^ 2) := mul_assoc _ _ _
  · exact (summable_tsum_inhomogeneousLittlewoodPaley_sq_mul_norm_sq_mFourierCoeff φ f).mul_left _

/-! ### $`L^p` bounds -/

/-- *The $`L^p` bound for a periodic Littlewood–Paley block.* For $`1 \le p \le \infty` and
$`f \in L^2(\mathbb{T}^d)`,
$`\|\Delta_j f\|_p \le \|\mathcal{F}^- \psi_j\|_{L^1(\mathbb{R}^d)} \|f\|_p`, the bound of the
corresponding block on $`L^p(\mathbb{R}^d)`. -/
theorem eLpNorm_littlewoodPaleyBlock_le (j : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : L²(UnitAddTorus d)) :
    eLpNorm (littlewoodPaleyBlock φ j f) p volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ.inhomogeneousLittlewoodPaley j ξ : ℂ)) x‖) *
        eLpNorm f p volume := by
  have h := eLpNorm_fourierMultiplier_le (φ.inhomogeneousLittlewoodPaleySchwartz j)
    (m := littlewoodPaleySymbol φ j) (fun n ↦ by simp) hp f
  rwa [φ.coe_inhomogeneousLittlewoodPaleySchwartz] at h

/-- *The periodic Littlewood–Paley blocks are bounded on $`L^p` uniformly in $`j`.* There is $`C`,
depending only on {lean}`φ`, with $`\|\Delta_j f\|_p \le C \|f\|_p` for every $`j`, every
$`1 \le p \le \infty` and every $`f \in L^2(\mathbb{T}^d)`. The kernels $`\mathcal{F}^- \psi_j`,
$`j \ge 1`, are $`L^1`-normalised dilates of $`\mathcal{F}^- \psi_1`. -/
theorem exists_eLpNorm_littlewoodPaleyBlock_le :
    ∃ C : ℝ≥0, ∀ (j : ℕ) {p : ℝ≥0∞}, 1 ≤ p → ∀ f : L²(UnitAddTorus d),
      eLpNorm (littlewoodPaleyBlock φ j f) p volume ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := φ.exists_integral_norm_pow_mul_norm_fourierInv_inhomogeneousLittlewoodPaley_le 0
  refine ⟨C, fun j p hp f ↦ (eLpNorm_littlewoodPaleyBlock_le φ j hp f).trans ?_⟩
  gcongr
  exact (ENNReal.ofReal_le_ofReal (by simpa using hC j)).trans_eq ENNReal.ofReal_coe_nnreal

/-- *The periodic low-pass truncations are bounded on $`L^p` uniformly in {lean}`N`.* For
$`1 \le p \le \infty` and $`f \in L^2(\mathbb{T}^d)`, the truncation
$`S_N f = \sum_{j \le N} \Delta_j f` satisfies
$`\|S_N f\|_p \le \|\mathcal{F}^- \varphi\|_{L^1(\mathbb{R}^d)} \|f\|_p`. The truncation is the
multiplier with symbol $`\varphi (2^{-N} \cdot)`, whose kernel is an $`L^1`-normalised dilate of
$`\mathcal{F}^- \varphi`. -/
theorem eLpNorm_sum_littlewoodPaleyBlock_range_le (N : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : L²(UnitAddTorus d)) :
    eLpNorm ((∑ j ∈ Finset.range (N + 1), littlewoodPaleyBlock φ j) f) p volume ≤
      ENNReal.ofReal (∫ x, ‖𝓕⁻ (fun ξ ↦ (φ ξ : ℂ)) x‖) * eLpNorm f p volume := by
  have hc : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := by positivity
  -- The symbol `φ (2^{-N} ·) = ∑_{j ≤ N} ψⱼ` is a sum of the Schwartz pieces of the partition.
  set σ : 𝓢(EuclideanSpace ℝ d, ℂ) :=
    ∑ j ∈ Finset.range (N + 1), φ.inhomogeneousLittlewoodPaleySchwartz j
  have hσ : (σ : EuclideanSpace ℝ d → ℂ) = fun ξ ↦ (φ (((2 : ℝ) ^ N)⁻¹ • ξ) : ℂ) := by
    ext ξ
    simp [σ, ← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]
  have h := eLpNorm_fourierMultiplier_le σ
    (m := ∑ j ∈ Finset.range (N + 1), littlewoodPaleySymbol φ j) (fun n ↦ by
      rw [hσ, FunLike.coe_sum, Finset.sum_apply]
      simp [← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range]) hp f
  rw [hσ, TauCeti.integral_norm_fourierInv_comp_smul (fun ξ ↦ (φ ξ : ℂ)) hc] at h
  simpa only [littlewoodPaleyBlock_eq_fourierMultiplier, map_sum] using h

end TauCeti.UnitAddTorus
