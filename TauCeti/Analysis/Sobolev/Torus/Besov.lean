/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus
public import TauCeti.Analysis.Sobolev.Torus.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import scripts.DocRoles

set_option doc.verso true

/-!
# Periodic Bessel-potential spaces between periodic Besov spaces

On the torus $`\mathbb{T}^d` ({forward_lean}`UnitAddTorus d`) the Bessel potential $`J^s` of order
$`s : \mathbb{R}` multiplies the Fourier coefficients by
$`\langle n\rangle^s = (1 + \|n\|^2)^{s/2}`. For $`1 \le p \le \infty`, a formal Fourier series
$`c : \mathbb{Z}^d \to \mathbb{C}` lies in the *periodic Bessel-potential space*
$`H^{s,p}(\mathbb{T}^d)` ({name}`TauCeti.UnitAddTorus.MemSobolev` $`s` $`p` $`c`) when $`J^s c` is
the Fourier series of a function in $`L^p(\mathbb{T}^d)`: some $`f \in L^p(\mathbb{T}^d)` has
$`\hat{f}(n) = \langle n\rangle^s c(n)` for every $`n`. At $`s = 0` these are the coefficient
sequences of the functions in $`L^p(\mathbb{T}^d)`
({name}`TauCeti.UnitAddTorus.memSobolev_zero_iff`). The predicate and its linear structure are in
{module}`TauCeti.Analysis.Sobolev.Torus.Basic`.

This file proves that $`H^{s,p}(\mathbb{T}^d)` lies between two periodic Besov spaces with the same
smoothness and integrability,

$`B^s_{p,1}(\mathbb{T}^d) \subseteq H^{s,p}(\mathbb{T}^d) \subseteq B^s_{p,\infty}(\mathbb{T}^d)`,

for every bump function $`\varphi` defining the blocks $`\Delta_j` of
{name}`TauCeti.UnitAddTorus.MemBesov`, every $`s : \mathbb{R}` and every $`1 \le p \le \infty`, with
norm bounds. This is the periodic counterpart of
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.Besov")}`TemperedDistribution.MemBesov.memSobolev`
and
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.Besov")}`TemperedDistribution.MemSobolev.memBesov`
on $`\mathbb{R}^d`.

## The argument

Both inclusions rest on the localized estimate
$`\|J^s \Delta_j c\|_p \le C 2^{js} \|\Delta_j c\|_p`, with $`C` independent of $`j`, $`p` and $`c`.
On the support of the piece $`\psi_j` the symbol $`\langle\xi\rangle^s` agrees with a Schwartz
function $`\sigma_j` whose kernel has $`\|\mathcal{F}^- \sigma_j\|_{L^1(\mathbb{R}^d)} \le C 2^{js}`
({name}`ContDiffBump.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul`), and the
Fourier multiplier on $`\mathbb{T}^d` with the symbol $`\sigma_j` sampled on $`\mathbb{Z}^d` is
bounded on $`L^p(\mathbb{T}^d)` by $`\|\mathcal{F}^- \sigma_j\|_{L^1(\mathbb{R}^d)}`
({name}`TauCeti.UnitAddTorus.eLpNorm_tsum_mul_mFourierCoeff_mul_mFourier_le`).

* If $`\hat{f} = \langle\cdot\rangle^s c` with $`f \in L^p(\mathbb{T}^d)`, then $`\Delta_j c` is the
  multiplier with the symbol $`\langle\cdot\rangle^{-s}`, localized to the piece $`\psi_j`, applied
  to the block $`\Delta_j \hat{f}`. The blocks are bounded on $`L^p(\mathbb{T}^d)` uniformly in $`j`
  ({name}`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le`), so
  $`2^{js} \|\Delta_j c\|_p \le C \|f\|_p` for every $`j`: this is
  $`c \in B^s_{p,\infty}(\mathbb{T}^d)`.
* If the weighted block norms $`2^{js} \|\Delta_j c\|_p` are summable, then by the localized
  estimate the trigonometric polynomials $`g_j = J^s \Delta_j c` are summable in
  $`L^p(\mathbb{T}^d)`, which is complete. Every Fourier coefficient is a continuous functional on
  $`L^p(\mathbb{T}^d)`, so the sum $`f = \sum_j g_j` has
  $`\hat{f}(n) = \sum_j \psi_j(n) \langle n\rangle^s c(n) = \langle n\rangle^s c(n)`, since the
  pieces $`\psi_j` sum to one: this is $`c \in H^{s,p}(\mathbb{T}^d)`.

Composing the two inclusions with the strict monotonicity of the Besov scale shows that
$`H^{s,p}(\mathbb{T}^d)` decreases in $`s` ({forward}`TauCeti.UnitAddTorus.MemSobolev.of_le`).

At $`p = q = 2` the two inclusions close up: $`B^s_{2,2}(\mathbb{T}^d) = H^{s,2}(\mathbb{T}^d)`,
with equivalent norms. By Parseval's identity for each block, the squared Besov norm is the
frequency series

$`\sum_j (2^{js} \|\Delta_j c\|_2)^2 = \sum_n \left(\sum_j (2^{js} \psi_j(n))^2\right) \|c(n)\|^2`,

and on the support of $`\psi_j` the dyadic weight $`2^{js}` is comparable to the Bessel weight
$`(1 + \|n\|^2)^{s/2}`, while the squares $`\psi_j(n)^2` sum to a quantity bounded above and below.
So the weight $`\sum_j (2^{js} \psi_j(n))^2` is comparable to $`((1 + \|n\|^2)^{s/2})^2`
({name}`ContDiffBump.exists_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq_le`,
{name}`ContDiffBump.exists_one_add_norm_sq_rpow_sq_le_mul_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq`),
and the frequency series is comparable to $`\sum_n ((1 + \|n\|^2)^{s/2})^2 \|c(n)\|^2`, which is
$`\|J^s c\|_2^2` by Parseval's identity in $`H^{s,2}(\mathbb{T}^d)`
({name}`TauCeti.UnitAddTorus.hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq`). This is the periodic
counterpart of
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.Besov")}`TemperedDistribution.memBesov_two_two_iff_memSobolev`
on $`\mathbb{R}^d`.

As in {name}`TauCeti.UnitAddTorus.MemBesov`, $`L^p(\mathbb{T}^d)` is taken for the product of the
Haar probability measures on the circle factors.

## Main declarations

* {forward}`TauCeti.UnitAddTorus.memSobolev_of_finite_support`: the trigonometric polynomials lie in
  $`H^{s,p}(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq`
  and {forward}`TauCeti.UnitAddTorus.MemSobolev.memBesov`:
  $`H^{s,p}(\mathbb{T}^d) \subseteq B^s_{p,\infty}(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov` and
  {forward}`TauCeti.UnitAddTorus.MemBesov.memSobolev`:
  $`B^s_{p,1}(\mathbb{T}^d) \subseteq H^{s,p}(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.MemSobolev.of_le`:
  $`H^{s,p}(\mathbb{T}^d) \subseteq H^{s',p}(\mathbb{T}^d)` for $`s' \le s`.
* {forward}`TauCeti.UnitAddTorus.tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp` and
  {forward}`TauCeti.UnitAddTorus.summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff`: the weighted
  $`L^2` square function as a frequency series.
* {forward}`TauCeti.UnitAddTorus.memBesov_two_two_iff_memSobolev`:
  $`B^s_{2,2}(\mathbb{T}^d) = H^{s,2}(\mathbb{T}^d)`, with the norm bounds
  {forward}`TauCeti.UnitAddTorus.exists_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq`
  and
  {forward (full := TauCeti.UnitAddTorus.exists_norm_sq_le_mul_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_of_mFourierCoeff_eq)}`exists_norm_sq_le_mul_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_of_mFourierCoeff_eq`.

## References

* H.-J. Schmeisser and H. Triebel, _Topics in Fourier Analysis and Function Spaces_, Wiley, 1987,
  Chapter 3 (the periodic Besov and Bessel-potential spaces).
* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Theorem 6.2.4 (the inclusions
  on $`\mathbb{R}^d`, whose proof is followed here).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Littlewood–Paley blocks and `H^{s,p}(𝕋ᵈ)` live on `Lᵖ` for the product of the Haar
-- probability measures on the circle factors, given by this instance.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

variable {s : ℝ} {p : ℝ≥0∞} {c : (d → ℤ) → ℂ} {φ : ContDiffBump (0 : EuclideanSpace ℝ d)}

/-! ### $`H^{s,p}(\mathbb{T}^d) \subseteq B^s_{p,\infty}(\mathbb{T}^d)` -/

variable (φ) in
/-- *$`H^{s,p}(\mathbb{T}^d) \subseteq B^s_{p,\infty}(\mathbb{T}^d)`, quantitatively.* There is
$`C \ge 0`, depending only on {lean}`φ` and {lean}`s`, such that for every $`1 \le p \le \infty`: if
the Fourier coefficients of $`f \in L^p(\mathbb{T}^d)` are $`\hat{f}(n) = (1 + \|n\|^2)^{s/2} c(n)`,
then $`2^{js} \|\Delta_j c\|_p \le C \|f\|_p` for every $`j`. -/
theorem exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ)
      (f : Lp ℂ p (volume : Measure (UnitAddTorus d))),
      (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) →
      ∀ j : ℕ, 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖ ≤ C * ‖f‖ := by
  obtain ⟨C₁, hC₁, hblock⟩ := exists_norm_littlewoodPaleyBlockLp_mFourierCoeff_le φ
  obtain ⟨C₂, hC₂⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul (-s)
  choose σ hσ hσC using hC₂
  refine ⟨max C₂ 0 * C₁, by positivity, fun p _ c f hf j ↦ ?_⟩
  -- `Δⱼ c` is the multiplier with the symbol `σⱼ`, equal to `⟨ξ⟩^{-s}` near the support of `ψⱼ`,
  -- applied to the block `Δⱼ f̂`.
  have h := norm_littlewoodPaleyBlockLp_le_of_mul_eq (c := c) (σ j) j
    (littlewoodPaleyBlockLp φ p j (mFourierCoeff f)) fun n ↦ by
      -- The Bessel weights of orders `-s` and `s` are inverse to each other.
      have hw : (((1 + ‖latticePoint n‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ) *
          (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), neg_div, neg_add_cancel,
          Real.rpow_zero, Complex.ofReal_one]
      rw [mFourierCoeff_littlewoodPaleyBlockLp, hf n, ← mul_assoc, hσ j]
      linear_combination (-(φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) * c n) * hw
  -- `2^{js} 2^{-js} = 1`.
  have h2 : (2 : ℝ) ^ (s * j) * ((2 : ℝ) ^ j) ^ (-s) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    simp [mul_comm]
  calc 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖
      ≤ 2 ^ (s * j) * ((max C₂ 0 * ((2 : ℝ) ^ j) ^ (-s)) * (C₁ * ‖f‖)) := by
        gcongr
        refine h.trans ?_
        gcongr
        · exact (hσC j).trans (by gcongr; exact le_max_left _ _)
        · exact hblock p j f
    _ = max C₂ 0 * C₁ * ‖f‖ := by
        linear_combination (max C₂ 0 * C₁ * ‖f‖) * h2

/-- *$`H^{s,p}(\mathbb{T}^d) \subseteq B^s_{p,\infty}(\mathbb{T}^d)`.* -/
theorem MemSobolev.memBesov [Fact (1 ≤ p)] (hc : MemSobolev s p c)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) : MemBesov φ s p ∞ c := by
  obtain ⟨C, -, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq φ s
  obtain ⟨f, hf⟩ := memSobolev_def.1 hc
  refine memBesov_def.2 (memℓp_infty_iff.2 ⟨C * ‖f‖, ?_⟩)
  rintro _ ⟨j, rfl⟩
  dsimp only
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC p c f hf j

/-! ### $`B^s_{p,1}(\mathbb{T}^d) \subseteq H^{s,p}(\mathbb{T}^d)` -/

variable (φ) in
/-- *$`B^s_{p,1}(\mathbb{T}^d) \subseteq H^{s,p}(\mathbb{T}^d)`, quantitatively.* There is
$`C \ge 0`, depending only on {lean}`φ` and {lean}`s`, such that for every $`1 \le p \le \infty` and
every $`c \in B^s_{p,1}(\mathbb{T}^d)` some $`f \in L^p(\mathbb{T}^d)` has the Fourier coefficients
$`\hat{f}(n) = (1 + \|n\|^2)^{s/2} c(n)` and

$`\|f\|_p \le C \sum_j 2^{js} \|\Delta_j c\|_p`. -/
theorem exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ), MemBesov φ s p 1 c →
      ∃ f : Lp ℂ p (volume : Measure (UnitAddTorus d)),
        (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) ∧
          ‖f‖ ≤ C * ∑' j : ℕ, 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖ := by
  obtain ⟨C, hC⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul s
  choose σ hσ hσC using hC
  refine ⟨max C 0, le_max_right _ _, fun p _ c hc ↦ ?_⟩
  -- The pieces `gⱼ = J^s Δⱼ c`, the blocks of `σⱼ c`.
  set g : ℕ → Lp ℂ p (volume : Measure (UnitAddTorus d)) := fun j ↦
    littlewoodPaleyBlockLp φ p j (fun n ↦ σ j (latticePoint n) * c n)
  have h2 (j : ℕ) : ((2 : ℝ) ^ j) ^ s = 2 ^ (s * j) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
  have hg (j : ℕ) : ‖g j‖ ≤ max C 0 * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖) := by
    refine (norm_littlewoodPaleyBlockLp_le_of_mul_eq (σ j) j (littlewoodPaleyBlockLp φ p j c)
      fun n ↦ by rw [mFourierCoeff_littlewoodPaleyBlockLp]; ring).trans ?_
    rw [← mul_assoc]
    gcongr
    exact (hσC j).trans (by rw [h2]; gcongr; exact le_max_left _ _)
  have hsum : Summable fun j : ℕ ↦ 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖ := by
    have h := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).1 (memBesov_def.1 hc)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    exact h.congr fun j ↦ Real.norm_of_nonneg (by positivity)
  refine ⟨∑' j, g j, fun n ↦ ?_, tsum_of_norm_bounded (hsum.hasSum.mul_left (max C 0)) hg⟩
  -- The coefficients of `∑ⱼ gⱼ` are `∑ⱼ ψⱼ(n) ⟨n⟩^s c(n) = ⟨n⟩^s c(n)`.
  have hψ : HasSum (fun j ↦ (φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ)) 1 := by
    have h := Complex.hasSum_ofReal.2 (φ.hasSum_inhomogeneousLittlewoodPaley (latticePoint n))
    rwa [Complex.ofReal_one] at h
  rw [← mFourierCoeffCLM_apply,
    (mFourierCoeffCLM p n).map_tsum (Summable.of_norm_bounded (hsum.mul_left (max C 0)) hg)]
  refine ((hψ.mul_left ((((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n)).congr_fun
    fun j ↦ ?_).tsum_eq.trans (mul_one _)
  simp only [g, mFourierCoeffCLM_apply, mFourierCoeff_littlewoodPaleyBlockLp]
  linear_combination (c n) * hσ j (latticePoint n)

/-- *$`B^s_{p,1}(\mathbb{T}^d) \subseteq H^{s,p}(\mathbb{T}^d)`.* -/
theorem MemBesov.memSobolev [Fact (1 ≤ p)] (hc : MemBesov φ s p 1 c) : MemSobolev s p c := by
  obtain ⟨C, -, hC⟩ := exists_mFourierCoeff_eq_and_norm_le_tsum_of_memBesov φ s
  obtain ⟨f, hf, -⟩ := hC p c hc
  exact memSobolev_def.2 ⟨f, hf⟩

/-! ### Consequences -/

/-- *Trigonometric polynomials lie in every periodic Bessel-potential space.* -/
theorem memSobolev_of_finite_support [Fact (1 ≤ p)] (hc : (Function.support c).Finite) :
    MemSobolev s p c :=
  (memBesov_of_finite_support (φ := (default : ContDiffBump (0 : EuclideanSpace ℝ d)))
    (q := 1) hc).memSobolev

/-- *Monotonicity of the periodic Bessel-potential scale.*
$`H^{s,p}(\mathbb{T}^d) \subseteq H^{s',p}(\mathbb{T}^d)` for $`s' \le s`: for $`s' < s` this is
$`H^{s,p} \subseteq B^s_{p,\infty} \subseteq B^{s'}_{p,1} \subseteq H^{s',p}`. -/
theorem MemSobolev.of_le [Fact (1 ≤ p)] (hc : MemSobolev s p c) {s' : ℝ} (hs : s' ≤ s) :
    MemSobolev s' p c := by
  rcases hs.eq_or_lt with rfl | hs
  · exact hc
  · exact ((hc.memBesov default).of_lt hs one_ne_zero).memSobolev

/-! ### $`B^s_{2,2}(\mathbb{T}^d) = H^{s,2}(\mathbb{T}^d)` -/

/-- $`(2^j)^s = 2^{sj}`, converting the dyadic weights of the bump-function lemmas into those of the
periodic Besov spaces. -/
private theorem two_pow_rpow_eq (s : ℝ) (j : ℕ) : ((2 : ℝ) ^ j) ^ s = 2 ^ (s * j) := by
  rw [mul_comm, Real.rpow_natCast_mul zero_le_two]

/-- Both forms of the weighted $`L^2` square function: the series converge together, and their sums
agree. -/
private theorem summable_iff_and_tsum_eq :
    ((Summable fun j : ℕ ↦ (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2) ↔
      Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2) ∧
    ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 =
      ∑' n, (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 := by
  set b : ℕ → (d → ℤ) → ℝ := fun j n ↦
    (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2 * ‖c n‖ ^ 2
  have hb0 : 0 ≤ Function.uncurry b := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Parseval's identity for each block gives the sums over the frequencies `n`.
  have hrow (j : ℕ) : HasSum (b j) ((2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2) := by
    have h := (hasSum_norm_sq_littlewoodPaleyBlockLp (φ := φ) j c).mul_left
      (((2 : ℝ) ^ (s * j)) ^ 2)
    rw [← mul_pow] at h
    exact h.congr_fun fun n ↦ by ring
  -- Only finitely many blocks meet each frequency, so the sums over `j` converge.
  have hcol (n : d → ℤ) : HasSum (fun j ↦ b j n) ((∑' j : ℕ, (2 ^ (s * j) *
      φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2) * ‖c n‖ ^ 2) := by
    have h := φ.summable_rpow_mul_inhomogeneousLittlewoodPaley_sq s (latticePoint n)
    simp only [two_pow_rpow_eq] at h
    exact h.hasSum.mul_right _
  have hrows : Summable (Function.uncurry b) ↔
      Summable fun j : ℕ ↦ (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 := by
    rw [summable_prod_of_nonneg hb0]
    simp only [Function.uncurry_apply_pair, fun j ↦ (hrow j).tsum_eq]
    exact ⟨And.right, fun h ↦ ⟨fun j ↦ (hrow j).summable, h⟩⟩
  have hcols : Summable (Function.uncurry b) ↔ Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) *
      φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 := by
    rw [← (Equiv.prodComm _ _).summable_iff,
      summable_prod_of_nonneg (f := Function.uncurry b ∘ Equiv.prodComm _ _) fun _ ↦ hb0 _]
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Function.uncurry_apply_pair, fun n ↦ (hcol n).tsum_eq]
    exact ⟨And.right, fun h ↦ ⟨fun n ↦ (hcol n).summable, h⟩⟩
  refine ⟨hrows.symm.trans hcols, ?_⟩
  by_cases hb : Summable (Function.uncurry b)
  · calc ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 = ∑' j, ∑' n, b j n :=
          tsum_congr fun j ↦ (hrow j).tsum_eq.symm
      _ = ∑' n, ∑' j, b j n :=
          (hb.tsum_comm' (fun j ↦ (hrow j).summable) fun n ↦ (hcol n).summable).symm
      _ = _ := tsum_congr fun n ↦ (hcol n).tsum_eq
  · rw [tsum_eq_zero_of_not_summable (hrows.not.1 hb),
      tsum_eq_zero_of_not_summable (hcols.not.1 hb)]

/-- *The weighted $`L^2` square function, summability.* The squared weighted block norms
$`(2^{js} \|\Delta_j c\|_2)^2` are summable exactly when the frequency series
$`\sum_n \left(\sum_j (2^{js} \psi_j(n))^2\right) \|c(n)\|^2` converges. -/
theorem summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff :
    (Summable fun j : ℕ ↦ (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2) ↔
      Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 :=
  summable_iff_and_tsum_eq.1

/-- *The weighted $`L^2` square function.* By Parseval's identity for each block,
$`\sum_j (2^{js} \|\Delta_j c\|_2)^2 = \sum_n \left(\sum_j (2^{js} \psi_j(n))^2\right) \|c(n)\|^2`.
Both series converge together
({name}`TauCeti.UnitAddTorus.summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff`), so the identity
holds for every formal Fourier series {lean}`c`. -/
theorem tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp :
    ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 =
      ∑' n, (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
        (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 :=
  summable_iff_and_tsum_eq.2

/-- The terms $`\left(\sum_j (2^{js} \psi_j(n))^2\right) \|c(n)\|^2` of the weighted $`L^2` square
function are comparable to the terms $`((1 + \|n\|^2)^{s/2})^2 \|c(n)\|^2` of the squared
$`H^{s,2}(\mathbb{T}^d)` norm, with constants depending only on {lean}`φ` and {lean}`s`. -/
private theorem exists_tsum_sq_rpow_mul_le_and_sq_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : (d → ℤ) → ℂ) (n : d → ℤ),
      (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j (latticePoint n)) ^ 2) *
          ‖c n‖ ^ 2 ≤ C * (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖c n‖ ^ 2) ∧
        ((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2)) ^ 2 * ‖c n‖ ^ 2 ≤
          C * ((∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
            (latticePoint n)) ^ 2) * ‖c n‖ ^ 2) := by
  obtain ⟨C₁, hC₁, h₁⟩ := φ.exists_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq_le s
  obtain ⟨C₂, -, h₂⟩ :=
    φ.exists_one_add_norm_sq_rpow_sq_le_mul_tsum_rpow_mul_inhomogeneousLittlewoodPaley_sq s
  simp only [two_pow_rpow_eq] at h₁ h₂
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun c n ↦ ⟨?_, ?_⟩⟩ <;> rw [← mul_assoc] <;>
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  · exact (h₁ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · exact (h₂ _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (tsum_nonneg fun _ ↦ sq_nonneg _))

/-- *$`B^s_{2,2}(\mathbb{T}^d) = H^{s,2}(\mathbb{T}^d)`.* A formal Fourier series lies in the
periodic Besov space $`B^s_{2,2}(\mathbb{T}^d)` built from any bump function {lean}`φ` exactly when
it lies in the periodic Bessel-potential space $`H^{s,2}(\mathbb{T}^d)`. -/
theorem memBesov_two_two_iff_memSobolev : MemBesov φ s 2 2 c ↔ MemSobolev s 2 c := by
  obtain ⟨C, -, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  rw [memBesov_def, memℓp_gen_iff (by simp), memSobolev_two_iff]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [summable_sq_rpow_mul_norm_littlewoodPaleyBlockLp_iff]
  exact ⟨fun h ↦ (h.mul_left C).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ (hC c n).2,
    fun h ↦ (h.mul_left C).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ (hC c n).1⟩

/-- If $`f \in L^2(\mathbb{T}^d)` has the Fourier coefficients
$`\hat{f}(n) = (1 + \|n\|^2)^{s/2} c(n)`, then the frequency series
$`\sum_n \left(\sum_j (2^{js} \psi_j(n))^2\right) \|c(n)\|^2` of the weighted $`L^2` square function
converges. -/
private theorem summable_tsum_sq_rpow_mul_of_mFourierCoeff_eq
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))}
    (hf : ∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) :
    Summable fun n ↦ (∑' j : ℕ, (2 ^ (s * j) * φ.inhomogeneousLittlewoodPaley j
      (latticePoint n)) ^ 2) * ‖c n‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  exact ((hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf).summable.mul_left C).of_nonneg_of_le
    (fun n ↦ by positivity) fun n ↦ (hC c n).1

variable (φ) in
/-- *$`H^{s,2}(\mathbb{T}^d) \subseteq B^s_{2,2}(\mathbb{T}^d)`, quantitatively.* There is
$`C \ge 0`, depending only on {lean}`φ` and {lean}`s`, such that if $`f \in L^2(\mathbb{T}^d)` has
the Fourier coefficients $`\hat{f}(n) = (1 + \|n\|^2)^{s/2} c(n)`, then
$`\sum_j (2^{js} \|\Delta_j c\|_2)^2 \le C \|f\|_2^2`. -/
theorem exists_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_le_of_mFourierCoeff_eq (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : (d → ℤ) → ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))),
      (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) →
      ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  refine ⟨C, hC0, fun c f hf ↦ ?_⟩
  have hf' := hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf
  rw [tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp, ← hf'.tsum_eq, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n ↦ (hC c n).1)
    (summable_tsum_sq_rpow_mul_of_mFourierCoeff_eq (φ := φ) hf) (hf'.summable.mul_left C)

variable (φ) in
/-- *$`B^s_{2,2}(\mathbb{T}^d) \subseteq H^{s,2}(\mathbb{T}^d)`, quantitatively.* There is
$`C \ge 0`, depending only on {lean}`φ` and {lean}`s`, such that if $`f \in L^2(\mathbb{T}^d)` has
the Fourier coefficients $`\hat{f}(n) = (1 + \|n\|^2)^{s/2} c(n)`, then
$`\|f\|_2^2 \le C \sum_j (2^{js} \|\Delta_j c\|_2)^2`. -/
theorem exists_norm_sq_le_mul_tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp_of_mFourierCoeff_eq
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : (d → ℤ) → ℂ) (f : Lp ℂ 2 (volume : Measure (UnitAddTorus d))),
      (∀ n, mFourierCoeff f n = (((1 + ‖latticePoint n‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * c n) →
      ‖f‖ ^ 2 ≤ C * ∑' j : ℕ, (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ 2 j c‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_sq_rpow_mul_le_and_sq_le (φ := φ) (s := s)
  refine ⟨C, hC0, fun c f hf ↦ ?_⟩
  have hf' := hasSum_sq_mul_norm_sq_of_mFourierCoeff_eq hf
  rw [tsum_sq_rpow_mul_norm_littlewoodPaleyBlockLp, ← hf'.tsum_eq, ← tsum_mul_left]
  exact hf'.summable.tsum_le_tsum (fun n ↦ (hC c n).2)
    ((summable_tsum_sq_rpow_mul_of_mFourierCoeff_eq (φ := φ) hf).mul_left C)

end TauCeti.UnitAddTorus
