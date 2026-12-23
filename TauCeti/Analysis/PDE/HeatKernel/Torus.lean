/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Torus.Little
public import TauCeti.Analysis.Semigroups.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.FrequencyLocalized
import scripts.DocRoles

set_option doc.verso true

/-!
# The heat semigroup on periodic Besov spaces

On the torus $`\mathbb{T}^d` = {name}`UnitAddTorus` $`d` the Laplacian acts on the Fourier mode
$`e_n(x) = e^{2\pi i n \cdot x}` by $`\Delta e_n = -4\pi^2 \|n\|^2 e_n`, so the heat semigroup
$`e^{t\Delta}` multiplies the $`n`-th Fourier coefficient by $`\exp(-4\pi^2 t \|n\|^2)`. Periodic
distributions, and the periodic Besov spaces $`B^s_{p,q}(\mathbb{T}^d)`
({name}`TauCeti.UnitAddTorus.BesovSpace`), are described by their Fourier coefficients
$`c : \mathbb{Z}^d \to \mathbb{C}`, and this file defines $`e^{t\Delta}` on all formal Fourier
series ({forward}`TauCeti.UnitAddTorus.heatSemigroup`).

The heat semigroup acts on every periodic Besov space $`B^s_{p,q}(\mathbb{T}^d)`,
$`1 \le p, q \le \infty`, by contractions
({forward}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup`), and for $`t > 0` it gains any amount of
smoothness: it is a continuous linear map $`B^s_{p,q}(\mathbb{T}^d) \to B^{s'}_{p,q}(\mathbb{T}^d)`
for every $`s'` ({forward}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroupOfNeZero`), and for
$`\sigma \ge 0` there is a constant $`C`, depending only on the bump function $`\varphi` of the
Littlewood–Paley partition and on $`\sigma`, such that

$`\|e^{t\Delta} u\|_{B^{s + 2\sigma}_{p,q}} \le C t^{-\sigma} \|u\|_{B^s_{p,q}}` for $`0 < t \le 1`

({forward}`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le_rpow_neg`). At
$`p = q = \infty` this is the smoothing estimate
$`\|e^{t\Delta} u\|_{\mathcal{C}^{s + 2\sigma}} \le C t^{-\sigma} \|u\|_{\mathcal{C}^s}` on the
periodic Hölder–Zygmund scale. For $`\sigma > 0` the restriction $`t \le 1` cannot be dropped: the
constant function $`1`, whose only nonzero Fourier coefficient is at $`n = 0`, lies in every
$`B^s_{p,q}(\mathbb{T}^d)` and is fixed by $`e^{t\Delta}`, so its norm does not tend to $`0` as
$`t \to \infty`, while $`t^{-\sigma}` does. For all $`t > 0` the bound holds with
$`\max 1 (t^{-\sigma})` in place of $`t^{-\sigma}`
({forward}`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le`). This is the
periodic counterpart of
{name (scope := "TauCeti.Analysis.PDE.HeatKernel.Besov")}`TauCeti.BesovSpace.exists_norm_heatSemigroupOfNeZero_le_rpow_neg`
on $`\mathbb{R}^d`.

The heat semigroup is *strongly continuous* on $`B^s_{p,q}(\mathbb{T}^d)` for $`q < \infty`:
$`e^{t\Delta} u \to u` as $`t \to 0` for every $`u` and every $`1 \le p \le \infty`
({forward}`TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup`), so it is a strongly continuous
contraction semigroup there ({forward}`TauCeti.UnitAddTorus.BesovSpace.heatContractionSemigroup`).
On $`B^s_{p,\infty}(\mathbb{T}^d)` it is strongly continuous at $`u` exactly when $`u` lies in the
periodic little Besov space $`b^s_{p,\infty}(\mathbb{T}^d)`, the closure of the trigonometric
polynomials ({forward}`TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup_iff_mem_littleBesov`),
for every $`1 \le p \le \infty`. At $`p = \infty` this is the periodic little Hölder–Zygmund space
$`c^s(\mathbb{T}^d)`, on which the heat semigroup is a strongly continuous contraction semigroup
({forward}`TauCeti.UnitAddTorus.BesovSpace.heatLittleContractionSemigroup`). These are the periodic
counterparts of
{name (scope := "TauCeti.Analysis.PDE.HeatKernel.Besov")}`TauCeti.BesovSpace.tendsto_heatSemigroup`
and
{name (scope := "TauCeti.Analysis.PDE.HeatKernel.Besov")}`TauCeti.BesovSpace.tendsto_heatSemigroup_iff`
on $`\mathbb{R}^d`; on the torus the characterization by the little space holds at $`p = \infty` as
well.

## The argument

Everything reduces to the blocks $`\Delta_j c = \sum_n \psi_j(n) c(n) e_n`, which are trigonometric
polynomials. If a Schwartz function $`\sigma` on $`\mathbb{R}^d` agrees with the heat symbol
$`\exp(-4\pi^2 t \|\xi\|^2)` wherever $`\psi_j` does not vanish, then $`\Delta_j e^{t\Delta} c` is
the Fourier multiplier with symbol $`\sigma` applied to $`\Delta_j c`, which by transference from
$`\mathbb{R}^d` ({name}`TauCeti.UnitAddTorus.eLpNorm_fourierMultiplier_le`) has $`L^p(\mathbb{T}^d)`
norm at most $`\|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)} \|\Delta_j c\|_p`.

* With $`\sigma` the Gaussian itself, $`\mathcal{F}^- \sigma` is the heat kernel of $`\mathbb{R}^d`,
  a probability density, so $`\|\Delta_j e^{t\Delta} c\|_p \le \|\Delta_j c\|_p` for every $`j`
  ({forward}`TauCeti.UnitAddTorus.norm_littlewoodPaleyBlockLp_heatSemigroup_le`).
* For $`j \ge 1` the symbol $`\psi_j` lives in an annulus of size $`2^j`, and $`\sigma` can be the
  Gaussian cut off to that annulus ({name}`TauCeti.cutoffHeatSymbol`), whose kernel has $`L^1` norm
  $`O(\exp(-c 4^j t))` ({name}`TauCeti.exists_integral_norm_fourierInv_mul_exp_le`). This gives
  $`\|\Delta_j e^{t\Delta} c\|_p \le C \exp(-c (4^j - 1) t) \|\Delta_j c\|_p` for every $`j`
  ({forward}`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_heatSemigroup_le`).

Finally $`2^{js'} \exp(-c (4^j - 1) t) \le A \max 1 (t^{-\sigma}) 2^{js}` for $`s' \le s + 2\sigma`
({name}`TauCeti.exists_two_rpow_mul_exp_neg_le`), which converts the decay of the $`j`-th block into
the gain $`2^{2\sigma j}` of the weights of $`B^{s+2\sigma}_{p,q}`.

For strong continuity, the block $`\Delta_j c` has frequencies in a finite set depending only on
$`j`, on which $`\exp(-4\pi^2 t \|n\|^2) \to 1`, and its Fourier coefficients are bounded by
$`\|\Delta_j c\|_p`, so $`\|\Delta_j (e^{t\Delta} c - c)\|_p \le a_j(t) \|\Delta_j c\|_p` with
$`a_j(t) \to 0`
({forward}`TauCeti.UnitAddTorus.exists_tendsto_and_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le`).
Each weighted block of $`e^{t\Delta} u - u` is also at most twice that of $`u`. For $`q < \infty`
dominated convergence in $`\sum_j (2^{js} \|\Delta_j (e^{t\Delta} u - u)\|_p)^q` gives the
convergence; for $`q = \infty` the decay of the weighted blocks of $`u` controls the high blocks
uniformly in $`t`. Conversely, for $`t > 0` the heat flow $`e^{t\Delta} u` lies in
$`B^{s+1}_{p,\infty}(\mathbb{T}^d)`, so its weighted blocks in $`B^s_{p,\infty}(\mathbb{T}^d)`
vanish at high frequency, and it lies in the closed subspace $`b^s_{p,\infty}(\mathbb{T}^d)`, which
then contains the limit $`u`.

## Main declarations

* {forward}`TauCeti.UnitAddTorus.heatSemigroup`: $`e^{t\Delta}` on formal Fourier series, with
  {forward}`TauCeti.UnitAddTorus.heatSemigroup_zero` and the semigroup law
  {forward}`TauCeti.UnitAddTorus.heatSemigroup_heatSemigroup_apply`.
* {forward}`TauCeti.UnitAddTorus.norm_littlewoodPaleyBlockLp_heatSemigroup_le` and
  {forward}`TauCeti.UnitAddTorus.exists_norm_littlewoodPaleyBlockLp_heatSemigroup_le`: the heat flow
  of a periodic Littlewood–Paley block, a contraction in every $`L^p(\mathbb{T}^d)`, decaying like
  $`\exp(-c (4^j - 1) t)`.
* {forward}`TauCeti.UnitAddTorus.MemBesov.heatSemigroup` and
  {forward}`TauCeti.UnitAddTorus.MemBesov.heatSemigroup_of_ne_zero`: $`e^{t\Delta}` preserves
  $`B^s_{p,q}(\mathbb{T}^d)` and, for $`t > 0`, maps it into every $`B^{s'}_{p,q}(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup`: $`e^{t\Delta}` as a contraction of
  $`B^s_{p,q}(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroupOfNeZero`: for $`t > 0`, $`e^{t\Delta}` as
  a continuous linear map $`B^s_{p,q}(\mathbb{T}^d) \to B^{s'}_{p,q}(\mathbb{T}^d)`, with the bounds
  {forward}`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le` and
  {forward}`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le_rpow_neg`.
* {forward}`TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup` and
  {forward}`TauCeti.UnitAddTorus.BesovSpace.heatContractionSemigroup`: strong continuity on
  $`B^s_{p,q}(\mathbb{T}^d)` for $`q < \infty`.
* {forward}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup_mem_littleBesov`: for $`t > 0`,
  $`e^{t\Delta}` maps $`B^s_{p,\infty}(\mathbb{T}^d)` into $`b^s_{p,\infty}(\mathbb{T}^d)`.
* {forward}`TauCeti.UnitAddTorus.BesovSpace.tendsto_heatSemigroup_iff_mem_littleBesov` and
  {forward}`TauCeti.UnitAddTorus.BesovSpace.heatLittleContractionSemigroup`: strong continuity on
  $`B^s_{p,\infty}(\mathbb{T}^d)` exactly on $`b^s_{p,\infty}(\mathbb{T}^d)`, where $`e^{t\Delta}`
  is a strongly continuous contraction semigroup.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.4 (the
  heat flow on frequency-localized functions).
* H.-J. Schmeisser and H. Triebel, _Topics in Fourier Analysis and Function Spaces_, Wiley, 1987,
  Chapter 3 (periodic Besov spaces).
* E. M. Stein and G. Weiss, _Introduction to Fourier Analysis on Euclidean Spaces_, Chapter VII,
  Section 3 (the transference of multipliers to the torus).
-/

public section

noncomputable section

open MeasureTheory Real
open scoped ENNReal NNReal FourierTransform SchwartzMap lp

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

-- The periodic Littlewood–Paley blocks and the periodic Besov spaces live on `Lᵖ` for the product
-- of the Haar probability measures on the circle factors, given by this instance; use it here so
-- that the bounds below are about those same spaces.
attribute [local instance 2000] instMeasureSpaceUnitAddCircle

/-! ### The heat semigroup on formal Fourier series -/

variable (d) in
/-- The *heat semigroup* $`e^{t\Delta}` on formal Fourier series on the torus $`\mathbb{T}^d`: it
multiplies the $`n`-th Fourier coefficient by $`\exp(-4\pi^2 t \|n\|^2)`, the eigenvalue of
$`e^{t\Delta}` on the Fourier mode $`e_n(x) = e^{2\pi i n \cdot x}`. -/
def heatSemigroup (t : ℝ≥0) : ((d → ℤ) → ℂ) →ₗ[ℂ] (d → ℤ) → ℂ where
  toFun c n := (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) * c n
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _

@[simp]
theorem heatSemigroup_apply (t : ℝ≥0) (c : (d → ℤ) → ℂ) (n : d → ℤ) :
    heatSemigroup d t c n = (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) * c n :=
  (rfl)

variable (d) in
/-- At time $`0` the heat semigroup is the identity. -/
@[simp]
theorem heatSemigroup_zero : heatSemigroup d 0 = LinearMap.id :=
  LinearMap.ext fun c ↦ funext fun n ↦ by simp

/-- *The semigroup law* $`e^{t_2\Delta} e^{t_1\Delta} = e^{(t_1+t_2)\Delta}` on formal Fourier
series. -/
@[simp]
theorem heatSemigroup_heatSemigroup_apply (t₁ t₂ : ℝ≥0) (c : (d → ℤ) → ℂ) :
    heatSemigroup d t₂ (heatSemigroup d t₁ c) = heatSemigroup d (t₁ + t₂) c := by
  funext n
  simp only [heatSemigroup_apply, NNReal.coe_add, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add]
  congr 3
  ring

/-! ### The heat flow of the periodic Littlewood–Paley blocks -/

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ d)}

/-- *Transference of the heat flow of a block.* If a Schwartz function {lean}`σ` on $`\mathbb{R}^d`
agrees with the heat symbol $`\exp(-4\pi^2 t \|\xi\|^2)` wherever $`\psi_j` does not vanish, then
the heat flow of the block $`\Delta_j c` is bounded in every $`L^p(\mathbb{T}^d)` by
$`\|\mathcal{F}^- \sigma\|_{L^1(\mathbb{R}^d)}`. -/
private theorem norm_littlewoodPaleyBlockLp_heatSemigroup_le_of_eq
    (σ : 𝓢(EuclideanSpace ℝ d, ℂ)) {j : ℕ} {t : ℝ≥0}
    (hσ : ∀ ξ, φ.inhomogeneousLittlewoodPaley j ξ ≠ 0 →
      σ ξ = (rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : (d → ℤ) → ℂ) :
    ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖ ≤
      (∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖) * ‖littlewoodPaleyBlockLp φ p j c‖ := by
  -- The symbol `σ` sampled on the lattice, a bounded sequence.
  let m : ℓ^∞(d → ℤ, ℂ) := ⟨fun n ↦ σ (latticePoint n), memℓp_infty
    ⟨SchwartzMap.seminorm ℂ 0 0 σ, by rintro _ ⟨n, rfl⟩; exact σ.norm_le_seminorm ℂ _⟩⟩
  have hm : ∀ n, m n = σ (latticePoint n) := fun _ ↦ rfl
  -- On the block `Δⱼ c ∈ L²(𝕋ᵈ)` the multiplier with symbol `σ` is the heat flow.
  have hf : fourierMultiplier m (littlewoodPaleyBlockLp φ 2 j c) =
      littlewoodPaleyBlockLp φ 2 j (heatSemigroup d t c) := by
    refine mFourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
    simp only [mFourierBasis_repr, mFourierCoeff_fourierMultiplier,
      mFourierCoeff_littlewoodPaleyBlockLp, hm, heatSemigroup_apply]
    by_cases hψ : φ.inhomogeneousLittlewoodPaley j (latticePoint n) = 0
    · simp [hψ]
    · rw [hσ _ hψ]
      ring
  have h := eLpNorm_fourierMultiplier_le σ hm (Fact.out : (1 : ℝ≥0∞) ≤ p)
    (littlewoodPaleyBlockLp φ 2 j c)
  rw [hf, eLpNorm_congr_ae (coeFn_littlewoodPaleyBlockLp_ae_eq 2 p j _),
    eLpNorm_congr_ae (coeFn_littlewoodPaleyBlockLp_ae_eq 2 p j c)] at h
  have hI : 0 ≤ ∫ x, ‖𝓕⁻ (σ : EuclideanSpace ℝ d → ℂ) x‖ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  simpa [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) h

/-- *The heat flow contracts every periodic block:*
$`\|\Delta_j e^{t\Delta} c\|_p \le \|\Delta_j c\|_p` for every $`1 \le p \le \infty`, every
{lean}`j`, every $`t \ge 0` and every formal Fourier series {lean}`c`. The kernel of $`e^{t\Delta}`
is a probability density. -/
theorem norm_littlewoodPaleyBlockLp_heatSemigroup_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ)
    (t : ℝ≥0) (c : (d → ℤ) → ℂ) :
    ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖ ≤ ‖littlewoodPaleyBlockLp φ p j c‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht' : (0 : ℝ) < t := by positivity
  have hb : 0 < ((4 * π ^ 2 * t : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  set g : 𝓢(EuclideanSpace ℝ d, ℂ) := SchwartzMap.gaussian hb
  have hg : (g : EuclideanSpace ℝ d → ℂ) =
      fun ξ ↦ ((rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℝ) : ℂ) :=
    SchwartzMap.coe_gaussian_ofReal hb
  have h := norm_littlewoodPaleyBlockLp_heatSemigroup_le_of_eq (φ := φ) g (j := j) (t := t)
    (fun ξ _ ↦ by rw [hg]) p c
  -- The kernel of the Gaussian symbol is the heat kernel, of integral `1`.
  have hI : ∫ x, ‖𝓕⁻ (g : EuclideanSpace ℝ d → ℂ) x‖ = 1 := by
    rw [hg, fourierInv_exp_neg_mul_norm_sq ht',
      ← integral_heatKernel (E := EuclideanSpace ℝ d) ht']
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (heatKernel_pos ht' x).le]
  rwa [hI, one_mul] at h

variable (φ) in
/-- *The heat flow of every periodic Littlewood–Paley block.* There are constants $`C \ge 1` and
$`\kappa > 0`, depending only on {lean}`φ`, such that for every $`1 \le p \le \infty`, every $`j`,
every $`t \ge 0` and every formal Fourier series $`c`,

$`\|\Delta_j e^{t\Delta} c\|_p \le C \exp(-\kappa (4^j - 1) t) \|\Delta_j c\|_p`.

The factor $`\exp(-\kappa (4^j - 1) t)` is $`1` for the low-frequency block $`j = 0`; for $`j \ge 1`
the block has frequencies of size $`2^j`, on which the heat flow decays exponentially in $`4^j t`.
-/
theorem exists_norm_littlewoodPaleyBlockLp_heatSemigroup_le :
    ∃ C κ : ℝ, 1 ≤ C ∧ 0 < κ ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ) (t : ℝ≥0)
      (c : (d → ℤ) → ℂ),
      ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖ ≤
        C * rexp (-(κ * ((4 ^ j - 1) * t))) * ‖littlewoodPaleyBlockLp φ p j c‖ := by
  obtain ⟨χ, hχ, hχc, hχ0, -, hχ1⟩ :=
    exists_contDiff_cutoff_annulus (E := EuclideanSpace ℝ d) φ.rIn_pos (2 * φ.rOut)
  obtain ⟨C₀, hC₀⟩ := exists_integral_norm_fourierInv_mul_exp_le hχ hχc (half_pos φ.rIn_pos) hχ0
  have hκ : 0 < π ^ 2 * φ.rIn ^ 2 / 16 := by
    have := φ.rIn_pos
    positivity
  refine ⟨max C₀ 1, π ^ 2 * φ.rIn ^ 2 / 16, le_max_right _ _, hκ, fun p _ j t c ↦ ?_⟩
  cases j with
  | zero =>
    simp only [pow_zero, sub_self, zero_mul, mul_zero, neg_zero, exp_zero, mul_one]
    exact (norm_littlewoodPaleyBlockLp_heatSemigroup_le p 0 t c).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  | succ j =>
    -- The block `Δ_{j+1}` lives in the annulus `2^j φ.rIn ≤ ‖ξ‖ ≤ 2^j (2 φ.rOut)`, where the
    -- heat symbol cut off at scale `ν = 2^j` is the heat symbol itself.
    have hν : (0 : ℝ) < 2 ^ j := by positivity
    have hσ : ∀ ξ, φ.inhomogeneousLittlewoodPaley (j + 1) ξ ≠ 0 →
        cutoffHeatSymbol hχ hχc hν.ne' t ξ = (rexp (-(4 * π ^ 2 * t * ‖ξ‖ ^ 2)) : ℂ) := by
      intro ξ hξ
      obtain ⟨h₁, h₂⟩ :=
        φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j (subset_tsupport _ hξ)
      have hn : ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ = ((2 : ℝ) ^ j)⁻¹ * ‖ξ‖ := by
        rw [norm_smul, norm_inv, norm_of_nonneg hν.le]
      rw [cutoffHeatSymbol_apply, hχ1 _ (by rw [hn]; exact (le_inv_mul_iff₀ hν).2 h₁)
        (by rw [hn]; exact (inv_mul_le_iff₀ hν).2 (h₂.trans_eq (by ring))), one_mul]
    have hI := hC₀ (2 ^ j) hν t t.coe_nonneg
    rw [← funext (cutoffHeatSymbol_apply hχ hχc hν.ne' t)] at hI
    -- `π² (φ.rIn / 2)² 4^j t` dominates `κ (4^{j+1} - 1) t`.
    have he : -(π ^ 2 * (φ.rIn / 2) ^ 2 * (((2 : ℝ) ^ j) ^ 2 * t)) ≤
        -(π ^ 2 * φ.rIn ^ 2 / 16 * ((4 ^ (j + 1) - 1) * t)) := by
      have h4 : ((2 : ℝ) ^ j) ^ 2 = 4 ^ j := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      have hd : π ^ 2 * (φ.rIn / 2) ^ 2 * (4 ^ j * t) -
          π ^ 2 * φ.rIn ^ 2 / 16 * ((4 ^ (j + 1) - 1) * t) = π ^ 2 * φ.rIn ^ 2 / 16 * t := by
        ring
      have : 0 ≤ π ^ 2 * φ.rIn ^ 2 / 16 * (t : ℝ) := by positivity
      rw [h4]
      linarith
    refine (norm_littlewoodPaleyBlockLp_heatSemigroup_le_of_eq _ hσ p c).trans
      (mul_le_mul_of_nonneg_right (hI.trans ?_) (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 he) (zero_le_one.trans (le_max_right _ _)))

/-- *The weighted heat flow on a block.* For $`\sigma \ge 0` there is $`C \ge 0`, depending only on
{lean}`φ` and {lean}`σ`, such that
$`2^{js'} \|\Delta_j e^{t\Delta} c\|_p \le C \max(1, t^{-\sigma}) 2^{js} \|\Delta_j c\|_p` whenever
$`s' \le s + 2\sigma` and $`t > 0`. -/
private theorem exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le {σ : ℝ}
    (hσ : 0 ≤ σ) (φ : ContDiffBump (0 : EuclideanSpace ℝ d)) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)], s' ≤ s + 2 * σ → ∀ t : ℝ≥0, t ≠ 0 →
      ∀ (j : ℕ) (c : (d → ℤ) → ℂ),
        2 ^ (s' * j) * ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖ ≤
          C * max 1 ((t : ℝ) ^ (-σ)) * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖) := by
  obtain ⟨C, κ, hC1, hκ, hCκ⟩ := exists_norm_littlewoodPaleyBlockLp_heatSemigroup_le φ
  obtain ⟨A, hA0, hA⟩ := exists_two_rpow_mul_exp_neg_le hσ hκ
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine ⟨C * A, mul_nonneg hC0 hA0, fun {s s'} p _ hs' t ht j c ↦ ?_⟩
  calc 2 ^ (s' * j) * ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c)‖
      ≤ 2 ^ (s' * j) *
          (C * rexp (-(κ * ((4 ^ j - 1) * t))) * ‖littlewoodPaleyBlockLp φ p j c‖) := by
        gcongr
        exact hCκ p j t c
    _ = C * (2 ^ (s' * j) * rexp (-(κ * ((4 ^ j - 1) * t)))) *
          ‖littlewoodPaleyBlockLp φ p j c‖ := by
        ring
    _ ≤ C * (A * max 1 ((t : ℝ) ^ (-σ)) * 2 ^ (s * j)) * ‖littlewoodPaleyBlockLp φ p j c‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hA hs' j (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))) hC0) (norm_nonneg _)
    _ = C * A * max 1 ((t : ℝ) ^ (-σ)) * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j c‖) := by
        ring

/-! ### The heat semigroup on the periodic Besov spaces -/

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The heat flow preserves periodic Besov membership.* If $`c \in B^s_{p,q}(\mathbb{T}^d)`, then
$`e^{t\Delta} c \in B^s_{p,q}(\mathbb{T}^d)` for every $`t \ge 0`: each block is contracted. -/
theorem MemBesov.heatSemigroup {c : (d → ℤ) → ℂ} (hc : MemBesov φ s p q c) (t : ℝ≥0) :
    MemBesov φ s p q (UnitAddTorus.heatSemigroup d t c) :=
  memBesov_def.2 <| (memBesov_def.1 hc).mono fun j ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_littlewoodPaleyBlockLp_heatSemigroup_le p j t c)
      (by positivity)

/-- *The heat flow gains every amount of smoothness.* If $`c \in B^s_{p,q}(\mathbb{T}^d)` and
$`t > 0`, then $`e^{t\Delta} c \in B^{s'}_{p,q}(\mathbb{T}^d)` for every {lean}`s'`. -/
theorem MemBesov.heatSemigroup_of_ne_zero {c : (d → ℤ) → ℂ} (hc : MemBesov φ s p q c)
    {t : ℝ≥0} (ht : t ≠ 0) (s' : ℝ) : MemBesov φ s' p q (UnitAddTorus.heatSemigroup d t c) := by
  obtain ⟨C, -, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le
    (le_max_left 0 ((s' - s) / 2)) φ
  have hs' : s' ≤ s + 2 * max 0 ((s' - s) / 2) := by linarith [le_max_right 0 ((s' - s) / 2)]
  refine memBesov_def.2 <| ((memBesov_def.1 hc).const_mul
    (C * max 1 ((t : ℝ) ^ (-max 0 ((s' - s) / 2))))).mono fun j ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC p hs' t ht j c

namespace BesovSpace

variable [Fact (1 ≤ q)]

variable (φ s p q) in
/-- *The heat semigroup on a periodic Besov space.* For $`t \ge 0`, $`e^{t\Delta}` maps
$`B^s_{p,q}(\mathbb{T}^d)` to itself with norm at most $`1`. -/
def heatSemigroup (t : ℝ≥0) : BesovSpace φ s p q →L[ℂ] BesovSpace φ s p q :=
  LinearMap.mkContinuous
    { toFun u := ⟨UnitAddTorus.heatSemigroup d t u.coeff, u.memBesov_coeff.heatSemigroup t⟩
      map_add' u v := ext (map_add _ _ _)
      map_smul' a u := ext (map_smul _ _ _) }
    1 fun u ↦ norm_le_mul_norm_of_forall_rpow_mul_norm_le zero_le_one fun j ↦ by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_littlewoodPaleyBlockLp_heatSemigroup_le p j t u.coeff) (by positivity)

@[simp]
theorem coeff_heatSemigroup (t : ℝ≥0) (u : BesovSpace φ s p q) :
    (heatSemigroup φ s p q t u).coeff = UnitAddTorus.heatSemigroup d t u.coeff :=
  (rfl)

/-- The heat semigroup is a contraction of $`B^s_{p,q}(\mathbb{T}^d)`. -/
theorem norm_heatSemigroup_le (t : ℝ≥0) (u : BesovSpace φ s p q) :
    ‖heatSemigroup φ s p q t u‖ ≤ ‖u‖ :=
  ((heatSemigroup φ s p q t).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _)
    (LinearMap.mkContinuous_norm_le _ zero_le_one _))

variable (φ s p q) in
/-- At time $`0` the heat semigroup on $`B^s_{p,q}(\mathbb{T}^d)` is the identity. -/
@[simp]
theorem heatSemigroup_zero : heatSemigroup φ s p q 0 = ContinuousLinearMap.id ℂ _ := by
  ext1 u
  exact ext (by simp)

/-- *The semigroup law* $`e^{t_2\Delta} e^{t_1\Delta} = e^{(t_1+t_2)\Delta}` on
$`B^s_{p,q}(\mathbb{T}^d)`. -/
@[simp]
theorem heatSemigroup_heatSemigroup_apply (t₁ t₂ : ℝ≥0) (u : BesovSpace φ s p q) :
    heatSemigroup φ s p q t₂ (heatSemigroup φ s p q t₁ u) = heatSemigroup φ s p q (t₁ + t₂) u :=
  ext (by simp)

/-- The semigroup law $`e^{t_2\Delta} \circ e^{t_1\Delta} = e^{(t_1+t_2)\Delta}` on
$`B^s_{p,q}(\mathbb{T}^d)` as an identity of operators. -/
theorem heatSemigroup_compL_heatSemigroup (t₁ t₂ : ℝ≥0) :
    heatSemigroup φ s p q t₂ ∘L heatSemigroup φ s p q t₁ = heatSemigroup φ s p q (t₁ + t₂) := by
  ext1 u
  exact heatSemigroup_heatSemigroup_apply t₁ t₂ u

variable (φ s p q) in
/-- *The smoothing heat semigroup on the periodic Besov scale.* For $`t > 0`, $`e^{t\Delta}` maps
$`B^s_{p,q}(\mathbb{T}^d)` continuously into $`B^{s'}_{p,q}(\mathbb{T}^d)` for every {lean}`s'`
({name}`TauCeti.UnitAddTorus.MemBesov.heatSemigroup_of_ne_zero`). For $`\sigma \ge 0` and
$`s' \le s + 2\sigma` its norm is $`O(\max 1 (t^{-\sigma}))`, uniformly in {lean}`s`, {lean}`s'`,
{lean}`p`, {lean}`q` and {lean}`t`
({forward}`TauCeti.UnitAddTorus.BesovSpace.exists_norm_heatSemigroupOfNeZero_le`). -/
def heatSemigroupOfNeZero (s' : ℝ) {t : ℝ≥0} (ht : t ≠ 0) :
    BesovSpace φ s p q →L[ℂ] BesovSpace φ s' p q :=
  LinearMap.mkContinuousOfExistsBound
    { toFun u := ⟨UnitAddTorus.heatSemigroup d t u.coeff,
        u.memBesov_coeff.heatSemigroup_of_ne_zero ht s'⟩
      map_add' u v := ext (map_add _ _ _)
      map_smul' a u := ext (map_smul _ _ _) } <| by
    obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le
      (le_max_left 0 ((s' - s) / 2)) φ
    have hs' : s' ≤ s + 2 * max 0 ((s' - s) / 2) := by linarith [le_max_right 0 ((s' - s) / 2)]
    exact ⟨C * max 1 ((t : ℝ) ^ (-max 0 ((s' - s) / 2))), fun u ↦
      norm_le_mul_norm_of_forall_rpow_mul_norm_le (by positivity) fun j ↦
        hC p hs' t ht j u.coeff⟩

@[simp]
theorem coeff_heatSemigroupOfNeZero (s' : ℝ) {t : ℝ≥0} (ht : t ≠ 0) (u : BesovSpace φ s p q) :
    (heatSemigroupOfNeZero φ s p q s' ht u).coeff = UnitAddTorus.heatSemigroup d t u.coeff :=
  (rfl)

/-- At the order $`s' = s` the smoothing heat semigroup is the heat semigroup on
$`B^s_{p,q}(\mathbb{T}^d)`. -/
theorem heatSemigroupOfNeZero_self {t : ℝ≥0} (ht : t ≠ 0) :
    heatSemigroupOfNeZero φ s p q s ht = heatSemigroup φ s p q t := by
  ext1 u
  exact ext (by simp)

variable (φ) in
/-- *The heat semigroup on a periodic Besov space gains smoothness.* For $`\sigma \ge 0` there is a
constant $`C`, depending only on {lean}`φ` and {lean}`σ`, such that for every
$`1 \le p, q \le \infty`, every $`s`, every $`s' \le s + 2\sigma`, every $`t > 0` and every
$`u \in B^s_{p,q}(\mathbb{T}^d)`,

$`\|e^{t\Delta} u\|_{B^{s'}_{p,q}} \le C \max(1, t^{-\sigma}) \|u\|_{B^s_{p,q}}`. -/
theorem exists_norm_heatSemigroupOfNeZero_le {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], s' ≤ s + 2 * σ →
      ∀ {t : ℝ≥0} (ht : t ≠ 0) (u : BesovSpace φ s p q),
        ‖heatSemigroupOfNeZero φ s p q s' ht u‖ ≤ C * max 1 ((t : ℝ) ^ (-σ)) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_le hσ φ
  exact ⟨C, hC0, fun {s s' p q} _ _ hs' t ht u ↦
    norm_le_mul_norm_of_forall_rpow_mul_norm_le (by positivity) fun j ↦ hC p hs' t ht j u.coeff⟩

variable (φ) in
/-- *The smoothing estimate of the heat semigroup on periodic Besov spaces.* For $`\sigma \ge 0`
there is a constant $`C`, depending only on {lean}`φ` and {lean}`σ`, such that for every
$`1 \le p, q \le \infty`, every $`s`, every $`s' \le s + 2\sigma`, every $`0 < t \le 1` and every
$`u \in B^s_{p,q}(\mathbb{T}^d)`,

$`\|e^{t\Delta} u\|_{B^{s'}_{p,q}} \le C t^{-\sigma} \|u\|_{B^s_{p,q}}`.

For $`p = q = \infty` and $`s' = s + 2\sigma` this is the smoothing estimate of the heat semigroup
on the periodic Hölder–Zygmund scale
$`\mathcal{C}^s(\mathbb{T}^d) = B^s_{\infty,\infty}(\mathbb{T}^d)`. -/
theorem exists_norm_heatSemigroupOfNeZero_le_rpow_neg {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C, 0 ≤ C ∧ ∀ {s s' : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], s' ≤ s + 2 * σ →
      ∀ {t : ℝ≥0} (ht : t ≠ 0), t ≤ 1 → ∀ u : BesovSpace φ s p q,
        ‖heatSemigroupOfNeZero φ s p q s' ht u‖ ≤ C * (t : ℝ) ^ (-σ) * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_heatSemigroupOfNeZero_le φ hσ
  refine ⟨C, hC0, fun {s s' p q} _ _ hs' t ht ht1 u ↦ (hC hs' ht u).trans_eq ?_⟩
  rw [max_eq_right (one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
    (by exact_mod_cast ht1) (neg_nonpos.2 hσ))]

end BesovSpace

/-! ### Strong continuity -/

section StrongContinuity

open Filter Topology

variable (φ p) in
/-- *The heat flow of a single block tends to the block.* For every $`1 \le p \le \infty` and every
{lean}`j` there is a function $`a` of time with $`a t \to 0` as $`t \to 0` and
$`\|\Delta_j (e^{t\Delta} c - c)\|_p \le a(t) \|\Delta_j c\|_p` for every formal Fourier series
$`c`. The block $`\Delta_j c` is a trigonometric polynomial with frequencies in a finite set
independent of $`c`, on which the heat multipliers $`\exp(-4\pi^2 t \|n\|^2)` tend to one, and its
Fourier coefficients are bounded by its $`L^p` norm. -/
theorem exists_tendsto_and_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le (j : ℕ) :
    ∃ a : ℝ≥0 → ℝ, Tendsto a (𝓝 0) (𝓝 0) ∧ ∀ (t : ℝ≥0) (c : (d → ℤ) → ℂ),
      ‖littlewoodPaleyBlockLp φ p j (heatSemigroup d t c - c)‖ ≤
        a t * ‖littlewoodPaleyBlockLp φ p j c‖ := by
  set S := (finite_setOf_norm_latticePoint_le (ι := d) (2 ^ j * φ.rOut)).toFinset
  have hS : ∀ n ∉ S, φ.inhomogeneousLittlewoodPaley j (latticePoint n) = 0 := fun n hn ↦ by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
    exact φ.inhomogeneousLittlewoodPaley_eq_zero_of_le_norm hn.le
  -- The heat multiplier minus one, at the frequency `n` and the time `t`.
  set e : ℝ≥0 → (d → ℤ) → ℂ := fun t n ↦ (rexp (-(4 * π ^ 2 * t * ‖latticePoint n‖ ^ 2)) : ℂ) - 1
  refine ⟨fun t ↦ ∑ n ∈ S, ‖e t n‖ * ‖mFourierLp p n‖, ?_, fun t c ↦ ?_⟩
  · have h : Continuous fun t : ℝ≥0 ↦ ∑ n ∈ S, ‖e t n‖ * ‖mFourierLp p n‖ := by
      simp only [e]
      fun_prop
    simpa [e] using h.tendsto 0
  have hsum : littlewoodPaleyBlockLp φ p j (heatSemigroup d t c - c) =
      ∑ n ∈ S, (e t n * ((φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) * c n)) •
        mFourierLp p n := by
    rw [map_sub, littlewoodPaleyBlockLp_eq_sum hS, littlewoodPaleyBlockLp_eq_sum hS,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← sub_smul, heatSemigroup_apply]
    congr 1
    simp only [e]
    ring
  rw [hsum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  -- `ψⱼ(n) c(n)` is the `n`-th Fourier coefficient of `Δⱼ c`, bounded by `‖Δⱼ c‖_p`.
  have hc : ‖(φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) * c n‖ ≤
      ‖littlewoodPaleyBlockLp φ p j c‖ := by
    rw [← mFourierCoeff_littlewoodPaleyBlockLp (p := p)]
    exact norm_mFourierCoeff_le_norm _ n
  rw [norm_smul, norm_mul]
  calc ‖e t n‖ * ‖(φ.inhomogeneousLittlewoodPaley j (latticePoint n) : ℂ) * c n‖ *
        ‖mFourierLp p n‖
      ≤ ‖e t n‖ * ‖littlewoodPaleyBlockLp φ p j c‖ * ‖mFourierLp p n‖ := by gcongr
    _ = ‖e t n‖ * ‖mFourierLp p n‖ * ‖littlewoodPaleyBlockLp φ p j c‖ := by ring

namespace BesovSpace

variable [Fact (1 ≤ q)]

/-- The weighted blocks of $`e^{t\Delta} u - u` are at most twice those of {lean}`u`. -/
private theorem rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le (t : ℝ≥0)
    (u : BesovSpace φ s p q) (j : ℕ) :
    2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j (heatSemigroup φ s p q t u - u).coeff‖ ≤
      2 * (2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j u.coeff‖) := by
  rw [coeff_sub, coeff_heatSemigroup, map_sub, mul_left_comm,
    two_mul ‖littlewoodPaleyBlockLp φ p j u.coeff‖]
  gcongr
  exact (norm_sub_le _ _).trans
    (by gcongr; exact norm_littlewoodPaleyBlockLp_heatSemigroup_le p j t u.coeff)

/-- Each weighted block of $`e^{t\Delta} u - u` tends to $`0` as $`t \to 0`. -/
private theorem tendsto_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub
    (u : BesovSpace φ s p q) (j : ℕ) :
    Tendsto (fun t ↦ 2 ^ (s * j) *
      ‖littlewoodPaleyBlockLp φ p j (heatSemigroup φ s p q t u - u).coeff‖) (𝓝 0) (𝓝 0) := by
  obtain ⟨a, ha, hau⟩ := exists_tendsto_and_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le φ p j
  refine squeeze_zero (g := fun t ↦ 2 ^ (s * j) * (a t * ‖littlewoodPaleyBlockLp φ p j u.coeff‖))
    (fun t ↦ by positivity) (fun t ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · rw [coeff_sub, coeff_heatSemigroup]
    exact hau t u.coeff
  · simpa using (ha.mul_const ‖littlewoodPaleyBlockLp φ p j u.coeff‖).const_mul (2 ^ (s * j))

/-- *Strong continuity of the heat semigroup on $`B^s_{p,q}(\mathbb{T}^d)`, $`q < \infty`.* For
every $`u \in B^s_{p,q}(\mathbb{T}^d)` with $`q < \infty`, $`e^{t\Delta} u \to u` in
$`B^s_{p,q}(\mathbb{T}^d)` as $`t \to 0`. This holds for every $`1 \le p \le \infty`, including
$`p = \infty`. -/
theorem tendsto_heatSemigroup (hq : q ≠ ⊤) (u : BesovSpace φ s p q) :
    Tendsto (fun t ↦ heatSemigroup φ s p q t u) (𝓝 0) (𝓝 u) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_eq_tsum_rpow hq]
  refine TauCeti.tendsto_tsum_rpow_rpow_of_dominated hq0 (fun t j ↦ by positivity)
    (fun t j ↦ rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le t u j)
    (tendsto_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub u)
    (((Memℓp.summable hq0 (memBesov_def.1 u.memBesov_coeff)).mul_left (2 ^ q.toReal)).congr
      fun j ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.mul_rpow zero_le_two (by positivity)]

/-- *The heat flow lies in the periodic little Besov space.* For $`t > 0` and every
$`u \in B^s_{p,\infty}(\mathbb{T}^d)`, $`e^{t\Delta} u \in b^s_{p,\infty}(\mathbb{T}^d)`: it lies in
$`B^{s+1}_{p,\infty}(\mathbb{T}^d)`, so its weighted blocks in $`B^s_{p,\infty}(\mathbb{T}^d)` are
at most $`2^{-j}` times its norm there. -/
theorem heatSemigroup_mem_littleBesov {t : ℝ≥0} (ht : t ≠ 0) (u : BesovSpace φ s p ∞) :
    heatSemigroup φ s p ∞ t u ∈ littleBesov φ s p := by
  rw [mem_littleBesov_iff_tendsto]
  set w := heatSemigroupOfNeZero φ s p ∞ (s + 1) ht u
  have h (j : ℕ) : 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j
      (heatSemigroup φ s p ∞ t u).coeff‖ ≤ ((2 : ℝ) ^ j)⁻¹ * ‖w‖ := by
    have hw := rpow_mul_norm_littlewoodPaleyBlockLp_le w j
    rw [coeff_heatSemigroupOfNeZero, add_mul, one_mul, Real.rpow_add two_pos,
      Real.rpow_natCast] at hw
    rw [coeff_heatSemigroup, le_inv_mul_iff₀ (by positivity)]
    linarith
  refine squeeze_zero (fun j ↦ by positivity) h ?_
  simpa using (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).mul_const ‖w‖

/-- If the weighted blocks of $`u \in B^s_{p,\infty}(\mathbb{T}^d)` vanish at high frequency, the
heat flow of {lean}`u` tends to {lean}`u`: the high blocks are small uniformly in time, and each low
block converges. -/
private theorem tendsto_heatSemigroup_of_tendsto_rpow_mul_norm_littlewoodPaleyBlockLp
    {u : BesovSpace φ s p ∞}
    (ha : Tendsto (fun j : ℕ ↦ 2 ^ (s * j) * ‖littlewoodPaleyBlockLp φ p j u.coeff‖) atTop
      (𝓝 0)) :
    Tendsto (fun t ↦ heatSemigroup φ s p ∞ t u) (𝓝 0) (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [norm_eq_ciSup]
  exact TauCeti.tendsto_iSup_of_dominated (fun t j ↦ by positivity)
    (fun t j ↦ rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub_le t u j)
    (tendsto_rpow_mul_norm_littlewoodPaleyBlockLp_heatSemigroup_sub u)
    (by simpa using ha.const_mul 2)

/-- *Strong continuity of the heat semigroup on $`B^s_{p,\infty}(\mathbb{T}^d)`.* For every
$`1 \le p \le \infty` and $`u \in B^s_{p,\infty}(\mathbb{T}^d)`, $`e^{t\Delta} u \to u` in
$`B^s_{p,\infty}(\mathbb{T}^d)` as $`t \to 0` exactly when {lean}`u` lies in the periodic little
Besov space $`b^s_{p,\infty}(\mathbb{T}^d)`, the closure of the trigonometric polynomials. At
$`p = \infty` this is the periodic little Hölder–Zygmund space $`c^s(\mathbb{T}^d)` inside
$`\mathcal{C}^s(\mathbb{T}^d)`. -/
theorem tendsto_heatSemigroup_iff_mem_littleBesov (u : BesovSpace φ s p ∞) :
    Tendsto (fun t ↦ heatSemigroup φ s p ∞ t u) (𝓝 0) (𝓝 u) ↔ u ∈ littleBesov φ s p := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · exact isClosed_littleBesov.mem_of_tendsto
      (hu.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦
        heatSemigroup_mem_littleBesov (ne_of_gt ht) u)
  · exact tendsto_heatSemigroup_of_tendsto_rpow_mul_norm_littlewoodPaleyBlockLp
      ((mem_littleBesov_iff_tendsto u).1 hu)

variable (φ s p q) in
/-- *The heat semigroup on $`B^s_{p,q}(\mathbb{T}^d)`, $`q < \infty`, as a strongly continuous
contraction semigroup*, for every $`1 \le p \le \infty`. Its operators are those of
{name}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup`, viewed as real-linear maps. -/
def heatContractionSemigroup (hq : q ≠ ⊤) :
    Semigroups.ContractionSemigroup (BesovSpace φ s p q) where
  toFun t := (heatSemigroup φ s p q t).restrictScalars ℝ
  map_zero' := by ext1 u; simp
  map_add' t₁ t₂ := by ext1 u; simp [add_comm t₁ t₂]
  continuousAt_zero' u := by
    simpa [ContinuousAt] using tendsto_heatSemigroup hq u
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_heatSemigroup_le t u

@[simp]
theorem heatContractionSemigroup_apply (hq : q ≠ ⊤) (t : ℝ≥0) (u : BesovSpace φ s p q) :
    heatContractionSemigroup φ s p q hq t u = heatSemigroup φ s p q t u :=
  (rfl)

/-- The heat semigroup maps the periodic little Besov space $`b^s_{p,\infty}(\mathbb{T}^d)` into
itself. -/
theorem heatSemigroup_mem_littleBesov_of_mem {u : BesovSpace φ s p ∞}
    (hu : u ∈ littleBesov φ s p) (t : ℝ≥0) : heatSemigroup φ s p ∞ t u ∈ littleBesov φ s p := by
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hu
  · exact heatSemigroup_mem_littleBesov ht u

variable (φ s p) in
/-- *The heat semigroup on the periodic little Besov space $`b^s_{p,\infty}(\mathbb{T}^d)` as a
strongly continuous contraction semigroup*, for every $`1 \le p \le \infty`; at $`p = \infty` this
is the heat semigroup on the periodic little Hölder–Zygmund space $`c^s(\mathbb{T}^d)`. Its
operators are the restrictions of those of {name}`TauCeti.UnitAddTorus.BesovSpace.heatSemigroup` on
$`B^s_{p,\infty}(\mathbb{T}^d)`, viewed as real-linear maps.
-/
def heatLittleContractionSemigroup :
    Semigroups.ContractionSemigroup (littleBesov φ s p) where
  toFun t := (((heatSemigroup φ s p ∞ t).comp (littleBesov φ s p).subtypeL).codRestrict _
    fun u ↦ by simpa using heatSemigroup_mem_littleBesov_of_mem u.property t).restrictScalars ℝ
  map_zero' := by ext1 u; ext1; simp
  map_add' t₁ t₂ := by ext1 u; ext1; simp [add_comm t₁ t₂]
  continuousAt_zero' u := by
    rw [ContinuousAt, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    simpa [Function.comp_def] using
      (tendsto_heatSemigroup_iff_mem_littleBesov u.val).2 u.property
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact norm_heatSemigroup_le t u.val

@[simp]
theorem coe_heatLittleContractionSemigroup_apply (t : ℝ≥0) (u : littleBesov φ s p) :
    (heatLittleContractionSemigroup φ s p t u : BesovSpace φ s p ∞) =
      heatSemigroup φ s p ∞ t u :=
  (rfl)

end BesovSpace

end StrongContinuity

end TauCeti.UnitAddTorus
