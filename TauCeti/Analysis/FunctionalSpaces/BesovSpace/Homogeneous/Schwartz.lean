/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Homogeneous.Realization
public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Analysis.Fourier.Bernstein
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.SpecificLimits.DyadicSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Schwartz functions and the homogeneous Besov spaces over $`L^2`

Let $`P_j`, $`j \in \mathbb{Z}`, be the homogeneous Littlewood–Paley blocks built from a bump
function $`\varphi` on a real inner product space $`E` of dimension $`n`. For a Schwartz function
$`f` the blocks $`P_j f` are $`L^2` functions with two kinds of control:

* at high frequencies they decay faster than every power of $`2^{-j}`, because $`f` lies in every
  inhomogeneous Besov space $`B^s_{2,\infty}` ({name}`SchwartzMap.memBesov`), whose blocks agree
  with the homogeneous ones for $`j \ge 1`;
* at low frequencies Bernstein's inequality from $`L^1` to $`L^2`
  ({name}`ContDiffBump.exists_eLpNorm_fourierMultiplierCLM_littlewoodPaley_le`) and the uniform
  $`L^1` bound of the blocks give $`\|P_j f\|_2 \le C 2^{jn/2} \|f\|_1`.

So $`2^{js} \|P_j f\|_2` is bounded over $`j \in \mathbb{Z}` exactly when the low-frequency weight
$`2^{j(s + n/2)}` stays bounded as $`j \to -\infty`, that is for $`s \ge -n/2`
({forward}`SchwartzMap.exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le`): every
Schwartz function lies in $`\dot B^s_{2,\infty}` for $`s \ge -n/2`
({forward}`SchwartzMap.memHomogeneousBesov_two_top`). The bound $`s \ge -n/2` cannot be lowered in
general, since $`\|P_j f\|_2` is comparable to $`2^{jn/2} |\mathcal{F} f (0)|` as $`j \to -\infty`.
For $`s > -n/2` the weighted blocks decay geometrically in both directions, so every Schwartz
function lies in $`\dot B^s_{2,q}` for every $`q \ne 0`
({forward}`SchwartzMap.memHomogeneousBesov_two`), in particular in the spaces $`\dot B^s_{2,1}` of
the data of the Strichartz estimates.

With $`\sigma = -s \le n/2` the bound reads $`\|P_j f\|_2 \le C 2^{j\sigma}`. Since the blocks are
self-adjoint, it bounds the pairing of $`f` with every $`v \in L^2` whose spectrum lies at the scale
$`2^j`, in the sense that $`v` is reproduced by the blocks $`P_{d + j}`, $`-L \le d < L`:
$`|\langle f, v\rangle| \le K 2^{j\sigma} \|v\|_2`
({forward}`SchwartzMap.exists_norm_inner_le_of_sum_fourierMultiplierCLM_eq`). The blocks of an
element $`u` of $`\dot B^s_{2,q}` are such functions, and so are their images $`A P_j u` under every
bounded operator $`A` on $`L^2` commuting with the $`L^2` Fourier multipliers, for every order
$`\sigma \le n/2` of the bound
({forward}`TauCeti.HomogeneousBesovSpace.exists_norm_inner_apply_block_le`). So under the
realisation condition $`s < n/2`, or $`s = n/2` and $`q \le 1`, the pairings
$`\langle f, A P_j u\rangle` are dominated by a summable sequence, uniformly over the operators $`A`
of norm at most $`1`
({forward}`TauCeti.HomogeneousBesovSpace.exists_summable_norm_inner_apply_block_le`), and the
pairings $`\langle f, P_j u\rangle` are absolutely summable
({forward}`TauCeti.HomogeneousBesovSpace.summable_norm_inner_toLp_block`): at $`s = n/2` the bound
with $`\sigma = s` is the weighted block norm $`2^{js} \|P_j u\|_2`, summable for $`q \le 1`, and
for $`s < n/2` the bounds with $`\sigma = s \pm \varepsilon`, $`\varepsilon = n/2 - s`, gain the
factor $`2^{-\varepsilon|j|}` over the weighted block norms, which are bounded for every $`q`. This
covers the homogeneous Sobolev spaces $`\dot H^s = \dot B^s_{2,2}` with $`s < n/2`. The uniformity
over $`A` is what lets the pairings of $`f` with the dyadic series of an evolution
$`\sum_j A(t) P_j u` be differentiated term by term in $`t`. For scalar $`f`, the sum of the
pairings $`\int f(x) P_j u(x)\,dx` is the value at $`f` of the realisation $`\sum_j P_j u` of $`u`
as a tempered distribution ({forward}`TauCeti.HomogeneousBesovSpace.hasSum_integral_mul_block`), and
the sum of the $`\langle f, P_j u\rangle` is its value at $`\operatorname{conj}(f)`
({forward}`TauCeti.HomogeneousBesovSpace.hasSum_inner_toLp_block`). This is how test functions are
paired with dyadic series of evolutions of homogeneous Besov and Sobolev data.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.1
  (Bernstein) and Section 2.3.
-/

public section

open MeasureTheory TemperedDistribution Filter Topology
open scoped ENNReal NNReal SchwartzMap ComplexConjugate InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

namespace SchwartzMap

/-- *The homogeneous blocks of a Schwartz function are bounded in $`\dot B^s_{2,\infty}`.* Let $`n`
be the dimension of {lean}`E` and $`s \ge -n/2`. For every Schwartz function {lean}`f` there is $`C`
such that $`2^{js} \|P_j f\|_2 \le C` for every $`j \in \mathbb{Z}`, where $`P_j` is the $`L^2`
Fourier multiplier with any symbol in $`L^{\infty}` almost everywhere equal to $`\psi_j`. -/
theorem exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le (f : 𝓢(E, F))
    (φ : ContDiffBump (0 : E)) {s : ℝ} (hs : -((Module.finrank ℝ E : ℝ) / 2) ≤ s) :
    ∃ C : ℝ, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
        (2 : ℝ) ^ (s * j) * ‖Lp.fourierMultiplierCLM F m (f.toLp 2)‖ ≤ C := by
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  -- High frequencies: the blocks of `f ∈ B^{s'}_{2,∞} ⊆ \dot B^{s'}_{2,∞}` for `s' = max s 1 > 0`.
  set s' : ℝ := max s 1
  obtain ⟨g, hg, hmem⟩ := memHomogeneousBesov_iff.1 ((f.memBesov φ s' 2 (q := ∞)
    ENNReal.top_ne_zero).memHomogeneousBesov (lt_max_of_lt_right one_pos) ENNReal.top_ne_zero)
  obtain ⟨K, hK⟩ := memℓp_infty_iff.1 hmem
  have hgm (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E))
      (hm : m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))) :
      Lp.fourierMultiplierCLM F m (f.toLp 2) = g j :=
    Lp.toTemperedDistribution_injective <| by
      dsimp only
      rw [← hg, ← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ hm,
        Lp.toTemperedDistribution_toLp_eq]
  -- Low frequencies: Bernstein's inequality from `L¹`, `‖Pⱼ f‖₂ ≤ C 2^{jn/2} ‖f‖₁`.
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_fourierMultiplierCLM_littlewoodPaley_le_eLpNorm (F := F)
    le_rfl one_le_two
  set A : ℝ≥0∞ := C * eLpNorm f 1 volume
  have hlow (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E))
      (hm : m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))) :
      ‖Lp.fourierMultiplierCLM F m (f.toLp 2)‖ ≤ A.toReal * (2 : ℝ) ^ (n / 2 * j) := by
    have hexp : ((2 : ℝ) ^ j) ^ (n * ((1 : ℝ≥0∞).toReal⁻¹ - (2 : ℝ≥0∞).toReal⁻¹)) =
        (2 : ℝ) ^ (n / 2 * j) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul zero_le_two]
      congr 1
      simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
      ring
    have h := hC j m hm (f.toLp 2)
    rw [eLpNorm_congr_ae (f.coeFn_toLp two_ne_zero volume), hexp, mul_right_comm] at h
    rw [Lp.norm_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ (n / 2 * j)),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (f.memLp 1 one_ne_zero volume).eLpNorm_ne_top) ENNReal.ofReal_ne_top) h
  refine ⟨max K A.toReal, fun j m hm ↦ ?_⟩
  rcases le_or_gt 0 j with hj | hj
  · -- For `j ≥ 0`, `2^{js} ≤ 2^{js'}`.
    refine le_max_of_le_left ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
      one_le_two (mul_le_mul_of_nonneg_right (le_max_left s 1) (Int.cast_nonneg_iff.2 hj)))
      (norm_nonneg _)).trans ?_)
    rw [hgm j m hm]
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (s' * j))] using
      hK ⟨j, rfl⟩
  · -- For `j < 0`, `2^{js} 2^{jn/2} = 2^{j(s + n/2)} ≤ 1`.
    refine le_max_of_le_right ((mul_le_mul_of_nonneg_left (hlow j m hm) (by positivity)).trans ?_)
    rw [mul_left_comm, ← Real.rpow_add two_pos]
    refine mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.rpow_le_one_of_one_le_of_nonpos
      one_le_two ?_)
    nlinarith [(Int.cast_lt_zero.2 hj : (j : ℝ) < 0)]

/-- *Schwartz functions lie in $`\dot B^s_{2,\infty}` for $`s \ge -n/2`*, where $`n` is the
dimension of {lean}`E`: the weighted blocks $`2^{js} \|P_j f\|_2` of a Schwartz function {lean}`f`
are bounded over $`j \in \mathbb{Z}`. This is the case $`p = 2`, $`q = \infty` of the homogeneous
Besov membership, the exponents of the $`L^2` multiplier calculus. -/
theorem memHomogeneousBesov_two_top (f : 𝓢(E, F)) (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : -((Module.finrank ℝ E : ℝ) / 2) ≤ s) :
    (f : 𝓢'(E, F)).MemHomogeneousBesov φ s 2 ∞ := by
  obtain ⟨C, hC⟩ := f.exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le φ hs
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine (memHomogeneousBesov_iff_memℓp (f := fun j ↦ Lp.fourierMultiplierCLM F (m j) (f.toLp 2))
    fun j ↦ ?_).2 (memℓp_infty_iff.2 ⟨C, ?_⟩)
  · rw [← homogeneousLittlewoodPaleyBlock_toTemperedDistribution φ (hm j),
      Lp.toTemperedDistribution_toLp_eq]
  · rintro _ ⟨j, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (by positivity)]
    exact hC j (m j) (hm j)

/-- *Schwartz functions lie in $`\dot B^s_{2,q}` for $`s > -n/2`*, where $`n` is the dimension of
{lean}`E`, for every $`q \ne 0`; in particular in $`\dot B^s_{2,1}`, the data space of the
Strichartz estimates. Their weighted blocks are bounded at the orders $`-n/2` and $`s + 1`, so at
the order {lean}`s` they decay geometrically in both directions. -/
theorem memHomogeneousBesov_two (f : 𝓢(E, F)) (φ : ContDiffBump (0 : E)) {s : ℝ} {q : ℝ≥0∞}
    (hs : -((Module.finrank ℝ E : ℝ) / 2) < s) (hq : q ≠ 0) :
    (f : 𝓢'(E, F)).MemHomogeneousBesov φ s 2 q :=
  (f.memHomogeneousBesov_two_top φ le_rfl).of_lt_of_lt
    (f.memHomogeneousBesov_two_top φ (by linarith)) hs (lt_add_one s) hq

/-- *Pairing a Schwartz function with a function at frequency scale $`2^j`.* Let $`n` be the
dimension of {lean}`E`, $`\sigma \le n/2` and $`L : \mathbb{N}`. For every Schwartz function
{lean}`f` there is $`K` such that $`\|\langle f, v\rangle\| \le K 2^{j\sigma} \|v\|_2` for every
$`j \in \mathbb{Z}` and every $`v \in L^2` reproduced by the blocks $`P_{d + j}`, $`-L \le d < L`,
that is with $`\sum_{-L \le d < L} P_{d + j} v = v`, where $`P_k` is the $`L^2` Fourier multiplier
with any symbol in $`L^{\infty}` almost everywhere equal to $`\psi_k`. -/
theorem exists_norm_inner_le_of_sum_fourierMultiplierCLM_eq (f : 𝓢(E, F))
    (φ : ContDiffBump (0 : E)) {σ : ℝ} (hσ : σ ≤ (Module.finrank ℝ E : ℝ) / 2) (L : ℕ) :
    ∃ K : ℝ≥0, ∀ {m : ℤ → Lp ℂ ∞ (volume : Measure E)},
      (∀ k, m k =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ)) →
      ∀ (j : ℤ) (v : Lp F 2 (volume : Measure E)),
        ∑ d ∈ Finset.Ico (-(L : ℤ)) L, Lp.fourierMultiplierCLM F (m (d + j)) v = v →
          ‖⟪f.toLp 2, v⟫_ℂ‖ ≤ K * (2 : ℝ) ^ (σ * j) * ‖v‖ := by
  obtain ⟨C, hC⟩ := f.exists_two_rpow_mul_norm_fourierMultiplierCLM_littlewoodPaley_le φ
    (s := -σ) (by linarith)
  refine ⟨(max C 0).toNNReal * ∑ d ∈ Finset.Ico (-(L : ℤ)) L, (2 : ℝ≥0) ^ (σ * d),
    fun {m} hm j v hv ↦ ?_⟩
  -- `‖Pₖ f‖₂ ≤ C 2^{kσ}`.
  have hf (k : ℤ) : ‖Lp.fourierMultiplierCLM F (m k) (f.toLp 2)‖ ≤
      max C 0 * (2 : ℝ) ^ (σ * k) := by
    have h := hC k (m k) (hm k)
    rw [neg_mul, Real.rpow_neg zero_le_two, inv_mul_le_iff₀ (by positivity)] at h
    rw [mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg zero_le_two _))
  simp only [NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_ofNat,
    Real.coe_toNNReal _ (le_max_right C 0)]
  -- Write `v` as the sum of its blocks and move each `P_{d + j}` onto `f`.
  have e1 : ‖⟪f.toLp 2, v⟫_ℂ‖ = ‖∑ d ∈ Finset.Ico (-(L : ℤ)) L,
      ⟪Lp.fourierMultiplierCLM F (m (d + j)) (f.toLp 2), v⟫_ℂ‖ := by
    conv_lhs => rw [← hv, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    exact ((Lp.isSelfAdjoint_fourierMultiplierCLM
      (Lp.star_eq_self_of_ae_eq_ofReal (hm (d + j)))).isSymmetric _ _).symm
  have e2 : ‖∑ d ∈ Finset.Ico (-(L : ℤ)) L,
      ⟪Lp.fourierMultiplierCLM F (m (d + j)) (f.toLp 2), v⟫_ℂ‖ ≤
        ∑ d ∈ Finset.Ico (-(L : ℤ)) L, max C 0 * (2 : ℝ) ^ (σ * d) * (2 : ℝ) ^ (σ * j) * ‖v‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((hf (d + j)).trans
      (le_of_eq ?_)) (norm_nonneg v))
    rw [Int.cast_add, mul_add, Real.rpow_add two_pos, mul_assoc]
  have e3 : ∑ d ∈ Finset.Ico (-(L : ℤ)) L, max C 0 * (2 : ℝ) ^ (σ * d) * (2 : ℝ) ^ (σ * j) * ‖v‖ =
      max C 0 * (∑ d ∈ Finset.Ico (-(L : ℤ)) L, (2 : ℝ) ^ (σ * d)) * (2 : ℝ) ^ (σ * j) * ‖v‖ := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact e1.trans_le (e2.trans_eq e3)

end SchwartzMap

namespace TauCeti.HomogeneousBesovSpace

variable {φ : ContDiffBump (0 : E)} {σ : ℝ}

variable (φ) in
/-- *Schwartz functions against operators applied to the blocks of $`\dot B^\sigma_{2,q}`.* Let $`n`
be the dimension of {lean}`E` and $`\tau \le n/2`. For every Schwartz function {lean}`f` there is
$`K` such that $`\|\langle f, A P_j u\rangle\| \le K 2^{j\tau} \|A P_j u\|_2` for every
$`u \in \dot B^\sigma_{2,q}`, every $`j \in \mathbb{Z}` and every bounded operator $`A` on $`L^2`
commuting with the $`L^2` Fourier multipliers; with $`A` the identity this bounds the pairings with
the blocks themselves. The order {lean}`τ` is independent of the regularity {lean}`σ` of $`u`. -/
theorem exists_norm_inner_apply_block_le {q : ℝ≥0∞} {τ : ℝ}
    (hτ : τ ≤ (Module.finrank ℝ E : ℝ) / 2) (f : 𝓢(E, F)) :
    ∃ K : ℝ≥0, ∀ A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E),
      (∀ (n : Lp ℂ ∞ (volume : Measure E)) (x : Lp F 2 (volume : Measure E)),
        A (Lp.fourierMultiplierCLM F n x) = Lp.fourierMultiplierCLM F n (A x)) →
      ∀ (u : HomogeneousBesovSpace F φ σ 2 q) (j : ℤ),
        ‖⟪f.toLp 2, A (u.block j)⟫_ℂ‖ ≤ K * (2 : ℝ) ^ (τ * j) * ‖A (u.block j)‖ := by
  obtain ⟨L, hL⟩ := exists_sum_fourierMultiplierCLM_block_eq (G := F) (s := σ) (q := q) φ
  obtain ⟨K, hK⟩ := f.exists_norm_inner_le_of_sum_fourierMultiplierCLM_eq φ hτ L
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  -- `A Pⱼ u` is reproduced by the blocks that reproduce `Pⱼ u`, since `A` commutes with them.
  refine ⟨K, fun A hA u j ↦ hK hm j (A (u.block j)) ?_⟩
  simp_rw [← hA, ← map_sum, hL hm u j]

/-- *Pairings of a Schwartz function with contractions applied to the blocks of
$`\dot B^\sigma_{2,q}`* are dominated by a summable sequence under the realisation condition:
$`\sigma < n/2`, or $`\sigma = n/2` and $`q \le 1`, where $`n` is the dimension of {lean}`E`. For
every Schwartz function {lean}`f` there is a summable $`a : \mathbb{Z} \to \mathbb{R}` with
$`\|\langle f, A P_j u\rangle\| \le a(j)` for every $`j \in \mathbb{Z}` and every operator $`A` on
$`L^2` of norm at most $`1` commuting with the $`L^2` Fourier multipliers, such as the propagators
$`\cos(tD)` of the wave equation at all times $`t` at once. At $`\sigma = n/2` the pairings are
bounded by the weighted block norms, which are summable for $`q \le 1`. Below it they are bounded by
$`2^{-\varepsilon|j|}` times the weighted block norms, with $`\varepsilon = n/2 - \sigma`, and the
weighted block norms are bounded for every {lean}`q`; in particular this covers the homogeneous
Sobolev spaces $`\dot H^\sigma = \dot B^\sigma_{2,2}`, $`\sigma < n/2`. -/
theorem exists_summable_norm_inner_apply_block_le {q : ℝ≥0∞}
    (hσ : RealizationCondition E σ 2 q) (u : HomogeneousBesovSpace F φ σ 2 q) (f : 𝓢(E, F)) :
    ∃ a : ℤ → ℝ, Summable a ∧
      ∀ A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E),
        (∀ (n : Lp ℂ ∞ (volume : Measure E)) (x : Lp F 2 (volume : Measure E)),
          A (Lp.fourierMultiplierCLM F n x) = Lp.fourierMultiplierCLM F n (A x)) → ‖A‖ ≤ 1 →
        ∀ j : ℤ, ‖⟪f.toLp 2, A (u.block j)⟫_ℂ‖ ≤ a j := by
  -- `‖⟪f, A Pⱼ u⟫‖ ≤ K 2^{(τ - σ) j} ‖2^{jσ} Pⱼ u‖`.
  have hweight {τ : ℝ} (hτ : τ ≤ (Module.finrank ℝ E : ℝ) / 2) :
      ∃ K : ℝ≥0, ∀ A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E),
        (∀ (n : Lp ℂ ∞ (volume : Measure E)) (x : Lp F 2 (volume : Measure E)),
          A (Lp.fourierMultiplierCLM F n x) = Lp.fourierMultiplierCLM F n (A x)) → ‖A‖ ≤ 1 →
        ∀ j : ℤ, ‖⟪f.toLp 2, A (u.block j)⟫_ℂ‖ ≤
          K * (2 : ℝ) ^ ((τ - σ) * j) * ‖u.weightedBlocks j‖ := by
    obtain ⟨K, hK⟩ := exists_norm_inner_apply_block_le (σ := σ) (q := q) φ hτ f
    refine ⟨K, fun A hA hA₁ j ↦ (hK A hA u j).trans ?_⟩
    have hAu : ‖A (u.block j)‖ ≤ ‖u.block j‖ :=
      (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA₁)
    refine (mul_le_mul_of_nonneg_left hAu (by positivity)).trans_eq ?_
    rw [norm_weightedBlocks_apply, ← mul_assoc, mul_assoc (K : ℝ) (2 ^ ((τ - σ) * j)),
      ← Real.rpow_add two_pos, sub_mul, sub_add_cancel]
  rcases hσ with hσ | ⟨hσ, hq⟩
  · -- Below the critical regularity the pairings gain `2^{-ε|j|}`, `ε = n/2 - σ`, over the
    -- bounded weighted block norms.
    have hσ' : σ < (Module.finrank ℝ E : ℝ) / 2 := by simpa [div_eq_mul_inv] using hσ
    set ε := (Module.finrank ℝ E : ℝ) / 2 - σ
    have hε : 0 < ε := sub_pos.2 hσ'
    obtain ⟨K₁, hK₁⟩ := hweight (τ := σ + ε) (by simp [ε])
    obtain ⟨K₂, hK₂⟩ := hweight (τ := σ - ε) (by linarith)
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 ((lp.memℓp u.weightedBlocks).of_exponent_ge le_top)
    have hC' (j : ℤ) : ‖u.weightedBlocks j‖ ≤ C := hC ⟨j, rfl⟩
    -- Each of the two bounds, with the decay `2^{-ε|j|}` on its side of `j = 0`, is dominated by
    -- `(K₁ + K₂) C 2^{-ε|j|}`.
    have hdom {K : ℝ≥0} {τ : ℝ} {j : ℤ} {z : ℂ} (hK : (K : ℝ) ≤ K₁ + K₂)
        (hexp : (τ - σ) * j = -ε * |(j : ℝ)|)
        (h : ‖z‖ ≤ K * (2 : ℝ) ^ ((τ - σ) * j) * ‖u.weightedBlocks j‖) :
        ‖z‖ ≤ ((K₁ : ℝ) + K₂) * C * 2 ^ (-ε * |(j : ℝ)|) := by
      refine h.trans ?_
      rw [hexp, mul_right_comm]
      gcongr
      exact hC' j
    refine ⟨fun j ↦ ((K₁ : ℝ) + K₂) * C * 2 ^ (-ε * |(j : ℝ)|),
      (summable_two_rpow_neg_mul_abs hε).mul_left _, fun A hA hA₁ j ↦ ?_⟩
    rcases lt_or_ge j 0 with hj | hj
    · refine hdom (le_add_of_nonneg_right K₂.coe_nonneg) ?_ (hK₁ A hA hA₁ j)
      rw [abs_of_neg (Int.cast_lt_zero.2 hj)]
      ring
    · refine hdom (le_add_of_nonneg_left K₁.coe_nonneg) ?_ (hK₂ A hA hA₁ j)
      rw [abs_of_nonneg (Int.cast_nonneg hj)]
      ring
  · -- At the critical regularity the weighted block norms are summable, since `q ≤ 1`.
    obtain ⟨K, hK⟩ := hweight (τ := σ) (by simp [hσ, div_eq_mul_inv])
    refine ⟨fun j ↦ (K : ℝ) * ‖u.weightedBlocks j‖,
      by simpa using ((lp.memℓp u.weightedBlocks).of_exponent_ge hq).summable (by simp)
        |>.mul_left (K : ℝ),
      fun A hA hA₁ j ↦ (hK A hA hA₁ j).trans_eq ?_⟩
    rw [sub_self, zero_mul, Real.rpow_zero, mul_one]

/-- *The pairings of a Schwartz function with the blocks of $`\dot B^\sigma_{2,q}` are absolutely
summable* under the realisation condition: $`\sigma < n/2`, or $`\sigma = n/2` and $`q \le 1`, where
$`n` is the dimension of {lean}`E`. This is the case of the identity operator in
{name}`TauCeti.HomogeneousBesovSpace.exists_summable_norm_inner_apply_block_le`; in particular it
covers the homogeneous Sobolev spaces $`\dot H^\sigma = \dot B^\sigma_{2,2}`, $`\sigma < n/2`. -/
theorem summable_norm_inner_toLp_block {q : ℝ≥0∞} (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace F φ σ 2 q) (f : 𝓢(E, F)) :
    Summable fun j ↦ ‖⟪f.toLp 2, u.block j⟫_ℂ‖ := by
  obtain ⟨a, ha, hle⟩ := exists_summable_norm_inner_apply_block_le hσ u f
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun j ↦ hle (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl) ContinuousLinearMap.norm_id_le j) ha

/-- *The realisation paired with a Schwartz function.* Let $`u \in \dot B^\sigma_{2,q}` with
$`\sigma < n/2`, or $`\sigma = n/2` and $`q \le 1`. The value of the realisation $`\sum_j P_j u` of
{lean}`u` at a Schwartz function {lean}`ψ` is the sum of the pairings $`\int \psi(x) P_j u(x)\,dx`.
These pairings are $`\langle \operatorname{conj}(\psi), P_j u\rangle`, so the series also converges
absolutely, by {name}`summable_norm_inner_toLp_block`. -/
theorem hasSum_integral_mul_block {q : ℝ≥0∞} (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace ℂ φ σ 2 q) (ψ : 𝓢(E, ℂ)) :
    HasSum (fun j ↦ ∫ x, ψ x * u.block j x) (realization hσ u ψ) := by
  set χ := SchwartzMap.conjCLM ψ
  -- `ψ x * v = ⟪conj (ψ x), v⟫`.
  have hconj (j : ℤ) : ∫ x, ψ x * u.block j x = ⟪χ.toLp 2, u.block j⟫_ℂ := by
    rw [← χ.integral_inner_eq_inner_toLp]
    congr 1
    ext x
    rw [SchwartzMap.conjCLM_apply, RCLike.inner_apply, RCLike.conj_conj, mul_comm]
  have hsummable : Summable fun j ↦ ∫ x, ψ x * u.block j x :=
    Summable.of_norm (by simpa only [hconj] using summable_norm_inner_toLp_block hσ u χ)
  -- The partial sums over `(a, b]` tend both to the sum and to the realisation.
  convert hsummable.hasSum
  refine tendsto_nhds_unique (((continuous_eval_const ψ).tendsto _).comp
    (tendsto_sum_realization _ u))
    ((hsummable.hasSum.comp Finset.tendsto_Ioc_atBot_prod_atTop).congr fun ab ↦ ?_)
  have heval (v : ℤ → 𝓢'(E, ℂ)) (s : Finset ℤ) : (∑ j ∈ s, v j) ψ = ∑ j ∈ s, v j ψ :=
    map_sum (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ ψ) v s
  simp only [Function.comp_apply, heval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coe_block, Lp.toTemperedDistribution_apply]
  simp_rw [smul_eq_mul]

/-- *The realisation paired with a Schwartz function, in inner product form.* Let
$`u \in \dot B^\sigma_{2,q}` with $`\sigma < n/2`, or $`\sigma = n/2` and $`q \le 1`. The pairings
$`\langle \psi, P_j u\rangle = \int \operatorname{conj}(\psi(x)) P_j u(x)\,dx` sum to the value of
the realisation of {lean}`u` at $`\operatorname{conj}(\psi)`. -/
theorem hasSum_inner_toLp_block {q : ℝ≥0∞} (hσ : RealizationCondition E σ 2 q)
    (u : HomogeneousBesovSpace ℂ φ σ 2 q) (ψ : 𝓢(E, ℂ)) :
    HasSum (fun j ↦ ⟪ψ.toLp 2, u.block j⟫_ℂ) (realization hσ u (SchwartzMap.conjCLM ψ)) := by
  convert hasSum_integral_mul_block hσ u (SchwartzMap.conjCLM ψ) using 2 with j
  rw [← ψ.integral_inner_eq_inner_toLp]
  congr 1
  ext x
  rw [SchwartzMap.conjCLM_apply, RCLike.inner_apply, mul_comm]

end TauCeti.HomogeneousBesovSpace
