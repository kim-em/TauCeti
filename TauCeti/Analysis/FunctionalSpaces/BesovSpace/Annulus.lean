/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Analysis.SpecificLimits.DyadicSum
import scripts.DocRoles

set_option doc.verso true

/-!
# Reconstruction from pieces with spectra in dyadic annuli

Let $`0 < a`, $`b`, $`s \in \mathbb{R}` and $`1 \le p, q \le \infty`. Suppose that $`u_j \in L^p`,
$`j \ge 0`, has Fourier transform vanishing outside the dyadic annulus
$`2^j a \le \|\xi\| \le 2^j b` (for $`j = 0`, outside the ball of radius $`b`), and that
$`2^{js} \|u_j\|_p \le w_j` for some $`w \in \mathcal{l}^q`. Then the series $`\sum_j u_j` converges
in the tempered distributions to an element of the inhomogeneous Besov space $`B^s_{p,q}`, with

$`\|\sum_j u_j\|_{B^s_{p,q}} \le C \|w\|_{\mathcal{l}^q}`,

where $`C` depends only on the bump function, $`a`, $`b` and $`s`, not on $`p` or $`q`
({forward}`TauCeti.BesovSpace.exists_hasSum_toDistr_and_norm_le_of_annulus`; Bahouri–Chemin–Danchin,
Lemma 2.69).

This is how Besov regularity is recognised for a sum of pieces localised in dyadic annuli, as the
terms $`S_{j-1} f \cdot \Delta_j g` of Bony's paraproduct are. Unlike for pieces localised only in
balls, no sign condition on $`s` is needed: a block $`\Delta_k` meets only the boundedly many pieces
$`u_j` with $`|j - k|` bounded, so each block of the sum is a finite sum. For $`s \le 0` the series
need not converge in any $`L^p`, which is why its sum is taken in the tempered distributions.

## The argument

Choose $`L`, depending only on the bump function, $`a` and $`b`, with $`\Delta_k u_j = 0` unless
$`|j - k| < L`
({name}`TemperedDistribution.exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus`).

* _Convergence._ On the annulus of $`u_j` the Bessel potential $`J^{s-1}` costs a factor
  $`2^{j(s-1)}`
  ({name}`TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_isVanishingOn`), so
  $`\|J^{s-1} u_j\|_p \le C 2^{-j} w_j \le C 2^{-j} \|w\|`. The series $`\sum_j J^{s-1} u_j`
  therefore converges absolutely in $`L^p`, and applying the continuous map $`J^{1-s}` shows that
  $`\sum_j u_j` converges in the tempered distributions. This is the device used for the
  completeness of $`B^s_{p,q}`.
* _The Besov bound._ Applying $`\Delta_k` to the series,
  $`\Delta_k u = \sum_{k - L \le j < k + L} \Delta_k u_j`, so
  $`2^{ks} \|\Delta_k u\|_p \le C_0 2^{|s| L} \sum_{k - L \le j < k + L} w_j`, where $`C_0` bounds
  the blocks on $`L^p`. The window sums of $`w` have $`\mathcal{l}^q` norm at most $`2 L \|w\|`
  ({name}`lp.exists_eq_sum_Ico_sub_add_and_norm_le`).

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Lemma 2.69.
* H. Triebel, _Theory of Function Spaces_, Section 2.3.2.
-/

public section

noncomputable section

open MeasureTheory FourierTransform Distribution TemperedDistribution Metric
open scoped ENNReal SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

/-- *Convergence of a series of annular pieces.* If $`u_j \in L^p` has spectrum in the dyadic
annulus of radii $`2^j a` and $`2^j b` and $`2^{js} \|u_j\|_p` is bounded by an $`\mathcal{l}^q`
sequence, then $`\sum_j u_j` converges in the tempered distributions: the series
$`\sum_j J^{s-1} u_j` converges absolutely in $`L^p`. -/
private theorem exists_hasSum_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : ℕ → Lp F p (volume : Measure E))
    (w : lp (fun _ : ℕ ↦ ℝ) q)
    (hb : ∀ j : ℕ, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ)
    (ha' : ∀ j : ℕ, 0 < j → IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a)))
    (huw : ∀ j : ℕ, 2 ^ (s * j) * ‖u j‖ ≤ w j) :
    ∃ U : 𝓢'(E, F), HasSum (fun j ↦ (u j : 𝓢'(E, F))) U := by
  obtain ⟨C, hC, hJ⟩ :=
    exists_besselPotential_eq_and_norm_le_of_isVanishingOn (E := E) (F := F) (s - 1) ha b
  choose g hg hgC using fun j ↦ hJ j (u j) (hb j) (ha' j)
  have hq : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  obtain ⟨G, hG, -⟩ := exists_hasSum_and_norm_le_of_two_rpow_mul_le (t := fun j ↦ (j : ℝ)) hC
    (fun _ ↦ le_rfl)
    (fun j ↦ (huw j).trans ((Real.le_norm_self _).trans (lp.norm_apply_le_norm hq w j))) hgC
  -- `uⱼ = J^{1-s} gⱼ`, and `J^{1-s}` is continuous from `Lᵖ` to the tempered distributions.
  set T := besselPotential E F (1 - s) ∘L Lp.toTemperedDistributionCLM F volume p
  have hT (j : ℕ) : T (g j) = u j := by
    rw [ContinuousLinearMap.comp_apply, Lp.toTemperedDistributionCLM_apply, ← hg j,
      besselPotential_besselPotential_apply, show s - 1 + (1 - s) = 0 by ring,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  exact ⟨_, by simpa only [Function.comp_def, hT] using hG.map T T.continuous⟩

variable (φ : ContDiffBump (0 : E))

/-- *The blocks of a series of annular pieces.* There are $`K \ge 0` and $`L`, depending only on
{lean}`φ`, {lean}`a`, {lean}`b` and {lean}`s`, with the following property. If $`u_j \in L^p` has
spectrum in the dyadic annulus of radii $`2^j a` and $`2^j b` and $`\sum_j u_j = U` in the tempered
distributions, then the blocks $`\Delta_k U` are $`L^p` functions $`f_k` with
$`2^{ks} \|f_k\|_p \le K \sum_{k - L \le j < k + L} 2^{js} \|u_j\|_p`. -/
private theorem exists_littlewoodPaleyBlock_eq_and_le_of_hasSum (s : ℝ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    ∃ K : ℝ, ∃ L : ℕ, 0 ≤ K ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : ℕ → Lp F p (volume : Measure E))
      {U : 𝓢'(E, F)}, HasSum (fun j ↦ (u j : 𝓢'(E, F))) U →
      (∀ j : ℕ, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j : ℕ, 0 < j → IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
      ∃ f : ℕ → Lp F p (volume : Measure E), (∀ k, littlewoodPaleyBlock F φ k U = f k) ∧
        ∀ k : ℕ, 2 ^ (s * k) * ‖f k‖ ≤
          K * ∑ j ∈ Finset.Ico (k - L) (k + L), 2 ^ (s * j) * ‖u j‖ := by
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus (F := F) φ ha b
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  refine ⟨max C₀ 0 * 2 ^ (|s| * L), L, by positivity, fun {p} _ u U hU hb ha' ↦ ?_⟩
  -- `Δₖ U = ∑_{k - L ≤ j < k + L} Δₖ uⱼ`, and each `Δₖ uⱼ` is an `Lᵖ` function `gₖⱼ`.
  choose g hg hgC using fun k j ↦ hC₀ (p := p) k (u j)
  refine ⟨fun k ↦ ∑ j ∈ Finset.Ico (k - L) (k + L), g k j, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [littlewoodPaleyBlock_eq_sum_Ico_of_hasSum φ hU (fun j k ↦ hL j k _ (hb j) (ha' j)) k,
      Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hg k j
  · exact two_rpow_mul_norm_sum_Ico_le s (hgC k) k L

/-- *Reconstruction from pieces with spectra in dyadic annuli* (Bahouri–Chemin–Danchin, Lemma 2.69).
Let $`s : \mathbb{R}`, $`a > 0` and $`b : \mathbb{R}`. There is $`C`, depending only on {lean}`φ`,
{lean}`a`, {lean}`b` and {lean}`s`, with the following property. Let $`1 \le p, q \le \infty`, and
let $`u_j \in L^p` have Fourier transform vanishing outside the closed ball of radius $`2^j b` and,
for $`j > 0`, on the open ball of radius $`2^j a`. If $`2^{js} \|u_j\|_p \le w_j` for a sequence
$`w \in \mathcal{l}^q`, then $`\sum_j u_j` converges in the tempered distributions to an element
$`v` of the Besov space $`B^s_{p,q}` with $`\|v\| \le C \|w\|`. -/
theorem exists_hasSum_toDistr_and_norm_le_of_annulus (s : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
      (u : ℕ → Lp F p (volume : Measure E)) (w : lp (fun _ : ℕ ↦ ℝ) q),
      (∀ j : ℕ, IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ) →
      (∀ j : ℕ, 0 < j → IsVanishingOn (𝓕 (u j : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
      (∀ j : ℕ, 2 ^ (s * j) * ‖u j‖ ≤ w j) →
      ∃ v : BesovSpace F φ s p q,
        HasSum (fun j ↦ (u j : 𝓢'(E, F))) v.toDistr ∧ ‖v‖ ≤ C * ‖w‖ := by
  obtain ⟨K, L, hK, hKL⟩ := exists_littlewoodPaleyBlock_eq_and_le_of_hasSum (F := F) φ s ha b
  refine ⟨K * (2 * L), fun {p} _ {q} _ u w hb ha' huw ↦ ?_⟩
  obtain ⟨U, hU⟩ := exists_hasSum_of_annulus s ha b u w hb ha' huw
  obtain ⟨f, hf, hfu⟩ := hKL u hU hb ha'
  -- The window sums of `w`, as an element of `ℓ^q`; they dominate the weighted blocks of `U`.
  obtain ⟨W, hW, hWn⟩ := lp.exists_eq_sum_Ico_sub_add_and_norm_le w L
  have hle (k : ℕ) : 2 ^ (s * k) * ‖f k‖ ≤ (K • W) k := by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hW]
    exact (hfu k).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ huw j) hK)
  obtain ⟨v, hv, hvn⟩ := exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq f _ hf hle
  refine ⟨v, hv ▸ hU, hvn.trans ?_⟩
  calc ‖K • W‖ = K * ‖W‖ := by rw [norm_smul, Real.norm_of_nonneg hK]
    _ ≤ K * (2 * L * ‖w‖) := by gcongr
    _ = K * (2 * L) * ‖w‖ := by ring

end TauCeti.BesovSpace
