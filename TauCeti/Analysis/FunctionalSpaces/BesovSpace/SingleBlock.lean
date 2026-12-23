/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.PlaneWave
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.One
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Paraproduct.Basic
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.RealInterpolation
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Bony's decomposition for factors with a single Littlewood–Paley block

Bony's decomposition $`u v = T_u v + T_v u + R(u, v)`
({name}`TauCeti.BesovSpace.lowPass_smul_lowPass`) sorts the products $`\Delta_k u \cdot \Delta_l v`
of Littlewood–Paley blocks by the relative size of the two frequencies: with gap $`N`, the
paraproduct $`T_u v = \sum_j S_{j-N} u \cdot \Delta_j v` collects the pairs with $`k + N < l`, the
paraproduct $`T_v u = \sum_j \Delta_j u \cdot S_{j-N} v` those with $`l + N < k`, and the resonant
part $`R(u, v) = \sum_j \Delta_j u \cdot \sum_{|k - j| \le N} \Delta_k v` those with
$`|k - l| \le N`. Here $`S_m = \sum_{k < m} \Delta_k` ({name}`TauCeti.BesovSpace.lowPass`), so for
$`N = 1` the cut-off $`S_{j-1}` sums the blocks of index at most $`j - 2`, the convention of
Bahouri–Chemin–Danchin. When a factor has a single nonzero block the three series can be computed
exactly, and this file does so for the two basic examples.

* *Two factors at the same frequency.* If $`u` and $`v` each have only the block of index $`m`, then
  every term of both paraproducts vanishes and the resonant part is the single product
  $`\Delta_m u \cdot \Delta_m v`
  ({forward}`TauCeti.BesovSpace.hasSum_block_smul_sum_block_of_block_eq_zero`). For the plane wave
  $`e_{\xi}(x) = \mathbf{e}(\langle x, \xi \rangle)` with
  $`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, which is
  its own block of index $`j + 1`
  ({forward}`TauCeti.BesovSpace.block_eq_ite_of_toDistr_eq_fourierInv_delta`), this says that
  $`T_{e_{\xi}} e_{\xi} = 0` and that the resonant part carries the whole product
  $`e_{\xi} \cdot e_{\xi} = e_{2\xi}`, of twice the frequency
  ({forward}`TauCeti.BesovSpace.hasSum_block_smul_sum_block_of_toDistr_eq_fourierInv_delta`). A
  plane wave of low frequency, $`\|\xi\| \le \operatorname{rIn}(\varphi)`, is instead its own block
  of index $`0`
  ({forward}`TauCeti.BesovSpace.block_eq_ite_of_toDistr_eq_fourierInv_delta_of_norm_le`).
* *The constant $`1`.* The constant function $`1` is its own low-frequency block $`\Delta_0`
  ({name}`TauCeti.BesovSpace.block_eq_ite_of_toDistr_eq_volume`), so $`S_m 1 = 1` for $`m \ge 1` and
  $`S_0 1 = 0`. Hence, for every $`v`, $`T_1 v = \sum_{j > N} \Delta_j v`, every term of $`T_v 1`
  vanishes, and $`R(1, v) = \sum_{k \le N} \Delta_k v`; the three series add up to $`v`
  ({forward}`TauCeti.BesovSpace.hasSum_paraproduct_add_paraproduct_add_resonant_of_toDistr_eq_volume`).
  For $`N = 1` this is $`T_1 v = \sum_{j \ge 2} \Delta_j v` and
  $`R(1, v) = \Delta_0 v + \Delta_1 v`. The check pins the convention for the cut-offs: with the
  inclusive cut-offs $`S'_j = \sum_{k \le j} \Delta_k` in place of $`S_j`, the paraproduct is
  $`\sum_{j \ge 1} \Delta_j v` and the three terms add up to $`v + \Delta_1 v`, counting the pair of
  adjacent indices $`(0, 1)` both in the paraproduct and in the resonant part; for a gap $`N > 0`
  they add up to $`v + \Delta_N v`
  ({forward}`TauCeti.BesovSpace.hasSum_lowPass_add_one_sub_paraproducts_add_resonant_of_toDistr_eq_volume`).
  So Bony's decomposition with the inclusive cut-offs fails for every $`v` with $`\Delta_N v \ne 0`.

Each example has a single block, which is a bounded function, so it lies in $`B^s_{\infty,q}` for
every $`s` and $`q` ({name}`TemperedDistribution.memBesov_of_littlewoodPaleyBlock_eq_ite`), in
particular in every Hölder–Zygmund space $`\mathcal{C}^s = B^s_{\infty,\infty}`
({name}`TemperedDistribution.memBesov_toTemperedDistribution_volume`,
{forward}`TemperedDistribution.memBesov_fourierInv_delta`). The Besov norm of the plane wave
$`e_{\xi}` of block index $`j + 1` is $`2^{(j+1)s}`
({forward}`TauCeti.BesovSpace.norm_eq_of_toDistr_eq_fourierInv_delta`), whereas $`1` has norm $`1`:
multiplying $`1` by $`e_{\xi}`, a function of modulus $`1`, multiplies its norm by $`2^{(j+1)s}`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Section 2.6
  (Bony's decomposition).
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Real
open scoped ENNReal SchwartzMap RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

namespace TauCeti.BesovSpace

variable {φ : ContDiffBump (0 : E)} {s s' : ℝ} {p q q' : ℝ≥0∞} [Fact (1 ≤ p)]

section SingleBlock

variable {p₁ p₂ r : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [p₁.HolderTriple p₂ r]

/-- *The paraproduct $`T_u v` of two factors at the same frequency vanishes term by term.* If
{lean}`u` and {lean}`v` each have only the block of index {lean}`m`, then
$`S_{j-N} u \cdot \Delta_j v = 0` for every {lean}`j`. -/
theorem lowPass_smul_block_eq_zero_of_block_eq_zero (N : ℕ) {u : BesovSpace ℂ φ s p₁ q}
    {v : BesovSpace F φ s' p₂ q'} {m : ℕ} (hu : ∀ k, k ≠ m → u.block k = 0)
    (hv : ∀ k, k ≠ m → v.block k = 0) (j : ℕ) :
    (u.lowPass (j - N) • v.block j : Lp F r (volume : Measure E)) = 0 :=
  lowPass_smul_block_eq_zero N j fun k hkj ↦
    (eq_or_ne j m).imp (fun hj ↦ hu k (by omega)) (hv j)

/-- *The paraproduct $`T_v u` of two factors at the same frequency vanishes term by term.* If
{lean}`u` and {lean}`v` each have only the block of index {lean}`m`, then
$`\Delta_j u \cdot S_{j-N} v = 0` for every {lean}`j`. -/
theorem block_smul_lowPass_eq_zero_of_block_eq_zero (N : ℕ) {u : BesovSpace ℂ φ s p₁ q}
    {v : BesovSpace F φ s' p₂ q'} {m : ℕ} (hu : ∀ k, k ≠ m → u.block k = 0)
    (hv : ∀ k, k ≠ m → v.block k = 0) (j : ℕ) :
    (u.block j • v.lowPass (j - N) : Lp F r (volume : Measure E)) = 0 :=
  block_smul_lowPass_eq_zero N j fun k hkj ↦
    (eq_or_ne j m).symm.imp (hu j) fun hj ↦ hv k (by omega)

/-- *The terms of the resonant part of two factors at the same frequency.* If {lean}`u` and
{lean}`v` each have only the block of index {lean}`m`, then the {lean}`j`-th term
$`\Delta_j u \cdot \sum_{|k - j| \le N} \Delta_k v` of $`R(u, v)` is $`\Delta_m u \cdot \Delta_m v`
for $`j = m` and vanishes otherwise. -/
theorem block_smul_sum_block_eq_ite_of_block_eq_zero (N : ℕ) {u : BesovSpace ℂ φ s p₁ q}
    {v : BesovSpace F φ s' p₂ q'} {m : ℕ} (hu : ∀ k, k ≠ m → u.block k = 0)
    (hv : ∀ k, k ≠ m → v.block k = 0) (j : ℕ) :
    (u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k : Lp F r (volume : Measure E)) =
      if j = m then (u.block m • v.block m : Lp F r (volume : Measure E)) else 0 := by
  split_ifs with hjm
  · subst hjm
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_Icc.2 ⟨Nat.sub_le j N, Nat.le_add_right j N⟩)
      fun k _ hk ↦ hv k hk]
  · rw [hu j hjm, Lp.zero_smul]

/-- *The resonant part of two factors at the same frequency is their product.* If {lean}`u` and
{lean}`v` each have only the block of index {lean}`m`, then for every gap {lean}`N` the resonant
part $`R(u, v) = \sum_j \Delta_j u \cdot \sum_{|k - j| \le N} \Delta_k v` is the product
$`\Delta_m u \cdot \Delta_m v`, while both paraproducts vanish term by term
({name}`TauCeti.BesovSpace.lowPass_smul_block_eq_zero_of_block_eq_zero`,
{name}`TauCeti.BesovSpace.block_smul_lowPass_eq_zero_of_block_eq_zero`). -/
theorem hasSum_block_smul_sum_block_of_block_eq_zero [Fact (1 ≤ r)] (N : ℕ)
    {u : BesovSpace ℂ φ s p₁ q}
    {v : BesovSpace F φ s' p₂ q'} {m : ℕ} (hu : ∀ k, k ≠ m → u.block k = 0)
    (hv : ∀ k, k ≠ m → v.block k = 0) :
    HasSum (fun j ↦ ((u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k :
        Lp F r (volume : Measure E)) : 𝓢'(E, F)))
      ((u.block m • v.block m : Lp F r (volume : Measure E)) : 𝓢'(E, F)) := by
  simp_rw [block_smul_sum_block_eq_ite_of_block_eq_zero N hu hv, apply_ite (fun f :
    Lp F r (volume : Measure E) ↦ (f : 𝓢'(E, F))), Lp.toTemperedDistribution_zero]
  exact hasSum_ite_eq m _

end SingleBlock

section PlaneWave

/-- *The blocks of a plane wave of dyadic frequency.* If the tempered distribution of
$`u \in B^s_{\infty,q}` is the plane wave $`e_{\xi} = \mathcal{F}^- \delta_{\xi}` with
$`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, then
$`\Delta_{j+1} u` is the bounded function {lean}`fun x : E ↦ 𝐞 ⟪x, ξ⟫` and all other blocks of
{lean}`u` vanish. -/
theorem block_eq_ite_of_toDistr_eq_fourierInv_delta {u : BesovSpace ℂ φ s ∞ q} {ξ : E}
    (hu : u.toDistr = 𝓕⁻ (delta ξ)) {j : ℕ} (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖)
    (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (k : ℕ) :
    u.block k = if k = j + 1 then (memLp_top_fourierChar_inner ξ).toLp _ else 0 :=
  Lp.toTemperedDistribution_injective <| by
    simp only [coe_block, hu, littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le φ h₁ h₂]
    split_ifs
    · exact (TauCeti.toTemperedDistribution_toLp_fourierChar_inner ξ).symm
    · simp

/-- *The blocks of a plane wave of low frequency.* If the tempered distribution of
$`u \in B^s_{\infty,q}` is the plane wave $`e_{\xi} = \mathcal{F}^- \delta_{\xi}` with
{lean}`‖ξ‖ ≤ φ.rIn`, then $`\Delta_0 u` is the bounded function {lean}`fun x : E ↦ 𝐞 ⟪x, ξ⟫` and all
other blocks of {lean}`u` vanish. -/
theorem block_eq_ite_of_toDistr_eq_fourierInv_delta_of_norm_le {u : BesovSpace ℂ φ s ∞ q}
    {ξ : E} (hu : u.toDistr = 𝓕⁻ (delta ξ)) (hξ : ‖ξ‖ ≤ φ.rIn) (k : ℕ) :
    u.block k = if k = 0 then (memLp_top_fourierChar_inner ξ).toLp _ else 0 :=
  Lp.toTemperedDistribution_injective <| by
    simp only [coe_block, hu, littlewoodPaleyBlock_fourierInv_delta_of_norm_le φ hξ]
    split_ifs
    · exact (TauCeti.toTemperedDistribution_toLp_fourierChar_inner ξ).symm
    · simp

/-- *A plane wave of dyadic frequency lies in every Hölder–Zygmund space.* If
$`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, then the
plane wave $`e_{\xi} = \mathcal{F}^- \delta_{\xi}` lies in $`B^s_{\infty,q}` for every {lean}`s` and
{lean}`q`. -/
theorem _root_.TemperedDistribution.memBesov_fourierInv_delta {ξ : E} {j : ℕ}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) (s : ℝ) (q : ℝ≥0∞) :
    (𝓕⁻ (delta ξ) : 𝓢'(E, ℂ)).MemBesov φ s ∞ q :=
  memBesov_of_littlewoodPaleyBlock_eq_ite (m := j + 1) (p := ∞)
    (f := (memLp_top_fourierChar_inner ξ).toLp _) fun k ↦ by
      rw [littlewoodPaleyBlock_fourierInv_delta_of_le_norm_of_norm_le φ h₁ h₂,
        TauCeti.toTemperedDistribution_toLp_fourierChar_inner]

/-- *The Besov norm of a plane wave of dyadic frequency.* If the tempered distribution of
$`u \in B^s_{\infty,q}` is the plane wave $`e_{\xi} = \mathcal{F}^- \delta_{\xi}` with
$`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, then
$`\|u\| = 2^{(j+1)s}`: its only block is $`\Delta_{j+1} u = e_{\xi}`, of norm $`1` in $`L^{\infty}`.
-/
theorem norm_eq_of_toDistr_eq_fourierInv_delta [Fact (1 ≤ q)] {u : BesovSpace ℂ φ s ∞ q} {ξ : E}
    (hu : u.toDistr = 𝓕⁻ (delta ξ)) {j : ℕ} (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖)
    (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) : ‖u‖ = 2 ^ (s * (j + 1 : ℕ)) := by
  have hq : 0 < q := zero_lt_one.trans_le Fact.out
  have hc : (0 : ℝ) ≤ 2 ^ (s * (j + 1 : ℕ)) := by positivity
  rw [← norm_weightedBlocks, ← Real.norm_of_nonneg hc,
    ← lp.norm_single (E := fun _ : ℕ ↦ ℝ) hq (j + 1)]
  refine lp.norm_eq_of_forall_norm_eq_comp_equiv (Equiv.refl ℕ) fun k ↦ ?_
  rw [norm_weightedBlocks_apply, block_eq_ite_of_toDistr_eq_fourierInv_delta hu h₁ h₂,
    Equiv.refl_apply, lp.single_apply]
  by_cases hk : k = j + 1
  · subst hk
    simp only [↓reduceIte, Pi.single_eq_same, norm_toLp_fourierChar_inner, mul_one,
      Real.norm_of_nonneg hc]
  · simp only [hk, ↓reduceIte, ne_eq, not_false_eq_true, Pi.single_eq_of_ne, norm_zero, mul_zero]

/-- *Two plane waves at the same frequency: the resonant term carries the product*
(Bahouri–Chemin–Danchin, §2.6). Let
$`2^j \operatorname{rOut}(\varphi) \le \|\xi\| \le 2^{j+1} \operatorname{rIn}(\varphi)`, and let
$`u \in B^s_{\infty,q}` and $`v \in B^{s'}_{\infty,q'}` both be the plane wave $`e_{\xi}`, which is
its own block $`\Delta_{j+1}`. Then for every gap {lean}`N` the terms of both paraproducts $`T_u v`
and $`T_v u` vanish ({name}`TauCeti.BesovSpace.lowPass_smul_block_eq_zero_of_block_eq_zero`,
{name}`TauCeti.BesovSpace.block_smul_lowPass_eq_zero_of_block_eq_zero`), and the resonant part
$`R(u, v)` is the whole product $`e_{\xi} \cdot e_{\xi} = e_{2\xi}`. -/
theorem hasSum_block_smul_sum_block_of_toDistr_eq_fourierInv_delta (N : ℕ)
    {u : BesovSpace ℂ φ s ∞ q} {v : BesovSpace ℂ φ s' ∞ q'} {ξ : E}
    (hu : u.toDistr = 𝓕⁻ (delta ξ)) (hv : v.toDistr = 𝓕⁻ (delta ξ)) {j : ℕ}
    (h₁ : 2 ^ j * φ.rOut ≤ ‖ξ‖) (h₂ : ‖ξ‖ ≤ 2 ^ (j + 1) * φ.rIn) :
    HasSum (fun k ↦ ((u.block k • ∑ l ∈ Finset.Icc (k - N) (k + N), v.block l :
        Lp ℂ ∞ (volume : Measure E)) : 𝓢'(E, ℂ))) (𝓕⁻ (delta ((2 : ℝ) • ξ))) := by
  have hu' := block_eq_ite_of_toDistr_eq_fourierInv_delta hu h₁ h₂
  have hv' := block_eq_ite_of_toDistr_eq_fourierInv_delta hv h₁ h₂
  have hm : (u.block (j + 1) • v.block (j + 1) : Lp ℂ ∞ (volume : Measure E)) =
      (memLp_top_fourierChar_inner ((2 : ℝ) • ξ)).toLp _ := by
    simp only [hu', hv', ↓reduceIte]
    rw [toLp_fourierChar_inner_smul_toLp_fourierChar_inner, two_smul]
  convert hasSum_block_smul_sum_block_of_block_eq_zero (r := ∞) (u := u) (v := v) (m := j + 1) N
    (fun k hk ↦ by simp only [hu', hk, ↓reduceIte]) (fun k hk ↦ by simp only [hv', hk, ↓reduceIte])
    using 1
  rw [hm, TauCeti.toTemperedDistribution_toLp_fourierChar_inner]

end PlaneWave

section Constant

variable {u : BesovSpace ℂ φ s ∞ q} (hu : u.toDistr = (volume : Measure E).toTemperedDistribution)
  (N : ℕ) (v : BesovSpace F φ s' p q')
include hu

/-- *The paraproduct $`T_1 v`, term by term.* If {lean}`u` is the constant $`1`, then the
{lean}`j`-th term $`S_{j-N} u \cdot \Delta_j v` of $`T_u v` is $`\Delta_j v` for $`j > N` and
vanishes for $`j \le N`. -/
theorem lowPass_smul_block_eq_ite_of_toDistr_eq_volume (j : ℕ) :
    (u.lowPass (j - N) • v.block j : Lp F p (volume : Measure E)) =
      if N < j then v.block j else 0 := by
  rw [lowPass_eq_ite_of_block_eq_zero (m := 0)
    (fun k hk ↦ by rw [block_eq_ite_of_toDistr_eq_volume hu, ite_eq_right hk])]
  by_cases hj : N < j
  · rw [ite_eq_left (by omega), ite_eq_left hj, block_eq_ite_of_toDistr_eq_volume hu,
      ite_eq_left rfl, Lp.one_smul]
  · rw [ite_eq_right (by omega), ite_eq_right hj, Lp.zero_smul]

/-- *The paraproduct $`T_v 1` vanishes term by term.* If {lean}`u` is the constant $`1`, then
$`\Delta_j u \cdot S_{j-N} v = 0` for every {lean}`j`: the only nonzero block of {lean}`u` is
$`\Delta_0 u`, and $`S_0 v = 0`. -/
theorem block_smul_lowPass_eq_zero_of_toDistr_eq_volume (j : ℕ) :
    (u.block j • v.lowPass (j - N) : Lp F p (volume : Measure E)) = 0 := by
  rw [block_eq_ite_of_toDistr_eq_volume hu]
  split_ifs with hj
  · rw [hj, Nat.zero_sub, lowPass_zero_right, Lp.smul_zero]
  · rw [Lp.zero_smul]

/-- *The resonant part $`R(1, v)`, term by term.* If {lean}`u` is the constant $`1`, then the
{lean}`j`-th term $`\Delta_j u \cdot \sum_{|k - j| \le N} \Delta_k v` of $`R(u, v)` is
$`\sum_{k \le N} \Delta_k v` for $`j = 0` and vanishes otherwise. -/
theorem block_smul_sum_block_eq_ite_of_toDistr_eq_volume (j : ℕ) :
    (u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k : Lp F p (volume : Measure E)) =
      if j = 0 then ∑ k ∈ Finset.range (N + 1), v.block k else 0 := by
  rw [block_eq_ite_of_toDistr_eq_volume hu]
  split_ifs with hj
  · rw [Lp.one_smul, hj, Nat.zero_sub, zero_add, Nat.range_succ_eq_Icc_zero]
  · rw [Lp.zero_smul]

/-- *The resonant part $`R(1, v)`* (Bahouri–Chemin–Danchin, §2.6). If {lean}`u` is the constant
$`1`, then $`R(u, v) = \sum_j \Delta_j u \cdot \sum_{|k - j| \le N} \Delta_k v` is
$`\sum_{k \le N} \Delta_k v`. -/
theorem hasSum_block_smul_sum_block_of_toDistr_eq_volume :
    HasSum (fun j ↦ ((u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k :
        Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      (∑ k ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ k v.toDistr) := by
  simp_rw [block_smul_sum_block_eq_ite_of_toDistr_eq_volume hu, apply_ite (fun f :
    Lp F p (volume : Measure E) ↦ (f : 𝓢'(E, F))), Lp.toTemperedDistribution_zero,
    Lp.toTemperedDistribution_sum, coe_block]
  exact hasSum_ite_eq 0 _

variable [Fact (1 ≤ q')]

/-- *The paraproduct $`T_1 v`* (Bahouri–Chemin–Danchin, §2.6). If {lean}`u` is the constant $`1`,
then $`T_u v = \sum_j S_{j-N} u \cdot \Delta_j v` is
$`v - \sum_{k \le N} \Delta_k v = \sum_{j > N} \Delta_j v`. -/
theorem hasSum_lowPass_smul_block_of_toDistr_eq_volume :
    HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j : Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      (v.toDistr - ∑ k ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ k v.toDistr) := by
  have hlow : HasSum (fun j ↦ if j < N + 1 then littlewoodPaleyBlock F φ j v.toDistr else 0)
      (∑ k ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ k v.toDistr) := by
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (s := Finset.range (N + 1))
      (f := fun j ↦ if j < N + 1 then littlewoodPaleyBlock F φ j v.toDistr else 0)
      fun j hj ↦ ite_eq_right (by simpa using hj)
    rwa [Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.1 hk)] at h
  refine ((hasSum_littlewoodPaleyBlock_toDistr v).sub hlow).congr_fun fun j ↦ ?_
  rw [lowPass_smul_block_eq_ite_of_toDistr_eq_volume hu]
  split_ifs <;> first | omega | simp [coe_block]

/-- *Bony's decomposition of $`1 \cdot v`* (Bahouri–Chemin–Danchin, §2.6). If {lean}`u` is the
constant $`1`, then the three series $`T_u v = \sum_{j > N} \Delta_j v`, $`T_v u = 0` and
$`R(u, v) = \sum_{k \le N} \Delta_k v` add up to {lean}`v`: each block $`\Delta_k v` is counted
exactly once. -/
theorem hasSum_paraproduct_add_paraproduct_add_resonant_of_toDistr_eq_volume :
    HasSum (fun j ↦ ((u.lowPass (j - N) • v.block j + u.block j • v.lowPass (j - N) +
        u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k :
          Lp F p (volume : Measure E)) : 𝓢'(E, F))) v.toDistr := by
  have h := ((hasSum_lowPass_smul_block_of_toDistr_eq_volume hu N v).add hasSum_zero).add
    (hasSum_block_smul_sum_block_of_toDistr_eq_volume hu N v)
  rw [add_zero, sub_add_cancel] at h
  refine h.congr_fun fun j ↦ ?_
  rw [block_smul_lowPass_eq_zero_of_toDistr_eq_volume hu, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_zero]

/-! ### The inclusive cut-offs $`S'_m = \sum_{k \le m} \Delta_k`

The inclusive cut-off $`S'_m = \sum_{k \le m} \Delta_k` is $`S_{m+1}`, so $`S'_{j-N} = S_{j+1-N}`,
which vanishes for $`j < N` in natural-number subtraction. For $`N > 0` this is $`S_{j-(N-1)}`: the
paraproducts with the inclusive cut-offs and gap $`N` are those with the exclusive cut-offs and gap
$`N - 1`, while the resonant part keeps the gap $`N`. -/

/-- *Bony's decomposition of $`1 \cdot v` with the inclusive cut-offs counts $`\Delta_N v` twice*
(Bahouri–Chemin–Danchin, §2.6). Replace the cut-offs $`S_m = \sum_{k < m} \Delta_k` of the
paraproducts by $`S'_m = \sum_{k \le m} \Delta_k = S_{m+1}`, keeping the resonant part, and let
$`N > 0`. If {lean}`u` is the constant $`1`, then the three series
$`T'_u v = \sum_{j \ge N} \Delta_j v`, $`T'_v u = 0` and $`R(u, v) = \sum_{k \le N} \Delta_k v` add
up to $`v + \Delta_N v`: the pair of blocks $`(0, N)` is counted both in the paraproduct and in the
resonant part. Compare
{name}`TauCeti.BesovSpace.hasSum_paraproduct_add_paraproduct_add_resonant_of_toDistr_eq_volume`,
where the three series add up to {lean}`v`. -/
theorem hasSum_lowPass_add_one_sub_paraproducts_add_resonant_of_toDistr_eq_volume (hN : 0 < N) :
    HasSum (fun j ↦ ((u.lowPass (j + 1 - N) • v.block j + u.block j • v.lowPass (j + 1 - N) +
        u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k :
          Lp F p (volume : Measure E)) : 𝓢'(E, F)))
      (v.toDistr + littlewoodPaleyBlock F φ N v.toDistr) := by
  -- Write `N = M + 1`: the paraproducts are those of gap `M`, the resonant part has gap `M + 1`.
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp_rw [Nat.add_sub_add_right]
  have h := ((hasSum_lowPass_smul_block_of_toDistr_eq_volume hu M v).add hasSum_zero).add
    (hasSum_block_smul_sum_block_of_toDistr_eq_volume hu (M + 1) v)
  rw [add_zero, Finset.sum_range_succ _ (M + 1), ← add_assoc, sub_add_cancel] at h
  refine h.congr_fun fun j ↦ ?_
  rw [block_smul_lowPass_eq_zero_of_toDistr_eq_volume hu M, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_zero]

/-- *The inclusive cut-offs break Bony's decomposition.* With the cut-offs
$`S'_m = \sum_{k \le m} \Delta_k` in place of $`S_m = \sum_{k < m} \Delta_k` and a gap $`N > 0`, the
three series of Bony's decomposition of $`1 \cdot v` do not add up to {lean}`v` as soon as
$`\Delta_N v \ne 0`: their sum is $`v + \Delta_N v`
({name}`TauCeti.BesovSpace.hasSum_lowPass_add_one_sub_paraproducts_add_resonant_of_toDistr_eq_volume`).
This is why the paraproducts use the exclusive cut-offs $`S_{j-N}`. -/
theorem not_hasSum_lowPass_add_one_sub_paraproducts_add_resonant_of_toDistr_eq_volume
    (hN : 0 < N) (hv : v.block N ≠ 0) :
    ¬HasSum (fun j ↦ ((u.lowPass (j + 1 - N) • v.block j + u.block j • v.lowPass (j + 1 - N) +
        u.block j • ∑ k ∈ Finset.Icc (j - N) (j + N), v.block k :
          Lp F p (volume : Measure E)) : 𝓢'(E, F))) v.toDistr := fun h ↦
  hv <| block_eq_zero_iff.2 <| add_eq_left.1 <|
    (hasSum_lowPass_add_one_sub_paraproducts_add_resonant_of_toDistr_eq_volume hu N v hN).unique h

end Constant

end TauCeti.BesovSpace
