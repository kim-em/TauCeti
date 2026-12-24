/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
public import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Exponent
import scripts.DocRoles

set_option doc.verso true

/-!
# Higher-order Sobolev embeddings on bounded Lipschitz domains

Let $`\Omega` be a bounded Lipschitz domain in a finite-dimensional real inner product space $`F` of
dimension $`n`, such as {forward_lean}`EuclideanSpace ℝ (Fin n)`, let $`\mu` be an additive Haar
measure on $`F`, let $`1 \le p` and let $`p^{\star}` be the Sobolev conjugate,
$`1/p^{\star} = 1/p - 1/n`, with $`p^{\star} < \infty`, that is $`p < n`. Every derivative of order
at most $`k` of a function in $`W^{k+1,p}(\Omega)` lies in $`W^{1,p}(\Omega)`, so by the first-order
embedding {name}`TauCeti.W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain` it lies in
$`L^{p^{\star}}(\Omega)`. Keeping all the weak derivatives, the inclusion is therefore a continuous
linear map $`W^{k+1,p}(\Omega) \to W^{k,p^{\star}}(\Omega)`. Iterating,
$`W^{k,p}(\Omega) \to L^q(\Omega)` for $`1/q = 1/p - k/n > 0`. With the subcritical first-order
estimate for smaller steps, the iteration more generally gives
$`W^{k+1,p}(\Omega) \to W^{1,q}(\Omega)` whenever $`1/p - k/n \le 1/q \le 1/p` and $`q < \infty`,
also when $`k p \ge n`.

The passage from the first-order embedding to higher order holds on any open set and is
{name}`TauCeti.Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq`; this file feeds it the first-order
embeddings on bounded Lipschitz domains and iterates the exponent bookkeeping. A domain of the
model space {forward_lean}`WithLp 2 (ℝ × E)` with a uniform Lipschitz constant is a Lipschitz domain
({name}`Set.IsLipschitzDomainWith.isLipschitzDomain`), so the statements apply to it as well.

## Main declarations

* {forward}`TauCeti.Wkp.exists_sobolevEmbeddingL_of_isLipschitzDomain`: the embedding
  $`W^{k+1,p}(\Omega) \to W^{k,p^{\star}}(\Omega)`, a continuous $`\mathbb{R}`-linear map, which
  preserves the value.
* {forward}`TauCeti.Wkp.exists_sobolevEmbeddingL_succ_of_isLipschitzDomain`: at positive target
  order, the embedding $`W^{k+2,p}(\Omega) \to W^{k+1,p^{\star}}(\Omega)`, a continuous
  $`\mathbb{R}`-linear map also preserves the highest weak derivative.
* {forward}`TauCeti.Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain`: the embedding
  $`W^{k+1,p}(\Omega) \to W^{1,q}(\Omega)`, a continuous $`\mathbb{R}`-linear map for
  $`1/p - k/n \le 1/q \le 1/p`, $`q < \infty`.
* {forward}`TauCeti.Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain`: for the
  same exponents, the value and the weak gradient of $`u \in W^{k+1,p}(\Omega)` lie in
  $`L^q(\Omega)`.
* {forward}`TauCeti.Wkp.memLp_value_and_memLp_gradient_firstOrder_succ_mul_of_isLipschitzDomain`:
  the case $`q = (k + 1) p`, $`n \le (k + 1) p`, for instance
  $`W^{2,p}(\Omega) \to W^{1,2p}(\Omega)` for $`n \le 2 p`.
* {forward}`TauCeti.Wkp.exists_lpEmbeddingL_of_isLipschitzDomain`: the embedding
  $`W^{k,p}(\Omega) \to L^q(\Omega)`, a continuous $`\mathbb{R}`-linear map for $`1/q + k/n = 1/p`,
  $`q < \infty`.
* {forward}`TauCeti.Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain`: the estimate
  $`\|u\|_{L^r(\Omega)} \le C \|u\|_{W^{k,p}(\Omega)}` for $`r \le q`.
* {forward}`TauCeti.Wkp.memLp_value_of_isLipschitzDomain`: every $`u \in W^{k,p}(\Omega)` lies in
  $`L^r(\Omega)` for $`r \le q`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.6.3, Theorem 6 (i).
* R. A. Adams, J. J. F. Fournier, _Sobolev Spaces_, 2nd ed., Theorem 4.12, Part I, Case B.
-/

public section

noncomputable section

open Bornology MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {Ω : Opens F} {mu : Measure F} [mu.IsAddHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p pstar : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Higher-order Sobolev embedding on bounded Lipschitz domains.* If {lean}`Ω` is a bounded
Lipschitz domain in {lean}`F` of dimension $`n` with an additive Haar measure $`\mu`, $`1 \le p` and
$`1/p^{\star} + 1/n = 1/p` with $`p^{\star} < \infty`, then for every {lean}`k` inclusion is a
continuous linear map $`W^{k+2,p}(\Omega) \to W^{k+1,p^{\star}}(\Omega)`. It preserves the value and
the highest weak derivative of the target, the order-$`k + 1` derivative; by uniqueness of weak
derivatives it therefore preserves every weak derivative of order at most $`k + 1`. -/
theorem Wkp.exists_sobolevEmbeddingL_succ_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (k : ℕ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp mu Ω p (k + 2) →L[ℝ] Wkp mu Ω pstar (k + 1),
      ∀ u, Wkp.value (k + 1) (T u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.value (k + 2) u ∧
        Wkp.iteratedGradient k (T u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u) := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (mu := mu) hpstar hexp hΩ hb
  exact Wkp.exists_sobolevEmbeddingL_succ_of_ae_eq le_rfl S hS k

/-- *Higher-order Sobolev embedding on bounded Lipschitz domains.* If {lean}`Ω` is a bounded
Lipschitz domain in {lean}`F` of dimension $`n` with an additive Haar measure $`\mu`, $`1 \le p` and
$`1/p^{\star} + 1/n = 1/p` with $`p^{\star} < \infty`, then for every {lean}`k` inclusion is a
continuous linear map $`W^{k+1,p}(\Omega) \to W^{k,p^{\star}}(\Omega)`, preserving the value. At
positive target order the highest derivative is preserved as well
({name}`TauCeti.Wkp.exists_sobolevEmbeddingL_succ_of_isLipschitzDomain`). -/
theorem Wkp.exists_sobolevEmbeddingL_of_isLipschitzDomain (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (k : ℕ) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] Wkp mu Ω pstar k,
      ∀ u, Wkp.value k (T u) =ᵐ[mu.restrict (Ω : Set F)]
        Wkp.value (k + 1) u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (mu := mu) hpstar hexp hΩ hb
  exact Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S hS k

/-- Iteration of the first-order embedding with steps $`t \le 1/n` down to $`W^{1,q}(\Omega)`, where
$`1/q + k t = 1/p`. Each step $`W^{1,p}(\Omega) \to L^r(\Omega)` with $`1/r + t = 1/p` is the
subcritical estimate when $`t < 1/n` and the Sobolev embedding when $`t = 1/n`. -/
private theorem exists_lipschitzWkpW1pEmbedding [Nontrivial F]
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {t : ℝ≥0∞}
    (ht : t ≤ (finrank ℝ F : ℝ≥0∞)⁻¹) :
    ∀ (k : ℕ) {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)], q ≠ ∞ → q⁻¹ + k * t = p⁻¹ →
      ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω q,
        ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.value (k + 1) u
  | 0, p, q, _, _, _, hexp => by
    obtain rfl : q = p := by simpa using hexp
    exact ⟨Wkp.firstOrderL 0, fun u ↦ by rw [Wkp.firstOrderL_apply, Wkp.value_firstOrder]⟩
  | k + 1, p, q, _, _, hq, hexp => by
    obtain ⟨r, hr, hrinv⟩ := exists_inv_eq_inv_add_of_ne_top hq (k * t)
    have hrexp : r⁻¹ + t = p⁻¹ := by
      rw [hrinv, ← hexp]
      push_cast
      ring
    have : Fact (1 ≤ r) := ⟨one_le_of_inv_add_eq_inv hrexp⟩
    have hle : p⁻¹ ≤ r⁻¹ + (finrank ℝ F : ℝ≥0∞)⁻¹ := by
      rw [← hrexp]
      gcongr
    obtain ⟨S, hS⟩ : ∃ S : Wkp mu Ω p (k + 2) →L[ℝ] Wkp mu Ω r (k + 1),
        ∀ u, Wkp.value (k + 1) (S u) =ᵐ[mu.restrict (Ω : Set F)]
          Wkp.value (k + 2) u := by
      rcases hle.lt_or_eq with hlt | heq
      · obtain ⟨S₁, hS₁⟩ := W1p.exists_lpEmbeddingL_of_eLpNorm_value_le subset_rfl
          (W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomain (mu := mu) hr hlt hΩ
            hb)
        exact Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S₁ hS₁ (k + 1)
      · exact Wkp.exists_sobolevEmbeddingL_of_isLipschitzDomain hr heq.symm hΩ hb (k + 1)
    obtain ⟨T, hT⟩ := exists_lipschitzWkpW1pEmbedding hΩ hb ht k (p := r) (q := q) hq
      hrinv.symm
    exact ⟨T.comp S, fun u ↦ (hT (S u)).trans (hS u)⟩

/-- *Higher-order Sobolev embedding into $`W^{1,q}` on bounded Lipschitz domains.* If {lean}`Ω` is a
bounded Lipschitz domain in a nontrivial {lean}`F` of dimension $`n` with an additive Haar measure
$`\mu`, $`1 \le p` and $`1/p - k/n \le 1/q \le 1/p` with $`q < \infty`, then inclusion is a
continuous linear map $`W^{k+1,p}(\Omega) \to W^{1,q}(\Omega)`, preserving the value. At
$`1/q = 1/p - k/n` this is the iterated exact Sobolev embedding; the other exponents also reach
targets with $`k p \ge n`. -/
theorem Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain [Nontrivial F] (k : ℕ) {q : ℝ≥0∞}
    [Fact (1 ≤ q)]
    (hq : q ≠ ∞) (hq₁ : p⁻¹ ≤ q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hq₂ : q⁻¹ ≤ p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    ∃ T : Wkp mu Ω p (k + 1) →L[ℝ] W1p mu Ω q,
      ∀ u, W1p.value (T u) =ᵐ[mu.restrict (Ω : Set F)]
        Wkp.value (k + 1) u := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine exists_lipschitzWkpW1pEmbedding hΩ hb zero_le 0 hq ?_
    simpa using hq₂.antisymm (by simpa using hq₁)
  -- The ladder with equal steps `t = (1/p - 1/q)/k ≤ 1/n`.
  refine exists_lipschitzWkpW1pEmbedding hΩ hb (t := (p⁻¹ - q⁻¹) / k) ?_ k hq ?_
  · refine ENNReal.div_le_of_le_mul ?_
    rwa [tsub_le_iff_left, mul_comm]
  · rw [ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hk) (ENNReal.natCast_ne_top k),
      add_tsub_cancel_of_le hq₂]

/-- *The value and the weak gradient in $`L^q` on bounded Lipschitz domains.* If {lean}`Ω` is a
bounded Lipschitz domain in a nontrivial {lean}`F` of dimension $`n` with an additive Haar measure
$`\mu`, $`1 \le p` and $`1/p - k/n \le 1/q \le 1/p` with $`q < \infty`, then the value and the weak
gradient of every $`u \in W^{k+1,p}(\Omega)` lie in $`L^q(\Omega)`. -/
theorem Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain [Nontrivial F] (k : ℕ)
    {q : ℝ≥0∞} (hq : q ≠ ∞) (hq₁ : p⁻¹ ≤ q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹)
    (hq₂ : q⁻¹ ≤ p⁻¹) (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : Wkp mu Ω p (k + 1)) :
    MemLp (Wkp.value (k + 1) u) q (mu.restrict (Ω : Set F)) ∧
      MemLp (W1p.gradient (Wkp.firstOrder k u)) q
        (mu.restrict (Ω : Set F)) := by
  let _ : Fact (1 ≤ q) := ⟨(Fact.out : 1 ≤ p).trans (ENNReal.inv_le_inv.1 hq₂)⟩
  obtain ⟨T, hT⟩ := Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) k hq hq₁ hq₂ hΩ hb
  -- Weak gradients are determined by the values, across exponents.
  have hg : (W1p.gradient (T u) : F → F)
      =ᵐ[mu.restrict (Ω : Set F)] W1p.gradient (Wkp.firstOrder k u) := by
    have hW := (W1p.hasWeakFDerivOn (T u)).congr_ae (w := W1p.value (Wkp.firstOrder k u))
      (by rw [Wkp.value_firstOrder]; exact hT u)
    filter_upwards [hW.ae_eq (W1p.hasWeakFDerivOn _)] with x hx
    exact innerSL_inj.1 hx
  exact ⟨(Lp.memLp (W1p.value (T u))).ae_eq (hT u), (Lp.memLp (W1p.gradient (T u))).ae_eq hg⟩

/-- *The value and the weak gradient in $`L^{(k+1)p}` on bounded Lipschitz domains.* If {lean}`Ω` is
a bounded Lipschitz domain in a nontrivial {lean}`F` of dimension $`n` with an additive Haar measure
$`\mu`, $`1 \le p < \infty` and $`n \le (k + 1) p`, then the value and the weak gradient of every
$`u \in W^{k+1,p}(\Omega)` lie in $`L^{(k+1)p}(\Omega)`. This is the case $`q = (k + 1) p` of
{name}`TauCeti.Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain`; for $`k = 1` it
is the embedding $`W^{2,p}(\Omega) \to W^{1,2p}(\Omega)` for $`n \le 2 p`. -/
theorem Wkp.memLp_value_and_memLp_gradient_firstOrder_succ_mul_of_isLipschitzDomain [Nontrivial F]
    (k : ℕ)
    (hp : p ≠ ∞) (hkp : (finrank ℝ F : ℝ≥0∞) ≤ (k + 1) * p)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) (u : Wkp mu Ω p (k + 1)) :
    MemLp (Wkp.value (k + 1) u) ((k + 1) * p) (mu.restrict (Ω : Set F)) ∧
      MemLp (W1p.gradient (Wkp.firstOrder k u)) ((k + 1) * p)
        (mu.restrict (Ω : Set F)) := by
  lift p to ℝ≥0 using hp
  have hq : ((((k + 1 : ℕ) : ℝ≥0) * p : ℝ≥0) : ℝ≥0∞) = (k + 1) * p := by push_cast; rfl
  obtain ⟨hq₁, hq₂⟩ := ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv (n := finrank ℝ _) (j := k)
    (p := p) (by rw [← ENNReal.coe_le_coe, ENNReal.coe_natCast, hq]; exact hkp)
  exact hq ▸ Wkp.memLp_value_and_memLp_gradient_firstOrder_of_isLipschitzDomain k
    ENNReal.coe_ne_top hq₁ hq₂ hΩ hb u

/-- *Higher-order Sobolev embedding into Lebesgue spaces on bounded Lipschitz domains.* If {lean}`Ω`
is a bounded Lipschitz domain in {lean}`F` of dimension $`n` with an additive Haar measure $`\mu`,
$`1 \le p`, and $`1/q + k/n = 1/p` with $`q < \infty`, that is $`kp < n`, then inclusion is a
continuous linear map $`W^{k,p}(\Omega) \to L^q(\Omega)`. -/
theorem Wkp.exists_lpEmbeddingL_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) :
    letI := Fact.mk (one_le_of_inv_add_eq_inv hexp)
    ∃ T : Wkp mu Ω p k →L[ℝ] Lp ℝ q (mu.restrict (Ω : Set F)),
      ∀ u, T u =ᵐ[mu.restrict (Ω : Set F)] Wkp.value k u := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  rcases k with _ | k
  · obtain rfl : q = p := by simpa using hexp
    exact ⟨ContinuousLinearMap.id ℝ _, fun u ↦ by simp⟩
  -- The ladder with steps `1/n` down to `W^{1,r}`, `1/r = 1/q + 1/n`, then the first-order
  -- Sobolev embedding `W^{1,r}(Ω) → L^q(Ω)`.
  -- The exponent relation forces `n ≥ 1`, since `p ≠ 0`.
  have : Nontrivial F := by
    refine Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero fun h => ?_)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    simpa [h, hp0] using hexp.symm
  set n : ℝ≥0∞ := (finrank ℝ F : ℝ≥0∞)
  obtain ⟨r, hr, hrinv⟩ := exists_inv_eq_inv_add_of_ne_top hq n⁻¹
  have hrexp : r⁻¹ + k * n⁻¹ = p⁻¹ := by
    rw [hrinv, ← hexp]
    push_cast
    ring
  let _ : Fact (1 ≤ r) := ⟨one_le_of_inv_add_eq_inv hrexp⟩
  obtain ⟨T, hT⟩ := Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := mu) k hr hrexp.ge
    (le_self_add.trans_eq hrexp) hΩ hb
  obtain ⟨S, hS⟩ := W1p.exists_sobolevEmbeddingL_of_isLipschitzDomain (mu := mu) hq hrinv.symm hΩ hb
  exact ⟨S.comp T, fun u ↦ (hS (T u)).trans (hT u)⟩

/-- *The higher-order Sobolev inequality on bounded Lipschitz domains.* If {lean}`Ω` is a bounded
Lipschitz domain in {lean}`F` of dimension $`n` with an additive Haar measure $`\mu`, $`1 \le p`,
and $`1/q + k/n = 1/p` with $`q < \infty`, then for every $`r \le q` there is a constant $`C` with
$`\|u\|_{L^r(\Omega)} \le C \|u\|_{W^{k,p}(\Omega)}`. -/
theorem Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {r : ℝ≥0∞} (hr : r ≤ q) :
    ∃ C : ℝ≥0, ∀ u : Wkp mu Ω p k,
      eLpNorm (Wkp.value k u) r (mu.restrict (Ω : Set F)) ≤ C * ‖u‖ₑ := by
  let _ := Fact.mk (one_le_of_inv_add_eq_inv hexp)
  obtain ⟨T, hT⟩ := Wkp.exists_lpEmbeddingL_of_isLipschitzDomain (mu := mu) k hq hexp hΩ hb
  have hμ : mu.restrict (Ω : Set F) univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top.ne
  refine exists_eLpNorm_le_mul_enorm_of_eLpNorm_le hμ hr (K := ‖T‖₊) fun u ↦ ?_
  rw [← eLpNorm_congr_ae (hT u), ← Lp.eNorm_def, ← eNorm_eq_nnNorm]
  exact T.le_opENorm u

/-- *Integrability on bounded Lipschitz domains at higher order.* If {lean}`Ω` is a bounded
Lipschitz domain in {lean}`F` of dimension $`n` with an additive Haar measure $`\mu`, every
$`u \in W^{k,p}(\Omega)` lies in $`L^r(\Omega)` for every $`r \le q`, where $`1/q + k/n = 1/p` and
$`q < \infty`. -/
theorem Wkp.memLp_value_of_isLipschitzDomain (k : ℕ) {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hexp : q⁻¹ + k * (finrank ℝ F : ℝ≥0∞)⁻¹ = p⁻¹)
    (hΩ : (Ω : Set F).IsLipschitzDomain E)
    (hb : IsBounded (Ω : Set F)) {r : ℝ≥0∞} (hr : r ≤ q)
    (u : Wkp mu Ω p k) :
    MemLp (Wkp.value k u) r (mu.restrict (Ω : Set F)) := by
  obtain ⟨C, hC⟩ := Wkp.exists_eLpNorm_value_le_of_isLipschitzDomain (mu := mu) k hq hexp hΩ hb hr
  have hfin : C * ‖u‖ₑ < ∞ := by finiteness
  have : IsFiniteMeasure (mu.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  exact memLp_iff_eLpNorm_of_isFiniteMeasure.2 ((hC u).trans_lt hfin)

end TauCeti

end
