/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.PopulationSampling.Reindex
import TauCeti.Algebra.BigOperators.Perm
import scripts.DocRoles

set_option doc.verso true

/-!
# Hoeffding's comparison of sampling without and with replacement

Let $`x : \kappa \to E` be a finite population in a real vector space and let
$`f : E \to \mathbb{R}` be convex. Hoeffding's comparison theorem says that the sample sum of a
sample drawn without replacement is smaller in the convex order than the sample sum of a sample of
the same size drawn with replacement: the mean of $`f` of the first is at most the mean of $`f` of
the second. Applied to $`f = \exp (t \cdot)`, it transfers every bound on the moment generating
function of a sum of independent draws to sampling without replacement, and with it the Chernoff
tail bounds that are derived from such bounds.

The proof is by symmetrization over permutations. For an embedding
$`e : \iota \hookrightarrow \kappa`, reading the population along $`\sigma \circ e` for a uniform
permutation $`\sigma` of $`\kappa` samples it without replacement. Any index map
$`k : \iota \to \kappa` factors as $`e' \circ g` with $`e'` an embedding and $`g : \iota \to \iota`.
Averaging the word $`x \circ \sigma \circ e' \circ \pi \circ g` over the permutations $`\pi` of
$`\iota` returns $`x \circ \sigma \circ e'` on summing, since every position is hit equally often;
Jensen's inequality then compares $`f` of the sample sum along $`\sigma \circ e'` with the mean over
$`\pi`, and the reindexing $`\sigma \mapsto \sigma \circ \pi'`, with $`\pi'` the permutation of
$`\kappa` that $`\pi` induces through $`e'`, removes $`\pi`. Averaging the result over all index
maps $`k`, and reindexing $`k \mapsto \sigma \circ k`, gives the comparison. This argument is
finite, and the finite-average lemmas are stated for convex $`f : E \to \mathbb{k}` on a module over
any linearly ordered field $`\mathbb{k}`; only the statements about measures specialize to
$`\mathbb{R}`.

## Main results

* {forward}`ConvexOn.map_sum_le_expect_perm_sum_comp`: $`f(\sum_i y_i)` is at most the average over
  the permutations $`\pi` of $`f(\sum_i y(\pi(g(i))))`, for any self-map $`g` of the index type;
* {forward}`ConvexOn.expect_perm_map_sum_embedding_le`: the average over permutations $`\sigma` of
  $`\kappa` of $`f(\sum_i x(\sigma(e(i))))` is at most that of $`f(\sum_i x(\sigma(k(i))))`, for any
  index map $`k`;
* {forward}`ConvexOn.expect_perm_map_sum_embedding_le_expect_pi`: the finite-average form of
  Hoeffding's comparison;
* {forward}`TauCeti.Probability.integral_sum_sampleWithoutReplacement_le`: Hoeffding's comparison
  for the laws {name}`TauCeti.Probability.sampleWithoutReplacement` and
  {name}`TauCeti.Probability.sampleWithReplacement` of a deterministic population;
* {forward}`TauCeti.Probability.mgf_sum_sampleWithoutReplacement_le`: its consequence for the moment
  generating functions of real sample sums.

## References

* W. Hoeffding, _Probability inequalities for sums of bounded random variables_, J. Amer. Statist.
  Assoc. 58 (1963), 13–30, Theorem 4.
* D. Gross and V. Nesme, *Note on sampling without replacing from a finite collection of
  matrices*, arXiv:1001.2738.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace ConvexOn

variable {𝕜 ι κ E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Fintype ι] [Fintype κ]
  [AddCommGroup E] [Module 𝕜 E] {f : E → 𝕜}

/-- *Symmetrization by permutations.* For a convex {lean}`f`, a word $`y : \iota \to E` and any
self-map $`g : \iota \to \iota`, $`f(\sum_i y_i)` is at most the average over the permutations
$`\pi` of {lean}`ι` of $`f(\sum_i y(\pi(g(i))))`. -/
theorem map_sum_le_expect_perm_sum_comp [DecidableEq ι] (hf : ConvexOn 𝕜 Set.univ f)
    (y : ι → E) (g : ι → ι) :
    f (∑ i, y i) ≤ 𝔼 π : Equiv.Perm ι, f (∑ i, y (π (g i))) := by
  set P : 𝕜 := (Fintype.card (Equiv.Perm ι) : 𝕜)
  have hP : P ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Summed over all permutations, every index `a` is hit equally often by `π a`.
  have hsum : ∑ π : Equiv.Perm ι, ∑ i, y (π (g i)) = P • ∑ i, y i := by
    calc ∑ π : Equiv.Perm ι, ∑ i, y (π (g i))
        _ = ∑ i, ∑ π : Equiv.Perm ι, y (π i) := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ Equiv.Perm.sum_apply_eq_sum_apply y (g i) i
        _ = P • ∑ i, y i := by rw [Equiv.Perm.sum_sum_apply, Nat.cast_smul_eq_nsmul]
  have hmean : ∑ π : Equiv.Perm ι, P⁻¹ • ∑ i, y (π (g i)) = ∑ i, y i := by
    rw [← smul_sum, hsum, smul_smul, inv_mul_cancel₀ hP, one_smul]
  calc f (∑ i, y i) = f (∑ π : Equiv.Perm ι, P⁻¹ • ∑ i, y (π (g i))) := by rw [hmean]
    _ ≤ ∑ π : Equiv.Perm ι, P⁻¹ • f (∑ i, y (π (g i))) :=
      hf.map_sum_le (fun _ _ ↦ by positivity) (by simp [P, hP]) fun _ _ ↦ Set.mem_univ _
    _ = 𝔼 π : Equiv.Perm ι, f (∑ i, y (π (g i))) := by
      rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul, mul_sum]
      simp [P, smul_eq_mul]

/-- *Hoeffding's comparison, one index map at a time.* For a convex {lean}`f`, a population
$`x : \kappa \to E`, an embedding $`e : \iota \hookrightarrow \kappa` and any index map
$`k : \iota \to \kappa`, the average over the permutations $`\sigma` of {lean}`κ` of
$`f(\sum_i x(\sigma(e(i))))`, the mean of {lean}`f` of a sample sum without replacement, is at most
the average of $`f(\sum_i x(\sigma(k(i))))`. -/
theorem expect_perm_map_sum_embedding_le [DecidableEq κ] (hf : ConvexOn 𝕜 Set.univ f)
    (x : κ → E) (e : ι ↪ κ) (k : ι → κ) :
    𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) ≤ 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) := by
  classical
  -- Factor `k` through an embedding `e'` as `k = e' ∘ g`, by choosing a set `T` of `|ι|` indices
  -- containing the range of `k`.
  obtain ⟨T, hkT, -, hT⟩ := exists_subsuperset_card_eq (subset_univ (univ.image k))
    (card_image_le.trans_eq (card_univ (α := ι))) (by simpa using Fintype.card_le_of_embedding e)
  let eT : ι ≃ T := Fintype.equivOfCardEq (by simp [hT])
  let e' : ι ↪ κ := eT.toEmbedding.trans (Function.Embedding.subtype _)
  let g : ι → ι := fun i ↦ eT.symm ⟨k i, hkT (mem_image_of_mem k (mem_univ i))⟩
  have hg (i : ι) : e' (g i) = k i := by simp [e', g]
  -- Replace `e` by `e'`, which differ by a permutation `τ` of `κ`.
  obtain ⟨τ, hτ'⟩ := Equiv.Perm.exists_extending_pair e e' e.injective e'.injective
  have he : 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) = 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' i))) :=
    Fintype.expect_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ by simp [Equiv.Perm.mul_apply, ← hτ']
  -- For each permutation `π` of `ι`, the reindexing `σ ↦ σ ∘ π'` removes `π`.
  have hπ (π : Equiv.Perm ι) : 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' (π (g i))))) =
      𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) :=
    Fintype.expect_equiv (Equiv.mulRight (π.viaFintypeEmbedding e')) _ _ fun σ ↦ by
      simp [Equiv.Perm.mul_apply, ← hg]
  calc 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i)))
      _ = 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' i))) := he
      _ ≤ 𝔼 σ : Equiv.Perm κ, 𝔼 π : Equiv.Perm ι, f (∑ i, x (σ (e' (π (g i))))) :=
        expect_le_expect fun σ _ ↦ hf.map_sum_le_expect_perm_sum_comp (fun i ↦ x (σ (e' i))) g
      _ = 𝔼 π : Equiv.Perm ι, 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e' (π (g i))))) := expect_comm ..
      _ = 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) := by simp_rw [hπ, Fintype.expect_const]

/-- *Hoeffding's comparison, finite-average form.* For a convex {lean}`f`, a population
$`x : \kappa \to E` and an embedding $`e : \iota \hookrightarrow \kappa`, the average over the
permutations $`\sigma` of {lean}`κ` of $`f(\sum_i x(\sigma(e(i))))` is at most the average over all
index maps $`k : \iota \to \kappa` of $`f(\sum_i x(k(i)))`: the mean of {lean}`f` of a sample sum
without replacement is at most its mean with replacement. -/
theorem expect_perm_map_sum_embedding_le_expect_pi [DecidableEq ι] [DecidableEq κ]
    (hf : ConvexOn 𝕜 Set.univ f) (x : κ → E) (e : ι ↪ κ) :
    𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) ≤ 𝔼 k : ι → κ, f (∑ i, x (k i)) := by
  have : Nonempty (ι → κ) := ⟨e⟩
  calc 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i)))
      _ = 𝔼 _k : ι → κ, 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (e i))) := (Fintype.expect_const _).symm
      _ ≤ 𝔼 k : ι → κ, 𝔼 σ : Equiv.Perm κ, f (∑ i, x (σ (k i))) :=
        expect_le_expect fun k _ ↦ hf.expect_perm_map_sum_embedding_le x e k
      _ = 𝔼 σ : Equiv.Perm κ, 𝔼 k : ι → κ, f (∑ i, x (σ (k i))) := expect_comm ..
      _ = 𝔼 σ : Equiv.Perm κ, 𝔼 k : ι → κ, f (∑ i, x (k i)) := by
        congr! 1 with σ
        exact Fintype.expect_equiv ((Equiv.refl ι).arrowCongr σ) _ _ fun k ↦ by simp
      _ = 𝔼 k : ι → κ, f (∑ i, x (k i)) := Fintype.expect_const _

end ConvexOn

namespace TauCeti.Probability

/-- *Hoeffding's comparison of sampling without and with replacement.* For a population
$`x : \kappa \to E` in a real vector space whose points are measurable, a sample index {lean}`ι`
that embeds in {lean}`κ`, and a convex $`f : E \to \mathbb{R}`, the mean of {lean}`f` of the sample
sum under sampling without replacement is at most its mean under sampling with replacement. No
measurability of {lean}`f` is assumed. -/
theorem integral_sum_sampleWithoutReplacement_le {ι κ E : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (x : κ → E) (e : ι ↪ κ) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    ∫ y, f (∑ i, y i) ∂(sampleWithoutReplacement (ι := ι) (Measure.dirac x)) ≤
      ∫ y, f (∑ i, y i) ∂(sampleWithReplacement (ι := ι) (Measure.dirac x)) := by
  classical
  have := Fintype.ofFinite κ
  let _ : MeasurableSpace (Equiv.Perm κ) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm κ) := ⟨fun _ ↦ trivial⟩
  rw [← map_readPopulation_comp_uniformOn_perm x e, sampleWithReplacement_dirac,
    ← coe_univ, integral_map_uniformOn_finset, ← coe_univ, integral_map_uniformOn_finset]
  simpa [expect_eq_sum_div_card, div_eq_inv_mul] using
    hf.expect_perm_map_sum_embedding_le_expect_pi x e

/-- *Moment generating functions without and with replacement.* For a real population
$`x : \kappa \to \mathbb{R}` and a sample index {lean}`ι` that embeds in {lean}`κ`, the moment
generating function of the sample sum under sampling without replacement is at most its moment
generating function under sampling with replacement, at every real {lean}`t`. -/
theorem mgf_sum_sampleWithoutReplacement_le {ι κ : Type*} [Fintype ι] [Finite κ]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] (x : κ → ℝ) (e : ι ↪ κ) (t : ℝ) :
    mgf (fun y : ι → ℝ ↦ ∑ i, y i) (sampleWithoutReplacement (ι := ι) (Measure.dirac x)) t ≤
      mgf (fun y : ι → ℝ ↦ ∑ i, y i) (sampleWithReplacement (ι := ι) (Measure.dirac x)) t := by
  have hconv : ConvexOn ℝ Set.univ fun s : ℝ ↦ Real.exp (t * s) := by
    simpa [Function.comp_def] using convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ t)
  rw [mgf, mgf]
  exact integral_sum_sampleWithoutReplacement_le x e hconv

end TauCeti.Probability
