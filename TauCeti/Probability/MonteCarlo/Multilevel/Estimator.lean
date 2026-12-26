/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.MonteCarlo.Multilevel.Budget
import TauCeti.Probability.Moments.Variance
import scripts.DocRoles

set_option doc.verso true

/-!
# The multilevel Monte Carlo estimator

For level corrections $`D(l, n)` (the $`n`-th sample on level $`l`) and sample sizes $`N(l)`, the
multilevel estimator $`\sum_{l \le L} (N l)^{-1} \sum_{n < N l} D l n`
({forward}`TauCeti.multilevelEstimator`) sums the sample means of the corrections over the levels
$`l \le L`. If the level-$`l` corrections have mean $`m(l) - m(l - 1)` (with $`m(-1) = 0`) and
variance $`V(l)`, all samples are square-integrable and pairwise independent, and every level
$`l \le L` has at least one sample, then the estimator has mean $`m(L)`, by telescoping, and
variance $`\sum_{l \le L} V l / N l`, since pairwise independent samples are uncorrelated. By the
bias–variance decomposition its mean square error about any $`z` is
$`(m L - z)^2 + \sum_{l \le L} V l / N l`, the quantity that the deterministic complexity theorem
{name}`TauCeti.exists_multilevel_sampleBudget` controls; so the estimator itself reaches mean square
error $`\varepsilon^2` at the costs of that theorem.

## Main definitions

* {forward_lean}`TauCeti.multilevelEstimator D N L`: the multilevel estimator with finest level
  $`L`.

## Main results

* {forward}`TauCeti.multilevelEstimator_mean_and_meanSquareError`: the mean $`m(L)` and the mean
  square error $`(m L - z)^2 + \sum_{l \le L} V l / N l` about $`z`.
* {forward}`TauCeti.exists_multilevelEstimator`: the multilevel complexity theorem for the
  estimator.

## References

* M. B. Giles, _Multilevel Monte Carlo methods_, Acta Numerica 24 (2015), 259–328: the
  two-level estimator, p. 261; (2.1)–(2.3), p. 264; Theorem 2.1, pp. 264–265.
* G. J. Lord, C. E. Powell and T. Shardlow, _An Introduction to Computational Stochastic PDEs_,
  Cambridge University Press, 2014, (8.86)–(8.88), pp. 353–354.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {Ω : Type*}

/-- *The multilevel estimator* $`\sum_{l \le L} (N l)^{-1} \sum_{n < N l} D l n`, where $`D(l, n)`
is the $`n`-th sample of the level-$`l` correction. A level with $`N(l) = 0` contributes $`0`. -/
def multilevelEstimator (D : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ) (L : ℕ) (ω : Ω) : ℝ :=
  ∑ l ∈ range (L + 1), (N l : ℝ)⁻¹ * ∑ n ∈ range (N l), D l n ω

/-- The defining formula of {name}`TauCeti.multilevelEstimator`. -/
theorem multilevelEstimator_def (D : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ) (L : ℕ) (ω : Ω) :
    multilevelEstimator D N L ω =
      ∑ l ∈ range (L + 1), (N l : ℝ)⁻¹ * ∑ n ∈ range (N l), D l n ω :=
  (rfl)

/-- With the single level $`0`, the multilevel estimator is the sample mean of the level-$`0`
samples. -/
@[simp]
theorem multilevelEstimator_zero (D : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ) (ω : Ω) :
    multilevelEstimator D N 0 ω = (N 0 : ℝ)⁻¹ * ∑ n ∈ range (N 0), D 0 n ω := by
  rw [multilevelEstimator_def, sum_range_one]

/-- Adding the level $`L + 1` adds the sample mean of its corrections. -/
@[simp]
theorem multilevelEstimator_succ (D : ℕ → ℕ → Ω → ℝ) (N : ℕ → ℕ) (L : ℕ) (ω : Ω) :
    multilevelEstimator D N (L + 1) ω = multilevelEstimator D N L ω +
      (N (L + 1) : ℝ)⁻¹ * ∑ n ∈ range (N (L + 1)), D (L + 1) n ω := by
  rw [multilevelEstimator_def, multilevelEstimator_def, sum_range_succ]

variable [MeasurableSpace Ω]

/-- *Mean and mean square error of the multilevel estimator.* If the level-$`l` samples are
square-integrable, pairwise independent, of mean $`m(l) - m(l - 1)` (with $`m(-1) = 0`) and of
variance $`V(l)`, and every level $`l \le L` has at least one sample, then the estimator has mean
{lean}`m L` and, for every {lean}`z`, mean square error about {lean}`z` equal to
$`(m L - z)^2 + \sum_{l \le L} V l / N l`. -/
theorem multilevelEstimator_mean_and_meanSquareError (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℕ → ℕ → Ω → ℝ) (hD : ∀ l n, MemLp (D l n) 2 P)
    (hind : Pairwise fun p q : ℕ × ℕ => D p.1 p.2 ⟂ᵢ[P] D q.1 q.2) (m V : ℕ → ℝ)
    (hmean : ∀ l n, P[D l n] = m l - if l = 0 then 0 else m (l - 1))
    (hvar : ∀ l n, Var[D l n; P] = V l) (L : ℕ) (N : ℕ → ℕ) (hN : ∀ l ≤ L, 0 < N l)
    (z : ℝ) :
    P[multilevelEstimator D N L] = m L ∧
      ∫ ω, (multilevelEstimator D N L ω - z) ^ 2 ∂P =
        (m L - z) ^ 2 + ∑ l ∈ range (L + 1), V l / N l := by
  -- the estimator as one sum over the pairs `(l, n)` with `l ≤ L` and `n < N l`
  set S := (range (L + 1)).sigma fun l ↦ range (N l)
  set X : (Σ _ : ℕ, ℕ) → Ω → ℝ := fun x ω ↦ (N x.1 : ℝ)⁻¹ * D x.1 x.2 ω
  have hY : multilevelEstimator D N L = fun ω ↦ ∑ x ∈ S, X x ω := by
    ext ω
    simp only [multilevelEstimator_def, S, X, sum_sigma, mul_sum]
  have hX (x : Σ _ : ℕ, ℕ) : MemLp (X x) 2 P := (hD x.1 x.2).const_mul _
  have hN' (l : ℕ) (hl : l ∈ range (L + 1)) : (N l : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (hN l (Nat.lt_succ_iff.1 (mem_range.1 hl))).ne'
  have hmeanY : P[multilevelEstimator D N L] = m L := by
    -- level `l` contributes its mean `m l - m (l - 1)`, and these differences telescope
    rw [hY, eq_sum_range_sub' m L,
      integral_finsetSum S fun x _ ↦ (hX x).integrable one_le_two, sum_sigma]
    refine sum_congr rfl fun l hl ↦ ?_
    simp only [X, integral_const_mul, hmean, sum_const, card_range, nsmul_eq_mul,
      mul_inv_cancel_left₀ (hN' l hl)]
    split_ifs with hl0 <;> simp [hl0]
  -- distinct pairs `(l, n)` index pairwise independent samples
  have hpair : (S : Set (Σ _ : ℕ, ℕ)).Pairwise fun x y ↦ D x.1 x.2 ⟂ᵢ[P] D y.1 y.2 :=
    fun x _ y _ hxy ↦ @hind (x.1, x.2) (y.1, y.2) fun h ↦
      hxy (Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
  have hvarY : Var[multilevelEstimator D N L; P] = ∑ l ∈ range (L + 1), V l / N l := by
    rw [hY, Probability.variance_weighted_coordinate_sum (fun x ↦ (N x.1 : ℝ)⁻¹)
      (fun x _ ↦ hD x.1 x.2) hpair, sum_sigma]
    simp only [hvar, sum_const, card_range, nsmul_eq_mul]
    refine sum_congr rfl fun l hl ↦ ?_
    field_simp [hN' l hl]
  refine ⟨hmeanY, ?_⟩
  rw [integral_sub_sq_eq_variance_add (hY ▸ memLp_finsetSum S fun x _ ↦ hX x), hvarY, hmeanY,
    add_comm]

/-- *The multilevel complexity theorem for the estimator* (Giles, Theorem 2.1). Under the hypotheses
of {name}`TauCeti.multilevelEstimator_mean_and_meanSquareError`, with the bias $`m(l) - z` decaying
like $`2^{-\alpha l}`, the level variances like $`2^{-\beta l}` and the level costs growing like
$`2^{\gamma l}`, where $`\beta, \gamma > 0` and {lean}`α ≥ min β γ / 2`, there is $`c_4 > 0` such
that for every $`\varepsilon \in (0, e^{-1})` some finest level $`L` and sample sizes $`N l \ge 1`
make the mean square error of the multilevel estimator about {lean}`z` less than $`\varepsilon^2` at
a cost at most $`c_4 \varepsilon^{-2}` for $`\gamma < \beta`,
$`c_4 \varepsilon^{-2} (\log \varepsilon)^2` for $`\beta = \gamma` and
$`c_4 \varepsilon^{-2 - (\gamma - \beta) / \alpha}` for $`\beta < \gamma`. -/
theorem exists_multilevelEstimator (P : Measure Ω) [IsProbabilityMeasure P]
    (D : ℕ → ℕ → Ω → ℝ) (hD : ∀ l n, MemLp (D l n) 2 P)
    (hind : Pairwise fun p q : ℕ × ℕ => D p.1 p.2 ⟂ᵢ[P] D q.1 q.2) (m V C : ℕ → ℝ) (z : ℝ)
    (hmean : ∀ l n, P[D l n] = m l - if l = 0 then 0 else m (l - 1))
    (hvar : ∀ l n, Var[D l n; P] = V l) {α β γ c₁ c₂ c₃ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hαβγ : min β γ / 2 ≤ α)
    (hbias : ∀ l : ℕ, |m l - z| ≤ c₁ * (2 : ℝ) ^ (-α * l))
    (hV : ∀ l : ℕ, V l ≤ c₂ * (2 : ℝ) ^ (-β * l)) (hC : ∀ l : ℕ, C l ≤ c₃ * (2 : ℝ) ^ (γ * l)) :
    ∃ c₄ > 0, ∀ ε : ℝ, 0 < ε → ε < Real.exp (-1) →
      ∃ (L : ℕ) (N : ℕ → ℕ), (∀ l ≤ L, 1 ≤ N l) ∧
        ∫ ω, (multilevelEstimator D N L ω - z) ^ 2 ∂P < ε ^ 2 ∧
        ∑ l ∈ range (L + 1), (N l : ℝ) * C l ≤
          c₄ * (if γ < β then ε ^ (-2 : ℝ) else if β = γ then ε ^ (-2 : ℝ) * Real.log ε ^ 2
            else ε ^ (-2 - (γ - β) / α)) := by
  obtain ⟨c₄, hc₄, h⟩ :=
    exists_multilevel_sampleBudget (fun l ↦ m l - z) V C hβ hγ hαβγ hbias hV hC
  refine ⟨c₄, hc₄, fun ε hε hεe ↦ ?_⟩
  obtain ⟨L, N, hN, hmse, hcost⟩ := h ε hε hεe
  refine ⟨L, N, hN, ?_, hcost⟩
  rwa [(multilevelEstimator_mean_and_meanSquareError P D hD hind m V hmean hvar L N hN z).2]

end TauCeti
