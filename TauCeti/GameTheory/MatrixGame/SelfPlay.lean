/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.MatrixGame
public import TauCeti.GameTheory.Regret.Matching.Plus
import TauCeti.Analysis.Convex.Combination
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# No-regret self-play in matrix games

Let two players repeat the zero-sum matrix game $`M \in \mathbb{R}^{\iota \times \kappa}` for $`T`
rounds, the row player playing the mixed strategies $`x(t)` and the column player $`y(t)`. The row
player sees the payoff vector $`M \, y(t)` of its actions and the column player the payoff vector
$`-(x(t) \, M)` of its actions, which it maximizes. If their regrets against these payoffs are at
most $`R_1` and $`R_2`, the averages $`\bar{x} = T^{-1} \sum_t x(t)` and
$`\bar{y} = T^{-1} \sum_t y(t)` satisfy the duality gap bound
$`\operatorname{payoff}(M, x, \bar{y}) - \operatorname{payoff}(M, \bar{x}, y) \le (R_1 + R_2) / T`
for all mixed strategies $`x` and $`y`. If moreover $`T \ge 1` and all plays are mixed strategies,
the averages are mixed strategies, so $`(\bar{x}, \bar{y})` is an $`\varepsilon`-equilibrium with
$`\varepsilon = (R_1 + R_2) / T`, and $`\operatorname{payoff}(M, \bar{x}, \bar{y})` is within
$`\varepsilon` of the value of the game.

When both players run regret matching, or regret matching+, against each other in a game whose
entries lie in an interval of length $`\Delta`, the payoff vectors have range $`\Delta`, and the
regret bounds of the two algorithms give
$`\varepsilon \le \Delta (\sqrt{|}\iota| + \sqrt{|}\kappa|) / \sqrt{T}`.

## Main definitions

* {forward}`TauCeti.OnlineAlgorithm.selfPlay` applied to $`A`, $`B` and $`M`: the plays of the
  online algorithms $`A` (rows) and $`B` (columns) against each other in the matrix game $`M`. They
  are mixed strategies when the algorithms play mixed strategies
  ({forward}`TauCeti.OnlineAlgorithm.selfPlay_fst_mem_simplex`,
  {forward}`TauCeti.OnlineAlgorithm.selfPlay_snd_mem_simplex`).

## Main results

* {forward}`Matrix.payoff_sub_payoff_le_of_regret_le`: the duality gap bound $`(R_1 + R_2) / T` for
  the averaged plays.
* {forward}`Matrix.isApproxNash_neg_of_regret_le`: for $`T \ge 1` and mixed plays, the averaged
  plays are an $`\varepsilon`-approximate Nash equilibrium of $`(M, -M)` with
  $`\varepsilon = (R_1 + R_2) / T`.
* {forward}`Matrix.abs_payoff_sub_iSup_iInf_le_of_regret_le`: the payoff of the averaged plays is
  within $`(R_1 + R_2) / T` of the value.
* {forward}`TauCeti.OnlineAlgorithm.payoff_sub_payoff_selfPlay_le`: the duality gap bound for
  self-play of online algorithms with regret bounds against payoffs of range $`\Delta`.
* {forward}`TauCeti.payoff_sub_payoff_selfPlay_le_of_regretMatching`: for self-play of regret
  matching or regret matching+, the duality gap is at most
  $`\Delta (\sqrt{|}\iota| + \sqrt{|}\kappa|) / \sqrt{T}`.

## References

* Y. Freund and R. E. Schapire, _Adaptive game playing using multiplicative weights_, Games
  Econom. Behav. *29* (1999), 79–103, Sections 5 and 6.1.
* N. Cesa-Bianchi and G. Lugosi, _Prediction, learning, and games_, Cambridge University Press,
  2006, Section 7.3.
-/

public section

open Finset TauCeti

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- *The duality gap of no-regret play.* Let the row player play $`x(t)` with regret at most
{lean}`R₁` against the payoff vectors $`M \, y(t)`, and the column player play $`y(t)` with regret
at most {lean}`R₂` against the payoff vectors $`-(x(t) \, M)`, over {lean}`T` rounds. Then the
averaged plays $`\bar{x}` and $`\bar{y}` satisfy
$`\operatorname{payoff}(M, x', \bar{y}) - \operatorname{payoff}(M, \bar{x}, y') \le (R_1 + R_2) / T`
for all mixed strategies {lean}`x'` and {lean}`y'`. -/
theorem payoff_sub_payoff_le_of_regret_le (M : Matrix ι κ ℝ) {x : ℕ → ι → ℝ} {y : ℕ → κ → ℝ}
    {T : ℕ} {R₁ R₂ : ℝ} (hx : ∀ a, regret x (fun t ↦ M *ᵥ y t) T a ≤ R₁)
    (hy : ∀ b, regret y (fun t ↦ -(x t ᵥ* M)) T b ≤ R₂) {x' : ι → ℝ} (hx' : x' ∈ simplex ι)
    {y' : κ → ℝ} (hy' : y' ∈ simplex κ) :
    M.payoff x' ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) -
        M.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) y' ≤ (R₁ + R₂) / T := by
  -- The regrets against the mixed comparators `x'` and `y'` are averages of the regrets against
  -- single actions.
  have h₁ : ∑ t ∈ range T, (x' ⬝ᵥ (M *ᵥ y t) - x t ⬝ᵥ (M *ᵥ y t)) ≤ R₁ := by
    rw [sum_sub_eq_sum_mul_regret x _ (mem_simplex_iff.1 hx').2]
    exact dotProduct_le_of_mem_simplex hx' hx
  have h₂ : ∑ t ∈ range T, (y' ⬝ᵥ -(x t ᵥ* M) - y t ⬝ᵥ -(x t ᵥ* M)) ≤ R₂ := by
    rw [sum_sub_eq_sum_mul_regret y _ (mem_simplex_iff.1 hy').2]
    exact dotProduct_le_of_mem_simplex hy' hy
  have e (t : ℕ) (z : κ → ℝ) : z ⬝ᵥ -(x t ᵥ* M) = -M.payoff (x t) z := by
    rw [dotProduct_neg, dotProduct_comm, payoff_eq_vecMul_dotProduct]
  simp only [e, ← payoff_def, sum_sub_distrib, sum_neg_distrib] at h₁ h₂
  simp only [payoff_smul_left, payoff_smul_right, payoff_sum_left, payoff_sum_right, ← mul_sub,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- *No-regret play gives an approximate equilibrium.* If over $`T \ge 1` rounds the row player
plays mixed strategies $`x(t)` with regret at most {lean}`R₁` against $`M \, y(t)` and the column
player plays mixed strategies $`y(t)` with regret at most {lean}`R₂` against $`-(x(t) \, M)`, then
the averaged plays are an $`\varepsilon`-approximate Nash equilibrium of the bimatrix game
$`(M, -M)` with $`\varepsilon = (R_1 + R_2) / T`. -/
theorem isApproxNash_neg_of_regret_le (M : Matrix ι κ ℝ) {x : ℕ → ι → ℝ} {y : ℕ → κ → ℝ} {T : ℕ}
    (hT : T ≠ 0) (hxs : ∀ t < T, x t ∈ simplex ι) (hys : ∀ t < T, y t ∈ simplex κ) {R₁ R₂ : ℝ}
    (hx : ∀ a, regret x (fun t ↦ M *ᵥ y t) T a ≤ R₁)
    (hy : ∀ b, regret y (fun t ↦ -(x t ᵥ* M)) T b ≤ R₂) :
    IsApproxNash M (-M) ((R₁ + R₂) / T) ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t)
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) :=
  M.isApproxNash_neg_of_payoff_sub_payoff_le ((convex_simplex ι).inv_smul_sum_range_mem hT hxs)
    ((convex_simplex κ).inv_smul_sum_range_mem hT hys) fun _ hx' _ hy' ↦
      M.payoff_sub_payoff_le_of_regret_le hx hy hx' hy'

/-- *No-regret play approximates the value.* If over $`T \ge 1` rounds the row player plays mixed
strategies $`x(t)` with regret at most {lean}`R₁` against $`M \, y(t)` and the column player plays
mixed strategies $`y(t)` with regret at most {lean}`R₂` against $`-(x(t) \, M)`, then the payoff of
the averaged plays is within $`(R_1 + R_2) / T` of the value of the game. -/
theorem abs_payoff_sub_iSup_iInf_le_of_regret_le (M : Matrix ι κ ℝ) {x : ℕ → ι → ℝ}
    {y : ℕ → κ → ℝ} {T : ℕ} (hT : T ≠ 0) (hxs : ∀ t < T, x t ∈ simplex ι)
    (hys : ∀ t < T, y t ∈ simplex κ) {R₁ R₂ : ℝ} (hx : ∀ a, regret x (fun t ↦ M *ᵥ y t) T a ≤ R₁)
    (hy : ∀ b, regret y (fun t ↦ -(x t ᵥ* M)) T b ≤ R₂) :
    |M.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) -
        ⨆ x : simplex ι, ⨅ y : simplex κ, M.payoff x y| ≤ (R₁ + R₂) / T :=
  M.abs_payoff_sub_iSup_iInf_le ((convex_simplex ι).inv_smul_sum_range_mem hT hxs)
    ((convex_simplex κ).inv_smul_sum_range_mem hT hys) fun _ hx' _ hy' ↦
      M.payoff_sub_payoff_le_of_regret_le hx hy hx' hy'

end Matrix

namespace TauCeti

open Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in
/-- If the entries of {lean}`M` lie in the interval $`[c, c + \Delta]` and every $`y(t)` is a mixed
strategy, the payoff vectors $`M \, y(t)` have range {lean}`Δ`. -/
theorem hasRange_mulVec {M : Matrix ι κ ℝ} {c Δ : ℝ} (hM : ∀ i j, M i j ∈ Set.Icc c (c + Δ))
    {y : ℕ → κ → ℝ} (hy : ∀ t, y t ∈ simplex κ) : HasRange (fun t ↦ M *ᵥ y t) Δ := by
  refine hasRange_iff.2 fun t a b ↦ ?_
  linarith [(mulVec_apply_mem_Icc_of_mem_simplex (hM a) (hy t)).2,
    (mulVec_apply_mem_Icc_of_mem_simplex (hM b) (hy t)).1]

omit [Fintype κ] in
/-- If the entries of {lean}`M` lie in the interval $`[c, c + \Delta]` and every $`x(t)` is a mixed
strategy, the payoff vectors $`-(x(t) \, M)` of the column player have range {lean}`Δ`. -/
theorem hasRange_neg_vecMul {M : Matrix ι κ ℝ} {c Δ : ℝ} (hM : ∀ i j, M i j ∈ Set.Icc c (c + Δ))
    {x : ℕ → ι → ℝ} (hx : ∀ t, x t ∈ simplex ι) : HasRange (fun t ↦ -(x t ᵥ* M)) Δ := by
  have h := hasRange_mulVec (M := -Mᵀ) (c := -(c + Δ)) (fun j i ↦ by
    rw [Matrix.neg_apply, transpose_apply, Set.mem_Icc]
    constructor <;> linarith [(hM i j).1, (hM i j).2]) hx
  simpa only [neg_mulVec, mulVec_transpose] using h

namespace OnlineAlgorithm

/-- The plays of the online algorithms {lean}`A` and {lean}`B` against each other in the matrix game
{lean}`M`. At time {lean}`t`, the row player plays the output of {lean}`A` on the payoff vectors
$`M \, y(s)` of the rounds $`s < t`, and the column player plays the output of {lean}`B` on the
payoff vectors $`-(x(s) \, M)`, where $`x(s)` and $`y(s)` are the plays at time $`s`. -/
noncomputable def selfPlay (A : OnlineAlgorithm ι) (B : OnlineAlgorithm κ) (M : Matrix ι κ ℝ)
    (t : ℕ) : (ι → ℝ) × (κ → ℝ) :=
  (A t fun s ↦ M *ᵥ (selfPlay A B M s).2, B t fun s ↦ -((selfPlay A B M s).1 ᵥ* M))
termination_by t
decreasing_by all_goals exact s.isLt

/-- In self-play, the row player plays {lean}`A` against the payoff vectors $`M \, y(t)`. -/
theorem selfPlay_fst (A : OnlineAlgorithm ι) (B : OnlineAlgorithm κ) (M : Matrix ι κ ℝ)
    (t : ℕ) : (A.selfPlay B M t).1 = A.play (fun s ↦ M *ᵥ (A.selfPlay B M s).2) t := by
  rw [selfPlay, play_def]

/-- In self-play, the column player plays {lean}`B` against the payoff vectors $`-(x(t) \, M)`. -/
theorem selfPlay_snd (A : OnlineAlgorithm ι) (B : OnlineAlgorithm κ) (M : Matrix ι κ ℝ)
    (t : ℕ) : (A.selfPlay B M t).2 = B.play (fun s ↦ -((A.selfPlay B M s).1 ᵥ* M)) t := by
  rw [selfPlay, play_def]

/-- If the online algorithm {lean}`A` plays mixed strategies, so does the row player in self-play.
-/
theorem selfPlay_fst_mem_simplex {A : OnlineAlgorithm ι} (hA : ∀ t h, A t h ∈ simplex ι)
    (B : OnlineAlgorithm κ) (M : Matrix ι κ ℝ) (t : ℕ) : (A.selfPlay B M t).1 ∈ simplex ι := by
  rw [selfPlay_fst, play_def]
  exact hA _ _

/-- If the online algorithm {lean}`B` plays mixed strategies, so does the column player in
self-play. -/
theorem selfPlay_snd_mem_simplex (A : OnlineAlgorithm ι) {B : OnlineAlgorithm κ}
    (hB : ∀ t h, B t h ∈ simplex κ) (M : Matrix ι κ ℝ) (t : ℕ) :
    (A.selfPlay B M t).2 ∈ simplex κ := by
  rw [selfPlay_snd, play_def]
  exact hB _ _

/-- *The duality gap of no-regret self-play.* Let the entries of {lean}`M` lie in the interval
$`[c, c + \Delta]`, and let the online algorithms {lean}`A` and {lean}`B` play mixed strategies and
have regret at most {lean}`R₁` and {lean}`R₂` after {lean}`T` rounds against every payoff sequence
of range {lean}`Δ`. Then the averages $`\bar{x}` and $`\bar{y}` of their plays against each other
satisfy
$`\operatorname{payoff}(M, x', \bar{y}) - \operatorname{payoff}(M, \bar{x}, y') \le (R_1 + R_2) / T`
for all mixed strategies {lean}`x'` and {lean}`y'`. -/
theorem payoff_sub_payoff_selfPlay_le {A : OnlineAlgorithm ι} {B : OnlineAlgorithm κ}
    {M : Matrix ι κ ℝ} {c Δ : ℝ} (hM : ∀ i j, M i j ∈ Set.Icc c (c + Δ))
    (hA : ∀ t h, A t h ∈ simplex ι) (hB : ∀ t h, B t h ∈ simplex κ) {T : ℕ} {R₁ R₂ : ℝ}
    (hAR : ∀ u, HasRange u Δ → ∀ a, regret (A.play u) u T a ≤ R₁)
    (hBR : ∀ v, HasRange v Δ → ∀ b, regret (B.play v) v T b ≤ R₂) {x' : ι → ℝ}
    (hx' : x' ∈ simplex ι) {y' : κ → ℝ} (hy' : y' ∈ simplex κ) :
    M.payoff x' ((T : ℝ)⁻¹ • ∑ t ∈ range T, (A.selfPlay B M t).2) -
        M.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, (A.selfPlay B M t).1) y' ≤ (R₁ + R₂) / T := by
  have hx : (fun t ↦ (A.selfPlay B M t).1) = A.play fun t ↦ M *ᵥ (A.selfPlay B M t).2 :=
    funext (selfPlay_fst A B M)
  have hy : (fun t ↦ (A.selfPlay B M t).2) = B.play fun t ↦ -((A.selfPlay B M t).1 ᵥ* M) :=
    funext (selfPlay_snd A B M)
  refine M.payoff_sub_payoff_le_of_regret_le (x := fun t ↦ (A.selfPlay B M t).1)
    (y := fun t ↦ (A.selfPlay B M t).2) (fun a ↦ ?_) (fun b ↦ ?_) hx' hy'
  · rw [hx]
    exact hAR _ (hasRange_mulVec hM (selfPlay_snd_mem_simplex A hB M)) a
  · rw [hy]
    exact hBR _ (hasRange_neg_vecMul hM (selfPlay_fst_mem_simplex hA B M)) b

end OnlineAlgorithm

/-- Regret matching and regret matching+ play mixed strategies, and have regret at most
$`\Delta \sqrt{n T}` after {lean}`T` rounds against every payoff sequence of range {lean}`Δ` over
$`n` actions. -/
private theorem mem_simplex_and_regret_le_of_regretMatching [Nonempty ι] {A : OnlineAlgorithm ι}
    (hA : A = regretMatching ∨ A = regretMatchingPlus) (Δ : ℝ) (T : ℕ) :
    (∀ t h, A t h ∈ simplex ι) ∧
      ∀ u, HasRange u Δ → ∀ a, regret (A.play u) u T a ≤ Δ * √(Fintype.card ι * T) := by
  rcases hA with rfl | rfl
  · exact ⟨regretMatching_mem_simplex, fun u hu ↦ regret_regretMatching_play_le u hu T⟩
  · exact ⟨regretMatchingPlus_mem_simplex, fun u hu ↦ regret_regretMatchingPlus_play_le u hu T⟩

/-- *Regret-matching self-play.* Let the entries of {lean}`M` lie in the interval
$`[c, c + \Delta]`, and let each player run regret matching or regret matching+ against the other.
After {lean}`T` rounds the averages $`\bar{x}` and $`\bar{y}` of their plays satisfy
$`\operatorname{payoff}(M, x', \bar{y}) - \operatorname{payoff}(M, \bar{x}, y') \le \Delta (\sqrt{|\iota|} + \sqrt{|\kappa|}) / \sqrt{T}`
for all mixed strategies {lean}`x'` and {lean}`y'`. For $`T \ge 1` the averages are mixed
strategies, so by {name}`Matrix.isApproxNash_neg_of_payoff_sub_payoff_le` the pair
$`(\bar{x}, \bar{y})` is then an $`\varepsilon`-equilibrium with
$`\varepsilon = \Delta (\sqrt{|}\iota| + \sqrt{|}\kappa|) / \sqrt{T}`. -/
theorem payoff_sub_payoff_selfPlay_le_of_regretMatching {A : OnlineAlgorithm ι}
    {B : OnlineAlgorithm κ} (hA : A = regretMatching ∨ A = regretMatchingPlus)
    (hB : B = regretMatching ∨ B = regretMatchingPlus) {M : Matrix ι κ ℝ} {c Δ : ℝ}
    (hM : ∀ i j, M i j ∈ Set.Icc c (c + Δ)) (T : ℕ) {x' : ι → ℝ} (hx' : x' ∈ simplex ι)
    {y' : κ → ℝ} (hy' : y' ∈ simplex κ) :
    M.payoff x' ((T : ℝ)⁻¹ • ∑ t ∈ range T, (A.selfPlay B M t).2) -
        M.payoff ((T : ℝ)⁻¹ • ∑ t ∈ range T, (A.selfPlay B M t).1) y' ≤
      Δ * (√(Fintype.card ι) + √(Fintype.card κ)) / √T := by
  have := nonempty_of_mem_simplex hx'
  have := nonempty_of_mem_simplex hy'
  obtain ⟨hA, hAR⟩ := mem_simplex_and_regret_le_of_regretMatching hA Δ T
  obtain ⟨hB, hBR⟩ := mem_simplex_and_regret_le_of_regretMatching hB Δ T
  refine (OnlineAlgorithm.payoff_sub_payoff_selfPlay_le hM hA hB hAR hBR hx' hy').trans_eq ?_
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  have hT' : 0 < √(T : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
    div_eq_div_iff (by positivity) hT'.ne']
  linear_combination (Δ * (√(Fintype.card ι) + √(Fintype.card κ))) *
    Real.mul_self_sqrt (Nat.cast_nonneg (T : ℕ))

end TauCeti
