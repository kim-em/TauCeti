/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.ODE.OneStep.Convergence
public import TauCeti.Analysis.ODE.RungeKutta.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Topology.MetricSpace.Contracting
import scripts.DocRoles

set_option doc.verso true

/-!
# Solvability of the stage equations and the Lipschitz constant of Runge–Kutta methods

For an implicit Butcher tableau the stage equations

  $`k_i = f(t + c_i h, y + h \sum_j A_{ij} k_j)`, for every stage $`i`,

are a genuine fixed-point problem. If the field $`f` is $`L`-Lipschitz in the state and every
absolute row sum {forward_lean (ns := TauCeti.ButcherTableau)}`∑ j, |A i j|` of the matrix of the
tableau is at most $`\alpha`, the stage map {name}`TauCeti.ButcherTableau.stageMap` is Lipschitz
with constant $`|h| L \alpha` for the supremum norm on stage vectors. When $`|h| L \alpha < 1` it is
a contraction, so on a complete space the stage equations have exactly one solution, by the
contraction mapping theorem. This applies to every tableau, explicit or implicit, and is what the
increment function {name}`TauCeti.ButcherTableau.increment` needs to be the genuine Runge–Kutta
method rather than its junk value.

Under the same smallness condition the stage vectors at two points $`y` and $`y'` differ by at most
$`L / (1 - |h| L \alpha) \|y - y'\|`, so the increment function is Lipschitz in the state with
constant $`L (\sum_i |b_i|) / (1 - |h| L \alpha)`. This is the hypothesis on the increment function
of the convergence theorem {name}`TauCeti.norm_sub_oneStepSeq_le`, which therefore applies to every
Runge–Kutta method with small enough steps.

## Main results

* {forward}`TauCeti.ButcherTableau.norm_stageMap_apply_sub_stageMap_apply_le`: at every stage $`i`,
  $`\|\operatorname{stageMap}(y, k, i) - \operatorname{stageMap}(y', k', i)\| \le L (\|y - y'\| + |h| \|\sum_j A_{ij} (k_j - k'_j)\|)`.
* {forward}`TauCeti.ButcherTableau.norm_stageMap_sub_stageMap_le`: the stage map at two points $`y`,
  $`y'` and two stage vectors $`k`, $`k'` satisfies
  $`\|\operatorname{stageMap}(y, k) - \operatorname{stageMap}(y', k')\| \le L \|y - y'\| + |h| L \alpha \|k - k'\|`.
* {forward}`TauCeti.ButcherTableau.contractingWith_stageMap`: for $`|h| L \alpha < 1` the stage map
  is a contraction with constant $`|h| L \alpha`.
* {forward}`TauCeti.ButcherTableau.existsUnique_isStage`: on a complete space the stage equations
  have exactly one solution when $`|h| L \alpha < 1`.
* {forward}`TauCeti.ButcherTableau.norm_sub_le_of_isStage`: two stage vectors at $`y` and $`y'`
  differ by at most $`L / (1 - |h| L \alpha) \|y - y'\|`, with no completeness assumption.
* {forward}`TauCeti.ButcherTableau.norm_increment_sub_le`: the increment function is Lipschitz in
  the state with constant $`L (\sum_i |b_i|) / (1 - |h| L \alpha)`.
* {forward}`TauCeti.ButcherTableau.continuousOn_increment`: for a jointly continuous field the
  increment function is jointly continuous on the set of $`(t, y, h)` with $`|h| L \alpha < 1`.
* {forward}`TauCeti.ButcherTableau.norm_sub_oneStepSeq_increment_le`: the convergence theorem for a
  Runge–Kutta method on meshes with steps in $`[0, \operatorname{hmax}]`,
  $`\operatorname{hmax}(L, \alpha) < 1`, with Lipschitz constant
  $`L (\sum_i |b_i|) / (1 - \operatorname{hmax} L \alpha)`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.7, Theorem 7.2, for unique solvability of the
  stage equations by fixed-point iteration when $`h L \max_i \sum_j |A_{ij}| < 1`.
* J. C. Butcher, _Runge–Kutta methods_, Scholarpedia *2*(9):3147, 2007, section Implicit
  Runge-Kutta methods.
-/

public section

open Finset Filter Function Topology
open scoped NNReal

namespace TauCeti

namespace ButcherTableau

variable {s : ℕ} {T : ButcherTableau s}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {L : ℝ≥0}
  {α t h : ℝ}

/-! ### The stage map is a contraction -/

/-- *The stage map is Lipschitz, stage by stage.* If {lean}`f` is {lean}`L`-Lipschitz in the state,
then at every stage {lean}`i`
$`\|\operatorname{stageMap}(f, t, y, h, k, i) - \operatorname{stageMap}(f, t, y', h, k', i)\| \le L (\|y - y'\| + |h| \|\sum_j A_{ij} (k_j - k'_j)\|)`.
-/
theorem norm_stageMap_apply_sub_stageMap_apply_le (hf : ∀ t, LipschitzWith L (f t)) (t : ℝ)
    (y y' : E) (h : ℝ) (k k' : Fin s → E) (i : Fin s) :
    ‖T.stageMap f t y h k i - T.stageMap f t y' h k' i‖ ≤
      L * (‖y - y'‖ + |h| * ‖∑ j, T.A i j • (k j - k' j)‖) := by
  have hdiff : (y + h • ∑ j, T.A i j • k j) - (y' + h • ∑ j, T.A i j • k' j) =
      (y - y') + h • ∑ j, T.A i j • (k j - k' j) := by
    simp only [smul_sub, sum_sub_distrib]
    abel
  rw [stageMap_apply, stageMap_apply]
  refine ((hf _).norm_sub_le _ _).trans ?_
  rw [hdiff, ← Real.norm_eq_abs, ← norm_smul]
  gcongr
  exact norm_add_le _ _

/-- *The stage map is Lipschitz.* If {lean}`f` is {lean}`L`-Lipschitz in the state and every
absolute row sum of {name}`A` is at most {lean}`α`, then for the supremum norm on stage vectors
$`\|\operatorname{stageMap}(f, t, y, h, k) - \operatorname{stageMap}(f, t, y', h, k')\| \le L \|y - y'\| + |h| L \alpha \|k - k'\|`.
-/
theorem norm_stageMap_sub_stageMap_le (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (t : ℝ) (y y' : E) (h : ℝ) (k k' : Fin s → E) :
    ‖T.stageMap f t y h k - T.stageMap f t y' h k'‖ ≤
      L * ‖y - y'‖ + |h| * L * α * ‖k - k'‖ := by
  rcases isEmpty_or_nonempty (Fin s) with hs | hs
  · rw [Subsingleton.elim (T.stageMap f t y h k - T.stageMap f t y' h k') 0,
      Subsingleton.elim (k - k') 0, norm_zero, mul_zero, add_zero]
    positivity
  refine (pi_norm_le_iff_of_nonempty _).2 fun i ↦ ?_
  calc ‖T.stageMap f t y h k i - T.stageMap f t y' h k' i‖
      ≤ L * (‖y - y'‖ + |h| * ‖∑ j, T.A i j • (k - k') j‖) :=
        norm_stageMap_apply_sub_stageMap_apply_le hf t y y' h k k' i
    _ ≤ L * (‖y - y'‖ + |h| * (α * ‖k - k'‖)) := by
        gcongr
        refine (norm_sum_smul_le_sum_norm_mul (s := univ) fun j _ ↦ norm_le_pi_norm _ j).trans ?_
        simp only [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hα i) (norm_nonneg _)
    _ = L * ‖y - y'‖ + |h| * L * α * ‖k - k'‖ := by ring

/-- If {lean}`f` is {lean}`L`-Lipschitz in the state and every absolute row sum of {name}`A` is at
most {lean}`α`, the stage map is Lipschitz with constant $`|h| L \alpha` for the supremum norm on
stage vectors. -/
theorem lipschitzWith_stageMap (hα : ∀ i, ∑ j, |T.A i j| ≤ α) (hf : ∀ t, LipschitzWith L (f t))
    (t : ℝ) (y : E) (h : ℝ) : LipschitzWith (|h| * L * α).toNNReal (T.stageMap f t y h) :=
  LipschitzWith.of_dist_le_mul fun k k' ↦ by
    have := norm_stageMap_sub_stageMap_le hα hf t y y h k k'
    rw [sub_self, norm_zero, mul_zero, zero_add] at this
    rw [dist_eq_norm, dist_eq_norm]
    exact this.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

/-- *The stage map is a contraction.* If {lean}`f` is {lean}`L`-Lipschitz in the state, every
absolute row sum of {name}`A` is at most {lean}`α` and $`|h| L \alpha < 1`, the stage map is a
contraction with constant $`|h| L \alpha` for the supremum norm on stage vectors. -/
theorem contractingWith_stageMap (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hsmall : |h| * L * α < 1) (t : ℝ) (y : E) :
    ContractingWith (|h| * L * α).toNNReal (T.stageMap f t y h) :=
  ⟨Real.toNNReal_lt_one.2 hsmall, lipschitzWith_stageMap hα hf t y h⟩

/-! ### Solvability of the stage equations -/

/-- *Stage vectors depend Lipschitz-continuously on the point.* If {lean}`f` is {lean}`L`-Lipschitz
in the state, every absolute row sum of {name}`A` is at most {lean}`α` and $`|h| L \alpha < 1`, then
a stage vector {lean}`k` at {lean}`y` and a stage vector {lean}`k'` at {lean}`y'` satisfy
$`\|k - k'\| \le L / (1 - |h| L \alpha) \|y - y'\|` for the supremum norm. No completeness of
{lean}`E` is needed; for $`y = y'` this is uniqueness of the stage vector. -/
theorem norm_sub_le_of_isStage (hα : ∀ i, ∑ j, |T.A i j| ≤ α) (hf : ∀ t, LipschitzWith L (f t))
    (hsmall : |h| * L * α < 1) {y y' : E} {k k' : Fin s → E} (hk : T.IsStage f t y h k)
    (hk' : T.IsStage f t y' h k') :
    ‖k - k'‖ ≤ L / (1 - |h| * L * α) * ‖y - y'‖ := by
  have hle := norm_stageMap_sub_stageMap_le hα hf t y y' h k k'
  rw [(isStage_iff_isFixedPt.mp hk).eq, (isStage_iff_isFixedPt.mp hk').eq] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hsmall)]
  linarith

/-- *Unique solvability of the stage equations.* On a complete space, if {lean}`f` is
{lean}`L`-Lipschitz in the state, every absolute row sum of {name}`A` is at most {lean}`α` and
$`|h| L \alpha < 1`, the stage equations have exactly one solution, for every time {lean}`t` and
point {lean}`y`. -/
theorem existsUnique_isStage [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hsmall : |h| * L * α < 1) (t : ℝ) (y : E) :
    ∃! k, T.IsStage f t y h k := by
  have hc := contractingWith_stageMap hα hf hsmall t y
  exact ⟨_, isStage_iff_isFixedPt.mpr (hc.fixedPoint_isFixedPt (f := T.stageMap f t y h)),
    fun k hk ↦ hc.fixedPoint_unique (isStage_iff_isFixedPt.mp hk)⟩

/-! ### The Lipschitz constant of the increment function -/

/-- *Lipschitz bound on the stages.* On a complete space, if {lean}`f` is {lean}`L`-Lipschitz in the
state, every absolute row sum of {name}`A` is at most {lean}`α` and $`|h| L \alpha < 1`, then
$`\|\operatorname{stages}(f, t, y, h) - \operatorname{stages}(f, t, y', h)\| \le L / (1 - |h| L \alpha) \|y - y'\|`
for the supremum norm. -/
theorem norm_stages_sub_le [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hsmall : |h| * L * α < 1) (t : ℝ) (y y' : E) :
    ‖T.stages f t y h - T.stages f t y' h‖ ≤ L / (1 - |h| * L * α) * ‖y - y'‖ :=
  norm_sub_le_of_isStage hα hf hsmall (isStage_stages (existsUnique_isStage hα hf hsmall t y))
    (isStage_stages (existsUnique_isStage hα hf hsmall t y'))

/-- *Lipschitz constant of a Runge–Kutta method.* On a complete space, if {lean}`f` is
{lean}`L`-Lipschitz in the state, every absolute row sum of {name}`A` is at most {lean}`α` and
$`|h| L \alpha < 1`, the increment function satisfies
$`\|\operatorname{increment}(f, t, y, h) - \operatorname{increment}(f, t, y', h)\| \le L (\sum_i |b_i|) / (1 - |h| L \alpha) \|y - y'\|`.
-/
theorem norm_increment_sub_le [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hsmall : |h| * L * α < 1) (t : ℝ) (y y' : E) :
    ‖T.increment f t y h - T.increment f t y' h‖ ≤
      L * (∑ i, |T.b i|) / (1 - |h| * L * α) * ‖y - y'‖ := by
  rw [increment_def, increment_def, ← sum_sub_distrib]
  simp_rw [← smul_sub]
  calc ‖∑ i, T.b i • (T.stages f t y h - T.stages f t y' h) i‖
      ≤ (∑ i, |T.b i|) * ‖T.stages f t y h - T.stages f t y' h‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_sum_smul_le_sum_norm_mul (s := univ) (a := T.b) fun j _ ↦ norm_le_pi_norm _ j
    _ ≤ (∑ i, |T.b i|) * (L / (1 - |h| * L * α) * ‖y - y'‖) := by
        gcongr
        exact norm_stages_sub_le hα hf hsmall t y y'
    _ = L * (∑ i, |T.b i|) / (1 - |h| * L * α) * ‖y - y'‖ := by ring

/-- On a complete space, if {lean}`f` is {lean}`L`-Lipschitz in the state, every absolute row sum of
{name}`A` is at most {lean}`α` and $`|h| L \alpha < 1`, the increment function is Lipschitz in the
state with constant $`L (\sum_i |b_i|) / (1 - |h| L \alpha)`. -/
theorem lipschitzWith_increment [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hsmall : |h| * L * α < 1) (t : ℝ) :
    LipschitzWith (L * (∑ i, |T.b i|) / (1 - |h| * L * α)).toNNReal
      fun y ↦ T.increment f t y h :=
  LipschitzWith.of_dist_le' fun y y' ↦ by
    simpa only [dist_eq_norm] using norm_increment_sub_le hα hf hsmall t y y'

/-- *A Lipschitz constant for all small steps.* On a complete space, if {lean}`f` is
{lean}`L`-Lipschitz in the state, every absolute row sum of {name}`A` is at most {lean}`α` and
$`\operatorname{hmax}(L, \alpha) < 1`, then for every step {lean}`h` with {lean}`|h| ≤ hmax` the
increment function is Lipschitz in the state with constant
$`L (\sum_i |b_i|) / (1 - \operatorname{hmax} L \alpha)`. -/
theorem lipschitzWith_increment_of_abs_le [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) {hmax : ℝ} (hsmall : hmax * L * α < 1) (hle : |h| ≤ hmax)
    (t : ℝ) :
    LipschitzWith (L * (∑ i, |T.b i|) / (1 - hmax * L * α)).toNNReal
      fun y ↦ T.increment f t y h := by
  rcases lt_or_ge α 0 with hα₀ | hα₀
  · -- A negative bound `α` on the absolute row sums forces `s = 0`, so the weights vanish.
    have hb : ∑ i, |T.b i| = 0 := sum_eq_zero fun i _ ↦
      absurd (hα i) (not_le.mpr (hα₀.trans_le (sum_nonneg fun j _ ↦ abs_nonneg _)))
    have hsmall' : |h| * L * α < 1 :=
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hα₀.le).trans_lt one_pos
    simpa only [hb, mul_zero, zero_div] using lipschitzWith_increment hα hf hsmall' t
  have hmono : |h| * L * α ≤ hmax * L * α := by gcongr
  refine (lipschitzWith_increment hα hf (hmono.trans_lt hsmall) t).weaken
    (Real.toNNReal_le_toNNReal ?_)
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hsmall) (by linarith)

/-- *The convergence theorem for Runge–Kutta methods.* On a complete space, let {lean}`f` be
{lean}`L`-Lipschitz in the state, let every absolute row sum of {name}`A` be at most {lean}`α`, let
$`\operatorname{hmax}(L, \alpha) < 1`, and let the defect of the curve {lean}`y` for the method of
the tableau be at most $`C s^{p + 1}` for steps $`s \in [0, \operatorname{hmax}]` inside
$`[t_0, b]`. On every mesh with steps in {lean}`[0, hmax]` and last node $`t_N \le b`, the numerical
solution $`Y` from {lean}`y₀` satisfies
$`\|y(t_n) - Y(n)\| \le \operatorname{gronwallBound}(\|y(t_0) - y_0\|, L (\sum_i |b_i|) / (1 - \operatorname{hmax} L \alpha), C \operatorname{hmax}^p, t_n - t_0)`
for $`n \le N`. -/
theorem norm_sub_oneStepSeq_increment_le [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) {y : ℝ → E} {t₀ b hmax C : ℝ} {p N : ℕ} {h : ℕ → ℝ}
    (hsmall : hmax * L * α < 1) (y₀ : E) (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax)
    (hb : meshNode t₀ h N ≤ b)
    (hdef : ∀ t s, t₀ ≤ t → 0 ≤ s → s ≤ hmax → t + s ≤ b →
      ‖oneStepDefect (T.increment f) y t s‖ ≤ C * s ^ (p + 1))
    {n : ℕ} (hn : n ≤ N) :
    ‖y (meshNode t₀ h n) - oneStepSeq (T.increment f) t₀ h y₀ n‖ ≤
      gronwallBound ‖y t₀ - y₀‖ (L * (∑ i, |T.b i|) / (1 - hmax * L * α)) (C * hmax ^ p)
        (meshNode t₀ h n - t₀) := by
  have hK : 0 ≤ L * (∑ i, |T.b i|) / (1 - hmax * L * α) :=
    div_nonneg (mul_nonneg L.coe_nonneg (sum_nonneg fun i _ ↦ abs_nonneg _))
      (sub_pos.mpr hsmall).le
  simpa only [Real.coe_toNNReal _ hK] using norm_sub_oneStepSeq_le y₀ hh hb
    (fun k hk ↦ lipschitzWith_increment_of_abs_le hα hf hsmall
      ((abs_of_nonneg (hh k hk).1).trans_le (hh k hk).2) _) hdef hn

/-! ### Continuity -/

/-- *Continuity of the stages.* On a complete space, if {lean}`f` is jointly continuous and
{lean}`L`-Lipschitz in the state, and every absolute row sum of {name}`A` is at most {lean}`α`, the
stage vector is jointly continuous in time, point and step on the open set of $`(t, y, h)` with
$`|h| L \alpha < 1`. -/
theorem continuousOn_stages [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hfc : Continuous (uncurry f)) :
    ContinuousOn (fun q : ℝ × E × ℝ ↦ T.stages f q.1 q.2.1 q.2.2)
      {q | |q.2.2| * L * α < 1} := by
  intro q₀ hq₀
  -- Near `q₀` the stage maps contract with one constant `κ` between `|h₀| L α` and `1`.
  obtain ⟨κ, hq₀κ, hκ⟩ := exists_between (show |q₀.2.2| * L * α < 1 from hq₀)
  have hS : IsOpen {q : ℝ × E × ℝ | |q.2.2| * L * α < κ} := isOpen_lt (by fun_prop) continuous_const
  have hcon (q : ℝ × E × ℝ) (hq : |q.2.2| * L * α < κ) :
      ContractingWith κ.toNNReal ((Set.mapsTo_univ (T.stageMap f q.1 q.2.1 q.2.2) Set.univ).restrict
        _ Set.univ Set.univ) :=
    ⟨Real.toNNReal_lt_one.2 hκ, LipschitzWith.of_dist_le_mul fun k k' ↦ by
      simpa only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply] using
        ((lipschitzWith_stageMap hα hf q.1 q.2.1 q.2.2).weaken
          (Real.toNNReal_le_toNNReal hq.le)).dist_le_mul k k'⟩
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt
    (continuousOn_of_forall_contractingWith (S := {q : ℝ × E × ℝ | |q.2.2| * L * α < κ})
      (F := fun q ↦ T.stageMap f q.1 q.2.1 q.2.2)
      (fun _ _ ↦ Set.mapsTo_univ _ _) hcon (fun q hq ↦ ⟨Set.mem_univ _,
        (isStage_iff_isFixedPt.mp (isStage_stages
          (existsUnique_isStage hα hf (hq.trans hκ) q.1 q.2.1))).eq⟩)
      fun k _ ↦ (T.continuous_stageMap hfc (K := fun _ ↦ k) continuous_const).continuousOn)
    (hS.mem_nhds hq₀κ))

/-- *Continuity of the increment function.* On a complete space, if {lean}`f` is jointly continuous
and {lean}`L`-Lipschitz in the state, and every absolute row sum of {name}`A` is at most {lean}`α`,
the increment function is jointly continuous in time, point and step on the open set of $`(t, y, h)`
with $`|h| L \alpha < 1`. -/
theorem continuousOn_increment [CompleteSpace E] (hα : ∀ i, ∑ j, |T.A i j| ≤ α)
    (hf : ∀ t, LipschitzWith L (f t)) (hfc : Continuous (uncurry f)) :
    ContinuousOn (fun q : ℝ × E × ℝ ↦ T.increment f q.1 q.2.1 q.2.2)
      {q | |q.2.2| * L * α < 1} := by
  have hk := continuousOn_stages hα hf hfc
  simp only [increment_def]
  fun_prop

end ButcherTableau

end TauCeti
