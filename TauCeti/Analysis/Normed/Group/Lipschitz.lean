/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Limits of translates of uniformly Lipschitz maps

For uniformly $`K`-Lipschitz maps $`u i` on a seminormed group, pointwise limits of the translates
$`z \mapsto u i (z + \sigma i)` and $`z \mapsto u i (z + \sigma' i)` are translates of each other
when $`\sigma' i - \sigma i` converges.

## Main results

* {forward}`TauCeti.apply_eq_apply_add_of_tendsto_sub`: limits of translates of uniformly Lipschitz
  maps along shifts with convergent difference are translates of each other.
* {forward}`TauCeti.apply_eq_apply_add_prodMk_zero_of_tendsto_sub`: the same for maps on a product
  translated in the first coordinate.
* {forward}`LipschitzWith.norm_comp`: postcomposing a $`K`-Lipschitz map with $`\|\cdot\|` is
  $`K`-Lipschitz.
* {forward}`LipschitzOnWith.norm_le_norm_zero_add_mul`: a map $`K`-Lipschitz on a set containing
  $`0` is bounded there by $`\|f 0\| + K \|z\|`;
  {forward}`LipschitzOnWith.norm_le_norm_zero_add_mul_of_mem_closedBall` is the bound
  $`\|f 0\| + K r` on the closed ball of radius $`r`.
* {forward}`LipschitzOnWith.exists_closedBall_subset_and_norm_lt`: a map Lipschitz on a closed ball
  around $`0` with $`\|f 0\| < \varepsilon` stays below $`\varepsilon` on a smaller closed ball.
* {forward}`TauCeti.lipschitzWith_sqrt_add_norm_sq`: for $`b \ge 0`, $`x \mapsto \sqrt{b + \|x\|^2}`
  is $`1`-Lipschitz, and {forward}`TauCeti.lipschitzWith_sqrt_one_add_norm_sq` is its case $`b = 1`.
* {forward}`TauCeti.continuous_inv_sqrt_one_add_norm_sq`:
  $`x \mapsto \left(\sqrt{1 + \|x\|^2}\right)^{-1}` is continuous.
* {forward}`TauCeti.norm_le_sqrt_one_add_norm_sq`: $`\|x\| \le \sqrt{1 + \|x\|^2}`.
* {forward}`LipschitzWith.fun_prod`, {forward}`LipschitzWith.fun_sum`: a finite product (resp. sum)
  of $`K_i`-Lipschitz maps is $`\sum K_i`-Lipschitz.
* {forward}`LocallyLipschitz.fun_prod`, {forward}`LocallyLipschitz.fun_sum`: a finite product (resp.
  sum) of locally Lipschitz maps is locally Lipschitz.
* {forward}`LipschitzOnWith.snd_sub_comp_fst`: for $`w` $`L`-Lipschitz on $`s` with values in
  $`E \times F` and an $`M`-Lipschitz $`A : E \to F`, the map $`u \mapsto w(u)_2 - A(w(u)_1)` is
  $`(1 + M) L`-Lipschitz on $`s`.
* {forward}`LipschitzWith.const_smul_sub_const`: if $`f` is $`K`-Lipschitz, then
  $`x \mapsto c \cdot f x - b` is $`\|c\| K`-Lipschitz.
* {forward}`LipschitzWith.of_const_smul_sub_const`: conversely, for $`c \ne 0`, if
  $`x \mapsto c \cdot f x - b` is $`K`-Lipschitz, then $`f` is $`K / \|c\|`-Lipschitz.
* {forward}`TauCeti.nnNorm_mul_le_of_lipschitzWith_const_smul_sub_const`: if every Lipschitz
  constant of $`f` is at least $`L`, then every Lipschitz constant of $`x \mapsto c \cdot f x - b`
  is at least $`\|c\| L`.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

/-- *Limits of translates of uniformly Lipschitz maps.* Let $`u i` be {lean}`K`-Lipschitz maps on a
seminormed additive group, and let $`\sigma i`, $`\sigma' i` be shifts whose difference
$`\sigma' i - \sigma i` tends to {lean}`δ`. If the translates $`z \mapsto u i (z + \sigma i)`
converge pointwise to {lean}`g` and the translates $`z \mapsto u i (z + \sigma' i)` converge
pointwise to {lean}`g'`, then {lean}`g'` is the translate $`z \mapsto g (z + \delta)`. -/
theorem apply_eq_apply_add_of_tendsto_sub {ι E F : Type*} [SeminormedAddCommGroup E]
    [MetricSpace F] {l : Filter ι} [l.NeBot] {u : ι → E → F} {K : ℝ≥0}
    (hu : ∀ i, LipschitzWith K (u i)) {σ σ' : ι → E} {δ : E}
    (hδ : Tendsto (fun i ↦ σ' i - σ i) l (𝓝 δ)) {g g' : E → F}
    (hg : ∀ z, Tendsto (fun i ↦ u i (z + σ i)) l (𝓝 (g z)))
    (hg' : ∀ z, Tendsto (fun i ↦ u i (z + σ' i)) l (𝓝 (g' z))) (z : E) :
    g' z = g (z + δ) := by
  refine tendsto_nhds_unique (hg' z) ((hg (z + δ)).congr_dist ?_)
  -- The points `z + δ + σ i` and `z + σ' i` are `‖σ' i - σ i - δ‖` apart.
  have h : Tendsto (fun i ↦ (K : ℝ) * ‖σ' i - σ i - δ‖) l (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hδ).const_mul (K : ℝ)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun i ↦ ?_) h
  calc dist (u i (z + δ + σ i)) (u i (z + σ' i))
      ≤ K * dist (z + δ + σ i) (z + σ' i) := (hu i).dist_le_mul _ _
    _ = K * ‖σ' i - σ i - δ‖ := by
      rw [dist_eq_norm, ← norm_neg]
      congr 2
      abel

/-- *Limits of translates in the first coordinate.* The special case of
{name}`apply_eq_apply_add_of_tendsto_sub` for maps on a product $`E \times E'` translated by
$`(\sigma i, 0)` and $`(\sigma' i, 0)`: if $`\sigma' i - \sigma i \to \delta`, the two pointwise
limits differ by the translation $`(\delta, 0)`. -/
theorem apply_eq_apply_add_prodMk_zero_of_tendsto_sub {ι E E' F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup E'] [MetricSpace F] {l : Filter ι}
    [l.NeBot] {u : ι → E × E' → F} {K : ℝ≥0} (hu : ∀ i, LipschitzWith K (u i)) {σ σ' : ι → E}
    {δ : E} (hδ : Tendsto (fun i ↦ σ' i - σ i) l (𝓝 δ)) {g g' : E × E' → F}
    (hg : ∀ z, Tendsto (fun i ↦ u i (z + (σ i, 0))) l (𝓝 (g z)))
    (hg' : ∀ z, Tendsto (fun i ↦ u i (z + (σ' i, 0))) l (𝓝 (g' z))) (z : E × E') :
    g' z = g (z + (δ, 0)) :=
  apply_eq_apply_add_of_tendsto_sub hu (by simpa using hδ.prodMk_nhds tendsto_const_nhds) hg hg' z

/-- Postcomposing a {lean}`K`-Lipschitz map with $`\|\cdot\|` is {lean}`K`-Lipschitz. -/
theorem _root_.LipschitzWith.norm_comp {α F : Type*} [PseudoEMetricSpace α]
    [SeminormedAddGroup F] {K : ℝ≥0} {u : α → F} (hu : LipschitzWith K u) :
    LipschitzWith K fun x ↦ ‖u x‖ := by
  simpa only [one_mul, Function.comp_def] using
    (lipschitzWith_one_norm : LipschitzWith 1 (norm : F → ℝ)).comp hu

/-- A map that is {lean}`K`-Lipschitz on a set containing $`0` is bounded at each point {lean}`z` of
the set by its norm at $`0` plus $`K \|z\|`. -/
theorem _root_.LipschitzOnWith.norm_le_norm_zero_add_mul {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} {s : Set E}
    (hf : LipschitzOnWith K f s) (h0 : 0 ∈ s) {z : E} (hz : z ∈ s) :
    ‖f z‖ ≤ ‖f 0‖ + K * ‖z‖ := by
  have h := hf.norm_sub_le hz h0
  rw [sub_zero] at h
  calc ‖f z‖ ≤ ‖f z - f 0‖ + ‖f 0‖ := norm_le_norm_sub_add _ _
    _ ≤ K * ‖z‖ + ‖f 0‖ := by gcongr
    _ = ‖f 0‖ + K * ‖z‖ := add_comm _ _

/-- A map that is {lean}`K`-Lipschitz on the closed ball of radius {lean}`r` around $`0` is bounded
there by its norm at $`0` plus {lean}`(K : ℝ) * r`. -/
theorem _root_.LipschitzOnWith.norm_le_norm_zero_add_mul_of_mem_closedBall {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {f : E → F} {r : ℝ}
    (hf : LipschitzOnWith K f (Metric.closedBall 0 r)) {z : E} (hz : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ ‖f 0‖ + K * r :=
  (hf.norm_le_norm_zero_add_mul (Metric.mem_closedBall_self (dist_nonneg.trans hz)) hz).trans
    (by gcongr; exact mem_closedBall_zero_iff.1 hz)

/-- Shrinking the ball of a Lipschitz map keeps its values small: if {lean}`g` is
{lean}`K`-Lipschitz on the closed ball of radius $`\delta_0 > 0` around $`0` and {lean}`‖g 0‖ < ε`,
then the closed ball of some radius $`\delta > 0` lies in the first ball and
$`\|g v\| < \varepsilon` on it. -/
theorem _root_.LipschitzOnWith.exists_closedBall_subset_and_norm_lt {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {K : ℝ≥0} {g : E → F} {δ₀ ε : ℝ}
    (hg : LipschitzOnWith K g (Metric.closedBall 0 δ₀)) (hδ₀ : 0 < δ₀) (hg₀ : ‖g 0‖ < ε) :
    ∃ δ > 0, Metric.closedBall (0 : E) δ ⊆ Metric.closedBall 0 δ₀ ∩ {v | ‖g v‖ < ε} :=
  Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (Metric.closedBall_mem_nhds 0 hδ₀)
      (((hg.continuousOn.continuousAt (Metric.closedBall_mem_nhds 0 hδ₀)).norm).eventually_lt
        continuousAt_const hg₀))

/-- For $`b \ge 0`, the regularized norm $`x \mapsto \sqrt{b + \|x\|^2}` on a seminormed group is
$`1`-Lipschitz. -/
theorem lipschitzWith_sqrt_add_norm_sq {E : Type*} [SeminormedAddGroup E] {b : ℝ} (hb : 0 ≤ b) :
    LipschitzWith 1 fun x : E ↦ √(b + ‖x‖ ^ 2) := by
  have h : LipschitzWith 1 fun t : ℝ ↦ √(b + t ^ 2) :=
    LipschitzWith.mk_one (Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le_abs_sub hb)
  simpa only [one_mul, Function.comp_def] using h.comp (lipschitzWith_one_norm (E := E))

/-- The function $`x \mapsto \sqrt{1 + \|x\|^2}` on a seminormed group is $`1`-Lipschitz. -/
theorem lipschitzWith_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] :
    LipschitzWith 1 fun x : E ↦ √(1 + ‖x‖ ^ 2) :=
  lipschitzWith_sqrt_add_norm_sq zero_le_one

/-- The function $`x \mapsto \left(\sqrt{1 + \|x\|^2}\right)^{-1}` on a seminormed group is
continuous. -/
theorem continuous_inv_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] :
    Continuous fun x : E ↦ (√(1 + ‖x‖ ^ 2))⁻¹ :=
  lipschitzWith_sqrt_one_add_norm_sq.continuous.inv₀ fun _ ↦ by positivity

/-- In a seminormed group, $`\|x\| \le \sqrt{1 + \|x\|^2}`. -/
theorem norm_le_sqrt_one_add_norm_sq {E : Type*} [SeminormedAddGroup E] (x : E) :
    ‖x‖ ≤ √(1 + ‖x‖ ^ 2) :=
  Real.le_sqrt_of_sq_le (by linarith)

/-- A finite product of $`K_i`-Lipschitz maps into a seminormed commutative group is
$`\sum K_i`-Lipschitz. -/
@[to_additive /-- A finite sum of $`K_i`-Lipschitz maps into a seminormed additive
commutative group is $`\sum K_i`-Lipschitz. -/]
theorem _root_.LipschitzWith.fun_prod {α ι F : Type*} [PseudoEMetricSpace α]
    [SeminormedCommGroup F] {s : Finset ι} {K : ι → ℝ≥0} {u : ι → α → F}
    (hu : ∀ i ∈ s, LipschitzWith (K i) (u i)) :
    LipschitzWith (∑ i ∈ s, K i) fun x ↦ ∏ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LipschitzWith.const (1 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hu i (s.mem_insert_self i)).mul (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- A finite product of locally Lipschitz maps into a seminormed commutative group is locally
Lipschitz. -/
@[to_additive /-- A finite sum of locally Lipschitz maps into a seminormed additive commutative
group is locally Lipschitz. -/]
theorem _root_.LocallyLipschitz.fun_prod {α ι F : Type*} [PseudoEMetricSpace α]
    [SeminormedCommGroup F] {s : Finset ι} {u : ι → α → F}
    (hu : ∀ i ∈ s, LocallyLipschitz (u i)) :
    LocallyLipschitz fun x ↦ ∏ i ∈ s, u i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LocallyLipschitz.const (1 : F)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hu i (s.mem_insert_self i)).mul (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- If {lean}`w` is {lean}`L`-Lipschitz on {lean}`s` with values in $`E \times F` and $`A : E \to F`
is {lean}`M`-Lipschitz, then $`u \mapsto w(u)_2 - A(w(u)_1)` is $`(1 + M) L`-Lipschitz on {lean}`s`.
-/
theorem _root_.LipschitzOnWith.snd_sub_comp_fst {α E F : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace E] [SeminormedAddCommGroup F] {w : α → E × F} {s : Set α}
    {L M : ℝ≥0} {A : E → F} (hw : LipschitzOnWith L w s) (hA : LipschitzWith M A) :
    LipschitzOnWith ((1 + M) * L) (fun u ↦ (w u).2 - A (w u).1) s :=
  ((LipschitzWith.prod_snd.comp_lipschitzOnWith hw).sub
    ((hA.comp LipschitzWith.prod_fst).comp_lipschitzOnWith hw)).weaken
    (by rw [mul_one, ← add_mul])

/-- If {lean}`f` is {lean}`K`-Lipschitz, then $`x \mapsto c \cdot f x - b` is $`\|c\| K`-Lipschitz.
-/
theorem _root_.LipschitzWith.const_smul_sub_const {α 𝕜 E : Type*} [PseudoEMetricSpace α]
    [SeminormedAddGroup 𝕜] [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    {K : ℝ≥0} {f : α → E} (hf : LipschitzWith K f) (c : 𝕜) (b : E) :
    LipschitzWith (‖c‖₊ * K) fun x ↦ c • f x - b := by
  simpa using ((lipschitzWith_smul c).comp hf).sub (LipschitzWith.const b)

/-- For $`c \ne 0`, if $`x \mapsto c \cdot f x - b` is {lean}`K`-Lipschitz, then {lean}`f` is
$`K / \|c\|`-Lipschitz. -/
theorem _root_.LipschitzWith.of_const_smul_sub_const {α 𝕜 E : Type*} [PseudoEMetricSpace α]
    [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {K : ℝ≥0} {f : α → E} {c : 𝕜} (hc : c ≠ 0) {b : E}
    (hf : LipschitzWith K fun x ↦ c • f x - b) : LipschitzWith (K / ‖c‖₊) f := by
  convert hf.const_smul_sub_const c⁻¹ (-(c⁻¹ • b)) using 1
  · rw [nnNorm_inv, div_eq_inv_mul]
  · ext x
    simp [smul_sub, smul_smul, hc]

/-- If every Lipschitz constant of {lean}`f` is at least {lean}`L`, then every Lipschitz constant of
$`x \mapsto c \cdot f x - b` is at least $`\|c\| L`. -/
theorem nnNorm_mul_le_of_lipschitzWith_const_smul_sub_const {α 𝕜 E : Type*}
    [PseudoEMetricSpace α] [NormedDivisionRing 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] {f : α → E} {L K : ℝ≥0} {c : 𝕜} {b : E}
    (hL : ∀ K', LipschitzWith K' f → L ≤ K') (hf : LipschitzWith K fun x ↦ c • f x - b) :
    ‖c‖₊ * L ≤ K := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [← le_div_iff₀' (nnNorm_pos.2 hc)]
  exact hL _ (hf.of_const_smul_sub_const hc)

end TauCeti
