/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.UniformlyContinuousData
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Topology.ContinuousOn.ConstSub
import scripts.DocRoles

set_option doc.verso true

/-!
# Terminal-value problems with uniformly continuous data: rate and classical solutions

On $`\mathbb{R}^n = \operatorname{EuclideanSpace}(\mathbb{R}, \iota)` and a time slab
$`Q = \mathbb{R}^n \times [0, T]`, let

$`P_{\mathrm{back}} u = \partial_t u + a^{ij} \partial_i \partial_j u + b^i \partial_i u + c u`

have coefficients in $`C_b^{\alpha,\alpha/2}(Q)`, $`0 < \alpha < 1`, with $`a` uniformly elliptic.
For a forcing $`f \in C_b^{\alpha,\alpha/2}(Q)` and a bounded uniformly continuous terminal datum
$`g`, the terminal-value problem $`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g` is solved by
{name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC`, the time reversal of the
extended solution operator {name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC` of the
Cauchy problem. This file transports to it, by time reversal, the remaining properties of that
operator:

* *The rate of attainment of the terminal datum.* If $`|a^{ij}| \le \Lambda`, $`|b^i| \le \beta`,
  $`|c| \le \gamma`, $`|f| \le K`, $`|g| \le M`, and $`g` moves by at most $`\eta` over distances at
  most $`\sqrt{T - t}`, then $`|u(x, t) - g(x)| \le C (\eta + (T - t) (M + K))`, with $`C` depending
  only on the dimension, $`T`, $`\Lambda`, $`\beta` and $`\gamma`
  ({forward (full := TauCeti.ParabolicC2HolderSpace.exists_abs_euclideanTerminalSolutionBUC_sub_le)}`exists_abs_euclideanTerminalSolutionBUC_sub_le`).
  Hence $`u(\cdot, t) \to g` uniformly over a uniformly bounded family of data whose terminal data
  are uniformly equicontinuous
  ({forward (full := TauCeti.ParabolicC2HolderSpace.exists_forall_abs_euclideanTerminalSolutionBUC_sub_lt_of_uniformEquicontinuous)}`exists_forall_abs_euclideanTerminalSolutionBUC_sub_lt_of_uniformEquicontinuous`,
  {forward (full := TauCeti.ParabolicC2HolderSpace.tendstoUniformly_euclideanTerminalSolutionBUC_of_uniformEquicontinuous)}`tendstoUniformly_euclideanTerminalSolutionBUC_of_uniformEquicontinuous`).
* *Bounded classical solutions.* A bounded function $`v` on $`[0, T] \times \mathbb{R}^n`,
  continuous there, $`C^2` in space and differentiable in time for $`0 < t < T`, with
  $`P_{\mathrm{back}} v \ge f` there and $`v(\cdot, T) \le g`, lies below the extended solution
  ({forward (full := TauCeti.ParabolicC2HolderSpace.le_euclideanTerminalSolutionBUC_apply_of_le_deriv_add)}`le_euclideanTerminalSolutionBUC_apply_of_le_deriv_add`);
  with the inequalities reversed it lies above it
  ({forward (full := TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC_apply_le_of_deriv_add_le)}`euclideanTerminalSolutionBUC_apply_le_of_deriv_add_le`).
  So the terminal-value problem has at most one solution among bounded functions continuous on
  $`[0, T] \times \mathbb{R}^n` and classical for $`t < T`, namely the extended solution
  ({forward (full := TauCeti.ParabolicC2HolderSpace.eq_euclideanTerminalSolutionBUC_apply_of_deriv_add_eq)}`eq_euclideanTerminalSolutionBUC_apply_of_deriv_add_eq`).

## The argument

Time reversal $`R(x, s) = (x, T - s)` sends a function $`v` of time and space to
$`v_R(s, \cdot) = v(T - s, \cdot)`, with $`\partial_s v_R(s) = -\partial_t v(T - s)`. So
$`\partial_s v_R - (a^{ij} \circ R) \partial_i \partial_j v_R - (b^i \circ R) \partial_i v_R - (c \circ R) v_R = -(P_{\mathrm{back}} v) \circ R`,
and $`P_{\mathrm{back}} v \ge f` becomes $`P_R v_R \le -f \circ R` for the forward operator $`P_R`
with the reversed coefficients, while the terminal condition at $`t = T` becomes the initial
condition at $`s = 0`. Since {name}`TauCeti.ParabolicC2HolderSpace.euclideanTerminalSolutionBUC` is
by definition the reversal of {name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC` with
these coefficients and data $`(-f \circ R, g)`, every statement follows from its forward
counterpart: the rate from
{name}`TauCeti.ParabolicC2HolderSpace.exists_abs_euclideanCauchySolutionBUC_sub_le`, and the
comparison from
{name}`TauCeti.ParabolicC2HolderSpace.le_euclideanCauchySolutionBUC_apply_of_deriv_sub_le` and
{name}`TauCeti.ParabolicC2HolderSpace.euclideanCauchySolutionBUC_apply_le_of_le_deriv_sub`. Reversal
keeps the bounds $`\Lambda`, $`\beta`, $`\gamma`, $`K` and the ellipticity of the coefficients.

## References

* A. Friedman, _Partial Differential Equations of Parabolic Type_, Chapter 2, Section 4 (the
  maximum principle; backward equations by time reversal).
* A. Lunardi, _Linear and nonlinear diffusion problems_, Cortona lecture notes, 2004, Chapter 4
  (solutions with continuous data as limits of solutions with smooth data).
-/

public section
noncomputable section

namespace TauCeti.ParabolicC2HolderSpace

open Set Filter ParabolicSpaceTime BoundedContinuousFunction
open HolderSpace (slabTimeReverseLIE)
open scoped NNReal Topology

variable {α : ℝ≥0} {ι : Type*} {T : ℝ≥0}

/-! ### The rate of attainment of the terminal datum -/

section Rate

variable [Fintype ι] [DecidableEq ι] (hT : (0 : ℝ) < T)

/-- *The rate of attainment of the terminal datum.* There is a constant {name}`C`, depending only on
the dimension, {lean}`T`, {lean}`Λ`, {lean}`β` and {lean}`γ`, with the following property. Let
$`P_{\mathrm{back}}` have coefficients in $`C_b^{\alpha,\alpha/2}(\mathbb{R}^n \times [0, T])` with
$`a` uniformly elliptic, $`|a^{ij}| \le \Lambda`, $`|b^i| \le \beta` and $`|c| \le \gamma`, and let
$`u` be the extended solution of $`P_{\mathrm{back}} u = f`, $`u(\cdot, T) = g` with $`|f| \le K`
and terminal datum $`g \in \operatorname{BUC}(\mathbb{R}^n)` with $`|g| \le M`. If, at a point
$`(x, t)` of the slab, $`g` moves by at most $`\eta` over distances at most $`\sqrt{T - t}`, then

$`|u(x, t) - g(x)| \le C (\eta + (T - t) (M + K))`.

Neither the Hölder norms of the coefficients and of the forcing, nor the ellipticity constant, nor
$`\alpha` enter the constant. This is the time reversal of
{name}`exists_abs_euclideanCauchySolutionBUC_sub_le`, with the same constant. -/
theorem exists_abs_euclideanTerminalSolutionBUC_sub_le (Λ β γ : ℝ) :
    ∃ C ≥ 0, ∀ {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
      {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
      {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
      {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
      (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
        lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ) {K M η : ℝ}
      (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
      (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ),
      (∀ p i j, |a i j p| ≤ Λ) → (∀ p i, |b i p| ≤ β) → (∀ p, |c p| ≤ γ) →
      (∀ p, |f p| ≤ K) → (∀ x, |(w : EuclideanSpace ℝ ι →ᵇ ℝ) x| ≤ M) →
      ∀ p : slab (E := EuclideanSpace ℝ ι) 0 T, (∀ x y, dist x y ≤ √(T - slabTime p) →
        |(w : EuclideanSpace ℝ ι →ᵇ ℝ) x - (w : EuclideanSpace ℝ ι →ᵇ ℝ) y| ≤ η) →
        |euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha (f, w) p -
            (w : EuclideanSpace ℝ ι →ᵇ ℝ) (p : ParabolicSpaceTime _).space| ≤
          C * (η + (T - slabTime p) * (M + K)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_euclideanCauchySolutionBUC_sub_le (ι := ι) hT Λ β γ
  refine ⟨C, hC0, fun hα₀ hα₁ a b c ha K M η f w hΛ hβ hγ hf hw p hη ↦ ?_⟩
  have h := hC hα₀ hα₁
    (a := fun i j ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (a i j))
    (b := fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
    (c := slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
    (ellipticity_slabTimeReverseLIE ha)
    (-slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm f) w
    (fun q i j ↦ by rw [HolderSpace.slabTimeReverseLIE_apply]; exact hΛ _ i j)
    (fun q i ↦ by rw [HolderSpace.slabTimeReverseLIE_apply]; exact hβ _ i)
    (fun q ↦ by rw [HolderSpace.slabTimeReverseLIE_apply]; exact hγ _)
    (fun q ↦ by
      rw [HolderSpace.neg_apply, HolderSpace.slabTimeReverseLIE_apply, abs_neg]; exact hf _)
    hw (slabTimeReverse (T : ℝ) (sub_self _).symm (sub_zero _).symm p)
    (by rwa [coe_slabTime_slabTimeReverse])
  rw [coe_slabTime_slabTimeReverse, coe_slabTimeReverse, space_timeReverse] at h
  rwa [euclideanTerminalSolutionBUC_apply]

/-- *Uniform attainment for equicontinuous families of data.* Let $`P_{\mathrm{back}}` have
coefficients in $`C_b^{\alpha,\alpha/2}(\mathbb{R}^n \times [0, T])` with {lean}`a` uniformly
elliptic, and let $`u_k` be the extended solutions of $`P_{\mathrm{back}} u_k = f_k`,
$`u_k(\cdot, T) = g_k` for a family of forcings with $`|f_k| \le K` and of terminal data
$`g_k \in \operatorname{BUC}(\mathbb{R}^n)` with $`|g_k| \le M` that is uniformly equicontinuous.
Then $`u_k(x, t) \to g_k(x)` as $`t \to T^-`, uniformly in $`k` and $`x`.
-/
theorem exists_forall_abs_euclideanTerminalSolutionBUC_sub_lt_of_uniformEquicontinuous
    (hα₀ : 0 < α) (hα₁ : α < 1)
    {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    {κ : Type*} {K M : ℝ} (f : κ → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (w : κ → uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (hf : ∀ k p, |f k p| ≤ K) (hw : ∀ k x, |(w k : EuclideanSpace ℝ ι →ᵇ ℝ) x| ≤ M)
    (hu : UniformEquicontinuous fun k x ↦ (w k : EuclideanSpace ℝ ι →ᵇ ℝ) x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k (p : slab (E := EuclideanSpace ℝ ι) 0 T), (T : ℝ) - slabTime p < δ →
      |euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha (f k, w k) p -
          (w k : EuclideanSpace ℝ ι →ᵇ ℝ) (p : ParabolicSpaceTime _).space| < ε := by
  obtain ⟨δ, hδ, h⟩ :=
    exists_forall_abs_euclideanCauchySolutionBUC_sub_lt_of_uniformEquicontinuous hT hα₀ hα₁
      (b := fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
      (c := slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
      (ellipticity_slabTimeReverseLIE ha)
      (fun k ↦ -slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (f k)) w
      (fun k q ↦ by
        rw [HolderSpace.neg_apply, HolderSpace.slabTimeReverseLIE_apply, abs_neg]; exact hf k _)
      hw hu hε
  refine ⟨δ, hδ, fun k p hp ↦ ?_⟩
  have h' := h k (slabTimeReverse (T : ℝ) (sub_self _).symm (sub_zero _).symm p)
    (by rwa [coe_slabTime_slabTimeReverse])
  rw [coe_slabTimeReverse, space_timeReverse] at h'
  rwa [euclideanTerminalSolutionBUC_apply]

end Rate

section Uniform

variable [Fintype ι] [DecidableEq ι]

/-- *Uniform attainment for an equicontinuous family of terminal data.* If the terminal data
$`g_k \in \operatorname{BUC}` are uniformly bounded and uniformly equicontinuous, the extended
solutions $`u_k` of $`P_{\mathrm{back}} u_k = f`, $`u_k(\cdot, T) = g_k` attain them uniformly in
the family: $`\sup_{k, x} |u_k(x, t) - g_k(x)| \to 0` as $`t \to T^-`. -/
theorem tendstoUniformly_euclideanTerminalSolutionBUC_of_uniformEquicontinuous (hα₀ : 0 < α)
    (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) {κ : Type*}
    (w : κ → uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ)
    (hw : UniformEquicontinuous fun k ↦ ⇑(w k : EuclideanSpace ℝ ι →ᵇ ℝ)) {M : ℝ}
    (hM : ∀ k x, |(w k : EuclideanSpace ℝ ι →ᵇ ℝ) x| ≤ M) :
    TendstoUniformly (fun (t : Icc (0 : ℝ) T) (q : κ × EuclideanSpace ℝ ι) ↦
      euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha (f, w q.1) (slabMk q.2 t))
      (fun q ↦ (w q.1 : EuclideanSpace ℝ ι →ᵇ ℝ) q.2) (𝓝 ⟨T, right_mem_Icc.2 hT.le⟩) := by
  -- Time reversal `t ↦ T - t` is continuous and sends `T` to `0`, where the reversed Cauchy
  -- solutions attain their initial data uniformly in the family.
  have hσ := (iccTimeReverse (T : ℝ) (sub_self _).symm (sub_zero _).symm).continuous.tendsto
    ⟨(T : ℝ), right_mem_Icc.2 hT.le⟩
  rw [iccTimeReverse_right _ _ _ hT.le] at hσ
  have h := tendstoUniformly_euclideanCauchySolutionBUC_of_uniformEquicontinuous hα₀ hα₁ hT
    (fun i j ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (a i j))
    (fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
    (slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
    (ellipticity_slabTimeReverseLIE ha)
    (-slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm f) w hw hM
  rw [Metric.tendstoUniformly_iff] at h ⊢
  intro ε hε
  filter_upwards [hσ.eventually (h ε hε)] with t ht q
  rw [euclideanTerminalSolutionBUC_apply, slabTimeReverse_slabMk]
  exact ht q

end Uniform

/-! ### Bounded classical solutions -/

section Classical

variable [Fintype ι]

/-- The time reversal $`t \mapsto T - t` of a point $`(x, s)` of the slab is $`(x, T - s)`. -/
private theorem slabTimeReverseLIE_apply_slabMk
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) (x : EuclideanSpace ℝ ι) {s : ℝ}
    (hs : s ∈ Icc 0 (T : ℝ)) (hs' : T - s ∈ Icc 0 (T : ℝ)) :
    slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm g (slabMk x ⟨s, hs⟩) =
      g (slabMk x ⟨T - s, hs'⟩) := by
  rw [HolderSpace.slabTimeReverseLIE_apply, slabTimeReverse_slabMk, iccTimeReverse_apply]

variable [DecidableEq ι]

/-- *The reversed forward operator.* At $`0 < s < T`, the forward operator with the reversed
coefficients $`a^{ij} \circ R`, $`b^i \circ R`, $`c \circ R` applied to the time reversal
$`v_R(s) = v(T - s)` is minus the backward operator $`P_{\mathrm{back}} v` at $`T - s`. -/
private theorem deriv_comp_const_sub_sub_eq_neg
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ) (v : ℝ → EuclideanSpace ℝ ι → ℝ)
    {s : ℝ} (hs : s ∈ Ioo 0 (T : ℝ)) (hs' : T - s ∈ Ioo 0 (T : ℝ)) (x : EuclideanSpace ℝ ι) :
    deriv (fun r ↦ v (T - r) x) s -
        (∑ i, ∑ j, slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (a i j)
            (slabMk x ⟨s, Ioo_subset_Icc_self hs⟩) *
          fderiv ℝ (fderiv ℝ (v (T - s))) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
        ∑ i, slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i)
            (slabMk x ⟨s, Ioo_subset_Icc_self hs⟩) *
          fderiv ℝ (v (T - s)) x (EuclideanSpace.single i 1) +
        slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c
            (slabMk x ⟨s, Ioo_subset_Icc_self hs⟩) * v (T - s) x) =
      -(deriv (fun r ↦ v r x) (T - s) +
        (∑ i, ∑ j, a i j (slabMk x ⟨T - s, Ioo_subset_Icc_self hs'⟩) *
            fderiv ℝ (fderiv ℝ (v (T - s))) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
          ∑ i, b i (slabMk x ⟨T - s, Ioo_subset_Icc_self hs'⟩) *
            fderiv ℝ (v (T - s)) x (EuclideanSpace.single i 1) +
          c (slabMk x ⟨T - s, Ioo_subset_Icc_self hs'⟩) * v (T - s) x)) := by
  simp only [slabTimeReverseLIE_apply_slabMk _ x (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs'),
    deriv_comp_const_sub (f := fun r ↦ v r x)]
  ring

variable (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
  {a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
  {b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
  {c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ}
  (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
    lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)

/-- *Bounded classical subsolutions lie below the extended solution.* Let
$`v : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}`, with time as its first argument, be continuous on
$`[0, T] \times \mathbb{R}^n` and bounded above there, $`C^2` in space and differentiable in time
for $`0 < t < T`, with
$`f \le \partial_t v + a^{ij} \partial_i \partial_j v + b^i \partial_i v + c v` there and
$`v(\cdot, T) \le g`. Then {lean}`v` lies below the extended solution
$`\operatorname{euclideanTerminalSolutionBUC}(f, g)` on $`[0, T] \times \mathbb{R}^n`. No regularity
of {lean}`v` at $`t = T` beyond continuity is needed.
-/
theorem le_euclideanTerminalSolutionBUC_apply_of_le_deriv_add
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc 0 (T : ℝ) ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry v '' Icc 0 (T : ℝ) ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄ (ht : t ∈ Ioo 0 (T : ℝ)) x, f (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) ≤
      deriv (fun s ↦ v s x) t + (∑ i, ∑ j, a i j (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (v t) x (EuclideanSpace.single i 1) +
        c (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) * v t x))
    (hterm : ∀ x, v T x ≤ (w : EuclideanSpace ℝ ι →ᵇ ℝ) x) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ))
    (x : EuclideanSpace ℝ ι) :
    v t x ≤ euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha (f, w) (slabMk x ⟨t, ht⟩) := by
  -- The time reversal `s ↦ v (T - s)` is a subsolution of the reversed Cauchy problem.
  have h := le_euclideanCauchySolutionBUC_apply_of_deriv_sub_le hα₀ hα₁ hT
    (b := fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
    (c := slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
    (ellipticity_slabTimeReverseLIE ha)
    (-slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm f) w
    (v := fun s ↦ v (T - s)) hcont.uncurry_comp_const_sub
    (by rwa [image_uncurry_comp_const_sub])
    (fun s hs y ↦ hcd (sub_mem_Ioo_zero_iff_right.2 hs) y)
    (fun s hs y ↦ differentiableAt_comp_const_sub.2 (hdiff (sub_mem_Ioo_zero_iff_right.2 hs) y))
    (fun s hs y ↦ by
      have hs' := sub_mem_Ioo_zero_iff_right.2 hs
      rw [deriv_comp_const_sub_sub_eq_neg a b c v hs hs' y, HolderSpace.neg_apply,
        slabTimeReverseLIE_apply_slabMk _ y (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs')]
      exact neg_le_neg (hP hs' y))
    (fun y ↦ by simpa using hterm y) (t := T - t) (sub_mem_Icc_zero_iff_right.2 ht) x
  rw [euclideanTerminalSolutionBUC_apply, slabTimeReverse_slabMk, iccTimeReverse_apply]
  simpa only [sub_sub_cancel] using h

/-- *Bounded classical supersolutions lie above the extended solution.* Let
$`v : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}`, with time as its first argument, be continuous on
$`[0, T] \times \mathbb{R}^n` and bounded below there, $`C^2` in space and differentiable in time
for $`0 < t < T`, with
$`\partial_t v + a^{ij} \partial_i \partial_j v + b^i \partial_i v + c v \le f` there and
$`g \le v(\cdot, T)`. Then {lean}`v` lies above the extended solution
$`\operatorname{euclideanTerminalSolutionBUC}(f, g)` on $`[0, T] \times \mathbb{R}^n`. -/
theorem euclideanTerminalSolutionBUC_apply_le_of_deriv_add_le
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc 0 (T : ℝ) ×ˢ univ))
    (hbdd : BddBelow (Function.uncurry v '' Icc 0 (T : ℝ) ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄ (ht : t ∈ Ioo 0 (T : ℝ)) x,
      deriv (fun s ↦ v s x) t + (∑ i, ∑ j, a i j (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (v t) x (EuclideanSpace.single i 1) +
        c (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) * v t x) ≤
        f (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩))
    (hterm : ∀ x, (w : EuclideanSpace ℝ ι →ᵇ ℝ) x ≤ v T x) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ))
    (x : EuclideanSpace ℝ ι) :
    euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha (f, w) (slabMk x ⟨t, ht⟩) ≤ v t x := by
  -- The time reversal `s ↦ v (T - s)` is a supersolution of the reversed Cauchy problem.
  have h := euclideanCauchySolutionBUC_apply_le_of_le_deriv_sub hα₀ hα₁ hT
    (b := fun i ↦ slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm (b i))
    (c := slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm c)
    (ellipticity_slabTimeReverseLIE ha)
    (-slabTimeReverseLIE (T : ℝ) (sub_self _).symm (sub_zero _).symm f) w
    (v := fun s ↦ v (T - s)) hcont.uncurry_comp_const_sub
    (by rwa [image_uncurry_comp_const_sub])
    (fun s hs y ↦ hcd (sub_mem_Ioo_zero_iff_right.2 hs) y)
    (fun s hs y ↦ differentiableAt_comp_const_sub.2 (hdiff (sub_mem_Ioo_zero_iff_right.2 hs) y))
    (fun s hs y ↦ by
      have hs' := sub_mem_Ioo_zero_iff_right.2 hs
      rw [deriv_comp_const_sub_sub_eq_neg a b c v hs hs' y, HolderSpace.neg_apply,
        slabTimeReverseLIE_apply_slabMk _ y (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self hs')]
      exact neg_le_neg (hP hs' y))
    (fun y ↦ by simpa using hterm y) (t := T - t) (sub_mem_Icc_zero_iff_right.2 ht) x
  rw [euclideanTerminalSolutionBUC_apply, slabTimeReverse_slabMk, iccTimeReverse_apply]
  simpa only [sub_sub_cancel] using h

/-- *Uniqueness among bounded classical solutions.* Let
$`v : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}`, with time as its first argument, be bounded and
continuous on $`[0, T] \times \mathbb{R}^n`, $`C^2` in space and differentiable in time for
$`0 < t < T`, with $`\partial_t v + a^{ij} \partial_i \partial_j v + b^i \partial_i v + c v = f`
there and $`v(\cdot, T) = g`. Then {lean}`v` is the extended solution
$`\operatorname{euclideanTerminalSolutionBUC}(f, g)` on $`[0, T] \times \mathbb{R}^n`. In particular
the terminal-value problem with data in $`C_b^{\alpha,\alpha/2} \times \operatorname{BUC}` has at
most one solution among bounded functions that are continuous on $`[0, T] \times \mathbb{R}^n` and
classical for $`t < T`. -/
theorem eq_euclideanTerminalSolutionBUC_apply_of_deriv_add_eq
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (w : uniformContinuousSubmodule ℝ (EuclideanSpace ℝ ι) ℝ) {v : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hcont : ContinuousOn (Function.uncurry v) (Icc 0 (T : ℝ) ×ˢ univ))
    (hbdd : Bornology.IsBounded (Function.uncurry v '' Icc 0 (T : ℝ) ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 (T : ℝ) → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 (T : ℝ) → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄ (ht : t ∈ Ioo 0 (T : ℝ)) x,
      deriv (fun s ↦ v s x) t + (∑ i, ∑ j, a i j (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fderiv ℝ (v t)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (v t) x (EuclideanSpace.single i 1) +
        c (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) * v t x) =
        f (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩))
    (hterm : ∀ x, v T x = (w : EuclideanSpace ℝ ι →ᵇ ℝ) x) {t : ℝ} (ht : t ∈ Icc 0 (T : ℝ))
    (x : EuclideanSpace ℝ ι) :
    v t x = euclideanTerminalSolutionBUC hα₀ hα₁ hT a b c ha (f, w) (slabMk x ⟨t, ht⟩) := by
  rw [isBounded_iff_bddBelow_bddAbove] at hbdd
  exact le_antisymm
    (le_euclideanTerminalSolutionBUC_apply_of_le_deriv_add hα₀ hα₁ hT ha f w hcont hbdd.2 hcd
      hdiff (fun s hs y ↦ (hP hs y).ge) (fun y ↦ (hterm y).le) ht x)
    (euclideanTerminalSolutionBUC_apply_le_of_deriv_add_le hα₀ hα₁ hT ha f w hcont hbdd.1 hcd
      hdiff (fun s hs y ↦ (hP hs y).le) (fun y ↦ (hterm y).ge) ht x)

end Classical

end TauCeti.ParabolicC2HolderSpace
