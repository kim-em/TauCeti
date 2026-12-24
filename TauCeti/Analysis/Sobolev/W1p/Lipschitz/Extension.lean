/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz boundary values of $`W^{1,\infty}` functions

On a bounded open set $`\Omega` in a finite-dimensional real inner product space, every function
$`g` that is $`K`-Lipschitz on the frontier of $`\Omega` is the boundary value of a
$`W^{1,\infty}(\Omega)` function: McShane's extension
$`f(x) = \inf_{y \in \partial\Omega} (g(y) + K \|x - y\|)` ({name}`LipschitzOnWith.extend_real`) is
$`K`-Lipschitz on the whole space and agrees with $`g` on $`\partial\Omega`, so its restriction to
$`\Omega` lies in $`W^{1,\infty}(\Omega)` with weak gradient bounded by $`K`. If $`M \ge 0` and
$`|g| \le M` on $`\partial\Omega`, then $`|f| \le M + K \operatorname{diam} \Omega` on $`\Omega`,
and $`\|f\|_{W^{1,\infty}(\Omega)} \le M + K \operatorname{diam} \Omega + K`.

Together with the trace at the infinite exponent of a bounded Lipschitz domain
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Infinity")}`TauCeti.W1p.exists_lipschitzWith_ae_eq_frontierTraceTop`),
whose values are restrictions of Lipschitz functions, this identifies the range of that trace with
the Lipschitz functions on the boundary.

## Main results

* {forward}`TauCeti.exists_w1pTop_eqOn_frontier_of_lipschitzOnWith`: the $`W^{1,\infty}(\Omega)`
  function with given Lipschitz boundary values, with its norm bound.

## References

* E. J. McShane, _Extension of range of functions_, Bull. Amer. Math. Soc. 40 (1934), 837–842.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace Set Metric
open scoped ENNReal NNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- *Lipschitz boundary values are attained in $`W^{1,\infty}`* (McShane): on a bounded open set
{lean}`Ω`, every function {lean}`g` that is {lean}`K`-Lipschitz on $`\partial\Omega` agrees on
$`\partial\Omega` with a {lean}`K`-Lipschitz function $`f` on the whole space whose restriction to
{lean}`Ω` is an element $`u` of $`W^{1,\infty}(\Omega)`, with
$`\|u\| \le M + K \operatorname{diam} \Omega + K` whenever $`M \ge 0` and $`|g| \le M` on
$`\partial\Omega`. -/
theorem exists_w1pTop_eqOn_frontier_of_lipschitzOnWith {Ω : Opens E}
    (hb : Bornology.IsBounded (Ω : Set E)) {K : ℝ≥0} {g : E → ℝ}
    (hg : LipschitzOnWith K g (frontier (Ω : Set E))) :
    ∃ (u : W1p μ Ω ∞) (f : E → ℝ), LipschitzWith K f ∧ EqOn f g (frontier (Ω : Set E)) ∧
      ⇑(W1p.value u) =ᵐ[μ.restrict Ω] f ∧
        ∀ M : ℝ, 0 ≤ M → (∀ x ∈ frontier (Ω : Set E), |g x| ≤ M) →
          ‖u‖ ≤ M + K * diam (Ω : Set E) + K := by
  -- the extension, bounded on `Ω` by `M + K diam Ω` when `|g| ≤ M` on the frontier
  obtain ⟨f, hf, hfg, hfb⟩ : ∃ f : E → ℝ, LipschitzWith K f ∧ EqOn f g (frontier (Ω : Set E)) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ frontier (Ω : Set E), |g x| ≤ M) →
        ∀ x ∈ (Ω : Set E), |f x| ≤ M + K * diam (Ω : Set E) := by
    rcases (frontier (Ω : Set E)).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · refine ⟨fun _ ↦ 0, LipschitzWith.const' 0, by simp [h], fun M hM _ x _ ↦ ?_⟩
      simpa using add_nonneg hM (mul_nonneg K.coe_nonneg diam_nonneg)
    obtain ⟨f, hf, hgf⟩ := hg.extend_real
    refine ⟨f, hf, hgf.symm, fun M _ hgM x hx ↦ ?_⟩
    have hxy : dist x y ≤ diam (Ω : Set E) := by
      rw [← diam_closure]
      exact dist_le_diam_of_mem hb.closure (subset_closure hx) (frontier_subset_closure hy)
    calc |f x| ≤ |f y| + K * dist x y := by
          have := hf.dist_le_mul x y
          rw [Real.dist_eq] at this
          linarith [abs_sub_abs_le_abs_sub (f x) (f y)]
      _ ≤ M + K * diam (Ω : Set E) := by
          rw [← hgf hy]
          gcongr
          exact hgM y hy
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_lipschitzOnWith (mu := μ) (p := ∞)
    hf.lipschitzOnWith (K₀ := |f 0| + K * R) (fun x hx ↦ by
      have := hf.dist_le_mul x 0
      rw [Real.dist_eq, dist_zero_right] at this
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 (hR hx)
      linarith [abs_sub_abs_le_abs_sub (f x) (f 0), mul_le_mul_of_nonneg_left hxR K.coe_nonneg])
    hb.measure_lt_top.ne
  refine ⟨u, f, hf, hfg, hu, fun M hM hgM ↦ ?_⟩
  have hval : ‖W1p.value u‖ ≤ M + K * diam (Ω : Set E) :=
    Lp.norm_le_of_ae_bound_top (add_nonneg hM (mul_nonneg K.coe_nonneg diam_nonneg)) <| by
      filter_upwards [hu, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      rw [hx, Real.norm_eq_abs]
      exact hfb M hM hgM x hxΩ
  have hgrad : ‖W1p.gradient u‖ ≤ K :=
    Lp.norm_le_of_ae_bound_top K.coe_nonneg
      (W1p.ae_norm_gradient_le_of_lipschitzOnWith u hu hf.lipschitzOnWith)
  linarith [W1p.norm_le_norm_value_add_norm_gradient u]

end TauCeti
