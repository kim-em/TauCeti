/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Normed.Operator.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The λ-lemma for linear hyperbolic maps

Let $`L = S \times T` be a block-diagonal linear map of a product $`E_s \times E_u`, contracting on
the stable factor $`E_s` and expanding on the unstable factor $`E_u`. The *λ-lemma* (inclination
lemma) says that iterating $`L` on a disc which crosses the stable factor transversally produces
discs that converge in $`C^1`, and in fact in $`C^n`, to the unstable factor.

This file proves it for any family $`S t \times T t` along a filter $`l`, where
$`S t : E_s \to L E_s` and $`T t : E_u \simeq L E_u` satisfy $`\|S t\| \to 0` and
$`\|(T t)^{-1}\| \to 0`. This covers the iterates of a hyperbolic linear map
($`l = \operatorname{atTop}` on $`\mathbb{N}`) and linear hyperbolic flows such as the split model
$`(x, y) \mapsto (e^{-t} x, e^t y)` of a nondegenerate critical point ($`l = \operatorname{atTop}`
on $`\mathbb{R}`), as well as their time reversals with the roles of the two factors exchanged.

* *Graph transform.* The map $`L` sends the graph $`\{(g(w), w)\}` of a map $`g : E_u \to E_s` to
  the graph of $`v \mapsto S(g(T^{-1} v))`. The $`i`-th derivative of this map at $`v` is bounded by
  $`\|S\| \|T^{-1}\|^i` times the $`i`-th derivative of $`g` at $`T^{-1} v`. If $`g` is $`C^n` at
  $`0`, then on any ball $`\|v\| < R` the points $`T^{-1} v` eventually stay near $`0`, where the
  derivatives of $`g` of order at most $`n` are bounded; so the transformed maps and their
  derivatives up to order $`n` tend to zero uniformly on that ball
  ({forward}`TauCeti.tendstoUniformlyOn_iteratedFDeriv_comp_comp_symm`).
* *Transverse discs are graphs.* A disc $`z \mapsto (a z, b z)`, $`C^n` at $`z_0`, whose unstable
  component $`b` has invertible derivative at $`z_0` is, near $`z_0`, the graph of the map
  $`a \circ b^{-1}`, which is $`C^n` at $`b z_0`, by the inverse function theorem
  ({name}`TauCeti.exists_contDiffAt_graph_of_isInvertible`). Transversality to the stable factor at
  a point of the disc with $`b z_0 = 0` means exactly that the derivative of $`b` at $`z_0` is onto;
  for a disc of the dimension of $`E_u` it is then invertible.
* *The λ-lemma.* Combining the two, for every neighbourhood $`U` of $`z_0` in the source of the disc
  and every radius $`R`, the image under $`S t \times T t` of the part of the disc over $`U`
  eventually contains the graph of a map on the ball $`\|v\| < R` of the unstable factor, and these
  maps tend to zero in $`C^n` uniformly on the ball
  ({forward}`TauCeti.exists_graph_tendstoUniformlyOn_iteratedFDeriv`).

For a vector field that is linear in a chart near a hyperbolic zero this is the λ-lemma in that
chart. In Morse theory an adapted pseudo-gradient is linear in Morse charts near its critical
points, so this is the form in which the λ-lemma applies to it. The λ-lemma for a general
nonlinear field at a hyperbolic zero is not proved here; it needs nonlinear graph-transform
estimates, since such a field need not be $`C^1`-linearizable.

## Main results

* {forward}`TauCeti.eventually_contDiffOn_comp_comp_symm`: the transformed graph maps are eventually
  $`C^k` on any ball, for $`k \le n`.
* {forward}`TauCeti.tendstoUniformlyOn_iteratedFDeriv_comp_comp_symm`: their derivatives of order at
  most $`n` tend to zero uniformly on any ball.
* {forward}`TauCeti.tendstoUniformlyOn_comp_comp_symm` and
  {forward}`TauCeti.tendstoUniformlyOn_fderiv_comp_comp_symm`: the values and the first derivatives,
  in the $`C^0` and $`C^1` forms.
* {forward}`TauCeti.exists_graph_tendstoUniformlyOn_iteratedFDeriv`: *the λ-lemma*.

## References

* J. Palis and W. de Melo, _Geometric Theory of Dynamical Systems_, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 2 (pseudo-gradients that are linear near the critical points).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace TauCeti

variable {ι F Eₛ Eᵤ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {l : Filter ι} {S : ι → Eₛ →L[ℝ] Eₛ} {T : ι → Eᵤ ≃L[ℝ] Eᵤ} {g : Eᵤ → Eₛ} {n : ℕ∞ω}

/-- *Smoothness of the transformed graphs.* If {lean}`g` is $`C^n` at $`0` and
$`\|(T t)^{-1}\| \to 0`, then for every $`k \le n` the maps $`v \mapsto S t (g ((T t)^{-1} v))`,
whose graphs are the images of the graph of {lean}`g` under $`S t \times T t`, are eventually $`C^k`
on the ball of radius {lean}`R`. -/
theorem eventually_contDiffOn_comp_comp_symm
    (hT : Tendsto (fun t ↦ ‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖) l (𝓝 0)) (hg : ContDiffAt ℝ n g 0)
    {k : ℕ} (hk : k ≤ n) (R : ℝ) :
    ∀ᶠ t in l, ContDiffOn ℝ k (fun v ↦ S t (g ((T t).symm v))) (ball 0 R) := by
  filter_upwards [hT.eventually_clm_mapsTo_of_opNorm_tendsto_zero
    (isBounded_ball (x := 0) (r := R)) ((hg.of_le hk).eventually (by simp))] with t ht v hv
  exact ((S t).contDiff.contDiffAt.comp v
    ((ht hv).comp v (T t).symm.contDiff.contDiffAt)).contDiffWithinAt

/-- *The graph transform converges to zero in $`C^n`.* Let $`\|S t\| \to 0` and
$`\|(T t)^{-1}\| \to 0` along {lean}`l`, and let {lean}`g` be $`C^n` at $`0`. For every $`i \le n`,
the {lean}`i`-th derivatives of the maps $`v \mapsto S t (g ((T t)^{-1} v))`, whose graphs are the
images of the graph of {lean}`g` under $`S t \times T t`, tend to zero uniformly on the ball of
radius {lean}`R`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_comp_comp_symm
    (hS : Tendsto (fun t ↦ ‖S t‖) l (𝓝 0))
    (hT : Tendsto (fun t ↦ ‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖) l (𝓝 0)) (hg : ContDiffAt ℝ n g 0)
    {i : ℕ} (hi : i ≤ n) (R : ℝ) :
    TendstoUniformlyOn (fun t v ↦ iteratedFDeriv ℝ i (fun v ↦ S t (g ((T t).symm v))) v) 0 l
      (ball 0 R) := by
  have hgi : ContDiffAt ℝ i g 0 := hg.of_le hi
  -- The `i`-th derivative at `v` is bounded by `‖S t‖ ‖(T t)⁻¹‖ ^ i` times the `i`-th derivative
  -- of `g` at `(T t)⁻¹ v`, which eventually lies in a neighbourhood of `0` where that derivative
  -- is bounded.
  -- Near `0`, `g` is `C^i` and its `i`-th derivative is bounded by `C`.
  set C := ‖iteratedFDeriv ℝ i g 0‖ + 1
  have hnear : ∀ᶠ w in 𝓝 (0 : Eᵤ), ContDiffAt ℝ i g w ∧ ‖iteratedFDeriv ℝ i g w‖ < C :=
    (hgi.eventually (by simp)).and
      ((hgi.continuousAt_iteratedFDeriv le_rfl).norm.eventually (gt_mem_nhds (lt_add_one _)))
  have hbound : Tendsto (fun t ↦ ‖S t‖ * ‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖ ^ i * C) l (𝓝 0) := by
    simpa using (hS.mul (hT.pow i)).mul_const C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hT.eventually_clm_mapsTo_of_opNorm_tendsto_zero
    (isBounded_ball (x := 0) (r := R)) hnear, hbound.eventually (gt_mem_nhds hε)]
    with t ht htε v hv
  obtain ⟨hgv, hgvC⟩ := ht hv
  rw [ContinuousLinearEquiv.coe_coe] at hgv hgvC
  rw [Pi.zero_apply, dist_zero_left]
  calc ‖iteratedFDeriv ℝ i (fun v ↦ S t (g ((T t).symm v))) v‖
      ≤ ‖S t‖ * ‖iteratedFDeriv ℝ i (g ∘ (T t).symm) v‖ :=
        (S t).norm_iteratedFDeriv_comp_left (hgv.comp v (T t).symm.contDiff.contDiffAt) le_rfl
    _ ≤ ‖S t‖ * (‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖ ^ i * ‖iteratedFDeriv ℝ i g ((T t).symm v)‖) := by
        gcongr
        exact (T t).symm.norm_iteratedFDeriv_comp_right_le g v i
    _ ≤ ‖S t‖ * (‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖ ^ i * C) := by gcongr
    _ < ε := by rwa [← mul_assoc]

/-- *The graph transform converges to zero uniformly.* If $`\|S t\| \to 0`, $`\|(T t)^{-1}\| \to 0`
and {lean}`g` is continuous at $`0`, the maps $`v \mapsto S t (g ((T t)^{-1} v))` tend to zero
uniformly on the ball of radius {lean}`R`. This is the $`C^0` part of the λ-lemma. -/
theorem tendstoUniformlyOn_comp_comp_symm
    (hS : Tendsto (fun t ↦ ‖S t‖) l (𝓝 0))
    (hT : Tendsto (fun t ↦ ‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖) l (𝓝 0)) (hg : ContinuousAt g 0)
    (R : ℝ) :
    TendstoUniformlyOn (fun t v ↦ S t (g ((T t).symm v))) 0 l (ball 0 R) := by
  -- Near `0`, `g` is bounded by `C`.
  set C := ‖g 0‖ + 1
  have hbound : Tendsto (fun t ↦ ‖S t‖ * C) l (𝓝 0) := by simpa using hS.mul_const C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hT.eventually_clm_mapsTo_of_opNorm_tendsto_zero
    (isBounded_ball (x := 0) (r := R)) (hg.norm.eventually (gt_mem_nhds (lt_add_one _))),
    hbound.eventually (gt_mem_nhds hε)] with t ht htε v hv
  rw [Pi.zero_apply, dist_zero_left]
  calc ‖S t (g ((T t).symm v))‖ ≤ ‖S t‖ * ‖g ((T t).symm v)‖ := (S t).le_opNorm _
    _ ≤ ‖S t‖ * C := by gcongr; exact (ht hv).le
    _ < ε := htε

/-- *The derivatives of the graph transform converge to zero uniformly.* If $`\|S t\| \to 0`,
$`\|(T t)^{-1}\| \to 0` and {lean}`g` is $`C^1` at $`0`, the derivatives of the maps
$`v \mapsto S t (g ((T t)^{-1} v))` tend to zero uniformly on the ball of radius {lean}`R`. This is
the $`C^1` part of the λ-lemma. -/
theorem tendstoUniformlyOn_fderiv_comp_comp_symm
    (hS : Tendsto (fun t ↦ ‖S t‖) l (𝓝 0))
    (hT : Tendsto (fun t ↦ ‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖) l (𝓝 0)) (hg : ContDiffAt ℝ 1 g 0)
    (R : ℝ) :
    TendstoUniformlyOn (fun t v ↦ fderiv ℝ (fun v ↦ S t (g ((T t).symm v))) v) 0 l
      (ball 0 R) := by
  have h := tendstoUniformlyOn_iteratedFDeriv_comp_comp_symm hS hT hg (i := 1) le_rfl R
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with t ht v hv
  simpa [dist_zero_left, norm_iteratedFDeriv_one] using ht v hv

/-- *The λ-lemma for linear hyperbolic maps.* Let $`\|S t\| \to 0` and $`\|(T t)^{-1}\| \to 0` along
{lean}`l`, and let $`z \mapsto (a z, b z)` be a disc, $`C^n` at {lean}`z₀` with $`n \ge 1`, through
the point {lean}`(a z₀, 0)` of the stable factor, transverse to it in the sense that the derivative
of {lean}`b` at {lean}`z₀` is invertible. Fix a neighbourhood {lean}`U` of {lean}`z₀` and a radius
{lean}`R`. Then there is a map $`g`, $`C^n` at $`0`, with $`g 0 = a z_0` such that:

* eventually along {lean}`l`, the image of the part of the disc over {lean}`U` under
  $`S t \times T t` contains the graph of $`v \mapsto S t (g ((T t)^{-1} v))` over the ball
  $`\|v\| < R` of the unstable factor;
* these maps tend to zero in $`C^n` uniformly on that ball: their derivatives of each order
  $`i \le n` tend to zero uniformly.

So the images of the disc contain discs converging in $`C^n` to the ball of radius {lean}`R` of the
unstable factor. -/
theorem exists_graph_tendstoUniformlyOn_iteratedFDeriv [CompleteSpace F]
    (hS : Tendsto (fun t ↦ ‖S t‖) l (𝓝 0))
    (hT : Tendsto (fun t ↦ ‖((T t).symm : Eᵤ →L[ℝ] Eᵤ)‖) l (𝓝 0)) {a : F → Eₛ} {b : F → Eᵤ}
    {b' : F →L[ℝ] Eᵤ} {z₀ : F} (ha : ContDiffAt ℝ n a z₀) (hb : ContDiffAt ℝ n b z₀)
    (hb' : HasFDerivAt b b' z₀) (hb'i : b'.IsInvertible) (hb₀ : b z₀ = 0) (hn : n ≠ 0)
    {U : Set F} (hU : U ∈ 𝓝 z₀) (R : ℝ) :
    ∃ g : Eᵤ → Eₛ, ContDiffAt ℝ n g 0 ∧ g 0 = a z₀ ∧
      (∀ᶠ t in l, ∀ v ∈ ball (0 : Eᵤ) R, ∃ z ∈ U,
        S t (a z) = S t (g ((T t).symm v)) ∧ T t (b z) = v) ∧
      ∀ i : ℕ, i ≤ n → TendstoUniformlyOn
        (fun t v ↦ iteratedFDeriv ℝ i (fun v ↦ S t (g ((T t).symm v))) v) 0 l (ball 0 R) := by
  obtain ⟨g, hg, hg₀, hgraph⟩ := exists_contDiffAt_graph_of_isInvertible ha hb hb' hb'i hn hU
  rw [hb₀] at hg hg₀ hgraph
  refine ⟨g, hg, hg₀, ?_, fun i hi ↦ tendstoUniformlyOn_iteratedFDeriv_comp_comp_symm hS hT hg hi R⟩
  filter_upwards [hT.eventually_clm_mapsTo_of_opNorm_tendsto_zero
    (isBounded_ball (x := 0) (r := R)) hgraph] with t ht v hv
  obtain ⟨z, hzU, haz, hbz⟩ := ht hv
  rw [ContinuousLinearEquiv.coe_coe] at haz hbz
  exact ⟨z, hzU, by rw [haz], by rw [hbz, ContinuousLinearEquiv.apply_symm_apply]⟩

end TauCeti
