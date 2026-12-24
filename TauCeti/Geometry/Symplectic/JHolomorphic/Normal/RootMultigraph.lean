/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Root.Collision
public import TauCeti.Analysis.Complex.Wirtinger.Root.Regularity
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Model
public import TauCeti.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# The Newton coefficient root multigraph is a $`J_N`-holomorphic curve of locally finite area

Let $`b_1, \ldots, b_m` be $`C^1` functions on an open set $`U` of the base $`\mathbb{C}`, with
$`b_j(y) = e_j(R(y))` for the multiset $`R(y)` of the $`m` roots of

$`P_y(W) = W^m - b_1(y) W^{m-1} + \cdots + (-1)^m b_m(y)`,

and suppose that they solve the equation of the elementary symmetric functions of $`m` solutions of
the real Cauchy–Riemann operator $`D_C = \bar\partial + \nu W + \mu \bar W`,

$`\bar\partial b_j + j \nu b_j + \left(\sum_{w \in R} \bar w \, e_{j-1}(R \setminus w)\right) \mu = 0`,
$`1 \le j \le m`.

In Taubes's analysis of Seiberg–Witten solutions concentrating along a pseudoholomorphic curve $`C`,
the $`b_j` are the limits of the Newton coefficients of the normal moments of the curvature current,
and the root multigraph $`\{(y, w) : w \in R(y)\}` in the normal bundle is the candidate for the
limiting curve. This file shows that it is a curve for the almost complex structure $`J_N` =
{name}`TauCeti.normalModelStructure` of the linear normal model, whose holomorphic sections are the
solutions of $`D_C`, normalizes it by $`J_N`-holomorphic discs across the collisions of its
branches, with multiplicities, and shows that it has locally finite area.

* *Branches as discs.* For the substitution $`y = x + t^k`, a branch $`t \mapsto (x + t^k, v(t))` is
  $`J_N`-holomorphic at $`t` exactly when $`v` is differentiable at $`t` and solves the pulled-back
  equation
  $`\bar\partial v + \overline{k t^{k-1}} \left(v \, \nu(x + t^k) + \bar v \, \mu(x + t^k)\right) = 0`
  there ({forward}`TauCeti.isJHolomorphicAt_add_pow_normalModelStructure_iff`). This is the equation
  that the branches of the root multigraph at a collision solve.
* *Normalization at a collision.* If the roots have the same number of distinct values at every
  point of a punctured disc about $`x` and the forms $`\nu`, $`\mu` are Hölder continuous, then near
  $`x` the root multigraph is the union of the images of finitely many $`J_N`-holomorphic discs
  $`t \mapsto (x + t^{k_a}, v_a(t))`, $`C^1` and injective, meeting one another only over $`x`, with
  sheet numbers $`k_a` and multiplicities $`N_a`, $`\sum N_a k_a = m`: $`R(x + s)` lists the values
  of the disc $`a` over $`s` each $`N_a` times. When the roots are simple at $`x`, every $`k_a` and
  $`N_a` is one ({forward}`TauCeti.exists_eq_sum_map_nthRoots_isJHolomorphicOn`).
* *The whole multigraph.* On a connected open set $`U` the roots have the largest number of distinct
  values over $`U` off a discrete set, so the root multigraph has such a normalization by
  $`J_N`-holomorphic discs at every point of $`U`, repeated roots included, as along a multiply
  covered component
  ({forward}`TauCeti.exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected`).
* *Locally finite area.* Over a small disc about each point of $`U` the root multigraph lies in
  finitely many images of closed discs under these $`C^1` normalizing discs, which are Lipschitz
  there. So it has finite two-dimensional Hausdorff measure over every compact subset of $`U`
  ({forward}`TauCeti.hausdorffMeasure_setOf_mem_lt_top_of_isPreconnected`) and in a neighbourhood of
  every point lying over $`U`, collisions included
  ({forward}`TauCeti.exists_mem_nhds_hausdorffMeasure_inter_lt_top_of_isPreconnected`). This is the
  locally-finite-area hypothesis under which such a set is reconstructed as a pseudoholomorphic
  curve.

The analytic content is the regularity of the root branches across a collision
({name}`TauCeti.exists_eq_sum_map_nthRoots_contDiffOn`) and the isolation of collisions
({name}`TauCeti.setOf_card_toFinset_eq_mem_codiscreteWithin`); the link with $`J_N` is the
characterization of $`J_N`-holomorphic curves $`t \mapsto (f t, v t)` with holomorphic base
component ({name}`TauCeti.isJHolomorphicAt_prodMk_normalModelStructure_iff`). Here the
$`(0,1)`-forms $`\nu`, $`\mu` of $`D_C` enter $`J_N` through their values $`\nu(y) 1`, $`\mu(y) 1`
on the unit vector of the base.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

open Complex Filter Metric Polynomial Set Topology MeasureTheory
open scoped ComplexConjugate NNReal ENNReal

namespace TauCeti

variable {m d : ℕ} {b : ℕ → ℂ → ℂ} {R : ℂ → Multiset ℂ} {ν μ : ℂ → ℂ →L⋆[ℂ] ℂ} {x : ℂ}

/-- *Branches of the root multigraph are $`J_N`-holomorphic discs.* For the substitution
$`y = x + t^k` of the base, the curve $`t \mapsto (x + t^k, v(t))` in the normal model is
$`J_N`-holomorphic at {lean}`t` exactly when {lean}`v` is differentiable at {lean}`t` and solves the
pulled-back normal equation

$`\bar\partial v + \overline{k t^{k-1}} \left(v \, \nu(x + t^k) + \bar v \, \mu(x + t^k)\right) = 0`

there, where $`J_N` is built from the values of the $`(0,1)`-forms {lean}`ν`, {lean}`μ` on $`1`. -/
theorem isJHolomorphicAt_add_pow_normalModelStructure_iff {v : ℂ → ℂ} {k : ℕ} {t : ℂ} :
    IsJHolomorphicAt (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
        (normalModelStructure (ν · 1) (μ · 1)) (fun t ↦ (x + t ^ k, v t)) t ↔
      DifferentiableAt ℝ v t ∧ conjWirtingerDeriv v t + conj ((k : ℂ) * t ^ (k - 1)) •
        (v t • ν (x + t ^ k) + conj (v t) • μ (x + t ^ k)) = 0 := by
  have hf : DifferentiableAt ℂ (fun t ↦ x + t ^ k) t := by fun_prop
  have hderiv : deriv (fun t ↦ x + t ^ k) t = k * t ^ (k - 1) := by simp
  rw [isJHolomorphicAt_prodMk_normalModelStructure_iff, hderiv]
  refine and_iff_right_of_imp (fun _ ↦ hf) |>.trans (and_congr_right fun _ ↦ ?_)
  -- an antilinear map on `ℂ` vanishes exactly when its value on `1` does
  refine ⟨fun h ↦ ContinuousLinearMap.coe_injective (LinearMap.ext_ring ?_), fun h ↦ ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, add_apply, smul_apply,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply, smul_eq_mul]
    linear_combination h
  · have h₁ := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) h
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at h₁
    linear_combination h₁

/-- *Normalization of the root multigraph at a collision by $`J_N`-holomorphic discs.* Let
$`b_1, \ldots, b_m` be $`C^1` on the disc {lean}`ball x r`, $`r > 0`, with $`b_j(y) = e_j(R(y))` for
multisets $`R(y)` of {lean}`m` points having the same number {lean}`d` of distinct points for every
$`y \ne x`, and let them solve the equation of the elementary symmetric functions of {lean}`m`
solutions of $`D_C = \bar\partial + \nu W + \mu \bar W`, with forms {lean}`ν`, {lean}`μ` that are
{lean}`α`-Hölder on the compact subsets of the disc for some $`\alpha > 0`. Then near {lean}`x` the
root multigraph $`\{(y, w) : w \in R(y)\}` is the union of the images of finitely many discs
$`u_a(t) = (x + t^{k_a}, v_a(t))`, {forward_lean}`t ∈ ball 0 δ`, with sheet numbers $`k_a \ge 1`
summing to {lean}`d` and multiplicities $`N_a \ge 1`, $`\sum N_a k_a = m`:

* for $`s` in a disc {forward_lean}`ball 0 ε`, $`R(x + s)` is, with multiplicity, $`N_a` times the
  multiset of the values $`v_a(t)` at the $`k_a`-th roots $`t` of $`s`, summed over the branches
  $`a`, and these roots lie in {forward_lean}`ball 0 δ`;
* each $`u_a` is injective on {forward_lean}`ball 0 δ`, distinct discs meet only over {lean}`x`, and
  $`u_a` lies over {lean}`ball x r`;
* each $`v_a` is $`C^1` and each $`u_a` is $`J_N`-holomorphic on {forward_lean}`ball 0 δ`, for the
  structure $`J_N` of $`D_C`;
* if the roots are simple at {lean}`x`, every $`k_a` and every $`N_a` is one, so that each disc
  $`t \mapsto (x + t, v_a(t))` is a graph over $`\operatorname{ball}(x, \delta)`. -/
theorem exists_eq_sum_map_nthRoots_isJHolomorphicOn {r : ℝ} (hr : 0 < r)
    (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) (ball x r))
    (hR : ∀ y ∈ ball x r, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    (hcard : ∀ y ∈ ball x r, y ≠ x → (R y).toFinset.card = d) {α : ℝ≥0} (hα : 0 < α)
    (hν : ∀ K ⊆ ball x r, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ ball x r, IsCompact K → ∃ C, HolderOnWith C α μ K)
    (heq : ∀ y ∈ ball x r, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (k N : ι → ℕ) (v : ι → ℂ → ℂ), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ (∀ a, 0 < N a) ∧ ∑ a, k a = d ∧ ∑ a, N a * k a = m ∧
      (∀ s ∈ ball (0 : ℂ) ε, R (x + s) = ∑ a, N a • (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ nthRoots (k a) s, t ∈ ball (0 : ℂ) δ) ∧
      (∀ a, InjOn (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ t ∈ ball (0 : ℂ) δ, ∀ t' ∈ ball (0 : ℂ) δ, t ≠ 0 →
        (x + t ^ k a, v a t) ≠ (x + t' ^ k a', v a' t')) ∧
      (∀ a, MapsTo (fun t ↦ x + t ^ k a) (ball 0 δ) (ball x r)) ∧
      (∀ a, ContDiffOn ℝ 1 (v a) (ball 0 δ)) ∧
      (∀ a, IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
        (normalModelStructure (ν · 1) (μ · 1)) (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
      ((R x).Nodup → ∀ a, k a = 1 ∧ N a = 1) := by
  obtain ⟨ι, _, k, N, v, ε, hε, δ, hδ, hk, hN, hksum, hsum, hroots, hnth, hinj, hdisj, hmaps, hvc,
    hveq, -⟩ := exists_eq_sum_map_nthRoots_contDiffOn hr hb hR hcard hα hν hμ heq
  -- the discs `uₐ` differ from the maps `t ↦ (t^(kₐ), vₐ(t))` by a translation of the base
  have hpair {p q w w' : ℂ} : ((x + p, w) = (x + q, w')) ↔ ((p, w) = (q, w')) := by
    simp only [Prod.mk.injEq, add_right_inj]
  refine ⟨ι, inferInstance, k, N, v, ε, hε, δ, hδ, hk, hN, hksum, hsum, hroots, hnth,
    fun a t ht t' ht' h ↦ hinj a ht ht' (hpair.1 h),
    fun a a' haa' t ht t' ht' ht0 h ↦ hdisj a a' haa' t ht t' ht' ht0 (hpair.1 h), hmaps, hvc,
    fun a ↦ (isJHolomorphicOn_iff _ _ _ _).2 fun t ht ↦ ?_, fun hnd a ↦ ?_⟩
  · -- each branch solves the pulled-back equation, so its disc is `J_N`-holomorphic
    have hvt : DifferentiableAt ℝ (v a) t :=
      ((hvc a).differentiableOn one_ne_zero t ht).differentiableAt (isOpen_ball.mem_nhds ht)
    exact (isJHolomorphicAt_add_pow_normalModelStructure_iff.2
      ⟨hvt, hveq a t ht⟩).isJHolomorphicWithinAt
  · -- at a simple point the summand `Nₐ (nthRoots kₐ 0).map vₐ`, which repeats `vₐ(0)` `Nₐ kₐ`
    -- times, is part of `R x`, which repeats nothing
    have hx := hroots 0 (mem_ball_self hε)
    rw [add_zero] at hx
    have hle : Multiset.replicate (N a * k a) (v a 0) ≤ R x := by
      rw [hx]
      simpa [nthRoots_zero_right, Multiset.map_replicate, Multiset.nsmul_replicate] using
        Finset.single_le_sum (f := fun a ↦ N a • (nthRoots (k a) (0 : ℂ)).map (v a))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ a)
    have h1 := (Multiset.le_count_iff_replicate_le.2 hle).trans
      (Multiset.nodup_iff_count_le_one.1 hnd _)
    have hk1 := (Nat.le_mul_of_pos_left (k a) (hN a)).trans h1
    have hN1 := (Nat.le_mul_of_pos_right (N a) (hk a)).trans h1
    exact ⟨le_antisymm hk1 (hk a), le_antisymm hN1 (hN a)⟩

/-- *The root multigraph is a $`J_N`-holomorphic curve.* Let $`b_1, \ldots, b_m` be $`C^1` on a
connected open set $`U \subseteq \mathbb{C}`, with $`b_j(y) = e_j(R(y))` for multisets $`R(y)` of
{lean}`m` points, solving the equation of the elementary symmetric functions of {lean}`m` solutions
of $`D_C = \bar\partial + \nu W + \mu \bar W` with forms {lean}`ν`, {lean}`μ` that are
{lean}`α`-Hölder on the compact subsets of {lean}`U`, $`\alpha > 0`. Then at every point $`x \in U`
the root multigraph $`\{(y, w) : y \in U, w \in R(y)\}` is normalized by finitely many injective
$`C^1` discs $`t \mapsto (x + t^{k_a}, v_a(t))` lying over {lean}`U`, $`J_N`-holomorphic for the
structure $`J_N` of $`D_C`, meeting one another only over {lean}`x`, with sheet numbers $`k_a \ge 1`
and multiplicities $`N_a \ge 1`, $`\sum N_a k_a = m`, all equal to one where the roots are simple,
as in {name}`TauCeti.exists_eq_sum_map_nthRoots_isJHolomorphicOn`. Repeated roots are allowed: along
a multiply covered component the roots coincide on an open set and the multiplicities $`N_a` record
it. -/
theorem exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    {α : ℝ≥0} (hα : 0 < α) (hν : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α μ K)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hx : x ∈ U) :
    ∃ (ι : Type) (_ : Fintype ι) (k N : ι → ℕ) (v : ι → ℂ → ℂ), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ (∀ a, 0 < N a) ∧ ∑ a, N a * k a = m ∧
      (∀ s ∈ ball (0 : ℂ) ε, R (x + s) = ∑ a, N a • (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ t ∈ nthRoots (k a) s, t ∈ ball (0 : ℂ) δ) ∧
      (∀ a, InjOn (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ t ∈ ball (0 : ℂ) δ, ∀ t' ∈ ball (0 : ℂ) δ, t ≠ 0 →
        (x + t ^ k a, v a t) ≠ (x + t' ^ k a', v a' t')) ∧
      (∀ a, MapsTo (fun t ↦ x + t ^ k a) (ball 0 δ) U) ∧
      (∀ a, ContDiffOn ℝ 1 (v a) (ball 0 δ)) ∧
      (∀ a, IsJHolomorphicOn (fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ)
        (normalModelStructure (ν · 1) (μ · 1)) (fun t ↦ (x + t ^ k a, v a t)) (ball 0 δ)) ∧
      ((R x).Nodup → ∀ a, k a = 1 ∧ N a = 1) := by
  -- the forms are continuous, hence locally bounded, on `U`
  have hbdd {f : ℂ → ℂ →L⋆[ℂ] ℂ} (hf : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α f K)
      (z : ℂ) (hz : z ∈ U) : ∃ M, ∀ᶠ w in 𝓝 z, ‖f w‖ ≤ M :=
    ⟨‖f z‖ + 1, (((continuousOn_of_forall_isCompact_holderOnWith hU hα hf).continuousAt
      (hU.mem_nhds hz)).norm.eventually (eventually_le_nhds (lt_add_one _)))⟩
  -- the largest number `d` of distinct roots over `U`, attained at some `y₀ ∈ U`
  have hbddR : BddAbove ((fun y ↦ (R y).toFinset.card) '' U) :=
    ⟨m, by
      rintro _ ⟨y, hy, rfl⟩
      exact (hR y hy).1 ▸ Multiset.toFinset_card_le _⟩
  obtain ⟨y₀, hy₀, hy₀d⟩ := Nat.sSup_mem (Set.image_nonempty.2 ⟨x, hx⟩) hbddR
  have hd (y : ℂ) (hy : y ∈ U) : (R y).toFinset.card ≤ sSup ((fun y ↦ (R y).toFinset.card) '' U) :=
    le_csSup hbddR ⟨y, hy, rfl⟩
  -- the collisions of the roots are isolated in `U`, so a disc about `x` contains no other one
  have hev : ∀ᶠ y in 𝓝[≠] x,
      (R y).toFinset.card = sSup ((fun y ↦ (R y).toFinset.card) '' U) ∨ y ∉ U :=
    mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 (setOf_card_toFinset_eq_mem_codiscreteWithin hU
      hUc hb hR hd (hbdd hν) (hbdd hμ) heq ⟨y₀, hy₀, hy₀d⟩) x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (eventually_nhdsWithin_iff.1 hev) (hU.mem_nhds hx))
  have hrU : ball x r ⊆ U := fun y hy ↦ (hball hy).2
  obtain ⟨ι, _, k, N, v, ε, hε, δ, hδ, hk, hN, -, hsum, hroots, hnth, hinj, hdisj, hmaps, hvc, hJ,
    hone⟩ := exists_eq_sum_map_nthRoots_isJHolomorphicOn hr (fun j hj ↦ (hb j hj).mono hrU)
      (fun y hy ↦ hR y (hrU hy))
      (fun y hy hyx ↦ ((hball hy).1 hyx).resolve_right fun hyU ↦ hyU (hball hy).2) hα
      (fun K hK ↦ hν K (hK.trans hrU)) (fun K hK ↦ hμ K (hK.trans hrU)) fun y hy ↦ heq y (hrU hy)
  exact ⟨ι, inferInstance, k, N, v, ε, hε, δ, hδ, hk, hN, hsum, hroots, hnth, hinj, hdisj,
    fun a ↦ (hmaps a).mono_right hrU, hvc, hJ, hone⟩

/-- Over a small disc about each point of {lean}`U`, the root multigraph lies in finitely many
images of closed discs under the $`C^1` normalizing discs, so it has finite two-dimensional
Hausdorff measure there. -/
private theorem exists_hausdorffMeasure_setOf_mem_ball_lt_top {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    {α : ℝ≥0} (hα : 0 < α) (hν : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α μ K)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hx : x ∈ U) :
    ∃ ε > 0, μH[2] {p : ℂ × ℂ | p.1 ∈ ball x ε ∧ p.2 ∈ R p.1} < ∞ := by
  obtain ⟨ι, _, k, N, v, ε, hε, δ, hδ, hk, hN, hsum, hroots, -, -, -, -, hvc, -, -⟩ :=
    exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected hU hUc hb hR hα hν hμ heq hx
  -- over `ball x (min ε (ρ ^ m))` the branches are parametrized by the closed disc of radius `ρ`
  set ρ : ℝ := min (δ / 2) 1
  have hρ : 0 < ρ := by positivity
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨min ε (ρ ^ m), by positivity, ?_⟩
  have hsub : {p : ℂ × ℂ | p.1 ∈ ball x (min ε (ρ ^ m)) ∧ p.2 ∈ R p.1} ⊆
      ⋃ a, (fun t ↦ (x + t ^ k a, v a t)) '' closedBall 0 ρ := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    rw [mem_ball, dist_eq_norm, lt_min_iff] at hy
    have hR' := hroots (y - x) (mem_ball_zero_iff.2 hy.1)
    rw [add_sub_cancel] at hR'
    obtain ⟨a, -, ha⟩ := Multiset.mem_sum.1 (hR' ▸ hw)
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_nsmul.1 ha).2
    have htk : t ^ k a = y - x := (mem_nthRoots (hk a)).1 ht
    -- `‖t‖ ^ kₐ = ‖y - x‖ < ρ ^ m ≤ ρ ^ kₐ`, since `ρ ≤ 1` and `kₐ ≤ m`
    have hkm : k a ≤ m := hsum ▸ Finset.le_sum_mul_of_pos (Finset.mem_univ a) (hN a)
    have htρ : ‖t‖ ^ k a < ρ ^ k a := by
      rw [← norm_pow, htk]
      exact hy.2.trans_le (pow_le_pow_of_le_one hρ.le (min_le_right _ _) hkm)
    refine mem_iUnion.2 ⟨a, t, mem_closedBall_zero_iff.2
      ((pow_lt_pow_iff_left₀ (norm_nonneg t) hρ.le (hk a).ne').1 htρ).le, ?_⟩
    simp [htk]
  refine (measure_mono hsub).trans_lt ((measure_iUnion_fintype_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun a _ ↦ ?_))
  -- each normalizing disc is `C¹`, hence Lipschitz on the compact convex closed disc
  have hc : ContDiffOn ℝ 1 (fun t ↦ (x + t ^ k a, v a t)) (closedBall 0 ρ) :=
    ((contDiff_const.add (contDiff_id.pow _)).contDiffOn).prodMk
      ((hvc a).mono (closedBall_subset_ball hρδ))
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  simpa [Complex.finrank_real_complex] using hK.hausdorffMeasure_image_lt_top isBounded_closedBall

/-- *The root multigraph has finite area over compact sets.* Under the hypotheses of
{name}`TauCeti.exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected`, the part
$`\{(y, w) : y \in K, w \in R(y)\}` of the root multigraph over a compact subset {lean}`K` of
{lean}`U` has finite two-dimensional Hausdorff measure, collisions of the branches included. -/
theorem hausdorffMeasure_setOf_mem_lt_top_of_isPreconnected {U K : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    {α : ℝ≥0} (hα : 0 < α) (hν : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α μ K)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    μH[2] {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ R p.1} < ∞ := by
  choose! ε hε hfin using fun x (hx : x ∈ K) ↦
    exists_hausdorffMeasure_setOf_mem_ball_lt_top hU hUc hb hR hα hν hμ heq (hKU hx)
  -- finitely many of the discs `ball x (ε x)` cover `K`
  obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (ε x))
    fun x hx ↦ ball_mem_nhds x (hε x hx)
  have hsub : {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ R p.1} ⊆
      ⋃ x ∈ t, {p : ℂ × ℂ | p.1 ∈ ball x (ε x) ∧ p.2 ∈ R p.1} := by
    rintro p ⟨hp, hpR⟩
    obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.1 (hcover hp)
    exact mem_iUnion₂.2 ⟨x, hxt, hpx, hpR⟩
  exact (measure_mono hsub).trans_lt ((measure_biUnion_finset_le _ _).trans_lt
    (ENNReal.sum_lt_top.2 fun x hx ↦ hfin x (htK x hx)))

/-- *The root multigraph has locally finite area.* Under the hypotheses of
{name}`TauCeti.exists_eq_sum_map_nthRoots_isJHolomorphicOn_of_isPreconnected`, every point {lean}`p`
of $`\mathbb{C} \times \mathbb{C}` lying over {lean}`U` has a neighbourhood $`V` in which the root
multigraph $`\{(y, w) : y \in U, w \in R(y)\}` has finite two-dimensional Hausdorff measure. -/
theorem exists_mem_nhds_hausdorffMeasure_inter_lt_top_of_isPreconnected {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hb : ∀ j ∈ Finset.Icc 1 m, ContDiffOn ℝ 1 (b j) U)
    (hR : ∀ y ∈ U, Multiset.card (R y) = m ∧ ∀ j ∈ Finset.Icc 1 m, b j y = (R y).esymm j)
    {α : ℝ≥0} (hα : 0 < α) (hν : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α ν K)
    (hμ : ∀ K ⊆ U, IsCompact K → ∃ C, HolderOnWith C α μ K)
    (heq : ∀ y ∈ U, ∀ j ∈ Finset.Icc 1 m, conjWirtingerDeriv (b j) y + (j * b j y) • ν y +
      ((R y).map fun w ↦ conj w * ((R y).erase w).esymm (j - 1)).sum • μ y = 0)
    {p : ℂ × ℂ} (hp : p.1 ∈ U) :
    ∃ V ∈ 𝓝 p, μH[2] ({q : ℂ × ℂ | q.1 ∈ U ∧ q.2 ∈ R q.1} ∩ V) < ∞ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p.1 hp
  -- the closed disc of radius `r / 2` about `p.1` is a compact subset of `U`
  have hKU : closedBall p.1 (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  refine ⟨ball p.1 (r / 2) ×ˢ univ, prod_mem_nhds (ball_mem_nhds _ (half_pos hr)) univ_mem,
    (measure_mono ?_).trans_lt (hausdorffMeasure_setOf_mem_lt_top_of_isPreconnected hU hUc hb hR
      hα hν hμ heq (isCompact_closedBall _ _) hKU)⟩
  rintro q ⟨⟨-, hqR⟩, hq, -⟩
  exact ⟨ball_subset_closedBall hq, hqR⟩

end TauCeti
