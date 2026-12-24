/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
public import TauCeti.Topology.Sym.Pi
import TauCeti.Data.Set.Pairwise
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.SymmetricPower.TotallyReal
import scripts.DocRoles

set_option doc.verso true

/-!
# Heegaard tori are totally real embedded tori in the symmetric power, meeting transversally

Let $`\alpha` be a Hausdorff complex curve, and let $`\gamma_1, \ldots, \gamma_n : S^1 \to \alpha`
be embeddings of the circle $`S^1`, that is {name}`AddCircle` $`p` with pairwise disjoint images,
such as the attaching circles $`\alpha_1, \ldots, \alpha_g` of a Heegaard diagram on a Riemann
surface $`\Sigma`. The product of the circles

$`\Gamma : (S^1)^n \to \operatorname{Sym} \alpha n`,
$`(\theta_1, \ldots, \theta_n) \mapsto \{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}`

parametrizes the torus $`T_{\alpha} = \alpha_1 \times \cdots \times \alpha_n` in the symmetric
power, the boundary condition of the holomorphic disks counted by Heegaard Floer homology; its image
is {forward_lean}`Sym.pi fun i => Set.range ((γ : Fin n → AddCircle (p : ℝ) → α) i)`
({name}`Sym.range_ofFn_map`). This file shows that $`\Gamma` is a totally real
embedding ({forward}`Sym.isTotallyRealEmbedding_ofFn_map`), of the same regularity
$`C^k`, $`k \ge 1`, as the circles, for the elementary-symmetric charts of
$`\operatorname{Sym} \alpha n` ({name}`TauCeti.symChartedSpace`) and the almost complex structure of
this complex manifold ({name}`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold`). This is the
form of a Lagrangian or totally real boundary condition used by the compactness and Fredholm theory
of holomorphic curves.

The three ingredients are the following.

* $`\Gamma` is a closed embedding: the circles are compact, and since they are pairwise disjoint the
  unordered tuple $`\{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}` determines the angles
  ({name}`Sym.isClosedEmbedding_ofFn_map`).
* Read in a chart of $`(S^1)^n`, which lifts each angle to $`\mathbb{R}`, and in an
  elementary-symmetric chart of $`\operatorname{Sym} \alpha n`, $`\Gamma` is the product of the
  lifted curves $`t \mapsto \gamma_i([t])`. Near a tuple of distinct points the chart is an analytic
  function of the points, so $`\Gamma` is as smooth as the curves
  ({forward}`Sym.contMDiff_ofFn_map`, from {name}`TauCeti.contDiffAt_symChartAt_ofFn`).
* The derivative of $`\Gamma` in these charts is a complex-linear injection applied to the diagonal
  map of the nonzero velocities of the curves, so its range is maximal totally real
  ({forward}`Sym.isMaximalTotallyRealMap_ofFn_map`, from
  {name}`TauCeti.isMaximalTotallyReal_range_fderiv_symChartAt_ofFn`).

A second family of circles $`\delta_1, \ldots, \delta_n`, such as the $`\beta`-curves, gives a
second torus $`T_{\beta}`. Its points shared with $`T_{\alpha}` are the unordered tuples
$`\{\gamma_1(x_1), \ldots, \gamma_n(x_n)\} = \{\delta_1(y_1), \ldots, \delta_n(y_n)\}`, the
generators of the Heegaard Floer complex. At such a point the tangent spaces of $`T_{\alpha}` and
$`T_{\beta}` are complementary, so that the two half-dimensional tori meet transversally, exactly
when every point $`\gamma_i(x_i) = \delta_j(y_j)` of the tuple is a transverse intersection of
$`\gamma_i` and $`\delta_j` ({forward}`Sym.isCompl_range_mfderiv_ofFn_map_iff`, from
{name}`TauCeti.isCompl_range_fderiv_symChartAt_ofFn_iff`). The intersections of the tori used as the
ends of holomorphic strips are thus transverse as soon as the attaching curves are.

## Main results

* {forward}`Sym.contMDiff_ofFn_map`: $`\Gamma` is as smooth as the circles.
* {forward}`Sym.isMaximalTotallyRealMap_ofFn_map`: the tangent spaces of $`T_{\alpha}` are maximal
  totally real.
* {forward}`Sym.isTotallyRealEmbedding_ofFn_map`: $`\Gamma` is a totally real embedding.
* {forward}`Sym.isCompl_range_mfderiv_ofFn_map_iff`: two such tori meet transversally at a common
  point exactly when the curves meet transversally at each point of the tuple.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §2.2 (the tori $`T_{\alpha}` and
  $`T_{\beta}` in $`\operatorname{Sym}^g(\Sigma)` are totally real, and meet transversally when the
  attaching curves do).
-/

public section

open Filter Set Topology
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

variable {α : Type*} [TopologicalSpace α] [ChartedSpace ℂ α]
  {n : ℕ} {p : ℝ} [Fact (0 < p)] {γ : Fin n → AddCircle p → α}

/-! ### Reading the torus and the curves in charts -/

/-- In the chart of the torus $`(S^1)^n` at {lean}`x`, which lifts the angles to $`\mathbb{R}`, and
the elementary-symmetric chart at the image, a map {lean}`f` into the symmetric power reads as
$`u \mapsto f ([u_1], \ldots, [u_n])`. -/
private theorem writtenInExtChartAt_eventuallyEq [T2Space α] (x : Fin n → AddCircle p)
    (f : (Fin n → AddCircle p) → Sym α n) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ) x f
      =ᶠ[𝓝 (extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x)]
        fun u => symChartAt (K := ℂ) (f x) (f fun i => (u i : AddCircle p)) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  filter_upwards [extChartAt_target_mem_nhds (I := ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x]
    with u hu
  simp only [writtenInExtChartAt, Function.comp_apply, AddCircle.extChartAt_pi_symm_apply x hu]
  simp

omit [TopologicalSpace α] [ChartedSpace ℂ α] in
/-- The lift of the angles of {lean}`x` by the chart of the torus at {lean}`x` returns the angles of
{lean}`x`. -/
private theorem coe_extChartAt_pi_self_apply (x : Fin n → AddCircle p) (i : Fin n) :
    ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ) : AddCircle p) = x i := by
  simp only [extChartAt_pi_apply, AddCircle.coe_extChartAt_self]

/-- At the lifts of the angles of {lean}`x`, the curves give the tuple at {lean}`x`, which lies in
the source of its chart. -/
private theorem ofFn_apply_coe_extChartAt_pi_self_mem_source [T2Space α] (x : Fin n → AddCircle p) :
    (Sym.ofFn fun i =>
      γ i ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ) : AddCircle p)) ∈
      (symChartAt (K := ℂ) (Sym.ofFn fun i => γ i (x i))).source := by
  simpa only [coe_extChartAt_pi_self_apply] using
    mem_symChartAt_source (K := ℂ) (Sym.ofFn fun i => γ i (x i))

/-- At the lift of the angle of {lean}`x i`, the {lean}`i`-th curve composed with the quotient map
$`\mathbb{R} \to S^1` is continuous, and read in the chart at its point, it has velocity the
derivative of the curve at {lean}`x i` on the unit vector. -/
private theorem continuousAt_and_hasDerivAt_apply_coe_extChartAt_pi_self
    {x : Fin n → AddCircle p} (hγ : ∀ i, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i))
    (i : Fin n) :
    ContinuousAt (fun t : ℝ => γ i t)
        (extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i) ∧
      HasDerivAt (fun t : ℝ => chartAt ℂ
          (γ i (extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ)) (γ i t))
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i) (1 : ℝ))
        (extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i) := by
  have hM : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i)
      ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ) : AddCircle p)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i)) := by
    rw [coe_extChartAt_pi_self_apply]
    exact (hγ i).hasMFDerivAt
  exact ⟨hM.continuousAt.comp (AddCircle.contMDiff_coe p 0).continuous.continuousAt,
    (AddCircle.hasFDerivAt_chartAt_comp_coe hM).hasDerivAt⟩

/-! ### Smoothness and total reality -/

variable [T2Space α] [IsManifold 𝓘(ℂ) 1 α]

/-- The derivative of $`(\theta_i)_i \mapsto \{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}` at
{lean}`x` is the derivative, at the lifts of the angles of {lean}`x`, of its expression in the chart
of the torus and the elementary-symmetric chart at its image, when the curves are differentiable and
pass through pairwise distinct points. -/
private theorem hasMFDerivAt_ofFn_map {x : Fin n → AddCircle p}
    (hγ : ∀ i, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i))
    (hinj : Function.Injective fun i => γ i (x i)) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ)
      (fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i)) x
      (fderiv ℝ (fun t => symChartAt (K := ℂ) (Sym.ofFn fun i => γ i (x i))
        (Sym.ofFn fun i => γ i (t i : AddCircle p)))
        (extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x)) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have hinj' : Function.Injective fun i =>
      γ i ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ) : AddCircle p) := by
    simpa only [coe_extChartAt_pi_self_apply] using hinj
  have hc := continuousAt_and_hasDerivAt_apply_coe_extChartAt_pi_self hγ
  have hD := (differentiableAt_symChartAt_ofFn (γ := fun i (t : ℝ) => γ i t) hinj'
    (fun i => (hc i).1) (fun i => (hc i).2) _
    (ofFn_apply_coe_extChartAt_pi_self_mem_source (γ := γ) x)).hasFDerivAt
  have hcontx : ContinuousAt (fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i)) x :=
    Sym.continuous_ofFn.continuousAt.comp (continuousAt_pi.2 fun i =>
      ContinuousAt.comp (g := γ i) (f := fun y : Fin n → AddCircle p => y i)
        (hγ i).continuousAt (continuous_apply i).continuousAt)
  exact ⟨hcontx,
    (hD.congr_of_eventuallyEq (writtenInExtChartAt_eventuallyEq x _)).hasFDerivWithinAt⟩

/-- *The product of smooth circles is smooth in the symmetric power.* If the curves
$`\gamma_i : S^1 \to \alpha` are $`C^k`, with pairwise disjoint ranges, then
$`(\theta_i)_i \mapsto \{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}` is a $`C^k` map from the
torus $`(S^1)^n` to the symmetric power, for its elementary-symmetric charts. -/
theorem _root_.Sym.contMDiff_ofFn_map {k : ℕ∞ω} (hγ : ∀ i, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) k (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    ContMDiff (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ) k
      fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  intro x
  have hinj := hdisj.injective_apply_of_disjoint_range fun i =>
    ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ) : AddCircle p)
  have hs := ofFn_apply_coe_extChartAt_pi_self_mem_source (γ := γ) x
  set u₀ := extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x
  have hcont : Continuous fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i) :=
    Sym.continuous_ofFn.comp (continuous_pi fun i => (hγ i).continuous.comp (continuous_apply i))
  have hc (i : Fin n) : ContinuousAt (fun t : ℝ => γ i t) (u₀ i) :=
    ((hγ i).continuous.comp (AddCircle.contMDiff_coe p 0).continuous).continuousAt
  have hk (i : Fin n) : ContDiffAt ℝ k (fun t : ℝ => chartAt ℂ (γ i (u₀ i)) (γ i t)) (u₀ i) :=
    AddCircle.contDiffAt_chartAt_comp_coe ((hγ i).contMDiffAt)
  -- In charts, the map is the product of the lifted curves, which is as smooth as they are.
  have hd : ContDiffAt ℝ k (fun u : Fin n → ℝ => symChartAt (K := ℂ)
      (Sym.ofFn fun i => γ i (x i)) (Sym.ofFn fun i => γ i (u i : AddCircle p))) u₀ :=
    contDiffAt_symChartAt_ofFn (γ := fun i (t : ℝ) => γ i t) hinj hc hk _ hs
  rw [contMDiffAt_iff]
  refine ⟨hcont.continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact hd.congr_of_eventuallyEq (writtenInExtChartAt_eventuallyEq x
    fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i))

/-- *The torus $`T_{\alpha}` is totally real.* If the curves $`\gamma_i : S^1 \to \alpha` have
injective derivatives and pairwise disjoint ranges, then the tangent spaces of
$`(\theta_i)_i \mapsto \{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}` are maximal totally real
for the almost complex structure of the complex manifold {lean}`Sym α n`. -/
theorem _root_.Sym.isMaximalTotallyRealMap_ofFn_map
    (hγ : ∀ i y, Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) y))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    letI := isManifold_symChartedSpace (α := α) (n := n)
    IsMaximalTotallyRealMap (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ)
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
        (Sym α n)).almostComplexStructureAt
      fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  let := isManifold_symChartedSpace (α := α) (n := n)
  rw [isMaximalTotallyRealMap_iff]
  intro x
  have hdiff (i : Fin n) := mdifferentiableAt_of_mfderiv_injective (hγ i (x i))
  have hinj : Function.Injective fun i => γ i (x i) := hdisj.injective_apply_of_disjoint_range x
  have hc := continuousAt_and_hasDerivAt_apply_coe_extChartAt_pi_self hdiff
  have hv0 (i : Fin n) : mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i) (1 : ℝ) ≠ 0 :=
    ((hγ i (x i)).ne (one_ne_zero' ℝ)).trans_eq (map_zero _)
  have hJ : ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
      (Sym α n)).almostComplexStructureAt (Sym.ofFn fun i => γ i (x i))).toLinearMap =
      (AlmostComplexStructure.ofComplexModule (Fin n → ℂ)).toLinearMap := by
    ext (v : Fin n → ℂ)
    exact (SmoothAlmostComplexStructure.almostComplexStructureAt_apply _ _ v).trans <|
      (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := Sym α n)
        (Sym.ofFn fun i => γ i (x i)) v).trans
        (AlmostComplexStructure.ofComplexModule_apply (V := Fin n → ℂ) v).symm
  rw [(hasMFDerivAt_ofFn_map hdiff hinj).mfderiv, hJ]
  exact isMaximalTotallyReal_range_fderiv_symChartAt_ofFn (γ := fun i (t : ℝ) => γ i t)
    (hdisj.injective_apply_of_disjoint_range _) (fun i => (hc i).1)
    (fun i => (hc i).2) hv0 _ (ofFn_apply_coe_extChartAt_pi_self_mem_source (γ := γ) x)

/-- *The Heegaard torus is a totally real embedding.* If $`\gamma_i : S^1 \to \alpha` are $`C^k`
embeddings of a circle, $`k \ge 1`, with pairwise disjoint images, such as the attaching circles of
a Heegaard diagram on a Riemann surface, then
$`(\theta_i)_i \mapsto \{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}` is a $`C^k` totally real
embedding of the torus $`(S^1)^n` into the complex manifold {lean}`Sym α n`. Its image is the torus
{lean}`Sym.pi fun i => Set.range (γ i)` ({name}`Sym.range_ofFn_map`). -/
theorem _root_.Sym.isTotallyRealEmbedding_ofFn_map {k : ℕ∞ω} (hk : 1 ≤ k)
    (hγ : ∀ i, Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℂ) k (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    letI := isManifold_symChartedSpace (α := α) (n := n)
    IsTotallyRealEmbedding (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ) k
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
        (Sym α n)).almostComplexStructureAt
      fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  let := isManifold_symChartedSpace (α := α) (n := n)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact absurd hk (by simp)
  refine isTotallyRealEmbedding_of_contMDiff hk
    (Sym.contMDiff_ofFn_map (fun i => (hγ i).isImmersion.contMDiff) hdisj)
    (Sym.isClosedEmbedding_ofFn_map (fun i => (hγ i).isEmbedding.continuous)
      (fun i => (hγ i).isEmbedding.injective) hdisj).isEmbedding ?_
    (Sym.isMaximalTotallyRealMap_ofFn_map
      (fun i y => (hγ i).isImmersion.mfderiv_injective hk0 y) hdisj)
  simp [Module.finrank_pi_fintype, mul_comm]

/-! ### Transversality of two tori -/

/-- *The tori $`T_{\alpha}` and $`T_{\beta}` meet transversally exactly where the curves do.* Let
$`\gamma_i, \delta_j : S^1 \to \alpha` be curves in a complex curve, differentiable at the angles
$`x_i` and $`y_j`, such that the points $`\gamma_i(x_i)` are pairwise distinct and form the same
unordered tuple as the points $`\delta_j(y_j)`. Then the tangent spaces at this common point of
{lean}`Sym α n` of the two tori
$`(\theta_i)_i \mapsto \{\gamma_1(\theta_1), \ldots, \gamma_n(\theta_n)\}` and
$`(\theta_j)_j \mapsto \{\delta_1(\theta_1), \ldots, \delta_n(\theta_n)\}` are complementary exactly
when, whenever $`\gamma_i(x_i) = \delta_j(y_j)`, the velocities of $`\gamma_i` and $`\delta_j` there
are linearly independent over $`\mathbb{R}`. For the attaching circles of a Heegaard diagram, whose
{lean}`α`-curves are pairwise disjoint, a generator is a transverse intersection point of
$`T_{\alpha}` and $`T_{\beta}` exactly when each of its points is a transverse intersection of an
{lean}`α`-curve and a $`\beta`-curve. -/
theorem _root_.Sym.isCompl_range_mfderiv_ofFn_map_iff {δ : Fin n → AddCircle p → α}
    {x y : Fin n → AddCircle p} (hγ : ∀ i, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i))
    (hδ : ∀ j, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (δ j) (y j))
    (hinj : Function.Injective fun i => γ i (x i))
    (hxy : (Sym.ofFn fun i => γ i (x i)) = Sym.ofFn fun j => δ j (y j)) :
    letI := symChartedSpace (K := ℂ) (α := α) (n := n)
    IsCompl
        (LinearMap.range (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ)
          (fun x : Fin n → AddCircle p => Sym.ofFn fun i => γ i (x i)) x).toLinearMap)
        (LinearMap.range (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) 𝓘(ℝ, Fin n → ℂ)
          (fun y : Fin n → AddCircle p => Sym.ofFn fun j => δ j (y j)) y).toLinearMap) ↔
      ∀ i j, γ i (x i) = δ j (y j) →
        LinearIndependent ℝ ![mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (γ i) (x i) (1 : ℝ),
          mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (δ j) (y j) (1 : ℝ)] := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  -- the two ordered tuples differ by a permutation, so both families pass through distinct points
  obtain ⟨τ, hτ⟩ := Sym.ofFn_eq_ofFn_iff.1 hxy
  have hτj (j : Fin n) : γ (τ j) (x (τ j)) = δ j (y j) := congrFun hτ j
  have hinjδ : Function.Injective fun j => δ j (y j) := by
    rw [← hτ]
    exact hinj.comp τ.injective
  have hσ (i : Fin n) : δ (τ.symm i)
      ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) y y (τ.symm i) : ℝ) : AddCircle p) =
      γ i ((extChartAt (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ)) x x i : ℝ) : AddCircle p) := by
    rw [coe_extChartAt_pi_self_apply, coe_extChartAt_pi_self_apply, ← hτj, τ.apply_symm_apply]
  have hcγ := continuousAt_and_hasDerivAt_apply_coe_extChartAt_pi_self hγ
  have hcδ := continuousAt_and_hasDerivAt_apply_coe_extChartAt_pi_self hδ
  -- in the chart at the common point, this is the transversality of the products of curves
  rw [(hasMFDerivAt_ofFn_map hγ hinj).mfderiv, (hasMFDerivAt_ofFn_map hδ hinjδ).mfderiv, ← hxy]
  refine (isCompl_range_fderiv_symChartAt_ofFn_iff (σ := τ.symm)
    (by simpa only [coe_extChartAt_pi_self_apply] using hinj) hσ (fun i => (hcγ i).1)
    (fun j => (hcδ j).1) (fun i => (hcγ i).2) (fun j => (hcδ j).2) _
    (ofFn_apply_coe_extChartAt_pi_self_mem_source x)).trans ?_
  -- the point `γ i (x i)` lies on `δ j` exactly for `j = τ⁻¹ i`
  refine ⟨fun h i j hij => ?_, fun h i => h i (τ.symm i) (by rw [← hτj, τ.apply_symm_apply])⟩
  obtain rfl : j = τ.symm i :=
    τ.injective (by rw [τ.apply_symm_apply]; exact hinj ((hτj j).trans hij.symm))
  exact h i

end TauCeti
