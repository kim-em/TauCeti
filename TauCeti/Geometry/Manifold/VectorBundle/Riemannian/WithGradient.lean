/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.WithGradient
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.WithGradient
import scripts.DocRoles

set_option doc.verso true

/-!
# Prescribing the gradient of a covector field over an open set

Let $`g` be a $`C^n` Riemannian metric on a finite-rank real vector bundle, $`\alpha` a covector
field and $`v` a section, both $`C^n` on an open set $`U` of the base, with $`\alpha v > 0` on $`U`.
Suppose that outside a closed set $`K \subseteq U` the section $`v` is already the $`g`-gradient of
$`\alpha`: $`g (v, \cdot) = \alpha` on $`U \setminus K`. This file modifies $`g` over $`U` so that
$`v` becomes the gradient of $`\alpha` there, without changing it outside $`K`
({forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn`). Over a point of $`U` the new metric is

$`g'(w, z) = g(P(w), P(z)) + \alpha(w) \cdot \alpha(z) / \alpha(v)`, where
$`P w = w - (\alpha w / \alpha v) \cdot v`

({name}`ContinuousLinearMap.withGradient`), the projection onto $`\ker \alpha` along $`v`. It is
symmetric and positive definite, it satisfies $`g' (v, \cdot) = \alpha` over $`U`
({forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_apply_left_self`), and it is $`g`
itself wherever $`g (v, \cdot) = \alpha` already held, so it equals $`g` outside $`K`
({forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_notMem`). It is a combination of
$`g` and of products of the covectors $`\alpha` and $`g v` with coefficients depending on
$`\alpha v` and $`g(v, v)`, so it is $`C^n` over $`U`, and it is $`g` near every point outside $`K`;
hence it is a $`C^n` metric. No smoothness beyond the order $`n` of the data is used.

For the tangent bundle, take $`\alpha = -df` for a function $`f` which is $`C^{n+1}` on $`U`, so
that $`-df` is $`C^n` there, and $`v = X` a vector field which is $`C^n` on $`U` and along which
$`f` strictly decreases there. If $`X` is the negative $`g`-gradient of $`f` on $`U` outside $`K`,
then it is the negative gradient of $`f` on all of $`U` for a $`C^n` metric which equals $`g`
outside $`K`
({forward}`Bundle.ContMDiffRiemannianMetric.exists_inner_apply_eq_neg_mvfderiv_and_inner_eq_of_notMem`).
This is how a modification of a negative gradient field supported in a closed subset of a region of
regular points, for instance a steering of the field across a slab between two regular levels, is
realized by a modification of the metric with the same support and the same finite regularity. The
global smooth statement, every adapted pseudo-gradient is a negative gradient, is
{name (scope := "TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric")}`TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq`.

## Main definitions

* {forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn`: the metric making $`v` the gradient of
  $`\alpha` over $`U`, equal to $`g` outside $`K`.

## Main results

* {forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_mem`: over $`U` it is
  $`\operatorname{withGradient}(g(b), \alpha(b), v(b))`.
* {forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_notMem`: outside $`K` it is
  $`g`.
* {forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_apply_left_self`:
  $`g' (v, \cdot) = \alpha` over $`U`.
* {forward}`Bundle.ContMDiffRiemannianMetric.exists_inner_apply_eq_neg_mvfderiv_and_inner_eq_of_notMem`:
  a vector field along which $`f` decreases on $`U`, and which is the negative gradient of $`f`
  outside $`K`, is the negative gradient of $`f` on $`U` for a $`C^n` metric equal to $`g` outside
  $`K`.

## References

* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Section 2.2 (pseudo-gradient fields and gradient fields).
* J. Milnor, _Lectures on the h-cobordism theorem_, Princeton University Press, 1965, §3
  (gradient-like vector fields are gradients for suitable metrics).
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

section VectorBundle

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {α : ∀ b, V b →L[ℝ] ℝ} {v : ∀ b, V b} {U K : Set B}

open Classical in
/-- The $`C^n` metric making {lean}`v` the gradient of the covector field {lean}`α` over the open
set {lean}`U`, and equal to {lean}`g` elsewhere. Over a point $`b` of {lean}`U` it is
$`g'(w, z) = g(P(w), P(z)) + \alpha(w) \cdot \alpha(z) / \alpha(v)` with
$`P w = w - (\alpha w / \alpha v) \cdot v` ({name}`ContinuousLinearMap.withGradient`). The data
{lean}`α` and {lean}`v` are $`C^n` on {lean}`U` with $`\alpha v > 0` there, and {lean}`v` is already
the {lean}`g`-gradient of {lean}`α` on {lean}`U` outside a closed set $`K \subseteq U`, so that the
new metric is {lean}`g` outside {lean}`K`
({forward}`Bundle.ContMDiffRiemannianMetric.withGradientOn_inner_of_notMem`). -/
def withGradientOn (g : ContMDiffRiemannianMetric IB n F V) (α : ∀ b, V b →L[ℝ] ℝ)
    (v : ∀ b, V b) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hα : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
      (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun b ↦ V b →L[ℝ] ℝ) b (α b)) U)
    (hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun b ↦ TotalSpace.mk' F (E := V) b (v b)) U)
    (hαv : ∀ b ∈ U, 0 < α b (v b)) (hgv : ∀ b ∈ U \ K, ∀ w, g.inner b (v b) w = α b w) :
    ContMDiffRiemannianMetric IB n F V :=
  ofPositiveDefiniteSection
    ⟨fun b ↦ if b ∈ U then (g.inner b).withGradient (α b) (v b) else g.inner b,
      by
        refine contMDiff_of_contMDiffOn_union_of_isOpen (s := U) (t := Kᶜ) ?_ ?_
          (eq_univ_of_forall fun b ↦ (Classical.em (b ∈ K)).imp (fun h ↦ hKU h) id) hU
          hK.isOpen_compl
        · -- Over `U` the field is the combination `withGradient` of `C^n` data with `α v ≠ 0`.
          intro b hb
          refine (((g.contMDiff b).clm_bundle_withGradient
            ((hα b hb).contMDiffAt (hU.mem_nhds hb)) ((hv b hb).contMDiffAt (hU.mem_nhds hb))
            (hαv b hb).ne').congr_of_eventuallyEq ?_).contMDiffWithinAt
          filter_upwards [hU.mem_nhds hb] with y hy
          simp [hy]
        · -- Outside `K` it is `g`, since `withGradient` does not change `g` where `g v = α`.
          refine g.contMDiff.contMDiffOn.congr fun b hb ↦ ?_
          split_ifs with hbU
          · rw [ContinuousLinearMap.withGradient_eq_self (hgv b ⟨hbU, hb⟩) (hαv b hbU).ne']
          · rfl⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun b w z ↦ by
          simp only [ContMDiffSection.coeFn_mk]
          split_ifs with hb
          · exact ContinuousLinearMap.withGradient_comm (g.symm b) w z
          · exact g.symm b w z,
        fun b w hw ↦ by
          simp only [ContMDiffSection.coeFn_mk]
          split_ifs with hb
          · exact ContinuousLinearMap.withGradient_apply_self_pos (g.symm b) (g.pos b)
              (hαv b hb) hw
          · exact g.pos b w hw⟩)

variable {g : ContMDiffRiemannianMetric IB n F V} {hU : IsOpen U} {hK : IsClosed K}
  {hKU : K ⊆ U}
  {hα : ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] ℝ)) n
    (fun b ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun b ↦ V b →L[ℝ] ℝ) b (α b)) U}
  {hv : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (fun b ↦ TotalSpace.mk' F (E := V) b (v b)) U}
  {hαv : ∀ b ∈ U, 0 < α b (v b)} {hgv : ∀ b ∈ U \ K, ∀ w, g.inner b (v b) w = α b w}

/-- Over {lean}`U`, the metric {lean}`g.withGradientOn α v hU hK hKU hα hv hαv hgv` is
$`\operatorname{withGradient}(g(b), \alpha(b), v(b))`. -/
@[simp]
theorem withGradientOn_inner_of_mem {b : B} (hb : b ∈ U) :
    (g.withGradientOn α v hU hK hKU hα hv hαv hgv).inner b =
      (g.inner b).withGradient (α b) (v b) := by
  ext w z
  simp [withGradientOn, hb]

/-- Outside {lean}`K`, the metric {lean}`g.withGradientOn α v hU hK hKU hα hv hαv hgv` is {lean}`g`.
-/
@[simp]
theorem withGradientOn_inner_of_notMem {b : B} (hb : b ∉ K) :
    (g.withGradientOn α v hU hK hKU hα hv hαv hgv).inner b = g.inner b := by
  by_cases hbU : b ∈ U
  · rw [withGradientOn_inner_of_mem hbU,
      ContinuousLinearMap.withGradient_eq_self (hgv b ⟨hbU, hb⟩) (hαv b hbU).ne']
  · ext w z
    simp [withGradientOn, hbU]

/-- *The section {lean}`v` is the gradient of {lean}`α` over {lean}`U`* for the metric
{lean}`g.withGradientOn α v hU hK hKU hα hv hαv hgv`: $`g' (v, w) = \alpha w`. -/
theorem withGradientOn_inner_apply_left_self {b : B} (hb : b ∈ U) (w : V b) :
    (g.withGradientOn α v hU hK hKU hα hv hαv hgv).inner b (v b) w = α b w := by
  rw [withGradientOn_inner_of_mem hb,
    ContinuousLinearMap.withGradient_apply_left_self (hαv b hb).ne']

end VectorBundle

section Gradient

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {n : WithTop ℕ∞} {f : M → ℝ} {X : (x : M) → TangentSpace I x}
  {U K : Set M}

/-- *A vector field along which {lean}`f` decreases is a negative gradient, relative to a closed
set.* Let {lean}`g` be a $`C^n` metric, {lean}`f` a function which is $`C^{n+1}` on an open set
{lean}`U`, and {lean}`X` a vector field which is $`C^n` on {lean}`U`, along which {lean}`f` strictly
decreases on {lean}`U`, and which is already the negative {lean}`g`-gradient of {lean}`f` on
{lean}`U` outside a closed set $`K \subseteq U`. Then {lean}`X` is the negative gradient of
{lean}`f` on all of {lean}`U` for a $`C^n` metric $`g'` equal to {lean}`g` outside {lean}`K`:
$`g'(X(y), w) = -df_y(w)` for $`y \in U`. -/
theorem exists_inner_apply_eq_neg_mvfderiv_and_inner_eq_of_notMem
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) (n + 1) f U)
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
      (fun y ↦ TotalSpace.mk' E (E := fun x : M ↦ TangentSpace I x) y (X y)) U)
    (hfX : ∀ y ∈ U, mvfderiv I f y (X y) < 0)
    (hgX : ∀ y ∈ U \ K, ∀ w, g.inner y (X y) w = -mvfderiv I f y w) :
    ∃ g' : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x),
      (∀ y ∈ U, ∀ w, g'.inner y (X y) w = -mvfderiv I f y w) ∧
        ∀ y ∉ K, g'.inner y = g.inner y := by
  -- The covector field `-df` is `C^n` on `U`, since `f` is `C^(n+1)` there.
  have hα : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
        (-mvfderiv I f y)) U := fun y hy ↦
    ((hf y hy).contMDiffAt (hU.mem_nhds hy)).contMDiffAt_totalSpaceMk_mvfderiv.neg_section
      |>.contMDiffWithinAt
  have hαX : ∀ y ∈ U, 0 < -mvfderiv I f y (X y) := fun y hy ↦ neg_pos.2 (hfX y hy)
  let g' := g.withGradientOn (fun y ↦ -mvfderiv I f y) X hU hK hKU hα hX hαX
    fun y hy w ↦ by rw [hgX y hy w, neg_apply]
  exact ⟨g', fun y hy w ↦ by
    rw [withGradientOn_inner_apply_left_self hy, neg_apply],
    fun y hy ↦ withGradientOn_inner_of_notMem hy⟩

end Gradient

end Bundle.ContMDiffRiemannianMetric
