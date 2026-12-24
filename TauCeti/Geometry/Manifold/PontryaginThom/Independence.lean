/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PontryaginThom.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.Homotopy.Isotopy.Linearization
import TauCeti.Topology.Homotopy.Isotopy.RadialShrink
import scripts.DocRoles

set_option doc.verso true

/-!
# Independence of the Pontryagin–Thom collapse from the tube

The Pontryagin–Thom collapse {forward_lean}`M → OnePoint V` of a framed submanifold is built from a
chosen framed tube $`\tau : S \times V \to M` around it ({name}`TauCeti.pontryaginThomCollapse`).
This file shows that, up to homotopy, it depends on the tube only through the framing it induces
along the core.

Let $`\tau_0` and $`\tau_1` be framed tubes around the same map $`f : S \to M`, with $`S` compact,
$`M` Hausdorff and $`V` a real normed space. Suppose that near the core $`\tau_1` reads in $`\tau_0`
as $`\tau_1 (x, v) = \tau_0 (x', A x v + o(\|v\|))`, uniformly in $`x`, for a continuous family $`A`
of linear automorphisms of $`V` ({forward}`TauCeti.HasTransitionFDeriv`). For tubes whose transition
is $`C^1` in the fibre direction, $`A x` is the fibre derivative of the normal coordinate of
$`\tau_0^{-1} \circ \tau_1` at $`(x, 0)` ({forward}`TauCeti.HasTransitionFDeriv.of_hasFDerivAt`).
Then:

* the collapse of $`\tau_1` is homotopic to the collapse of $`\tau_0` reframed by $`A`, the tube
  $`(x, v) \mapsto \tau_0 (x, A x v)`
  ({forward}`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel_comp_prodUnitsHomeomorph`);
* if $`A` is homotopic to the identity through linear automorphisms, the collapses of $`\tau_1` and
  $`\tau_0` are homotopic ({forward}`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel`),
  and so are their collapses onto the sphere $`S^k` for $`V = \mathbb{R}^k`
  ({forward}`TauCeti.IsFramedTube.pontryaginThomSphereMap_homotopicRel`).

Together with the invariance under homotopies of the framing
({name}`TauCeti.pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopic`), the homotopy class
of the collapse depends only on the homotopy class of the framing of the core read to first order.

These homotopies are relative to the points outside the two tubes, which stay at $`\infty`
throughout: every tube met along the way lies in the image of $`\tau_0` or of $`\tau_1`. So for a
base point of $`M` outside both tubes the collapse is independent of the tube up to based homotopy.

Some condition on $`A` is needed: reframing a tube with fibre $`\mathbb{R}^k`, $`k \ge 1`, by a
reflection of $`\mathbb{R}^k` in a hyperplane composes its collapse with a reflection of $`S^k`,
which has degree $`-1`.

The proof has two steps.

* *Shrinking.* The radial compressions $`v \mapsto (1 + s \|v\| / r)^{-1} \cdot v`, $`s \in [0, 1]`,
  form an isotopy of tubes from $`\tau_1` to its reparametrized restriction to $`S \times B(0, r)`
  ({name}`TauCeti.isOpenEmbedding_radialShrink_family`), so the collapse does not change up to
  homotopy. For small $`r` the shrunk tube lies in the image of $`\tau_0`, and it is
  $`\tau_0 \circ g` for an open embedding $`g` of $`S \times V` fixing the zero section.
* *The Alexander trick.* The rescalings
  $`g_t (x, v) = (\operatorname{pr}_1 g(x, t v), t^{-1} \operatorname{pr}_2 g(x, t v))`,
  $`t \in (0, 1]`, extended at $`t = 0` by the linearization $`(x, v) \mapsto (x, A x v)`, form an
  isotopy of open embeddings of $`S \times V` ({name}`TauCeti.isOpenEmbedding_zeroSectionRescale`).
  Continuity at $`t = 0` is the uniform first-order estimate for $`g`, and for its inverse, which
  follows from it by compactness of $`S`. So $`\tau_0 \circ g` is isotopic to the reframed tube, and
  their collapses are homotopic ({name}`TauCeti.pontryaginThomCollapseMap_homotopicRel`).

Only the topology of the tubes and the first-order estimate along the core are used; no smooth
structure on $`S` or $`M` is needed.

## Main definitions and results

* {forward}`TauCeti.HasTransitionFDeriv` τ₀ τ₁ A: the transition from $`\tau_1` to $`\tau_0` has
  fibre derivative $`A` along the core.
* {forward}`TauCeti.HasTransitionFDeriv.refl`,
  {forward}`TauCeti.HasTransitionFDeriv.comp_prodUnitsHomeomorph`: the transition from a tube to
  itself has fibre derivative the identity, and from a tube reframed by $`A` to the tube, fibre
  derivative $`A`.
* {forward}`TauCeti.HasTransitionFDeriv.of_hasFDerivAt`: a transition that is $`C^1` in the fibre
  direction has a fibre derivative along the core.
* {forward}`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel_comp_prodUnitsHomeomorph`:
  the collapse of $`\tau_1` is that of $`\tau_0` reframed by $`A`, up to homotopy relative to the
  points outside both tubes.
* {forward}`TauCeti.IsFramedTube.pontryaginThomCollapseMap_homotopicRel`,
  {forward}`TauCeti.IsFramedTube.pontryaginThomSphereMap_homotopicRel`: tubes whose transition
  derivative is homotopic to the identity have collapses homotopic relative to the points outside
  both tubes.

## References

* J. W. Milnor, _Topology from the Differentiable Viewpoint_, University Press of Virginia,
  1965, §7.
* M. W. Hirsch, _Differential Topology_, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 4, §5 (uniqueness of tubular neighbourhoods, through the rescaling of an embedding to
  its derivative along the zero section).
-/

public section

open Function Set Topology Metric

namespace TauCeti

variable {S M V : Type*} [TopologicalSpace S] [TopologicalSpace M] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {r : ℝ}

/-! ### Shrinking a tube into a ball -/

/-- *Shrinking a tube into a ball does not change its collapse up to homotopy.* The tube
$`(x, v) \mapsto \tau (x, (1 + \|v\| / r)^{-1} \cdot v)`, the restriction of {lean}`τ` to
$`S \times B(0, r)` reparametrized by a radial homeomorphism $`V \simeq B(0, r)`, has a collapse
homotopic to that of {lean}`τ`, relative to the complement of the image of {lean}`τ`. -/
private theorem pontryaginThomCollapseMap_homotopicRel_comp_radialShrink [CompactSpace S]
    [T2Space M] {τ : S × V → M} (hτ : IsOpenEmbedding τ) (hr : 0 < r) :
    (pontryaginThomCollapseMap hτ).HomotopicRel
      (pontryaginThomCollapseMap (hτ.comp (isOpenEmbedding_prodMap_radialShrink (X := S) hr
        zero_le_one))) (range τ)ᶜ := by
  -- The isotopy `q ↦ (q.1, τ (q.2.1, radialShrink r q.1 q.2.2))` is `(id × τ) ∘ family`, by
  -- unfolding `Prod.map` and `∘`.
  refine (pontryaginThomCollapseMap_homotopicRel _ _
    (τ := fun q ↦ τ (q.2.1, radialShrink r q.1 q.2.2))
    ((IsOpenEmbedding.id.prodMap hτ).comp (isOpenEmbedding_radialShrink_family hr))
    (fun p ↦ by simp) fun p ↦ by simp [Prod.map_apply']).mono
    (compl_subset_compl.2 (range_subset_iff.2 fun _ ↦ mem_range_self _))

/-! ### The derivative of the transition between two tubes -/

/-- The transition from a tube {lean}`τ₁` to a tube {lean}`τ₀` has *fibre derivative {lean}`A` along
the core*: near the core, $`\tau_1 (x, v) = \tau_0 (x', A x v + o(\|v\|))`, uniformly in $`x`.
Explicitly, for every $`\varepsilon > 0` there is $`\delta > 0` such that for $`\|v\| < \delta` the
point $`\tau_1 (x, v)` is $`\tau_0 p` for some $`p` with $`\|p_2 - A x v\| \le \varepsilon \|v\|`.
When the transition $`\tau_0^{-1} \circ \tau_1` is $`C^1` in the fibre direction near the core and
{lean}`S` is compact, this holds with $`A x` the fibre derivative of its normal coordinate at
$`(x, 0)` ({forward}`TauCeti.HasTransitionFDeriv.of_hasFDerivAt`). -/
@[expose] def HasTransitionFDeriv (τ₀ τ₁ : S × V → M) (A : S → V →L[ℝ] V) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x (v : V), ‖v‖ < δ →
    ∃ p : S × V, τ₁ (x, v) = τ₀ p ∧ ‖p.2 - A x v‖ ≤ ε * ‖v‖

omit [TopologicalSpace S] [TopologicalSpace M] in
/-- The transition from a tube to itself has fibre derivative the identity along the core. -/
theorem HasTransitionFDeriv.refl (τ : S × V → M) :
    HasTransitionFDeriv τ τ fun _ ↦ ContinuousLinearMap.id ℝ V :=
  fun _ hε ↦ ⟨1, one_pos, fun x v _ ↦ ⟨(x, v), rfl, by
    rw [ContinuousLinearMap.id_apply, sub_self, norm_zero]
    exact mul_nonneg hε.le (norm_nonneg v)⟩⟩

omit [TopologicalSpace M] in
/-- *Reframing a tube.* The transition from the tube
{lean}`fun ((x, v) : S × V) ↦ τ (x, (A x : V →L[ℝ] V) v)`, reframed by a continuous family {lean}`A`
of linear automorphisms of {lean}`V`, to {lean}`τ` has fibre derivative {lean}`A` along the core. -/
theorem HasTransitionFDeriv.comp_prodUnitsHomeomorph (τ : S × V → M) {A : S → (V →L[ℝ] V)ˣ}
    (hA : Continuous A) :
    HasTransitionFDeriv τ (τ ∘ prodUnitsHomeomorph A hA) fun x ↦ (A x : V →L[ℝ] V) :=
  fun _ hε ↦ ⟨1, one_pos, fun x v _ ↦ ⟨(x, (A x : V →L[ℝ] V) v),
    by rw [comp_apply, prodUnitsHomeomorph_apply], by
      rw [sub_self, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg v)⟩⟩

omit [TopologicalSpace M] in
/-- *A transition that is $`C^1` in the fibre direction has a fibre derivative along the core.*
Suppose that $`\tau_1 (x, v) = \tau_0 (\varphi (x, v))` for $`\|v\| < r`, where {lean}`φ` fixes the
normal coordinate $`0` and its normal coordinate $`w \mapsto \operatorname{pr}_2 \varphi(x, w)` has
derivative $`D(x, w)` at every $`w` of the ball $`B(0, r)`, with {lean}`D` continuous on
$`S \times B(0, r)`. If {lean}`S` is compact, the transition from {lean}`τ₁` to {lean}`τ₀` has fibre
derivative $`x \mapsto D (x, 0)` along the core. -/
theorem HasTransitionFDeriv.of_hasFDerivAt [CompactSpace S] {τ₀ τ₁ : S × V → M}
    {φ : S × V → S × V} {D : S × V → V →L[ℝ] V} (hr : 0 < r)
    (hφ : ∀ x (v : V), ‖v‖ < r → τ₁ (x, v) = τ₀ (φ (x, v))) (hφ0 : ∀ x, (φ (x, 0)).2 = 0)
    (hD : ∀ x (v : V), ‖v‖ < r → HasFDerivAt (fun w ↦ (φ (x, w)).2) (D (x, v)) v)
    (hDc : ContinuousOn D (univ ×ˢ ball 0 r)) :
    HasTransitionFDeriv τ₀ τ₁ fun x ↦ D (x, 0) := by
  intro ε hε
  have h0 (x : S) : (x, (0 : V)) ∈ univ ×ˢ ball (0 : V) r := ⟨trivial, mem_ball_self hr⟩
  -- Near the core, `D` stays within `ε` of its value on the core.
  have hO : IsOpen (univ ×ˢ ball (0 : V) r ∩ (fun p ↦ D p - D (p.1, 0)) ⁻¹' ball 0 ε) :=
    (hDc.sub (hDc.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun p _ ↦ h0 p.1)).isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) isOpen_ball
  obtain ⟨δ, hδ, hδO⟩ := isCompact_univ.exists_pos_forall_norm_lt
    (Q := fun (v : V) (x : S) ↦
      (x, v) ∈ univ ×ˢ ball (0 : V) r ∩ (fun p ↦ D p - D (p.1, 0)) ⁻¹' ball 0 ε)
    fun x _ ↦ (hO.preimage continuous_swap).mem_nhds ⟨h0 x, by simpa using hε⟩
  refine ⟨δ, hδ, fun x v hv ↦ ⟨φ (x, v), hφ x v (mem_ball_zero_iff.1 (hδO hv x trivial).1.2), ?_⟩⟩
  have hball (w : V) (hw : w ∈ ball (0 : V) δ) := hδO (mem_ball_zero_iff.1 hw) x (mem_univ x)
  -- The mean value inequality on the ball `B(0, δ)` bounds the deviation from `D (x, 0)`.
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun w ↦ (φ (x, w)).2) (φ := D (x, 0))
    (fun w hw ↦ (hD x w (mem_ball_zero_iff.1 (hball w hw).1.2)).hasFDerivWithinAt)
    (fun w hw ↦ (mem_ball_zero_iff.1 (hball w hw).2).le) (convex_ball (0 : V) δ)
    (mem_ball_self hδ) (mem_ball_zero_iff.2 hv)
  simpa [hφ0] using this

/-! ### Independence of the tube -/

omit [TopologicalSpace M] in
/-- After shrinking {lean}`τ₁` into a ball, its transition {lean}`g` into {lean}`τ₀` keeps the fibre
derivative {lean}`A` of the transition of {lean}`τ₁` along the core. -/
private theorem exists_norm_transition_sub_le [CompactSpace S] {τ₀ τ₁ : S × V → M}
    (hτ₀ : Injective τ₀) {g : S × V → S × V} (hr : 0 < r)
    (hg : ∀ p, τ₀ (g p) = τ₁ (p.1, radialShrink r 1 p.2)) {A : S → (V →L[ℝ] V)ˣ}
    (hA : Continuous A)
    (hτ : HasTransitionFDeriv τ₀ τ₁ fun x ↦ (A x : V →L[ℝ] V))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x v, ‖v‖ < δ → ‖(g (x, v)).2 - (A x : V →L[ℝ] V) v‖ ≤ ε * ‖v‖ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Units.continuous_val.comp hA).continuousOn
  set K := max C 1
  have hK : 0 < K := lt_max_of_lt_right one_pos
  have hAK (x : S) : ‖(A x : V →L[ℝ] V)‖ ≤ K := (hC x (mem_univ x)).trans (le_max_left _ _)
  obtain ⟨δ₁, hδ₁, h₁⟩ := hτ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε * r / (2 * K)), by positivity, fun x v hv ↦ ?_⟩
  have hvδ₁ : ‖v‖ < δ₁ := hv.trans_le (min_le_left _ _)
  have hvK : ‖v‖ ≤ ε * r / (2 * K) := hv.le.trans (min_le_right _ _)
  obtain ⟨p, hp, hpe⟩ := h₁ x (radialShrink r 1 v)
    ((norm_radialShrink_le hr zero_le_one v).trans_lt hvδ₁)
  rw [show g (x, v) = p from hτ₀ ((hg _).trans hp)]
  have hlin : ‖(A x : V →L[ℝ] V) (radialShrink r 1 v) - (A x : V →L[ℝ] V) v‖ ≤
      ε / 2 * ‖v‖ := by
    rw [← map_sub]
    calc _ ≤ K * (1 * ‖v‖ ^ 2 / r) := ((A x : V →L[ℝ] V).le_opNorm _).trans
          (mul_le_mul (hAK x) (norm_radialShrink_sub_le hr zero_le_one v) (norm_nonneg _) hK.le)
      _ = K / r * ‖v‖ * ‖v‖ := by ring
      _ ≤ K / r * (ε * r / (2 * K)) * ‖v‖ := by gcongr
      _ = ε / 2 * ‖v‖ := by field_simp
  calc ‖p.2 - (A x : V →L[ℝ] V) v‖
      ≤ ‖p.2 - (A x : V →L[ℝ] V) (radialShrink r 1 v)‖ +
        ‖(A x : V →L[ℝ] V) (radialShrink r 1 v) - (A x : V →L[ℝ] V) v‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε / 2 * ‖v‖ + ε / 2 * ‖v‖ :=
        add_le_add (hpe.trans (by gcongr; exact norm_radialShrink_le hr zero_le_one v)) hlin
    _ = ε * ‖v‖ := by ring

/-- *The collapse of a framed tube is the collapse of another one, reframed by the derivative of the
transition.* Let {lean}`τ₀` and {lean}`τ₁` be framed tubes around the same map $`f : S \to M`, with
compact {lean}`S` and Hausdorff {lean}`M`. Suppose that near the core {lean}`τ₁` reads in {lean}`τ₀`
as $`\tau_1 (x, v) = \tau_0 (x', A x v + o(\|v\|))`, uniformly in $`x`, for a continuous family
{lean}`A` of linear automorphisms of {lean}`V`: the transition from {lean}`τ₁` to {lean}`τ₀` has
fibre derivative {lean}`A` along the core. Then the collapse of {lean}`τ₁` is homotopic to that of
the tube $`(x, v) \mapsto \tau_0 (x, A x v)`, relative to the points outside both tubes. -/
theorem IsFramedTube.pontryaginThomCollapseMap_homotopicRel_comp_prodUnitsHomeomorph
    [CompactSpace S] [T2Space M] {f : S → M} {τ₀ τ₁ : S × V → M} (h₁ : IsFramedTube f τ₁)
    (h₀ : IsFramedTube f τ₀) {A : S → (V →L[ℝ] V)ˣ} (hA : Continuous A)
    (hτ : HasTransitionFDeriv τ₀ τ₁ fun x ↦ (A x : V →L[ℝ] V)) :
    (pontryaginThomCollapseMap h₁.isOpenEmbedding).HomotopicRel
      (pontryaginThomCollapseMap
        (h₀.isOpenEmbedding.comp (prodUnitsHomeomorph A hA).isOpenEmbedding))
      (range τ₀ ∪ range τ₁)ᶜ := by
  -- First shrink `τ₁` into the domain of `τ₀`, along a radial compression `ρ` onto `B(0, r)`.
  obtain ⟨r, hr, hτr⟩ := hτ 1 one_pos
  have hρ := isOpenEmbedding_prodMap_radialShrink (X := S) (V := V) hr zero_le_one
  refine ((pontryaginThomCollapseMap_homotopicRel_comp_radialShrink h₁.isOpenEmbedding hr).mono
    (compl_subset_compl.2 subset_union_right)).trans ?_
  have hmem (p : S × V) : τ₁ (p.1, radialShrink r 1 p.2) ∈ range τ₀ := by
    obtain ⟨q, hq, -⟩ := hτr p.1 _ (by simpa using mul_norm_radialShrink_lt hr zero_le_one p.2)
    exact ⟨q, hq.symm⟩
  -- Then `τ₁ ∘ ρ = τ₀ ∘ g` for the transition `g`, an open embedding of `S × V`.
  set g : S × V → S × V := fun p ↦ (hmem p).choose
  have hτ₀g (p : S × V) : τ₀ (g p) = τ₁ (p.1, radialShrink r 1 p.2) := (hmem p).choose_spec
  have hg : IsOpenEmbedding g := (IsOpenEmbedding.of_comp_iff g h₀.isOpenEmbedding).1 <| by
    convert h₁.isOpenEmbedding.comp hρ using 1
    exact funext hτ₀g
  have hg0 (x : S) : g (x, 0) = (x, 0) :=
    h₀.isOpenEmbedding.injective (by simp [hτ₀g, h₀.apply_zero, h₁.apply_zero])
  -- The Alexander isotopy deforms `τ₀ ∘ g` into the reframed tube `τ₀ ∘ (id × A)`. As a map
  -- `q ↦ (q.1, τ₀ (zeroSectionRescale g A q))` it is `(id × τ₀) ∘ (q ↦ (q.1, …))`, by unfolding
  -- `Prod.map` and `∘`. Its tubes all lie in the image of `τ₀`.
  refine ((pontryaginThomCollapseMap_homotopicRel _ _
    (τ := fun q ↦ τ₀ (zeroSectionRescale g (fun x ↦ (A x : V →L[ℝ] V)) q))
    ((IsOpenEmbedding.id.prodMap h₀.isOpenEmbedding).comp (isOpenEmbedding_zeroSectionRescale hg
      hg0 hA (exists_norm_transition_sub_le h₀.isOpenEmbedding.injective hr hτ₀g hA hτ)))
    (fun p ↦ ?_) fun p ↦ ?_).mono (compl_subset_compl.2 <| (range_subset_iff.2 fun _ ↦
      mem_range_self _).trans subset_union_left)).symm
  · simp
  · simp [hτ₀g, Prod.map_apply']

/-- *Based independence of the Pontryagin–Thom collapse from the tube.* Let {lean}`τ₀` and
{lean}`τ₁` be framed tubes around the same map $`f : S \to M`, with compact {lean}`S` and Hausdorff
{lean}`M`, such that near the core $`\tau_1 (x, v) = \tau_0 (x', B (0, x) v + o(\|v\|))` uniformly
in $`x`, for a homotopy {lean}`B` through linear automorphisms of {lean}`V` ending at the identity.
Then their Pontryagin–Thom collapses are homotopic relative to the points outside both tubes, which
stay at $`\infty` throughout; for a base point of {lean}`M` outside both tubes this is a based
homotopy. -/
theorem IsFramedTube.pontryaginThomCollapseMap_homotopicRel [CompactSpace S] [T2Space M]
    {f : S → M} {τ₀ τ₁ : S × V → M} (h₁ : IsFramedTube f τ₁) (h₀ : IsFramedTube f τ₀)
    {B : unitInterval × S → (V →L[ℝ] V)ˣ} (hB : Continuous B)
    (hτ : HasTransitionFDeriv τ₀ τ₁ fun x ↦ (B (0, x) : V →L[ℝ] V)) (hB₁ : ∀ x, B (1, x) = 1) :
    (pontryaginThomCollapseMap h₁.isOpenEmbedding).HomotopicRel
      (pontryaginThomCollapseMap h₀.isOpenEmbedding) (range τ₀ ∪ range τ₁)ᶜ := by
  have e₁ : pontryaginThomCollapseMap (h₀.isOpenEmbedding.comp (prodUnitsHomeomorph
      (fun x ↦ B (1, x)) (hB.comp (Continuous.prodMk_right 1))).isOpenEmbedding) =
      pontryaginThomCollapseMap h₀.isOpenEmbedding := by
    ext m
    simp only [hB₁, coe_pontryaginThomCollapseMap]
    congr 1
    funext p
    simp
  rw [← e₁]
  exact (h₁.pontryaginThomCollapseMap_homotopicRel_comp_prodUnitsHomeomorph h₀
    (hB.comp (Continuous.prodMk_right 0)) hτ).trans
    ((pontryaginThomCollapseMap_comp_prodUnitsHomeomorph_homotopicRel h₀.isOpenEmbedding hB).mono
      (compl_subset_compl.2 subset_union_left))

/-- *Based independence of the collapse onto the sphere from the tube.* For $`V = \mathbb{R}^k`, two
framed tubes around the same map whose transition has fibre derivative $`B (0, \cdot)` along the
core, for a homotopy {lean}`B` through linear automorphisms ending at the identity, have collapses
onto $`S^k` homotopic relative to the points outside both tubes, which stay at the basepoint
{lean}`s₀`. -/
theorem IsFramedTube.pontryaginThomSphereMap_homotopicRel {k : ℕ} [CompactSpace S] [T2Space M]
    {f : S → M} {τ₀ τ₁ : S × (Fin k → ℝ) → M} (h₁ : IsFramedTube f τ₁) (h₀ : IsFramedTube f τ₀)
    {B : unitInterval × S → ((Fin k → ℝ) →L[ℝ] (Fin k → ℝ))ˣ} (hB : Continuous B)
    (hτ : HasTransitionFDeriv τ₀ τ₁ fun x ↦ (B (0, x) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)))
    (hB₁ : ∀ x, B (1, x) = 1)
    (s₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    (pontryaginThomSphereMap h₁.isOpenEmbedding s₀).HomotopicRel
      (pontryaginThomSphereMap h₀.isOpenEmbedding s₀) (range τ₀ ∪ range τ₁)ᶜ := by
  rw [pontryaginThomSphereMap_eq_comp, pontryaginThomSphereMap_eq_comp]
  exact (h₁.pontryaginThomCollapseMap_homotopicRel h₀ hB hτ hB₁).comp_continuousMap _

end TauCeti
