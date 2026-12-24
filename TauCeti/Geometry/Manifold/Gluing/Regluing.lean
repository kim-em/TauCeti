/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.Gluing.PartialDiffeomorph
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.MetricSpace.SublevelImage
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutting out a closed set and regluing

Let $`M` be a manifold containing a manifold $`Y` through a map $`\iota : Y \to M`, a local
diffeomorphism injective on an open subset $`U` of $`Y`, and let $`C \subseteq M` be a closed set
which $`\iota` maps $`U` away from; typically $`\iota` is an open embedding and $`C` is the image of
$`Y \setminus U`. Let $`Q` be a manifold containing an open subset $`V` diffeomorphic to $`U` by
$`G : V \simeq U`. _Regluing_ $`Q` into $`M` along $`G` means removing $`C` from $`M` and gluing in
$`Q` by identifying each $`q \in V` with $`\iota(G(q))`. This is the gluing of $`M \setminus C` and
$`Q` along the partial diffeomorphism {forward}`TauCeti.regluingPartialDiffeomorph`,
$`q \mapsto \iota(G(q))` with source $`V` ({forward}`TauCeti.regluingPartialDiffeomorph_source`,
{forward}`TauCeti.coe_regluingPartialDiffeomorph_apply`): the lift
{name}`PartialDiffeomorph.liftOpens` of $`G` to $`Q \rightharpoonup Y`, followed by $`\iota` on
$`U`. By {name}`PartialDiffeomorph.isManifold_glueData` the glued space is a $`C^n` manifold for the
glued atlas, and the canonical maps of $`M \setminus C` and of $`Q` into it are $`C^n` local
diffeomorphisms; for $`\mathbb{k} = \mathbb{C}` and $`n = \omega` it is a complex manifold. The
logarithmic transforms of Kodaira are of this kind: $`C` is a fibre of a family of tori in $`M`, and
$`Q` a cyclic quotient with the same punctured neighbourhood.

The glued space need not be Hausdorff, even when $`M` and $`Q` are: a point of $`Q \setminus V` and
a point of $`M \setminus C` must not be limits of the same identified pairs. A radius function rules
this out ({forward}`TauCeti.isClosed_graphOn_regluingPartialDiffeomorph`,
{forward}`TauCeti.t2Space_glueData_regluingPartialDiffeomorph`). Suppose $`p : Y \to B` and
$`p_Q : Q \to B` are continuous maps to a metric space with $`p \circ G = p_Q`, that $`p_Q` takes
the value $`b_0` off $`V`, that $`\iota` sends the zeros $`p^{-1}(b_0)` into $`C`, and that some
closed sublevel $`\{\operatorname{dist}(p(y), b_0) \le \varepsilon\}` is compact. Then points of
$`Q` near $`Q \setminus V` are identified only with points of $`M` near the compact set
$`\iota(p^{-1}(b_0)) \subseteq C`, which lies outside $`M \setminus C`, and the glued space is
Hausdorff when $`M` and $`Q` are. For a family of tori over a disc, $`p` is the projection to the
disc, $`b_0 = 0`, and the compactness of the sublevels is the properness of the projection.

## Main definitions

* {forward}`TauCeti.regluingPartialDiffeomorph`: the partial diffeomorphism $`q \mapsto \iota(G(q))`
  from $`Q` to $`M \setminus C`, with source $`V`; its glue data glue $`Q` into $`M \setminus C`.

## Main results

* {forward}`TauCeti.regluingPartialDiffeomorph_source`,
  {forward}`TauCeti.regluingPartialDiffeomorph_target`,
  {forward}`TauCeti.coe_regluingPartialDiffeomorph_apply`,
  {forward}`TauCeti.coe_regluingPartialDiffeomorph_symm_apply`: its source $`V`, its target
  $`\iota(U)`, its values and those of its inverse.
* {forward}`TauCeti.isClosed_graphOn_regluingPartialDiffeomorph`: its graph is closed, under a
  radius function with a compact sublevel.
* {forward}`TauCeti.t2Space_glueData_regluingPartialDiffeomorph`: the reglued manifold is then
  Hausdorff.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, _Compact Complex Surfaces_, second
  edition, Springer (2004), Chapter V, section _Logarithmic transformations_, for the regluing
  of a cyclic quotient along a punctured neighbourhood of a fibre.
-/

public section

open Set Function TopologicalSpace Metric Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M Q : Type u} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace Q] [ChartedSpace H Q]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {ι : Y → M} {U : Opens Y} {V : Opens Q} [Nonempty V]

/-- *Regluing a manifold {lean}`Q` into $`M \setminus C`.* Let $`\iota : Y \to M` be a $`C^n` local
diffeomorphism injective on the open subset {lean}`U` of {lean}`Y`, let {lean}`C` be a closed subset
of {lean}`M` missed by $`\iota(U)`, and let $`G : V \simeq U` be a $`C^n` diffeomorphism from a
nonempty open subset {lean}`V` of {lean}`Q`. This is the partial diffeomorphism
$`q \mapsto \iota(G(q))` from {lean}`Q` to $`M \setminus C`, with source {lean}`V` and target
$`\iota(U)`. Gluing along it ({name}`OpenPartialHomeomorph.glueData` of its underlying open partial
homeomorphism) removes {lean}`C` from {lean}`M` and glues in {lean}`Q`, each $`q \in V` identified
with $`\iota(G(q))`. -/
noncomputable def regluingPartialDiffeomorph (hι : IsLocalDiffeomorphOn I I n ι U)
    (hιinj : InjOn ι U) (G : V ≃ₘ^n⟮I, I⟯ U) (C : Closeds M) (hUC : ∀ y ∈ U, ι y ∉ C) :
    PartialDiffeomorph I I Q C.compl n :=
  haveI : Nonempty U := ⟨G (Classical.arbitrary V)⟩
  haveI : Nonempty Y := ⟨(Classical.arbitrary U : Y)⟩
  haveI : Nonempty C.compl :=
    ⟨⟨ι (Classical.arbitrary U), hUC _ (Classical.arbitrary U).property⟩⟩
  ((G.toPartialDiffeomorph.liftOpens inferInstance).trans
    (hι.partialDiffeomorphOfInjOn U.isOpen hιinj)).trans
      (PartialDiffeomorph.subtypeVal I n C.compl inferInstance).symm

variable (hι : IsLocalDiffeomorphOn I I n ι U) (hιinj : InjOn ι U) (G : V ≃ₘ^n⟮I, I⟯ U)
  (C : Closeds M) (hUC : ∀ y ∈ U, ι y ∉ C)

/-- The regluing map sends a point {lean}`q` of {lean}`V` to {lean}`ι (G q)`. -/
@[simp]
theorem coe_regluingPartialDiffeomorph_apply (q : V) :
    (regluingPartialDiffeomorph hι hιinj G C hUC q : M) = ι (G q) := by
  have : Nonempty Y := ⟨(G q : Y)⟩
  simp only [regluingPartialDiffeomorph, PartialDiffeomorph.coe_trans, comp_apply,
    PartialDiffeomorph.liftOpens_apply_coe, IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn,
    Diffeomorph.coe_toPartialDiffeomorph, PartialDiffeomorph.symm_toPartialEquiv]
  exact congrArg Subtype.val
    (PartialDiffeomorph.subtypeVal_symm_apply C.compl _ (hUC _ (G q).property))

/-- The regluing map is defined exactly on {lean}`V`. -/
@[simp]
theorem regluingPartialDiffeomorph_source :
    (regluingPartialDiffeomorph hι hιinj G C hUC).source = V := by
  ext q
  rw [regluingPartialDiffeomorph, PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source,
    PartialDiffeomorph.liftOpens_source]
  refine ⟨fun ⟨⟨⟨q', _, hq'⟩, _⟩, _⟩ ↦ hq' ▸ q'.property, fun hq ↦ ?_⟩
  lift q to V using hq
  have : Nonempty Y := ⟨(G q : Y)⟩
  -- The lift of `G` sends `q` to `G q`, which lies in `U` and which `ι` sends off `C`.
  refine ⟨⟨mem_image_of_mem _ ?_, ?_⟩, ?_⟩
  · rw [Diffeomorph.toPartialDiffeomorph_toPartialEquiv, Equiv.toPartialEquiv_source]
    exact mem_univ q
  · rw [mem_preimage, PartialDiffeomorph.liftOpens_apply_coe,
      IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
    exact (G.toPartialDiffeomorph q).property
  · simpa [PartialDiffeomorph.liftOpens_apply_coe,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn, PartialDiffeomorph.subtypeVal_target]
      using hUC _ (G.toPartialDiffeomorph q).property

/-- The regluing map takes values exactly in $`\iota(U)`. -/
@[simp]
theorem regluingPartialDiffeomorph_target :
    (regluingPartialDiffeomorph hι hιinj G C hUC).target = Subtype.val ⁻¹' (ι '' U) := by
  rw [← (regluingPartialDiffeomorph hι hιinj G C hUC).toPartialEquiv.image_source_eq_target]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [regluingPartialDiffeomorph_source] at hq
    exact ⟨G ⟨q, hq⟩, (G ⟨q, hq⟩).property,
      (coe_regluingPartialDiffeomorph_apply hι hιinj G C hUC ⟨q, hq⟩).symm⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨G.symm ⟨y, hy⟩, by simp, Subtype.ext ?_⟩
    rw [← hyx]
    exact (coe_regluingPartialDiffeomorph_apply hι hιinj G C hUC _).trans (by simp)

/-- On $`\iota(U)`, the inverse of the regluing map is the inverse of {lean}`G`: it sends
{lean}`ι y`, for $`y \in U`, to $`G^{-1} y`. -/
@[simp]
theorem coe_regluingPartialDiffeomorph_symm_apply {y : Y} (hy : y ∈ U) :
    ((regluingPartialDiffeomorph hι hιinj G C hUC).toPartialEquiv.symm ⟨ι y, hUC y hy⟩ : Q) =
      G.symm ⟨y, hy⟩ := by
  set e := regluingPartialDiffeomorph hι hιinj G C hUC
  have hq : (G.symm ⟨y, hy⟩ : Q) ∈ e.source := by
    rw [regluingPartialDiffeomorph_source]
    exact (G.symm ⟨y, hy⟩).property
  have he : e (G.symm ⟨y, hy⟩) = ⟨ι y, hUC y hy⟩ := Subtype.ext <| by
    rw [coe_regluingPartialDiffeomorph_apply, Diffeomorph.apply_symm_apply]
  rw [← he]
  exact e.left_inv hq

/-- *The regluing map has closed graph.* Let $`p : Y \to B` and $`p_Q : Q \to B` be continuous maps
to a metric space with $`p(G(q)) = p_Q(q)` on {lean}`V`, such that $`p_Q` takes the value {lean}`b₀`
off {lean}`V` and {lean}`ι` sends the zeros of {lean}`p` into {lean}`C`. If {lean}`M` is Hausdorff,
{lean}`ι` is continuous, and some closed sublevel
$`\{\operatorname{dist}(p(y), b_0) \le \varepsilon\}`, $`\varepsilon > 0`, is compact, then the
graph of the regluing map on its source {lean}`V` is closed in $`Q \times (M \setminus C)`. -/
theorem isClosed_graphOn_regluingPartialDiffeomorph [T2Space M] (hιc : Continuous ι)
    {B : Type*} [MetricSpace B] {b₀ : B} {p : Y → B} (hp : Continuous p) {pQ : Q → B}
    (hpQ : Continuous pQ) (hV : ∀ q ∉ V, pQ q = b₀) (hG : ∀ q : V, p (G q) = pQ q)
    (hYC : ∀ y, p y = b₀ → ι y ∈ C) {ε : ℝ} (hε : 0 < ε)
    (hK : IsCompact (p ⁻¹' closedBall b₀ ε)) :
    IsClosed ((regluingPartialDiffeomorph hι hιinj G C hUC).source.graphOn
      (regluingPartialDiffeomorph hι hιinj G C hUC)) := by
  set e := regluingPartialDiffeomorph hι hιinj G C hUC
  have hsrc : e.source = V := regluingPartialDiffeomorph_source hι hιinj G C hUC
  have he : ∀ q (hq : q ∈ V), (e q : M) = ι (G ⟨q, hq⟩) := fun q hq ↦
    coe_regluingPartialDiffeomorph_apply hι hιinj G C hUC ⟨q, hq⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨q, x⟩ hqx
  simp only [mem_compl_iff, mem_graphOn, hsrc, SetLike.mem_coe, not_and] at hqx
  by_cases hq : q ∈ V
  · -- Over `V`, separate `x` from `e q` and use the continuity of `e` on its open source.
    obtain ⟨W₁, W₂, hW₁, hW₂, hqW₁, hxW₂, hW⟩ := t2_separation (hqx hq)
    have hcont : ContinuousAt e q := e.contMDiffOn.continuousOn.continuousAt
      (e.open_source.mem_nhds (by rwa [hsrc]))
    filter_upwards [prod_mem_nhds (hcont.preimage_mem_nhds (hW₁.mem_nhds hqW₁))
      (hW₂.mem_nhds hxW₂)]
    rintro ⟨q', x'⟩ ⟨hq'W₁, hx'W₂⟩ hgraph
    rw [mem_graphOn] at hgraph
    exact disjoint_left.1 hW (hgraph.2 ▸ hq'W₁) hx'W₂
  · -- Off `V`, `p_Q q = b₀`. Near `q` the identified points of `M` lie in the image of a small
    -- compact sublevel of `p`, which is closed and misses `x`.
    obtain ⟨δ, hδ, hδε, hxδ⟩ := exists_notMem_image_preimage_closedBall hp hιc hYC hε hK x.property
    have hKδ : IsClosed (ι '' (p ⁻¹' closedBall b₀ δ)) :=
      ((hK.of_isClosed_subset (isClosed_closedBall.preimage hp)
        (preimage_mono (closedBall_subset_closedBall hδε))).image hιc).isClosed
    have hqδ : pQ q ∈ ball b₀ δ := by rw [hV q hq]; exact mem_ball_self hδ
    filter_upwards [prod_mem_nhds ((isOpen_ball.preimage hpQ).mem_nhds hqδ)
      ((hKδ.isOpen_compl.preimage continuous_subtypeVal).mem_nhds hxδ)]
    rintro ⟨q', x'⟩ ⟨hq', hx'⟩ hgraph
    rw [mem_graphOn, hsrc] at hgraph
    obtain ⟨hq'V, hex⟩ := hgraph
    refine hx' ⟨G ⟨q', hq'V⟩, ?_, by rw [← he q' hq'V, ← hex]⟩
    rw [mem_preimage, mem_closedBall, hG]
    exact (mem_ball.1 hq').le

/-- *The reglued manifold is Hausdorff.* Under the hypotheses of
{name}`TauCeti.isClosed_graphOn_regluingPartialDiffeomorph`, if moreover {lean}`Q` is Hausdorff,
then gluing {lean}`Q` into $`M \setminus C` along the regluing map gives a Hausdorff space. -/
theorem t2Space_glueData_regluingPartialDiffeomorph [T2Space M] [T2Space Q] (hιc : Continuous ι)
    {B : Type*} [MetricSpace B] {b₀ : B} {p : Y → B} (hp : Continuous p) {pQ : Q → B}
    (hpQ : Continuous pQ) (hV : ∀ q ∉ V, pQ q = b₀) (hG : ∀ q : V, p (G q) = pQ q)
    (hYC : ∀ y, p y = b₀ → ι y ∈ C) {ε : ℝ} (hε : 0 < ε)
    (hK : IsCompact (p ⁻¹' closedBall b₀ ε)) :
    T2Space (regluingPartialDiffeomorph hι hιinj G C hUC
      |>.toOpenPartialHomeomorph.glueData.toGlueData.glued) :=
  OpenPartialHomeomorph.t2Space_glueData
    (isClosed_graphOn_regluingPartialDiffeomorph hι hιinj G C hUC hιc hp hpQ hV hG hYC hε hK)

end TauCeti
