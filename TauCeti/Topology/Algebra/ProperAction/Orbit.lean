/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.NhdsSet
public import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.GroupTheory.GroupAction.Free
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit maps of proper actions

Let a topological group $`G` act properly on a topological space $`X`, in the sense of Mathlib's
{name}`ProperSMul`: the map $`(g, y) \mapsto (g \cdot y, y)` is proper. Restricting this map to
$`G \times \{x\}` shows that the *orbit map* $`g \mapsto g \cdot x` is itself proper
({forward}`ProperSMul.isProperMap_smul_const`). Consequently:

* the stabilizer $`G_x`, the fibre of the orbit map over $`x`, is compact
  ({forward}`ProperSMul.isCompact_stabilizer`);
* every orbit, the range of the orbit map, is closed ({forward}`ProperSMul.isClosed_orbit`);
* where the stabilizer is trivial, the orbit map is injective, hence a closed embedding of $`G`
  onto the orbit ({forward}`ProperSMul.isClosedEmbedding_smul_const`);
* more generally, the orbit map descends to a closed embedding $`[g] \mapsto g \cdot x` of the coset
  space $`G / G_x` onto the orbit ({forward}`ProperSMul.isClosedEmbedding_ofQuotientStabilizer`);
* the elements moving a small neighbourhood $`W` of $`x` to meet itself shrink into any
  neighbourhood of the stabilizer, and every such set is a neighbourhood of the stabilizer
  ({forward}`ProperSMul.mem_nhdsSet_stabilizer_iff`). This uses that
  $`(g, y) \mapsto (g \cdot y, y)` is closed. In particular, they lie in $`G_x \cdot U` for any
  neighbourhood $`U` of $`1` ({forward}`ProperSMul.exists_mem_nhds_subset_stabilizer_mul`).
* on a weakly locally compact space, if the support of $`\beta` meets the preimage of every compact
  set of orbits in a compact set, then near each point $`x_0` the functions
  $`a \mapsto \beta (a \cdot x)` all vanish outside one compact set of $`G`
  ({forward}`ProperSMul.exists_isCompact_eventually_forall_notMem_eq_zero`). This is what makes
  averages $`x \mapsto \int \beta(a \cdot x) \cdot \varphi(a \cdot x) \, da` along the orbits of a
  proper action depend smoothly on $`x`.

No separation axiom on $`G` or $`X` is needed. These are the topological ingredients of the facts
that orbits of proper smooth actions are closed embedded submanifolds and that the stabilizers of
proper actions are compact, used in the proof of the quotient manifold theorem.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Springer, 2013, Proposition 21.7
  (orbits of proper actions) and Theorem 21.10 (the quotient manifold theorem).
* E. Meinrenken, _Group actions on manifolds_, lecture notes, University of Toronto, 2003,
  Section 1.6 (proper actions).
-/

public section

open Set Filter Topology
open scoped Pointwise

namespace ProperSMul

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [ProperSMul G X]

/-- *Orbit maps of proper actions are proper.* For a proper action of {lean}`G` on {lean}`X`, the
orbit map $`g \mapsto g \cdot x` of any point is a proper map. It is the restriction of the proper
map $`(g, y) \mapsto (g \cdot y, y)` to $`G \times \{x\}`, followed by the proper projection
$`X \times \{x\} \to X`.
-/
@[to_additive /-- *Orbit maps of proper actions are proper.* For a proper additive action of
{lean}`G` on {lean}`X`, the orbit map $`g \mapsto g +_{v} x` of any point is a proper map. -/]
theorem isProperMap_smul_const (x : X) : IsProperMap fun g : G ↦ g • x := by
  exact (isProperMap_fst_of_compactSpace.comp ProperSMul.isProperMap_smul_pair_set).comp
    (Homeomorph.prodUnique G ({x} : Set X)).symm.isProperMap

/-- *Stabilizers of proper actions are compact.* The stabilizer of {lean}`x` is the fibre over
{lean}`x` of the proper orbit map $`g \mapsto g \cdot x`. -/
@[to_additive /-- *Stabilizers of proper actions are compact.* The stabilizer of {lean}`x` is the
fibre over {lean}`x` of the proper orbit map $`g \mapsto g +_{v} x`. -/]
theorem isCompact_stabilizer (x : X) : IsCompact (MulAction.stabilizer G x : Set G) :=
  (isProperMap_smul_const x).isCompact_preimage isCompact_singleton

/-- *Orbits of proper actions are closed*, as ranges of the proper orbit maps. -/
@[to_additive /-- *Orbits of proper actions are closed*, as ranges of the proper orbit maps. -/]
theorem isClosed_orbit (x : X) : IsClosed (MulAction.orbit G x) :=
  (isProperMap_smul_const x).isClosed_range

/-- *Free orbits of proper actions are closed embeddings.* Where the stabilizer of {lean}`x` is
trivial, the orbit map $`g \mapsto g \cdot x` of a proper action is a closed embedding of {lean}`G`
onto the orbit of {lean}`x`. -/
@[to_additive /-- *Free orbits of proper actions are closed embeddings.* Where the stabilizer of
{lean}`x` is trivial, the orbit map $`g \mapsto g +_{v} x` of a proper additive action is a closed
embedding of {lean}`G` onto the orbit of {lean}`x`. -/]
theorem isClosedEmbedding_smul_const {x : X} (hx : MulAction.stabilizer G x = ⊥) :
    IsClosedEmbedding fun g : G ↦ g • x :=
  .of_continuous_injective_isClosedMap (isProperMap_smul_const x).continuous
    (MulAction.smul_left_injective_of_stabilizer_eq_bot hx) (isProperMap_smul_const x).isClosedMap

/-- *Orbit maps of proper actions are proper on $`G / G_x`.* For a proper action, the map
$`[g] \mapsto g \cdot x` ({lean}`MulAction.ofQuotientStabilizer G x`) out of the coset space
$`G / G_x` is proper: its composite with the projection $`G \to G / G_x` is the proper orbit map
$`g \mapsto g \cdot x`. -/
@[to_additive /-- *Orbit maps of proper actions are proper on $`G / G_x`.* For a proper additive
action, the map $`[g] \mapsto g +_{v} x` out of the coset space $`G / G_x` is proper. -/]
theorem isProperMap_ofQuotientStabilizer (x : X) :
    IsProperMap (MulAction.ofQuotientStabilizer G x) :=
  isProperMap_of_comp_of_surj QuotientGroup.continuous_mk
    (continuous_quot_lift _ (isProperMap_smul_const x).continuous) (isProperMap_smul_const x)
    QuotientGroup.mk_surjective

/-- *Orbits of proper actions are homeomorphic to $`G / G_x`.* For a proper action, the map
$`[g] \mapsto g \cdot x` is a closed embedding of the coset space $`G / G_x` onto the orbit of
{lean}`x`. -/
@[to_additive /-- *Orbits of proper actions are homeomorphic to $`G / G_x`.* For a proper additive
action, the map $`[g] \mapsto g +_{v} x` is a closed embedding of the coset space $`G / G_x` onto
the orbit of {lean}`x`. -/]
theorem isClosedEmbedding_ofQuotientStabilizer (x : X) :
    IsClosedEmbedding (MulAction.ofQuotientStabilizer G x) :=
  .of_continuous_injective_isClosedMap (isProperMap_ofQuotientStabilizer x).continuous
    (MulAction.injective_ofQuotientStabilizer G x) (isProperMap_ofQuotientStabilizer x).isClosedMap

/-- *Elements moving a small neighbourhood to meet itself lie near the stabilizer.* For a proper
action, a set $`V \subseteq G` is a neighbourhood of the stabilizer of {lean}`x` iff it contains
every element moving some neighbourhood $`W` of {lean}`x` to meet itself. -/
@[to_additive /-- *Elements moving a small neighbourhood to meet itself lie near the stabilizer.*
For a proper additive action, a set $`V \subseteq G` is a neighbourhood of the stabilizer of
{lean}`x` iff it contains every element moving some neighbourhood $`W` of {lean}`x` to meet itself.
-/]
theorem mem_nhdsSet_stabilizer_iff {x : X} {V : Set G} :
    V ∈ 𝓝ˢ (MulAction.stabilizer G x : Set G) ↔
      ∃ W ∈ 𝓝 x, {g : G | (g • W ∩ W).Nonempty} ⊆ V := by
  constructor
  · intro hV
    -- `(g, y) ↦ (g • y, y)` is closed and its fibre over `(x, x)` is `stabilizer G x × {x}`, on
    -- a neighbourhood of which the first coordinate lies in `V`; so the same holds on nearby
    -- fibres.
    have hfib := (ProperSMul.isProperMap_smul_pair (G := G) (X := X)).isClosedMap
      |>.eventually_nhds_fiber (p := fun q : G × X ↦ q.1 ∈ V) (x, x) fun ⟨g, y⟩ hq ↦ by
        obtain ⟨hgx, rfl⟩ := Prod.ext_iff.mp hq
        exact continuous_fst.continuousAt.preimage_mem_nhds
          (mem_nhdsSet_iff_forall.mp hV g (MulAction.mem_stabilizer_iff.mpr hgx))
    obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.mp hfib
    exact ⟨W₁ ∩ W₂, inter_mem hW₁ hW₂, fun g ⟨_, ⟨y, hy, rfl⟩, hgy⟩ ↦
      hW ⟨hgy.1, hy.2⟩ (g, y) rfl⟩
  · rintro ⟨W, hW, hWV⟩
    -- The elements carrying `x` into the interior of `W` form an open set containing the
    -- stabilizer, and each of them moves `W` to meet itself at `x`.
    refine mem_nhdsSet_iff_exists.mpr ⟨(· • x) ⁻¹' interior W,
      isOpen_interior.preimage (continuous_id.smul continuous_const), fun g hg ↦ ?_,
      fun g hg ↦ hWV ⟨g • x, smul_mem_smul_set (mem_of_mem_nhds hW), interior_subset hg⟩⟩
    rw [mem_preimage, MulAction.mem_stabilizer_iff.mp hg]
    exact mem_interior_iff_mem_nhds.mpr hW

/-- *Elements moving a small neighbourhood to meet itself lie near the stabilizer.* For a proper
action and a neighbourhood {lean}`U` of $`1`, every element moving some neighbourhood $`W` of
{lean}`x` to meet itself lies in $`G_x \cdot U`, as $`G_x \cdot U` is a neighbourhood of the
stabilizer $`G_x`. -/
@[to_additive /-- *Elements moving a small neighbourhood to meet itself lie near the stabilizer.*
For a proper additive action and a neighbourhood {lean}`U` of $`0`, every element moving some
neighbourhood $`W` of {lean}`x` to meet itself lies in $`G_x + U`. -/]
theorem exists_mem_nhds_subset_stabilizer_mul [ContinuousConstSMul G G] {x : X} {U : Set G}
    (hU : U ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 x, {g : G | (g • W ∩ W).Nonempty} ⊆ (MulAction.stabilizer G x : Set G) * U :=
  mem_nhdsSet_stabilizer_iff.mp <| mem_nhdsSet_iff_forall.mpr fun _ hg ↦
    mem_of_superset (smul_mem_nhds_self.mpr hU) (smul_set_subset_mul hg)

/-- *Orbitwise compactly supported functions vanish off one compact set near each point.* On a
weakly locally compact space with a proper action, if the support of {lean}`β` meets the preimage of
every compact set of orbits in a compact set, then near each point {lean}`x₀` the functions
$`a \mapsto \beta (a \cdot x)` all vanish outside one compact set of {lean}`G`. -/
@[to_additive /-- *Orbitwise compactly supported functions vanish off one compact set near each
point.* On a weakly locally compact space with a proper additive action, if the support of {lean}`β`
meets the preimage of every compact set of orbits in a compact set, then near each point {lean}`x₀`
the functions $`a \mapsto \beta(a +_{v} x)` all vanish outside one compact set of {lean}`G`. -/]
theorem exists_isCompact_eventually_forall_notMem_eq_zero [WeaklyLocallyCompactSpace X]
    {R : Type*} [Zero R] {β : X → R}
    (hβ : ∀ ⦃L : Set (MulAction.orbitRel.Quotient G X)⦄, IsCompact L →
      IsCompact (tsupport β ∩ Quotient.mk (MulAction.orbitRel G X) ⁻¹' L)) (x₀ : X) :
    ∃ K : Set G, IsCompact K ∧ ∀ᶠ x in 𝓝 x₀, ∀ a ∉ K, β (a • x) = 0 := by
  let π := Quotient.mk (MulAction.orbitRel G X)
  obtain ⟨U, hUc, hU⟩ := exists_compact_mem_nhds x₀
  -- A translate `a • x` with `x ∈ U` and `β (a • x) ≠ 0` lies in `a • U` and in the compact part
  -- of the support of `β` over `π '' U`, so `a` lies in a compact set by properness.
  refine ⟨{a : G | (a • U ∩ (tsupport β ∩ π ⁻¹' (π '' U))).Nonempty},
    ProperSMul.isCompact_setOfPred_inter_nonempty hUc
      (hβ (hUc.image continuous_quotient_mk')), ?_⟩
  filter_upwards [hU] with x hx a ha
  by_contra hne
  exact ha ⟨a • x, smul_mem_smul_set hx, subset_tsupport _ hne, x, hx,
    (Quotient.sound ⟨a, rfl⟩ : π (a • x) = π x).symm⟩

end ProperSMul
