/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# Fundamental domains for subgroups by coset tiling

If $`s` is a fundamental domain for a group $`G` acting on $`\alpha`, a subgroup $`H \le G` with
countable coset space has the $`[G : H]`-fold tiling
$`\bigcup_{q \in G / H} \operatorname{out}(q)^{-1} \cdot s` as a
fundamental domain. This is how a fundamental domain for a finite-index subgroup (a
congruence subgroup, say) is manufactured from a fundamental domain of the ambient group;
countability of $`G / H` — automatic at finite index — is what makes the tiling a countable
union.

In the other direction, a set whose translates tile the space with disjoint interiors, overlapping
only along a null frontier, is itself a fundamental domain.

## Main results

* {forward}`MeasureTheory.IsFundamentalDomain.iUnion_smul_of_transversal`: for any family
  $`r : \iota \to G` with $`i \mapsto [r(i)^{-1}]` bijective onto $`G / H`, the tiling
  $`\bigcup_i r(i) \cdot s` is an $`H`-fundamental domain.
* {forward}`MeasureTheory.IsFundamentalDomain.subgroup_iUnion_out_inv_smul`: the special case of
  the canonical representatives, $`\bigcup_{q \in G / H} \operatorname{out}(q)^{-1} \cdot s`.
* {forward}`MeasureTheory.IsFundamentalDomain.smul_of_eq_conjAct_pointwise_smul`: an
  $`H_1`-fundamental domain translates to a $`g H_1 g^{-1}`-fundamental domain under $`g`.
* {forward}`MeasureTheory.isFundamentalDomain_subgroupOf_iff`: a fundamental domain for $`H` as
  a subgroup of $`K` ({name}`Subgroup.subgroupOf`) is the same as one for $`H \sqcap K`, the two
  subgroups being the same elements acting the same way.
* {forward}`MeasureTheory.IsFundamentalDomain.iUnion_mul_smul_of_transversal`: the *double-coset
  tiling*, at an arbitrary transversal — for any $`r : \iota \to \Gamma_2` with
  $`i \mapsto [r(i)^{-1}]` bijective onto $`\Gamma_2 / (\delta^{-1}\Gamma_1\delta \sqcap \Gamma_2)`,
  the translates $`\bigcup_i (\delta \cdot r(i)) \cdot s` tile a fundamental domain for
  $`\Gamma_1 \sqcap \delta\Gamma_2\delta^{-1}`.
* {forward}`MeasureTheory.IsFundamentalDomain.iUnion_mul_out_inv_smul`: the same at the canonical
  {name}`Quotient.out` representatives, $`\bigcup_v (\delta \sigma_v^{-1}) \cdot s` over
  $`\Gamma_2 / (\delta^{-1}\Gamma_1\delta \sqcap \Gamma_2)`. A Hecke operator supplies its own
  representatives rather than {name}`Quotient.out`'s, so it is the transversal form above that
  applies there.
* {forward}`MeasureTheory.IsFundamentalDomain.aedisjoint_smul_of_inv_mul_mem`: translates
  $`g_1 \cdot D`, $`g_2 \cdot D` of an $`H`-fundamental domain are a.e. disjoint whenever
  $`g_1 \ne g_2` and $`g_1^{-1} g_2 \in H` (needing only quasi-measure-preservation of the one
  translation).
* {forward}`MeasureTheory.IsFundamentalDomain.of_disjoint_smul_interior`: a null-measurable set
  with null translated frontiers, whose translates cover almost everything and have pairwise
  disjoint interiors, is a fundamental domain. This is how a closed tile of a tessellation, such
  as a fundamental polygon, becomes a measurable fundamental domain.
* {forward}`MeasureTheory.IsFundamentalDomain.of_existsUnique_div`,
  {forward}`MeasureTheory.IsAddFundamentalDomain.of_existsUnique_sub`: in a commutative group, a
  null-measurable set meeting each coset of the subgroup swept out by a map $`\varphi` exactly
  once, in the form $`a / \varphi(x)` ($`a - \varphi(x)`), is a fundamental domain.
* {forward}`MeasureTheory.IsFundamentalDomain.congr_set`: a set a.e. equal to a fundamental domain
  is one.
* {forward}`MeasureTheory.IsFundamentalDomain.measure_le_of_aedisjoint_smul`: a set a.e. disjoint
  from its nonidentity translates has measure at most that of a fundamental domain.
* {forward}`MeasureTheory.IsFundamentalDomain.setLIntegral_le_of_pairwise_aedisjoint`: the
  integral of an invariant weight over a set with pairwise a.e. disjoint translates is at most its
  integral over a fundamental domain.
* {forward}`MeasureTheory.IsFundamentalDomain.measure_le_of_subset_iUnion_smul`: a fundamental
  domain has measure at most that of any set whose translates cover it.
* {forward}`MeasureTheory.covolume_pos`, {forward}`MeasureTheory.covolume_conjAct_smul`,
  {forward}`MeasureTheory.covolume_eq_card_mul_covolume`: for an invariant measure the covolume is
  positive, invariant under conjugation, and multiplied by the index on passing to a subgroup.
* {forward}`MeasureTheory.covolume_eq_index_mul_covolume`: the same multiplicativity at finite
  index, with the index as a natural number.
* {forward}`MeasureTheory.covolume_le_covolume_of_le`: passing to a subgroup does not decrease the
  covolume.
* {forward}`MeasureTheory.covolume_ne_top_iff_of_le`: a subgroup has finite covolume exactly when
  the larger group does and the index is finite.
* {forward}`Subgroup.Commensurable.relIndex_mul_covolume_eq`: commensurable subgroups
  $`\Gamma`, $`\Delta` have
  $`[\Gamma : \Gamma \cap \Delta] \cdot \operatorname{covol}(\Gamma) = [\Delta : \Gamma \cap \Delta] \cdot \operatorname{covol}(\Delta)`,
  both sides being the covolume of $`\Gamma \cap \Delta`.
* {forward}`Subgroup.Commensurable.exists_rat_covolume_toReal_eq_mul`: so the real covolumes of
  commensurable subgroups are in positive rational ratio.
* {forward}`MeasureTheory.covolume_smul_measure`: for an invariant measure, scaling the measure by
  $`c` scales the covolume by $`c`.

Ported from the [AINTLIB project LeanModularForms][AINTLIB-LeanModularForms],
[projects/LeanModularForms/Modularforms/PeterssonLevelN.lean][AINTLIB-PeterssonLevelN]
(measure-theory section), as a prerequisite for fundamental domains of congruence subgroups.

[AINTLIB-LeanModularForms]: https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms
[AINTLIB-PeterssonLevelN]: https://github.com/CBirkbeck/AINTLIB/blob/main/projects/LeanModularForms/Modularforms/PeterssonLevelN.lean
-/

public section

namespace MeasureTheory

open Measure Set

open scoped ENNReal Pointwise

/-- *Transversal coset tiling of a fundamental domain.* If {lean}`s` is a fundamental domain for a
group {lean}`G` acting on {lean}`α`, $`H \le G` a subgroup, and $`r : \iota \to G` a family such
that $`i \mapsto [r(i)^{-1}]` enumerates the left cosets $`G / H` bijectively, then
{lean}`⋃ i, r i • s` is a fundamental domain for the restricted {lean}`H`-action. The inverses make
{lean}`r` a _right_ transversal: each $`x \in G` factors as $`h \cdot r(i)` with $`h \in H` for
exactly one $`i`.

The index type must be countable ({lean}`[Countable ι]`), so that the tiling is a countable union.
Beyond that, the _only_ measure-theoretic hypothesis is null-measurability of the individual
translates $`r i \cdot s`: measurability and invariance of the whole ambient action are not needed.
{forward (full := MeasureTheory.IsFundamentalDomain.subgroup_iUnion_out_inv_smul)}`subgroup_iUnion_out_inv_smul`
is the convenience form that supplies {lean}`hnull` from {lean}`[MeasurableConstSMul G α]` and
{lean}`[SMulInvariantMeasure G α μ]`. -/
@[to_additive /-- *Transversal coset tiling of a fundamental domain.* If {lean}`s` is a fundamental
domain for an additive group {lean}`G` acting on {lean}`α`, $`H \le G` a subgroup, and
$`r : \iota \to G` a family over a *countable* index type ({lean}`[Countable ι]`) such that
$`i \mapsto [-r(i)]` enumerates the cosets $`G / H` bijectively, then {lean}`⋃ i, r i +ᵥ s` is a
fundamental domain for the restricted {lean}`H`-action. Beyond countability the only
measure-theoretic hypothesis is null-measurability of the individual translates $`r(i) +_v s`. -/]
theorem IsFundamentalDomain.iUnion_smul_of_transversal
    {G α ι : Type*} [Group G] [MeasurableSpace α] [MulAction G α] [Countable ι]
    {μ : Measure α}
    {H : Subgroup G} {s : Set α} (hs : IsFundamentalDomain G s μ)
    {r : ι → G} (hnull : ∀ i, NullMeasurableSet (r i • s) μ)
    (hr : Function.Bijective fun i ↦ (QuotientGroup.mk ((r i)⁻¹) : G ⧸ H)) :
    IsFundamentalDomain H (⋃ i, r i • s) μ := by
  refine ⟨.iUnion hnull, ?_, ?_⟩
  · filter_upwards [hs.ae_covers] with τ ⟨g, hg⟩
    -- `g` lies in the coset of some `(r i)⁻¹`, so `r i * g ∈ H` carries `τ` into `r i • s`
    obtain ⟨i, hi⟩ := hr.surjective g
    refine ⟨⟨r i * g, by simpa using QuotientGroup.eq.1 hi⟩, mem_iUnion.2 ⟨i, ?_⟩⟩
    rw [Submonoid.mk_smul, mul_smul]
    exact smul_mem_smul_set hg
  · intro h₁ h₂ hne
    simp only [Function.onFun, MulAction.subgroup_smul_def, smul_set_iUnion,
      AEDisjoint.iUnion_left_iff, AEDisjoint.iUnion_right_iff, ← mul_smul]
    refine fun i j ↦ hs.aedisjoint fun heq ↦ hne ?_
    -- `h₁ * r j = h₂ * r i` puts `(r j)⁻¹` and `(r i)⁻¹` in one left coset of `H`, so `j = i`
    have hji : r j * (r i)⁻¹ = (h₁ : G)⁻¹ * h₂ := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← heq, inv_mul_cancel_left]
    obtain rfl : j = i := hr.injective <| QuotientGroup.eq.2 <| by
      simpa [hji] using H.mul_mem (H.inv_mem h₁.property) h₂.property
    exact Subtype.ext (mul_right_cancel heq)

/-- *Subgroup coset tiling of a fundamental domain.* If {lean}`s` is a fundamental domain for a
group {lean}`G` acting on {lean}`α`, then for any subgroup $`H \le G`, the union of $`[G : H]`-many
translates $`\operatorname{out}(q)^{-1} \cdot s` (for $`q \in G / H`) is a fundamental domain for
the restricted {lean}`H`-action on {lean}`α`: the inverses $`\operatorname{out}(q)^{-1}` of the
canonical representatives form the right transversal. The coset space must be countable
({lean}`[Countable (G ⧸ H)]`) — in particular this covers every finite-index subgroup. This is
{name}`IsFundamentalDomain.iUnion_smul_of_transversal` at $`r(q) = \operatorname{out}(q)^{-1}`. -/
@[to_additive /-- *Subgroup coset tiling of a fundamental domain.* If {lean}`s` is a fundamental
domain for an additive group {lean}`G` acting on {lean}`α`, then for any subgroup $`H \le G` whose
coset space is *countable* ({lean}`[Countable (G ⧸ H)]`, automatic at finite index), the union of
the translates $`-\operatorname{out}(q) +_v s` (for $`q \in G / H`) is a fundamental domain for the
restricted {lean}`H`-action on {lean}`α`. -/]
theorem IsFundamentalDomain.subgroup_iUnion_out_inv_smul
    {G α : Type*} [Group G] [MeasurableSpace α] [MulAction G α]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ]
    (H : Subgroup G) [Countable (G ⧸ H)] {s : Set α}
    (hs : IsFundamentalDomain G s μ) :
    IsFundamentalDomain H (⋃ q : G ⧸ H, ((q.out : G))⁻¹ • s) μ :=
  hs.iUnion_smul_of_transversal (r := fun q : G ⧸ H ↦ (q.out : G)⁻¹)
      (fun q ↦ hs.nullMeasurableSet_smul _) <| by
    simpa only [inv_inv, QuotientGroup.out_eq', Function.id_def] using Function.bijective_id

/-- *Conjugation-shift of a fundamental domain.* If {lean}`s` is an {lean}`H₁`-fundamental
domain (where $`H_1 \le G`) and {lean}`H₂` is the pointwise conjugate $`g \cdot H_1 \cdot g^{-1}`
(in {name}`Subgroup` pointwise smul form, via the {lean}`ConjAct G`-action), then
$`g \cdot s` is an {lean}`H₂`-fundamental domain. Only quasi-measure-preservation of the single
translation $`x \mapsto g^{-1} \cdot x` is required, not invariance under the whole group. -/
theorem IsFundamentalDomain.smul_of_eq_conjAct_pointwise_smul
    {G α : Type*} [Group G] [MeasurableSpace α] [MulAction G α]
    {μ : Measure α}
    {H₁ H₂ : Subgroup G} {s : Set α} (hs : IsFundamentalDomain H₁ s μ)
    {g : G} (hg : QuasiMeasurePreserving (fun x : α ↦ g⁻¹ • x) μ μ)
    (hgH : H₂ = ConjAct.toConjAct g • H₁) :
    IsFundamentalDomain H₂ (g • s) μ := by
  subst hgH
  -- `Subgroup.pointwise_smul_def` is `rfl`, and the `ConjAct` monoid endomorphism at `g` is
  -- definitionally `MulAut.conj g`; naming the target form here (rather than letting the
  -- lemma leave it as `toMonoidEnd …`) is what lets `MulEquiv.subgroupMap_symm_apply`
  -- rewrite below, since simp matches the subgroup index syntactically.
  rw [show ConjAct.toConjAct g • H₁ = H₁.map (MulAut.conj g : G ≃* G) from
    Subgroup.pointwise_smul_def _]
  refine hs.image_of_equiv (MulAction.toPerm g) hg
    ((MulAut.conj g).subgroupMap H₁).symm.toEquiv fun h₂ x ↦ ?_
  -- `MulEquiv.subgroupMap` sends `h₁` to `g * h₁ * g⁻¹`, so its inverse sends `h₂` to
  -- `g⁻¹ * h₂ * g`; `MulAction.subgroup_smul_def` restricts the subtype action to the
  -- ambient one on each side.
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.subgroupMap_symm_apply,
    MulAut.conj_symm_apply, MulAction.subgroup_smul_def, MulAction.toPerm_apply, smul_smul,
    mul_inv_cancel_left, mul_assoc]

/-- *AE-disjointness of arbitrary {lean}`G`-translates related by an {lean}`H`-element.* Let
{lean}`D` be a fundamental domain for a subgroup $`H \le G` acting on {lean}`α` with a measure
{lean}`μ`. For any distinct pair $`g_1, g_2 \in G` whose relative position $`g_1^{-1} \cdot g_2`
lies in {lean}`H`, the translates $`g_1 \cdot D` and $`g_2 \cdot D` are AE-disjoint with respect
to {lean}`μ` — needing only quasi-measure-preservation of the single translation
$`x \mapsto g_1^{-1} \cdot x`, not invariance under the whole group. -/
@[to_additive /-- *AE-disjointness of arbitrary {lean}`G`-translates related by an
{lean}`H`-element.* Let {lean}`D` be a fundamental domain for a subgroup $`H \le G` of an additive
group acting on {lean}`α` with a measure {lean}`μ`. For any distinct pair $`g_1, g_2 \in G` with
$`-g_1 + g_2 \in H`, the translates {lean}`g₁ +ᵥ D` and {lean}`g₂ +ᵥ D` are AE-disjoint, given
quasi-measure-preservation of the single translation $`x \mapsto -g_1 +_v x`. -/]
theorem IsFundamentalDomain.aedisjoint_smul_of_inv_mul_mem
    {G α : Type*} [Group G] [MeasurableSpace α] [MulAction G α]
    {μ : Measure α}
    {H : Subgroup G} {D : Set α} (hD : IsFundamentalDomain H D μ)
    {g₁ g₂ : G} (hg₁ : QuasiMeasurePreserving (fun x : α ↦ g₁⁻¹ • x) μ μ)
    (h_mem : g₁⁻¹ * g₂ ∈ H) (h_ne : g₁ ≠ g₂) :
    AEDisjoint μ (g₁ • D) (g₂ • D) := by
  have h_ne' : g₁⁻¹ * g₂ ≠ 1 := fun h ↦ h_ne (inv_mul_eq_one.mp h)
  have h_core : AEDisjoint μ ((1 : H) • D) ((⟨g₁⁻¹ * g₂, h_mem⟩ : H) • D) :=
    hD.aedisjoint fun heq ↦ h_ne' <| by
      simpa [Subgroup.coe_one, eq_comm] using congr_arg (Subtype.val : H → G) heq
  rw [one_smul, MulAction.subgroup_smul_def] at h_core
  -- Pull the disjointness back along `x ↦ g₁⁻¹ • x`; the two preimages are the stated translates.
  simpa [Set.preimage_smul_inv, smul_smul] using h_core.preimage hg₁

/-- *A fundamental domain for a subgroup, read through a larger group it sits inside.* {lean}`s` is
a fundamental domain for {lean}`H.subgroupOf K` acting through {lean}`K` if and only if it is one
for $`H \sqcap K` acting through the ambient group: the two subgroups are the same set of elements
and act the same way, so only the packaging differs. -/
theorem isFundamentalDomain_subgroupOf_iff {G α : Type*} [Group G] [MeasurableSpace α]
    [MulAction G α] {μ : Measure α} {H K : Subgroup G} {s : Set α} :
    IsFundamentalDomain (H.subgroupOf K) s μ ↔ IsFundamentalDomain (H ⊓ K : Subgroup G) s μ := by
  -- `K.subtype` carries `H.subgroupOf K` onto `H ⊓ K`, and each element acts the same either way
  let e : H.subgroupOf K ≃* (H ⊓ K : Subgroup G) :=
    ((H.subgroupOf K).equivMapOfInjective K.subtype K.subtype_injective).trans
      (MulEquiv.subgroupCongr (H.subgroupOf_map_subtype K))
  have he (g : H.subgroupOf K) : Function.Semiconj (id : α → α) (e g • ·) (g • ·) := fun x ↦ by
    simp [e, Subgroup.smul_def]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simpa only [Set.preimage_id] using hs.preimage_of_equiv (.id μ) e.bijective he
  · simpa only [Equiv.coe_refl, Set.image_id] using hs.image_of_equiv (.refl α) (.id μ) e.toEquiv he

/-- *The double-coset tiling of a fundamental domain, at an arbitrary transversal.* Let {lean}`s` be
a fundamental domain for {lean}`Γ₂` and let {lean}`δ` be any element acting
quasi-measure-preservingly. If $`r : \iota \to \Gamma_2` is a family with $`i \mapsto [r(i)^{-1}]` a
bijection onto $`\Gamma_2 / (\delta^{-1}\Gamma_1\delta \sqcap \Gamma_2)`, then the translates
$`(\delta \cdot r i) \cdot s` tile a fundamental domain for
$`\Gamma_1 \sqcap \delta\Gamma_2\delta^{-1}`.

{forward (full := MeasureTheory.IsFundamentalDomain.iUnion_mul_out_inv_smul)}`iUnion_mul_out_inv_smul`
below is this at $`r v = \sigma_v^{-1}` for the canonical representatives, and is the statement to
reach for when the family is not already fixed. *The transversal form is what a Hecke operator
needs*, because the elements it sums over are supplied by the double-coset machinery rather than
chosen by {name}`Quotient.out`: two transversals of the same coset space give different translates,
so a tiling stated only at {name}`Quotient.out` does not transfer to them. That is the same reason
{name (full := MeasureTheory.IsFundamentalDomain.iUnion_smul_of_transversal)}`iUnion_smul_of_transversal`
sits under
{name (full := MeasureTheory.IsFundamentalDomain.subgroup_iUnion_out_inv_smul)}`subgroup_iUnion_out_inv_smul`
above.

Note the hypotheses this does _not_ take: no measurability of the ambient action and no
invariance of {lean}`μ` under it, only the null-measurability of the individual translates and
quasi-measure-preservation of the single translation by $`\delta^{-1}`. -/
theorem IsFundamentalDomain.iUnion_mul_smul_of_transversal {G α ι : Type*} [Group G]
    [MeasurableSpace α] [MulAction G α] [Countable ι] {μ : Measure α} {Γ₁ Γ₂ : Subgroup G}
    (δ : G) {s : Set α} (hs : IsFundamentalDomain Γ₂ s μ)
    (hδ : QuasiMeasurePreserving (fun x : α ↦ δ⁻¹ • x) μ μ)
    {r : ι → Γ₂} (hnull : ∀ i, NullMeasurableSet (((r i : Γ₂) : G) • s) μ)
    (hr : Function.Bijective fun i ↦
      (QuotientGroup.mk (r i)⁻¹ : Γ₂ ⧸ (ConjAct.toConjAct δ⁻¹ • Γ₁).subgroupOf Γ₂)) :
    IsFundamentalDomain (Γ₁ ⊓ ConjAct.toConjAct δ • Γ₂ : Subgroup G)
      (⋃ i, (δ * ((r i : Γ₂) : G)) • s) μ := by
  -- Tile `s` inside `Γ₂` along the transversal, then carry the tiling along `δ`. Only `hδ` is
  -- needed for the second step, which is why no measurability of the ambient action appears.
  have htile := isFundamentalDomain_subgroupOf_iff.1 <| hs.iUnion_smul_of_transversal
    (H := (ConjAct.toConjAct δ⁻¹ • Γ₁).subgroupOf Γ₂) hnull hr
  have hconj := htile.smul_of_eq_conjAct_pointwise_smul (g := δ) hδ (H₂ :=
    ConjAct.toConjAct δ • ((ConjAct.toConjAct δ⁻¹ • Γ₁) ⊓ Γ₂ : Subgroup G)) rfl
  have hgrp : ConjAct.toConjAct δ • ((ConjAct.toConjAct δ⁻¹ • Γ₁) ⊓ Γ₂ : Subgroup G) =
      (Γ₁ ⊓ ConjAct.toConjAct δ • Γ₂ : Subgroup G) := by
    rw [Subgroup.smul_inf, map_inv, smul_inv_smul]
  -- the `Γ₂`-action on `α` is the ambient one by definition, so the two spellings of each
  -- translate are the same set and the outer `δ` composes with them
  have hset : ∀ i, δ • ((r i) • s) = (δ * ((r i : Γ₂) : G)) • s := fun i ↦ by
    rw [show ((r i) • s : Set α) = (((r i : Γ₂) : G)) • s from rfl, smul_smul]
  rw [hgrp, Set.smul_set_iUnion] at hconj
  exact (Set.iUnion_congr hset) ▸ hconj

/-- *The double-coset tiling of a fundamental domain.* Let {lean}`s` be a fundamental domain for
{lean}`Γ₂`, and let {lean}`δ` be any element acting quasi-measure-preservingly. The translates
$`(\delta \cdot \sigma_v^{-1}) \cdot s`, taken over the canonical representatives $`\sigma_v` of
$`\Gamma_2 / (\delta^{-1}\Gamma_1\delta \sqcap \Gamma_2)`, tile a fundamental domain for
$`\Gamma_1 \sqcap \delta\Gamma_2\delta^{-1}`.

The index type {lean}`Γ₂ ⧸ (ConjAct.toConjAct δ⁻¹ • Γ₁).subgroupOf Γ₂` is the Hecke ring's
decomposition quotient of $`\Gamma_2` by $`\Gamma_1` at $`\delta^{-1}`, the one a Hecke
decomposition
$`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 (\delta \sigma_v^{-1})` is indexed by — but
$`\sigma_v` here is {name}`Quotient.out`'s choice, and a Hecke operator's $`\sigma_v` comes from the
double-coset machinery instead. *Two transversals of the same coset space give different
translates*, so this statement does not transfer to them;
{name (full := MeasureTheory.IsFundamentalDomain.iUnion_mul_smul_of_transversal)}`iUnion_mul_smul_of_transversal`
is the form that does.

Ported from AINTLIB (github.com/CBirkbeck/AINTLIB @
[6d87d596a5372d5b122c47b7082d4c3afa9b7c3b][AINTLIB-6d87d59], Apache-2.0),
[projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/FDTransport.lean](https://github.com/CBirkbeck/AINTLIB/blob/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/AdjointTheory/FDTransport.lean),
which proves this for $`\Gamma_1(N)` and a concrete {lean}`α`.

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
-/
theorem IsFundamentalDomain.iUnion_mul_out_inv_smul {G α : Type*} [Group G] [MeasurableSpace α]
    [MulAction G α] {μ : Measure α} {Γ₁ Γ₂ : Subgroup G}
    [MeasurableConstSMul Γ₂ α] [SMulInvariantMeasure Γ₂ α μ]
    (δ : G) {s : Set α} (hs : IsFundamentalDomain Γ₂ s μ)
    (hδ : QuasiMeasurePreserving (fun x : α ↦ δ⁻¹ • x) μ μ)
    [Countable (Γ₂ ⧸ (ConjAct.toConjAct δ⁻¹ • Γ₁).subgroupOf Γ₂)] :
    IsFundamentalDomain (Γ₁ ⊓ ConjAct.toConjAct δ • Γ₂ : Subgroup G)
      (⋃ v : Γ₂ ⧸ (ConjAct.toConjAct δ⁻¹ • Γ₁).subgroupOf Γ₂,
        (δ * ((v.out : Γ₂) : G)⁻¹) • s) μ :=
  hs.iUnion_mul_smul_of_transversal δ hδ
    (r := fun v : Γ₂ ⧸ (ConjAct.toConjAct δ⁻¹ • Γ₁).subgroupOf Γ₂ ↦ (v.out)⁻¹)
    (fun v ↦ hs.nullMeasurableSet_smul _) <| by
      simpa only [inv_inv, QuotientGroup.out_eq', Function.id_def] using Function.bijective_id

/-- *A set meeting every coset exactly once is a fundamental domain.* In a commutative group
{lean}`α`, a null-measurable set {lean}`s` containing exactly one quotient $`a / \varphi x` of every
point $`a` by the values of a map {lean}`φ` is a fundamental domain for the subgroup {lean}`S` swept
out by {lean}`φ`, acting by multiplication. -/
@[to_additive /-- *A set meeting every coset exactly once is an additive fundamental domain.* In a
commutative additive group {lean}`α`, a null-measurable set {lean}`s` containing exactly one
difference $`a - \varphi x` of every point $`a` with the values of a map {lean}`φ` is an additive
fundamental domain for the subgroup {lean}`S` swept out by {lean}`φ`, acting by addition. -/]
theorem IsFundamentalDomain.of_existsUnique_div {A α : Type*} [CommGroup α] [MeasurableSpace α]
    {μ : Measure α} (φ : A → α) {S : Subgroup α} (hS : ∀ g, g ∈ S ↔ ∃ x, φ x = g) {s : Set α}
    (hs : NullMeasurableSet s μ) (h : ∀ a, ∃! x, a / φ x ∈ s) :
    IsFundamentalDomain S s μ := by
  refine .mk' hs fun a ↦ ?_
  obtain ⟨x, hx, hxu⟩ := h a
  refine ⟨⟨(φ x)⁻¹, inv_mem ((hS _).2 ⟨x, rfl⟩)⟩, ?_, ?_⟩
  · simpa only [Subgroup.mk_smul, smul_eq_mul, inv_mul_eq_div] using hx
  · rintro ⟨g, hg⟩ hg'
    obtain ⟨y, hy⟩ := (hS _).1 (inv_mem hg)
    have hy' : a / φ y ∈ s := by
      rw [hy, div_inv_eq_mul, mul_comm]
      exact hg'
    obtain rfl := hxu y hy'
    exact Subtype.ext (show g = (φ y)⁻¹ by rw [hy, inv_inv])

/-- *A tile with disjoint interiors and null frontier is a fundamental domain.* Let {lean}`s` be a
null-measurable set whose translates cover almost every point, all of whose translated frontiers are
null, and whose interior is disjoint from its translates by nonidentity elements. Then {lean}`s` is
a fundamental domain. Neither invariance of the measure nor continuity of the action is needed; for
an invariant measure the frontier hypothesis follows from {lean}`μ (frontier s) = 0` by
{name}`measure_smul_null`. -/
@[to_additive /-- *A tile with disjoint interiors and null frontier is an additive fundamental
domain.* Let {lean}`s` be a null-measurable set whose translates cover almost every point, all of
whose translated frontiers are null, and whose interior is disjoint from its translates by nonzero
elements. Then {lean}`s` is an additive fundamental domain. -/]
theorem IsFundamentalDomain.of_disjoint_smul_interior {G α : Type*} [Group G] [MulAction G α]
    [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (h_meas : NullMeasurableSet s μ) (h_ae_covers : ∀ᵐ x ∂μ, ∃ g : G, g • x ∈ s)
    (h_frontier : ∀ g : G, μ (g • frontier s) = 0)
    (h_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior s) (interior s)) :
    IsFundamentalDomain G s μ where
  nullMeasurableSet := h_meas
  ae_covers := h_ae_covers
  aedisjoint g h hgh := by
    -- a point of `s` off its frontier lies in its interior
    have hint {y : α} (hy : y ∈ s) (hy' : y ∉ frontier s) : y ∈ interior s :=
      ((closure_eq_interior_union_frontier s).subset (subset_closure hy)).resolve_right hy'
    -- a common point of two distinct translates lies on the frontier of one of them
    have hsub : g • s ∩ h • s ⊆ g • frontier s ∪ h • frontier s := by
      rintro x ⟨hxg, hxh⟩
      rw [mem_smul_set_iff_inv_smul_mem] at hxg hxh
      by_contra hx
      rw [mem_union, mem_smul_set_iff_inv_smul_mem, mem_smul_set_iff_inv_smul_mem,
        not_or] at hx
      refine disjoint_left.1 (h_disj (h⁻¹ * g) fun h1 ↦ hgh (inv_mul_eq_one.1 h1).symm)
        ?_ (hint hxh hx.2)
      rw [mem_smul_set_iff_inv_smul_mem, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
      exact hint hxg hx.1
    exact measure_mono_null hsub (measure_union_null (h_frontier g) (h_frontier h))

/-- *A set a.e. equal to a fundamental domain is a fundamental domain.* Fundamental domains are
determined only up to null sets: changing {lean}`s` on a null set, for instance by choosing which
boundary points of a polygon to keep, gives another fundamental domain, provided the translations
are quasi-measure-preserving and the group is countable. -/
@[to_additive /-- *A set a.e. equal to an additive fundamental domain is an additive fundamental
domain*, for a countable group acting by quasi-measure-preserving translations. -/]
theorem IsFundamentalDomain.congr_set {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] [Countable G] {μ : Measure α} {s t : Set α}
    (h : IsFundamentalDomain G s μ) (hst : s =ᵐ[μ] t)
    (h_qmp : ∀ g : G, QuasiMeasurePreserving (g • · : α → α) μ μ) :
    IsFundamentalDomain G t μ where
  nullMeasurableSet := h.nullMeasurableSet.congr hst
  ae_covers := by
    have hmem : ∀ᵐ x ∂μ, ∀ g : G, (g • x ∈ s ↔ g • x ∈ t) :=
      ae_all_iff.2 fun g ↦ ((h_qmp g).preimage_ae_eq hst).mem_iff
    filter_upwards [h.ae_covers, hmem] with x ⟨g, hg⟩ hx
    exact ⟨g, (hx g).1 hg⟩
  aedisjoint g g' hne := by
    have key (g : G) : g • t =ᵐ[μ] g • s := by
      simpa only [preimage_smul_inv] using (h_qmp g⁻¹).preimage_ae_eq hst.symm
    exact (h.aedisjoint hne).congr (key g) (key g')

/-- *A set a.e. disjoint from its translates is no larger than a fundamental domain.* If a
null-measurable set {lean}`t` is a.e. disjoint from each of its translates by nonidentity elements,
so that it embeds in the orbit space up to a null set, then its measure is at most that of any
fundamental domain. -/
@[to_additive /-- *A set a.e. disjoint from its translates is no larger than a fundamental
domain.* If a null-measurable set {lean}`t` is a.e. disjoint from each of its translates by nonzero
elements, then its measure is at most that of any fundamental domain. -/]
theorem IsFundamentalDomain.measure_le_of_aedisjoint_smul {G α : Type*} [Group G]
    [MulAction G α] [MeasurableSpace α] [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
    [SMulInvariantMeasure G α μ] {s t : Set α} (hs : IsFundamentalDomain G s μ)
    (ht : NullMeasurableSet t μ) (hd : ∀ g : G, g ≠ 1 → AEDisjoint μ (g • t) t) : μ t ≤ μ s :=
  hs.measure_le_of_pairwise_disjoint ht <| (pairwise_aedisjoint_of_aedisjoint_forall_ne_one hd
    fun g ↦ (measurePreserving_smul g μ).quasiMeasurePreserving).mono fun _ _ h ↦
      h.mono inter_subset_left inter_subset_left

/-- *Integrals over a set with disjoint translates are bounded by integrals over a fundamental
domain.* For an invariant weight {lean}`f`, the integral of {lean}`f` over a null-measurable set
{lean}`t` whose translates are pairwise a.e. disjoint is at most its integral over any fundamental
domain {lean}`s`. -/
@[to_additive /-- *Integrals over a set with disjoint translates are bounded by integrals over an
additive fundamental domain.* For an invariant weight {lean}`f`, the integral of {lean}`f` over a
null-measurable set {lean}`t` whose translates are pairwise a.e. disjoint is at most its integral
over any additive fundamental domain {lean}`s`. -/]
theorem IsFundamentalDomain.setLIntegral_le_of_pairwise_aedisjoint {G α : Type*} [Group G]
    [MulAction G α] [MeasurableSpace α] [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
    [SMulInvariantMeasure G α μ] {s t : Set α} (hs : IsFundamentalDomain G s μ)
    (ht : NullMeasurableSet t μ) (hd : Pairwise (fun g g' : G ↦ AEDisjoint μ (g • t) (g' • t)))
    {f : α → ℝ≥0∞} (hf : ∀ (g : G) (x : α), f (g • x) = f x) :
    ∫⁻ x in t, f x ∂μ ≤ ∫⁻ x in s, f x ∂μ := by
  rw [hs.setLIntegral_eq_tsum' f t]
  simp only [hf]
  rw [← lintegral_iUnion₀ (fun g ↦ (ht.smul g).inter hs.nullMeasurableSet)
    (hd.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left)]
  exact lintegral_mono_set (iUnion_subset fun _ ↦ inter_subset_right)

/-- *A fundamental domain is no larger than a set whose translates cover it.* If the translates of
{lean}`t` cover a fundamental domain {lean}`s`, for instance because they cover the whole space,
then {lean}`μ s ≤ μ t`. -/
@[to_additive /-- *A fundamental domain is no larger than a set whose translates cover it.* If the
translates of {lean}`t` cover an additive fundamental domain {lean}`s`, then {lean}`μ s ≤ μ t`. -/]
theorem IsFundamentalDomain.measure_le_of_subset_iUnion_smul {G α : Type*} [Group G]
    [MulAction G α] [MeasurableSpace α] [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
    [SMulInvariantMeasure G α μ] {s t : Set α} (hs : IsFundamentalDomain G s μ)
    (hst : s ⊆ ⋃ g : G, g • t) : μ s ≤ μ t :=
  calc μ s ≤ μ (⋃ g : G, g • t ∩ s) := measure_mono <| by
        rw [← iUnion_inter]; exact subset_inter hst subset_rfl
    _ ≤ ∑' g : G, μ (g • t ∩ s) := measure_iUnion_le _
    _ = μ t := (hs.measure_eq_tsum t).symm

/-- *Covolume is positive*: a countable group acting with a fundamental domain for a nonzero
invariant measure has positive covolume. -/
theorem covolume_pos {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ]
    [HasFundamentalDomain G α μ] (hμ : μ ≠ 0) : 0 < covolume G α μ := by
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := G) (ν := μ)
  rw [hs.covolume_eq_volume]
  exact pos_iff_ne_zero.mpr (hs.measure_ne_zero hμ)

/-- *Covolume is a conjugacy invariant*: for an invariant measure, a countable subgroup {lean}`Γ`
with a fundamental domain and its conjugate $`g \Gamma g^{-1}` have the same covolume. -/
@[simp]
theorem covolume_conjAct_smul {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ] (Γ : Subgroup G)
    [Countable Γ] [HasFundamentalDomain Γ α μ] (g : G) :
    covolume (ConjAct.toConjAct g • Γ : Subgroup G) α μ = covolume Γ α μ := by
  have : Countable (ConjAct.toConjAct g • Γ : Subgroup G) :=
    (Subgroup.equivSMul (ConjAct.toConjAct g) Γ).symm.injective.countable
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  rw [hs.covolume_eq_volume, (hs.smul_of_eq_conjAct_pointwise_smul
    (measurePreserving_smul g⁻¹ μ).quasiMeasurePreserving rfl).covolume_eq_volume,
    measure_smul]

/-- *Covolume is multiplicative in the index*: for a measure invariant under subgroups
$`\Delta \le \Gamma` with {lean}`Γ` countable and having a fundamental domain, the covolume of
{lean}`Δ` is the index $`[\Gamma : \Delta]`, counted in {lean}`ℕ∞`, times the covolume of {lean}`Γ`.
-/
theorem covolume_eq_card_mul_covolume {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] {μ : Measure α} {Γ Δ : Subgroup G} [MeasurableConstSMul Γ α]
    [SMulInvariantMeasure Γ α μ] [Countable Γ] [HasFundamentalDomain Γ α μ] (h : Δ ≤ Γ) :
    covolume Δ α μ = ENat.card (Γ ⧸ Δ.subgroupOf Γ) * covolume Γ α μ := by
  have : MeasurableConstSMul Δ α := ⟨fun d ↦ measurable_const_smul (⟨d, h d.property⟩ : Γ)⟩
  have : SMulInvariantMeasure Δ α μ :=
    ⟨fun d ↦ SMulInvariantMeasure.measure_preimage_smul (⟨d, h d.property⟩ : Γ)⟩
  have : Countable Δ := (Subgroup.inclusion_injective h).countable
  have : Countable (Γ ⧸ Δ.subgroupOf Γ) := QuotientGroup.mk_surjective.countable
  obtain ⟨s, hs⟩ := HasFundamentalDomain.ExistsIsFundamentalDomain (G := Γ) (ν := μ)
  have ht := isFundamentalDomain_subgroupOf_iff.1 (hs.subgroup_iUnion_out_inv_smul (Δ.subgroupOf Γ))
  rw [inf_of_le_left h] at ht
  rw [ht.covolume_eq_volume, hs.covolume_eq_volume, measure_iUnion₀ ?_
    fun q ↦ hs.nullMeasurableSet_smul _]
  · simp_rw [measure_smul]
    exact ENNReal.tsum_const _
  · intro q q' hqq'
    refine hs.aedisjoint fun heq ↦ hqq' ?_
    rw [← q.out_eq', ← q'.out_eq', inv_inj.mp heq]

/-- *Covolume is multiplicative in a finite index*: the form of
{name}`MeasureTheory.covolume_eq_card_mul_covolume` for {lean}`Δ` of finite index in {lean}`Γ`, with
the index $`[\Gamma : \Delta]` as a natural number. -/
theorem covolume_eq_index_mul_covolume {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] {μ : Measure α} {Γ Δ : Subgroup G} [MeasurableConstSMul Γ α]
    [SMulInvariantMeasure Γ α μ] [Countable Γ] [HasFundamentalDomain Γ α μ] (h : Δ ≤ Γ)
    [Δ.IsFiniteRelIndex Γ] :
    covolume Δ α μ = (Δ.subgroupOf Γ).index * covolume Γ α μ := by
  rw [covolume_eq_card_mul_covolume h, ENat.card_eq_coe_natCard, ENat.toENNReal_coe,
    Subgroup.index]

/-- *Covolume is antitone*: for a measure invariant under subgroups $`\Delta \le \Gamma` with
{lean}`Γ` countable, the covolume of {lean}`Γ` is at most that of {lean}`Δ`. If {lean}`Γ` has a
fundamental domain, the index $`[\Gamma : \Delta]` is at least $`1`; otherwise the covolume of
{lean}`Γ` is $`0` by convention. -/
theorem covolume_le_covolume_of_le {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] {μ : Measure α} {Γ Δ : Subgroup G} [MeasurableConstSMul Γ α]
    [SMulInvariantMeasure Γ α μ] [Countable Γ] (h : Δ ≤ Γ) :
    covolume Γ α μ ≤ covolume Δ α μ := by
  by_cases hΓ : HasFundamentalDomain Γ α μ
  swap
  · simp [covolume, hΓ]
  rw [covolume_eq_card_mul_covolume h]
  refine le_mul_of_one_le_left' ?_
  have : ENat.card (Γ ⧸ Δ.subgroupOf Γ) ≠ 0 := by simp
  exact_mod_cast Order.one_le_iff_ne_zero.mpr this

/-- *Finite covolume and finite index*: for a measure invariant under subgroups $`\Delta \le \Gamma`
with {lean}`Γ` countable, having a fundamental domain and nonzero covolume, {lean}`Δ` has finite
covolume exactly when {lean}`Γ` has finite covolume and {lean}`Δ` has finite index in {lean}`Γ`. -/
theorem covolume_ne_top_iff_of_le {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] {μ : Measure α} {Γ Δ : Subgroup G} [MeasurableConstSMul Γ α]
    [SMulInvariantMeasure Γ α μ] [Countable Γ] [HasFundamentalDomain Γ α μ] (h : Δ ≤ Γ)
    (hΓ : covolume Γ α μ ≠ 0) :
    covolume Δ α μ ≠ ∞ ↔ covolume Γ α μ ≠ ∞ ∧ (Δ.subgroupOf Γ).FiniteIndex := by
  have hcard : (ENat.card (Γ ⧸ Δ.subgroupOf Γ) : ℝ≥0∞) ≠ 0 := by simp
  rw [covolume_eq_card_mul_covolume h, Subgroup.finiteIndex_iff_finite_quotient,
    ← ENat.card_lt_top, Ne, ENNReal.mul_eq_top]
  simp [hcard, hΓ, and_comm, lt_top_iff_ne_top]

/-- *Covolume scales with the measure*: multiplying the measure by {lean}`c` multiplies the covolume
by {lean}`c`. -/
@[to_additive (attr := simp) addCovolume_smul_measure /-- *Covolume scales with the measure*:
multiplying the measure by {lean}`c` multiplies the additive covolume by {lean}`c`. -/]
theorem covolume_smul_measure {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
    [Countable G] [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ]
    (c : ℝ≥0∞) : covolume G α (c • μ) = c * covolume G α μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul, zero_mul]
    unfold covolume
    split_ifs <;> simp
  by_cases h : HasFundamentalDomain G α μ
  · obtain ⟨s, hs⟩ := h.ExistsIsFundamentalDomain
    rw [(hs.mono smul_absolutelyContinuous).covolume_eq_volume, hs.covolume_eq_volume,
      smul_apply, smul_eq_mul]
  · have h' : ¬HasFundamentalDomain G α (c • μ) := fun ⟨⟨s, hs⟩⟩ =>
      h ⟨⟨s, hs.mono (absolutelyContinuous_smul hc)⟩⟩
    simp [covolume, h, h']

end MeasureTheory

namespace Subgroup.Commensurable

open MeasureTheory
open scoped ENNReal

/-- *Covolumes of commensurable subgroups*: for commensurable subgroups {lean}`Γ`, {lean}`Δ`, both
countable, leaving the measure invariant and having fundamental domains,
$`[\Gamma : \Gamma \cap \Delta] \cdot \operatorname{covol}(\Gamma) = [\Delta : \Gamma \cap \Delta] \cdot \operatorname{covol}(\Delta)`;
both sides are the covolume of $`\Gamma \cap \Delta`. So one covolume is finite exactly when the
other is, and when finite and nonzero they are in rational ratio. -/
theorem relIndex_mul_covolume_eq {G α : Type*} [Group G] [MulAction G α] [MeasurableSpace α]
    {μ : Measure α} {Γ Δ : Subgroup G} [MeasurableConstSMul Γ α] [SMulInvariantMeasure Γ α μ]
    [Countable Γ] [HasFundamentalDomain Γ α μ] [MeasurableConstSMul Δ α]
    [SMulInvariantMeasure Δ α μ] [Countable Δ] [HasFundamentalDomain Δ α μ]
    (h : Commensurable Γ Δ) :
    (Δ.relIndex Γ : ℝ≥0∞) * covolume Γ α μ = Γ.relIndex Δ * covolume Δ α μ := by
  have : (Γ ⊓ Δ).IsFiniteRelIndex Γ := ⟨by rw [inf_relIndex_left]; exact h.right.relIndex_ne_zero⟩
  have : (Γ ⊓ Δ).IsFiniteRelIndex Δ := ⟨by rw [inf_relIndex_right]; exact h.left.relIndex_ne_zero⟩
  calc (Δ.relIndex Γ : ℝ≥0∞) * covolume Γ α μ = covolume (Γ ⊓ Δ : Subgroup G) α μ := by
        rw [covolume_eq_index_mul_covolume inf_le_left, ← relIndex, inf_relIndex_left]
    _ = Γ.relIndex Δ * covolume Δ α μ := by
        rw [covolume_eq_index_mul_covolume inf_le_right, ← relIndex, inf_relIndex_right]

/-- *Commensurable subgroups have rationally related covolumes*: for commensurable subgroups
{lean}`Γ`, {lean}`Δ`, both countable, leaving the measure invariant and having fundamental domains,
the real covolume of {lean}`Γ` is a positive rational multiple of that of {lean}`Δ`, namely
$`[\Delta : \Gamma \cap \Delta] / [\Gamma : \Gamma \cap \Delta]`. When the covolumes are infinite
both real covolumes are $`0`. -/
theorem exists_rat_covolume_toReal_eq_mul {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] {μ : Measure α} {Γ Δ : Subgroup G} [MeasurableConstSMul Γ α]
    [SMulInvariantMeasure Γ α μ] [Countable Γ] [HasFundamentalDomain Γ α μ]
    [MeasurableConstSMul Δ α] [SMulInvariantMeasure Δ α μ] [Countable Δ]
    [HasFundamentalDomain Δ α μ] (h : Commensurable Γ Δ) :
    ∃ q : ℚ, 0 < q ∧ (covolume Γ α μ).toReal = q * (covolume Δ α μ).toReal := by
  have hΓ : (Δ.relIndex Γ : ℚ) ≠ 0 := by exact_mod_cast h.right.relIndex_ne_zero
  have hΔ : (Γ.relIndex Δ : ℚ) ≠ 0 := by exact_mod_cast h.left.relIndex_ne_zero
  refine ⟨Γ.relIndex Δ / Δ.relIndex Γ, by positivity, ?_⟩
  have hrel := congrArg ENNReal.toReal (h.relIndex_mul_covolume_eq (μ := μ))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hrel
  have hΓ' : (Δ.relIndex Γ : ℝ) ≠ 0 := by exact_mod_cast hΓ
  push_cast
  field_simp
  linarith

end Subgroup.Commensurable
