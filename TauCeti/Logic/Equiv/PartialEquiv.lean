/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Logic.Equiv.PartialEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Image transport, intertwining and plaques for partial equivalences

This file supplements {name}`PartialEquiv.image_source_inter_eq'` and
{name}`PartialEquiv.image_trans_source` in {module}`Mathlib.Logic.Equiv.PartialEquiv` with
equational formulas for source-restricted images under compositions {name}`PartialEquiv.trans` of
$`e` and $`e'`, source restrictions {name}`PartialEquiv.restr` of $`e` to $`u`, and coordinate
transitions {name}`PartialEquiv.trans` of {name}`PartialEquiv.symm` $`e` and $`e'` (with or without
restriction to a subset $`u` of the intermediate space). It also shows that if $`e` intertwines a
self-map of its source with a map $`A`, then the inverse {name}`PartialEquiv.symm` of $`e`
intertwines them in the other direction, and that two partial equivalences which agree on a subset
of both sources differ there by their comparison $`e_2^{-1} \circ e_1`, which fixes that subset
pointwise. Finally, it defines the plaques of a partial equivalence into a product: the slices of
its source on which the second coordinate is constant.

## Main declarations

* {forward}`PartialEquiv.image_trans_source_inter`:
  {lean}`∀ {α β γ : Type*} (e : PartialEquiv α β) (e' : PartialEquiv β γ) (s : Set α), (e.trans e') '' ((e.trans e').source ∩ s) = e' '' (e'.source ∩ e '' (e.source ∩ s))`.
* {forward}`PartialEquiv.image_restr_source_inter`:
  {lean}`∀ {α β : Type*} (e : PartialEquiv α β) (u s : Set α), (e.restr u) '' ((e.restr u).source ∩ s) = (e.restr u).target ∩ e '' (e.source ∩ s)`.
* {forward}`PartialEquiv.image_symm_trans_source_inter` and
  {forward}`PartialEquiv.image_restr_symm_trans_source_inter`: transport of
  $`e(\operatorname{source}(e) \cap s)` onto $`e'(\operatorname{source}(e') \cap s)` intersected
  with the transition target.
* {forward}`PartialEquiv.mem_target_and_mem_source_of_mem_symm_trans_source`: a point of the source
  of a transition {name}`PartialEquiv.trans` of {name}`PartialEquiv.symm` $`e` and $`e'` lies in the
  target of $`e`, and the inverse {name}`PartialEquiv.symm` of $`e` sends it into the source of
  $`e'`; a converse of {name}`PartialEquiv.mem_symm_trans_source`.
* {forward}`PartialEquiv.preimage_eq_iUnion_symm_image`: if every point of {forward_lean}`f ⁻¹' P`
  lies in the source of one of a family of partial equivalences $`e(x)`, the preimage is the union
  of the images under $`e(x)^{-1}` of the sets of coordinates which $`f \circ e(x)^{-1}` carries
  into $`P`.
* {forward}`PartialEquiv.preimage_singleton_inter_symm_image_eq_singleton`: the fibre of $`f` over
  $`f(x)` inside $`e^{-1}(s)` is $`\{x\}` when $`e(x)` is the only point of $`s` that
  $`f \circ e^{-1}` carries to $`f(x)`.
* {forward}`PartialEquiv.symm_map_of_intertwines`: if $`e` intertwines a self-map $`f` of its source
  with a map $`A`, then $`A` preserves the target and the inverse {name}`PartialEquiv.symm` of $`e`
  intertwines $`A` with $`f`.
* {forward}`PartialEquiv.eqOn_symm_invFunOn`: on the target, the inverse {name}`PartialEquiv.symm`
  of $`e` is {name}`Function.invFunOn` of $`e` on {name}`PartialEquiv.source` of $`e`.
* {forward}`PartialEquiv.subset_trans_symm_source`, {forward}`PartialEquiv.trans_symm_apply_eq_self`
  and {forward}`PartialEquiv.apply_trans_symm_apply`: if $`e_1` and $`e_2` agree on a subset $`S` of
  both sources, the comparison $`\theta = e_2^{-1} \circ e_1` is defined on $`S`, fixes its points,
  and satisfies $`e_2 \circ \theta = e_1` on its whole source.
* {forward}`PartialEquiv.plaque`: the plaque of
  $`\varphi : \operatorname{PartialEquiv}(\alpha, \beta \times \gamma)` at $`v`, the points of the
  source of $`\varphi` whose second coordinate is $`v`, with {forward}`PartialEquiv.mem_plaque`,
  {forward}`PartialEquiv.pairwise_disjoint_plaque`, {forward}`PartialEquiv.iUnion_plaque` (plaques
  partition the source), {forward}`PartialEquiv.plaque_eq_of_target_eq_prod` (slices of a product
  target) and {forward}`PartialEquiv.image_plaque`.
-/

public section

namespace PartialEquiv

variable {α β γ : Type*}

/-- Pushing a set forward along a composition {lean}`e.trans e'` of partial equivalences pushes its
{lean}`e`-source trace through {lean}`e` and then its {lean}`e'`-source trace through {lean}`e'`. -/
theorem image_trans_source_inter (e : PartialEquiv α β) (e' : PartialEquiv β γ) (s : Set α) :
    (e.trans e') '' ((e.trans e').source ∩ s) = e' '' (e'.source ∩ e '' (e.source ∩ s)) := by
  rw [(e.trans e').image_source_inter_eq', e'.image_source_inter_eq', e.image_source_inter_eq',
    trans_target, coe_trans_symm, Set.preimage_comp, Set.preimage_inter, Set.inter_assoc]

/-- Restricting a partial equivalence to {lean}`u` intersects source-restricted images with the
restricted target. -/
theorem image_restr_source_inter (e : PartialEquiv α β) (u s : Set α) :
    (e.restr u) '' ((e.restr u).source ∩ s) = (e.restr u).target ∩ e '' (e.source ∩ s) := by
  rw [(e.restr u).image_source_inter_eq', e.image_source_inter_eq', restr_target, restr_coe_symm,
    ← Set.inter_inter_distrib_left, Set.inter_assoc]

/-- A transition partial equivalence {lean}`e.symm.trans e'` transports the {lean}`e`-image of
{lean}`s` onto the part of the {lean}`e'`-image of {lean}`s` lying in
{lean}`(e.symm.trans e').target`. -/
theorem image_symm_trans_source_inter (e : PartialEquiv α β) (e' : PartialEquiv α γ) (s : Set α) :
    (e.symm.trans e') '' ((e.symm.trans e').source ∩ e '' (e.source ∩ s)) =
      (e.symm.trans e').target ∩ e' '' (e'.source ∩ s) := by
  have hsub : e '' (e.source ∩ s) ⊆ e.target :=
    e.image_source_inter_eq' s ▸ Set.inter_subset_left
  rw [e.symm.image_trans_source_inter e', symm_source, Set.inter_eq_self_of_subset_right hsub,
    e.symm_image_image_of_subset_source Set.inter_subset_left, e'.image_source_inter_eq',
    e'.image_source_inter_eq', trans_target, symm_target, Set.preimage_inter,
    Set.inter_inter_distrib_left]

/-- Restricting a transition partial equivalence {lean}`e.symm.trans e'` to $`u \subseteq \beta`
transports the {lean}`e`-image of {lean}`s` onto the part of the {lean}`e'`-image of {lean}`s` lying
in {lean}`((e.symm.trans e').restr u).target`. -/
theorem image_restr_symm_trans_source_inter (e : PartialEquiv α β) (e' : PartialEquiv α γ)
    (u : Set β) (s : Set α) :
    ((e.symm.trans e').restr u) ''
        (((e.symm.trans e').restr u).source ∩ e '' (e.source ∩ s)) =
      ((e.symm.trans e').restr u).target ∩ e' '' (e'.source ∩ s) := by
  have hsub : ((e.symm.trans e').restr u).target ⊆ (e.symm.trans e').target :=
    Set.inter_subset_left
  rw [(e.symm.trans e').image_restr_source_inter u, e.image_symm_trans_source_inter e',
    ← Set.inter_assoc, Set.inter_eq_self_of_subset_left hsub]

/-- A point of the source of a transition {lean}`e.symm.trans e'` lies in the target of {lean}`e`,
and {lean}`e.symm` sends it into the source of {lean}`e'`. This is a converse of
{name}`mem_symm_trans_source`. -/
theorem mem_target_and_mem_source_of_mem_symm_trans_source {e : PartialEquiv α β}
    {e' : PartialEquiv α γ} {y : β} (hy : y ∈ (e.symm.trans e').source) :
    y ∈ e.target ∧ e.symm y ∈ e'.source := by
  rwa [trans_source, symm_source, Set.mem_inter_iff, Set.mem_preimage] at hy

/-- *A preimage as a union of chart images.* Let $`e(x)` be partial equivalences with
{lean}`∀ x, T x ⊆ (e x).target` such that a coordinate $`w \in \operatorname{target}(e(x))` lies in
$`T(x)` exactly when its image under $`f \circ e(x)^{-1}` lies in {lean}`P`. If every point of
{lean}`f ⁻¹' P` lies in some source $`\operatorname{source}(e(x))`, then {lean}`f ⁻¹' P` is the
union of the sets $`e(x)^{-1}(T(x))`. -/
theorem preimage_eq_iUnion_symm_image {ι δ : Type*} {f : α → δ}
    {e : ι → PartialEquiv α β} {P : Set δ} {T : ι → Set β} (hT : ∀ x, T x ⊆ (e x).target)
    (hiff : ∀ x, ∀ w ∈ (e x).target, w ∈ T x ↔ f ((e x).symm w) ∈ P)
    (hfull : ∀ z, f z ∈ P → z ∈ ⋃ x, (e x).source) :
    f ⁻¹' P = ⋃ x, (e x).symm '' T x := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hfull z hz)
    refine Set.mem_iUnion.mpr
      ⟨x, e x z, (hiff x _ ((e x).map_source hx)).2 ?_, (e x).left_inv hx⟩
    rwa [(e x).left_inv hx]
  · intro hz
    obtain ⟨x, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
    exact (hiff x w (hT x hw)).1 hw

/-- If {lean}`e x` lies in a set {lean}`s` of coordinates and is the only point of {lean}`s` that
{lean}`f ∘ e.symm` carries to {lean}`f x`, then the fibre of {lean}`f` over {lean}`f x` inside
{lean}`e.symm '' s` is $`\{x\}`. -/
theorem preimage_singleton_inter_symm_image_eq_singleton {δ : Type*} {f : α → δ} {x : α}
    (e : PartialEquiv α β) (hx : x ∈ e.source) {s : Set β} (hxs : e x ∈ s)
    (hisol : ∀ z ∈ s, z ≠ e x → f (e.symm z) ≠ f x) :
    f ⁻¹' {f x} ∩ e.symm '' s = {x} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, e x, hxs, e.left_inv hx⟩, ?_⟩
  rintro _ ⟨hz, z, hzs, rfl⟩
  rw [not_imp_not.1 (hisol z hzs) hz, e.left_inv hx]

/-- If a partial equivalence {lean}`e` intertwines a map {lean}`f` of its source into itself with a
map {lean}`A`, then {lean}`A` maps the target of {lean}`e` into itself and {lean}`e.symm`
intertwines {lean}`A` with {lean}`f` there. -/
theorem symm_map_of_intertwines (e : PartialEquiv α β) {f : α → α} {A : β → β}
    (hA : ∀ x ∈ e.source, f x ∈ e.source ∧ e (f x) = A (e x)) {z : β} (hz : z ∈ e.target) :
    A z ∈ e.target ∧ e.symm (A z) = f (e.symm z) := by
  obtain ⟨hfs, hfe⟩ := hA (e.symm z) (e.map_target hz)
  rw [e.right_inv hz] at hfe
  rw [← hfe]
  exact ⟨e.map_source hfs, e.left_inv hfs⟩

/-- On its target, the inverse of a partial equivalence is the inverse {name}`Function.invFunOn` of
the map on its source. -/
theorem eqOn_symm_invFunOn [Nonempty α] (e : PartialEquiv α β) :
    Set.EqOn e.symm (Function.invFunOn e e.source) e.target := fun _ hy ↦
  e.injOn (e.map_target hy) (Function.invFunOn_mem ⟨_, e.map_target hy, e.right_inv hy⟩)
    ((e.right_inv hy).trans (Function.invFunOn_eq ⟨_, e.map_target hy, e.right_inv hy⟩).symm)

/-! ### Comparing two partial equivalences which agree at a point -/

section Comparison

variable {e₁ e₂ : PartialEquiv α β} {x : α}

/-- If {lean}`e₁` and {lean}`e₂` agree at a point {lean}`x` of both sources, then {lean}`x` lies in
the source of the comparison $`e_2^{-1} \circ e_1`. -/
theorem mem_trans_symm_source (h₁ : x ∈ e₁.source) (h₂ : x ∈ e₂.source) (h : e₁ x = e₂ x) :
    x ∈ (e₁.trans e₂.symm).source :=
  ⟨h₁, by rw [Set.mem_preimage, symm_source, symm_symm, h]; exact e₂.map_source h₂⟩

/-- If {lean}`e₁` and {lean}`e₂` agree on a subset {lean}`S` of both sources, then {lean}`S` lies in
the source of the comparison $`e_2^{-1} \circ e_1`. -/
theorem subset_trans_symm_source {S : Set α} (h₁ : S ⊆ e₁.source) (h₂ : S ⊆ e₂.source)
    (h : Set.EqOn e₁ e₂ S) : S ⊆ (e₁.trans e₂.symm).source :=
  fun _ hx ↦ mem_trans_symm_source (h₁ hx) (h₂ hx) (h hx)

/-- If {lean}`e₁` and {lean}`e₂` agree at a point {lean}`x` of the source of {lean}`e₂`, the
comparison $`e_2^{-1} \circ e_1` fixes {lean}`x`. -/
theorem trans_symm_apply_eq_self (h₂ : x ∈ e₂.source) (h : e₁ x = e₂ x) :
    e₁.trans e₂.symm x = x := by
  rw [coe_trans, Function.comp_apply, h]
  exact e₂.left_inv h₂

/-- On its source, the comparison $`\theta = e_2^{-1} \circ e_1` satisfies
$`e_2 \circ \theta = e_1`. -/
theorem apply_trans_symm_apply (hx : x ∈ (e₁.trans e₂.symm).source) :
    e₂ (e₁.trans e₂.symm x) = e₁ x :=
  e₂.right_inv hx.2

end Comparison

/-! ### Plaques of a partial equivalence into a product -/

section Plaque

open Set

/-- The plaque of $`\varphi : \alpha \to \beta \times \gamma` at the transverse coordinate
{lean}`v`: the points of the source of {lean}`φ` whose second coordinate is {lean}`v`. When the
target of {lean}`φ` is a product {forward_lean}`A ×ˢ B`, these are the slices
$`\varphi^{-1}(A \times \{v\})`, see {forward}`plaque_eq_of_target_eq_prod`. -/
def plaque (φ : PartialEquiv α (β × γ)) (v : γ) : Set α :=
  {y | y ∈ φ.source ∧ (φ y).2 = v}

/-- A point lies in the plaque of {lean}`φ` at {lean}`v` when it lies in the source of {lean}`φ` and
its second coordinate is {lean}`v`. -/
@[simp]
theorem mem_plaque {φ : PartialEquiv α (β × γ)} {v : γ} {y : α} :
    y ∈ φ.plaque v ↔ y ∈ φ.source ∧ (φ y).2 = v :=
  Iff.rfl

variable {φ : PartialEquiv α (β × γ)}

/-- Plaques lie in the source of the chart. -/
theorem plaque_subset_source (v : γ) : φ.plaque v ⊆ φ.source := fun _ hy ↦ hy.1

/-- A point of the source of {lean}`φ` lies in the plaque at its own second coordinate. -/
theorem mem_plaque_snd {y : α} (hy : y ∈ φ.source) : y ∈ φ.plaque (φ y).2 := ⟨hy, rfl⟩

open Function in
/-- Plaques at different transverse coordinates are disjoint. -/
theorem pairwise_disjoint_plaque : Pairwise (Disjoint on φ.plaque) := fun _ _ hvw ↦
  disjoint_left.2 fun _ hy hy' ↦ hvw (hy.2.symm.trans hy'.2)

/-- The plaques of {lean}`φ` cover its source. -/
theorem iUnion_plaque : ⋃ v, φ.plaque v = φ.source :=
  Subset.antisymm (iUnion_subset plaque_subset_source) fun _ hy ↦
    mem_iUnion.2 ⟨_, mem_plaque_snd hy⟩

/-- When the target of {lean}`φ` is a product {lean}`A ×ˢ B`, the plaque at {lean}`v` is the slice
$`\varphi^{-1}(A \times \{v\})`. -/
theorem plaque_eq_of_target_eq_prod {A : Set β} {B : Set γ} (h : φ.target = A ×ˢ B) (v : γ) :
    φ.plaque v = φ.source ∩ φ ⁻¹' (A ×ˢ {v}) := by
  ext y
  refine ⟨fun hy ↦ ⟨hy.1, (h ▸ φ.map_source hy.1 : φ y ∈ A ×ˢ B).1, hy.2⟩, fun hy ↦ ⟨hy.1, hy.2.2⟩⟩

/-- The image of the plaque of {lean}`φ` at {lean}`v` is the part of the target with second
coordinate {lean}`v`. -/
theorem image_plaque (v : γ) : φ '' φ.plaque v = φ.target ∩ Prod.snd ⁻¹' {v} := by
  rw [← φ.image_source_eq_target]
  -- `φ.plaque v` is `φ.source ∩ φ ⁻¹' (Prod.snd ⁻¹' {v})` by definition.
  exact image_inter_preimage φ φ.source (Prod.snd ⁻¹' {v})

end Plaque

end PartialEquiv
