/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Prod
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Lattice.Indexed
import scripts.DocRoles

set_option doc.verso true

/-!
# Graphs and fibre products of functions

This file adds to Mathlib's API for graphs of functions over a set and for the fibre product
{forward_lean}`Function.Pullback f g` of two functions with a common codomain. It also describes
unions of intersections of two set families indexed by pairs when one family covers the whole type.

## Main results

* {forward}`Set.mem_image_prodMk_self_snd_iff`: membership in the swapped graph over a set.
* {forward}`Set.mk_mem_kernImage_prodMap_id`: membership in a kernel image when only the first
  coordinate is mapped.
* {forward}`Set.graphOn_const`: the graph of a constant function over $`s` is a horizontal slice
  {forward_lean}`s ×ˢ {b}`.
* {forward}`Set.range_prodMk_const`, {forward}`Set.range_const_prodMk`: the ranges of
  $`x \mapsto (f x, b)` and $`x \mapsto (b, f x)` are the slices
  {forward_lean (ns := Set)}`range f ×ˢ {b}` and {forward_lean (ns := Set)}`{b} ×ˢ range f`.
* {forward}`Set.range_prodMk_const_inter_range_const_prodMk`: a horizontal and a vertical such slice
  meet in exactly one point.
* {forward}`Set.preimage_prodMk_singleton`: the fibre of $`x \mapsto (f x, g x)` over $`(b, c)` is
  the intersection of the fibres of $`f` over $`b` and of $`g` over $`c`.
* {forward}`Set.range_restrict_prod`: the values of $`f` on pairs of points of $`s` and $`t` form
  the image of {forward_lean}`s ×ˢ t`.
* {forward}`Function.Pullback.ext`: a point of the fibre product is determined by its two
  coordinates.
* {forward}`Function.Pullback.fst_mk`, {forward}`Function.Pullback.snd_mk`: the projections of a
  point given by its coordinates.
* {forward}`Function.Pullback.fstPreimageEquiv`: the fibre of the projection $`X \times_Y Z \to X`
  over $`x` is the fibre of $`g` over $`f(x)`.
-/

public section

open Function

namespace Set

/-- A pair belongs to the kernel image under {lean}`Prod.map f id` exactly when every point
in the fiber of its first coordinate pairs with its second coordinate in the original set. -/
@[simp]
theorem mk_mem_kernImage_prodMap_id {α β γ : Type*} {f : α → β} {s : Set (α × γ)}
    {y : β} {z : γ} :
    (y, z) ∈ kernImage (Prod.map f id) s ↔ ∀ x, f x = y → (x, z) ∈ s := by
  simp [kernImage, Prod.forall, Prod.ext_iff, and_imp]

/-- Over a cover {lean}`Q`, the pieces $`D i \cap Q j` with $`i \in I` make up {lean}`⋃ i ∈ I, D i`.
-/
theorem biUnion_preimage_fst_inter {Ω ι κ : Type*} (D : ι → Set Ω) {Q : κ → Set Ω}
    (hQ : ⋃ j, Q j = univ) (I : Set ι) :
    ⋃ p ∈ Prod.fst ⁻¹' I, D p.1 ∩ Q p.2 = ⋃ i ∈ I, D i := by
  have hQ' (ω) : ∃ j, ω ∈ Q j := mem_iUnion.mp (hQ.symm ▸ mem_univ ω)
  simp [Set.ext_iff, hQ', and_comm]

/-- Over a cover {lean}`D`, the pieces $`D i \cap Q j` with $`j \in I` make up {lean}`⋃ j ∈ I, Q j`.
-/
theorem biUnion_preimage_snd_inter {Ω ι κ : Type*} {D : ι → Set Ω} (Q : κ → Set Ω)
    (hD : ⋃ i, D i = univ) (I : Set κ) :
    ⋃ p ∈ Prod.snd ⁻¹' I, D p.1 ∩ Q p.2 = ⋃ j ∈ I, Q j := by
  rw [← biUnion_preimage_fst_inter Q hD I]
  simp [Set.ext_iff, and_comm]

end Set

/-- Membership in the swapped graph of {lean}`f` over {lean}`s` is determined by the second
coordinate and the graph equation. -/
theorem Set.mem_image_prodMk_self_snd_iff {N M : Type*} (f : N → M) (s : Set N)
    (x : M × N) :
    x ∈ (fun n => (f n, n)) '' s ↔ x.2 ∈ s ∧ x.1 = f x.2 := by
  have himage : (fun n => (f n, n)) '' s = Prod.swap '' s.graphOn f :=
    (Set.image_image Prod.swap (fun n => (n, f n)) s).symm
  rw [himage, Set.image_swap_eq_preimage_swap, Set.mem_preimage, Set.mem_graphOn]
  exact and_congr_right fun _ => eq_comm

/-- The graph of a constant function over a set {lean}`s` is the slice {lean}`s ×ˢ {b}`. -/
@[simp]
theorem Set.graphOn_const {α β : Type*} (s : Set α) (b : β) :
    s.graphOn (Function.const α b) = s ×ˢ {b} := by
  ext ⟨x, y⟩
  simp [eq_comm]

/-- The range of $`x \mapsto (f x, b)` is the horizontal slice
{forward_lean (ns := Set)}`range f ×ˢ {b}`. -/
@[simp]
theorem Set.range_prodMk_const {α β γ : Type*} (f : α → β) (b : γ) :
    Set.range (fun x ↦ (f x, b)) = Set.range f ×ˢ {b} := by
  ext ⟨y, z⟩
  simp [and_comm, eq_comm]

/-- The range of $`x \mapsto (b, f x)` is the vertical slice
{forward_lean (ns := Set)}`{b} ×ˢ range f`. -/
@[simp]
theorem Set.range_const_prodMk {α β γ : Type*} (b : β) (f : α → γ) :
    Set.range (fun x ↦ (b, f x)) = {b} ×ˢ Set.range f := by
  ext ⟨y, z⟩
  simp [eq_comm]

/-- The horizontal slice through {lean}`b` of the range of {lean}`f` and the vertical slice through
{lean}`b'` of the range of {lean}`f'` meet exactly in $`(b', b)` when {lean}`b'` lies in the range
of {lean}`f` and {lean}`b` in that of {lean}`f'`; for instance, when {lean}`f` and {lean}`f'` are
surjective. -/
theorem Set.range_prodMk_const_inter_range_const_prodMk {α α' β γ : Type*} {f : α → β}
    {f' : α' → γ} {b : γ} {b' : β} (hb' : b' ∈ Set.range f) (hb : b ∈ Set.range f') :
    Set.range (fun x ↦ (f x, b)) ∩ Set.range (fun x ↦ (b', f' x)) = {(b', b)} := by
  rw [Set.range_prodMk_const, Set.range_const_prodMk, Set.prod_inter_prod,
    Set.inter_singleton_of_mem hb', Set.singleton_inter_of_mem hb, Set.singleton_prod_singleton]

/-- The preimage of a point $`(b, c)` under $`x \mapsto (f x, g x)` is the intersection of the
fibres of {lean}`f` over {lean}`b` and of {lean}`g` over {lean}`c`. -/
theorem Set.preimage_prodMk_singleton {α β γ : Type*} (f : α → β) (g : α → γ) (b : β) (c : γ) :
    (fun x ↦ (f x, g x)) ⁻¹' {(b, c)} = f ⁻¹' {b} ∩ g ⁻¹' {c} := by
  rw [← Set.singleton_prod_singleton, Set.mk_preimage_prod]

/-- The values of {lean}`f` on the pairs of a point of {lean}`s` and a point of {lean}`t` form the
image of {lean}`s ×ˢ t`. -/
theorem Set.range_restrict_prod {α β γ : Type*} (f : α × β → γ) (s : Set α) (t : Set β) :
    Set.range (fun q : s × t ↦ f (q.1, q.2)) = f '' (s ×ˢ t) :=
  (Set.range_comp f (Prod.map Subtype.val Subtype.val)).trans
    (by rw [Set.range_prodMap, Subtype.range_val, Subtype.range_val])

variable {X Y Z : Type*} {f : X → Y} {g : Z → Y}

/-- A point of the fibre product $`X \times_Y Z` is determined by its two coordinates. -/
@[ext]
theorem Function.Pullback.ext {p q : f.Pullback g} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) :
    p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

@[simp]
theorem Function.Pullback.fst_mk (z : X × Z) (h : f z.1 = g z.2) :
    Pullback.fst (⟨z, h⟩ : f.Pullback g) = z.1 := (rfl)

@[simp]
theorem Function.Pullback.snd_mk (z : X × Z) (h : f z.1 = g z.2) :
    Pullback.snd (⟨z, h⟩ : f.Pullback g) = z.2 := (rfl)

/-- The fibre over {lean}`x` of the projection $`X \times_Y Z \to X` of the fibre product of
{lean}`f` and {lean}`g` is the fibre of {lean}`g` over {lean}`f x`. -/
def Function.Pullback.fstPreimageEquiv (x : X) :
    (Pullback.fst : f.Pullback g → X) ⁻¹' {x} ≃ g ⁻¹' {f x} where
  toFun y := ⟨y.val.snd, y.val.property.symm.trans (congrArg f y.property)⟩
  invFun z := ⟨⟨(x, z.val), z.property.symm⟩, rfl⟩
  left_inv y := Subtype.ext (Pullback.ext y.property.symm rfl)
  right_inv _ := rfl

/-- The fibre of the first pullback projection over {lean}`x` is finite exactly when the original
fibre over {lean}`f x` is finite. -/
@[simp]
theorem Function.Pullback.finite_preimage_fst_singleton_iff (x : X) :
    Finite ((Pullback.fst : f.Pullback g → X) ⁻¹' {x}) ↔ Finite (g ⁻¹' {f x}) :=
  (Pullback.fstPreimageEquiv x).finite_iff

@[simp]
theorem Function.Pullback.fstPreimageEquiv_apply_coe (x : X)
    (y : (Pullback.fst : f.Pullback g → X) ⁻¹' {x}) :
    (Pullback.fstPreimageEquiv x y : Z) = y.val.snd :=
  (rfl)

@[simp]
theorem Function.Pullback.fst_fstPreimageEquiv_symm_apply (x : X) (z : g ⁻¹' {f x}) :
    ((Pullback.fstPreimageEquiv x).symm z : f.Pullback g).fst = x :=
  (rfl)

@[simp]
theorem Function.Pullback.snd_fstPreimageEquiv_symm_apply (x : X) (z : g ⁻¹' {f x}) :
    ((Pullback.fstPreimageEquiv x).symm z : f.Pullback g).snd = z :=
  (rfl)

/-- The first pullback projection is surjective exactly when the range of the base map is
contained in the range of the other map. -/
@[simp]
theorem Function.Pullback.fst_surjective_iff :
    Surjective (Pullback.fst : f.Pullback g → X) ↔ Set.range f ⊆ Set.range g := by
  rw [Set.range_subset_iff]
  apply forall_congr'
  intro x
  simpa [Set.mem_range] using (Pullback.fstPreimageEquiv (f := f) (g := g) x).nonempty_congr
