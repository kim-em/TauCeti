/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.Order.Setoid.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Setoid helpers

This file records small generic additions to Mathlib's {name}`Setoid` API.

## Main declarations

* {forward}`TauCeti.Setoid.map_of_le_mk`: the quotient map induced by a setoid inequality sends a
  representative to the same representative in the larger quotient.
* {forward}`Setoid.iInf_iff`: an infimum of setoids relates two elements exactly when every setoid
  does.
* {forward}`Setoid.ofPred_rel_eq_iff`: two elements have the same class exactly when they are
  related.
* {forward}`Setoid.map_of_le_surjective`: the quotient map induced by a setoid inequality is
  surjective.
* {forward}`Setoid.map_of_le_comp_mk`: composed with the projection onto the finer quotient, that
  map is the projection onto the coarser quotient.
* {forward}`Setoid.preimage_image_quotientMk_eq_relPreimage` and
  {forward}`Setoid.preimage_image_quotientMk`: the saturation of a set described via
  {name}`SetRel.preimage` and via the projections of the graph subtype.
* {forward}`Setoid.preimage_image_quotientMk_setOfPred_rel`: every equivalence class
  $`\{y \mid r(x, y)\}` is saturated under {forward_lean}`Quotient.mk r`.
* {forward}`Setoid.correspondence_apply_mk`: the relation {name}`Setoid.correspondence` attaches to
  $`s \ge r` relates two classes exactly when $`s` relates their representatives.
* {forward}`Setoid.correspondence_symm_apply_rel`: the relation the inverse of
  {name}`Setoid.correspondence` attaches to $`t` on $`\alpha / r` relates two points exactly when
  $`t` relates their classes.
* {forward}`Setoid.correspondence_self`, {forward}`Setoid.correspondence_top`,
  {forward}`Setoid.correspondence_symm_bot` and {forward}`Setoid.correspondence_symm_top`:
  {name}`Setoid.correspondence` matches $`r` with $`\bot` and $`\top` with $`\top`.
* {forward}`Quotient.congrRight_mk`, {forward}`Quotient.rel_out_congrRight_out`:
  {name}`Quotient.congrRight` sends the class of $`a` to the class of $`a`, so a representative and
  the representative of its image are related.
-/

public section

namespace TauCeti

namespace Setoid

/-- The quotient map induced by a setoid inequality sends a representative to the same
representative in the larger quotient. -/
@[simp]
lemma map_of_le_mk {α : Type*} {s t : Setoid α} (h : s ≤ t) (x : α) :
    _root_.Setoid.map_of_le h (Quotient.mk'' x : Quotient s) =
      (Quotient.mk'' x : Quotient t) :=
  Quotient.map'_mk'' id h x

end Setoid

end TauCeti

namespace Setoid

/-- Two elements are related by an infimum of setoids exactly when every setoid relates them. -/
theorem iInf_iff {α : Type*} {ι : Sort*} {F : ι → Setoid α} {x y : α} :
    (⨅ i, F i) x y ↔ ∀ i, F i x y := by
  rw [iInf, sInf_iff, Set.forall_mem_range]

/-- Two elements have the same class exactly when they are related. -/
theorem ofPred_rel_eq_iff {α : Type*} {r : Setoid α} {x y : α} :
    {z | r z x} = {z | r z y} ↔ r x y :=
  ⟨fun h => (Set.ext_iff.mp h x).mp (r.refl' x), fun h =>
    Set.ext fun _ => ⟨fun hx => r.trans' hx h, fun hy => r.trans' hy (r.symm' h)⟩⟩

/-- The quotient map induced by a setoid inequality is surjective: every class of the coarser
setoid is the image of the class of any of its representatives. -/
theorem map_of_le_surjective {α : Type*} {s t : Setoid α} (h : s ≤ t) :
    Function.Surjective (map_of_le h) :=
  Quotient.map_surjective _ Function.surjective_id

/-- The quotient map induced by a setoid inequality $`s \le t`, composed with the projection onto
the quotient by {lean}`s`, is the projection onto the quotient by {lean}`t`. -/
@[simp]
theorem map_of_le_comp_mk {α : Type*} {s t : Setoid α} (h : s ≤ t) :
    map_of_le h ∘ Quotient.mk s = Quotient.mk t :=
  funext (TauCeti.Setoid.map_of_le_mk h)

/-- The saturation {lean}`Quotient.mk r ⁻¹' (Quotient.mk r '' s)` of a set {lean}`s`, the set of
points related to a point of {lean}`s`, is the preimage of {lean}`s` under the graph of {name}`r`.
-/
theorem preimage_image_quotientMk_eq_relPreimage {α : Type*} (r : Setoid α) (s : Set α) :
    Quotient.mk r ⁻¹' (Quotient.mk r '' s) = SetRel.preimage {p : α × α | r p.1 p.2} s := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image, Quotient.eq, SetRel.mem_preimage, Set.mem_ofPred_eq]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ ⟨r.symm, r.symm⟩

/-- The saturation {lean}`Quotient.mk r ⁻¹' (Quotient.mk r '' s)` of a set {lean}`s` is the image
under the second projection of the inverse image of {lean}`s` under the first projection of the
graph of {name}`r`. -/
theorem preimage_image_quotientMk {α : Type*} (r : Setoid α) (s : Set α) :
    Quotient.mk r ⁻¹' (Quotient.mk r '' s) =
      (fun q : {q : α × α // r q.1 q.2} ↦ q.val.2) ''
        ((fun q : {q : α × α // r q.1 q.2} ↦ q.val.1) ⁻¹' s) := by
  ext x
  constructor
  · rintro ⟨y, hys, hyx⟩
    exact ⟨⟨(y, x), Quotient.exact hyx⟩, hys, rfl⟩
  · rintro ⟨⟨⟨y, _⟩, hyx⟩, hys, rfl⟩
    exact ⟨y, hys, Quotient.sound hyx⟩

/-- Every equivalence class {lean}`{y : α | r x y}` is saturated under {lean}`Quotient.mk r`. -/
@[simp]
theorem preimage_image_quotientMk_setOfPred_rel {α : Type*} (r : Setoid α) (x : α) :
    Quotient.mk r ⁻¹' (Quotient.mk r '' {y : α | r x y}) = {y : α | r x y} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Quotient.eq]
  exact ⟨fun ⟨z, hxz, hzy⟩ ↦ r.trans hxz hzy, fun hxy ↦ ⟨y, hxy, r.refl y⟩⟩

/-- The relation {name}`Setoid.correspondence` attaches to $`s \ge r` relates the classes of
{lean}`x` and {lean}`y` exactly when {lean}`s` relates {lean}`x` and {lean}`y`. -/
@[simp]
theorem correspondence_apply_mk {α : Type*} (r : Setoid α) (s : {s // r ≤ s}) (x y : α) :
    r.correspondence s (Quotient.mk r x) (Quotient.mk r y) ↔ (s : Setoid α) x y :=
  -- The relation of `r.correspondence s` is `Quotient.lift₂ s`, which computes on classes.
  Iff.rfl

/-- {name}`Setoid.correspondence` sends {name}`r` itself to the bottom relation on $`\alpha / r`. -/
@[simp]
theorem correspondence_self {α : Type*} (r : Setoid α) : r.correspondence ⟨r, le_rfl⟩ = ⊥ :=
  le_bot_iff.1 fun {x y} => Quotient.inductionOn₂ x y fun _ _ h => by
    rw [correspondence_apply_mk] at h
    rw [bot_def]
    exact Quotient.sound h

/-- {name}`Setoid.correspondence` sends the top relation to the top relation. -/
@[simp]
theorem correspondence_top {α : Type*} (r : Setoid α) : r.correspondence ⟨⊤, le_top⟩ = ⊤ :=
  eq_top_iff.2 fun x y => Quotient.inductionOn₂ x y fun _ _ => by
    simp

/-- The relation the inverse of {name}`Setoid.correspondence` attaches to a relation {lean}`t` on
$`\alpha / r` relates {lean}`x` and {lean}`y` exactly when {lean}`t` relates their classes. -/
@[simp]
theorem correspondence_symm_apply_rel {α : Type*} (r : Setoid α) (t : Setoid (Quotient r))
    (x y : α) : (r.correspondence.symm t : Setoid α) x y ↔ t (Quotient.mk r x) (Quotient.mk r y) :=
  -- The inverse of `r.correspondence` is `comap (Quotient.mk r)`, which computes on points.
  Iff.rfl

/-- The inverse of {name}`Setoid.correspondence` sends the bottom relation on $`\alpha / r` to
{name}`r`. -/
@[simp]
theorem correspondence_symm_bot {α : Type*} (r : Setoid α) :
    r.correspondence.symm ⊥ = ⟨r, le_rfl⟩ :=
  Subtype.ext <| ext fun x y => by
    rw [correspondence_symm_apply_rel, bot_def]
    exact Quotient.eq

/-- The inverse of {name}`Setoid.correspondence` sends the top relation to the top relation. -/
@[simp]
theorem correspondence_symm_top {α : Type*} (r : Setoid α) :
    r.correspondence.symm ⊤ = ⟨⊤, le_top⟩ :=
  Subtype.ext <| ext fun x y => by
    simp

/-- The equivalence relations {lean}`y` that meet the relation with the two classes
{lean}`({b}ᶜ : Set α)` and {lean}`({b} : Set α)` in $`\bot` are $`\bot` and the relations whose only
nontrivial class is $`\{b, c\}` for some $`c \ne b`. -/
theorem inf_ker_eq_bot_iff {α : Type*} [DecidableEq α] (b : α) (y : Setoid α) :
    y ⊓ ker (· = b) = ⊥ ↔ y = ⊥ ∨ ∃ c ≠ b, y = ker fun x => if x = b then c else x := by
  have hiff : y ⊓ ker (· = b) = ⊥ ↔ ∀ x z, y x z → (x = b ↔ z = b) → x = z := by
    simp only [← le_bot_iff, le_def, inf_iff_and, ker_def, eq_iff_iff, and_imp]
  rw [hiff]
  constructor
  · intro h
    by_cases hy : y = ⊥
    · exact Or.inl hy
    right
    -- A pair of distinct related elements contains `b`; call the other one `c`.
    obtain ⟨x, z, hxz, hne⟩ : ∃ x z, y x z ∧ x ≠ z := by
      by_contra! H
      exact hy (le_bot_iff.1 fun {u v} huv => by simpa using H u v huv)
    obtain ⟨c, hcb, hbc⟩ : ∃ c ≠ b, y b c := by
      by_cases hx : x = b
      · subst hx
        exact ⟨z, fun hz => hne hz.symm, hxz⟩
      · have hz : z = b := by_contra fun hz => hne (h x z hxz (iff_of_false hx hz))
        subst hz
        exact ⟨x, hx, y.symm' hxz⟩
    refine ⟨c, hcb, ext fun u v => ?_⟩
    simp only [ker_def]
    constructor
    · intro huv
      split_ifs with hu hv hv
      · rfl
      · subst hu
        exact h c v (y.trans' (y.symm' hbc) huv) (iff_of_false hcb hv)
      · subst hv
        exact h u c (y.trans' huv hbc) (iff_of_false hu hcb)
      · exact h u v huv (iff_of_false hu hv)
    · intro huv
      split_ifs at huv with hu hv hv
      · rw [hu, hv]
      · rw [hu, ← huv]
        exact hbc
      · rw [hv, huv]
        exact y.symm' hbc
      · rw [huv]
  · rintro (rfl | ⟨c, -, rfl⟩) x z hxz hb
    · exact hxz
    · simp only [ker_def] at hxz
      split_ifs at hxz with hx hz hz
      · rw [hx, hz]
      · exact absurd (hb.1 hx) hz
      · exact absurd (hb.2 hz) hx
      · exact hxz

end Setoid

namespace Quotient

variable {α : Type*} {r r' : Setoid α} (e : ∀ a b, r a b ↔ r' a b)

/-- {name}`Quotient.congrRight` sends the class of {lean}`a` to the class of {lean}`a`. -/
@[simp]
theorem congrRight_mk (a : α) :
    Quotient.congrRight e (Quotient.mk'' a : Quotient r) = (Quotient.mk'' a : Quotient r') :=
  rfl

/-- The representative of a class and the representative of its image under
{name}`Quotient.congrRight` are related by the target relation. -/
theorem rel_out_congrRight_out (q : Quotient r) : r' q.out (Quotient.congrRight e q).out := by
  refine Quotient.exact' ?_
  rw [Quotient.out_eq', ← congrRight_mk e, Quotient.out_eq']

end Quotient
