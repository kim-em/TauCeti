/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Order.SuccPred.Nat
public import TauCeti.CategoryTheory.Functor.InverseSystem
public import TauCeti.CategoryTheory.Functor.ProZero
public import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
public import TauCeti.CategoryTheory.Subobject.Image
public import TauCeti.CategoryTheory.Subobject.Limits
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mittag–Leffler condition for towers in a category with images

A tower $`F : \mathbb{N}^{\mathrm{op}} \to C` (a functor) in a category with images is
_Mittag–Leffler_ when for every $`n` there is $`m \ge n` such that for every $`k \ge m` the image of
$`F k \longrightarrow F n` (as an
{name (full := CategoryTheory.Limits.imageSubobject)}`imageSubobject` of $`F n`) is the image of
$`F m \longrightarrow F n`: the images of the composite transitions into a fixed term stabilise.
Mathlib's
{name (scope := "Mathlib.CategoryTheory.CofilteredSystem")}`CategoryTheory.Functor.IsMittagLeffler`
is the same condition for functors to types, phrased with ranges; the condition here is named
{forward (full := CategoryTheory.Functor.IsMittagLefflerTower)}`IsMittagLefflerTower` to keep the
two apart.

We prove that pro-zero towers and towers of Artinian objects are Mittag–Leffler, that so are
towers whose transitions are eventually isomorphisms (in a category with equalizers), and, in a
balanced category with equalizers (for instance an abelian category), that so are towers with
epimorphic transitions and quotients of Mittag–Leffler towers (targets of levelwise epimorphic
morphisms of towers).

## Main declarations

* {forward}`CategoryTheory.Functor.IsMittagLefflerTower`: the Mittag–Leffler condition, unfolded by
  {forward}`CategoryTheory.Functor.isMittagLefflerTower_iff`.
* {forward}`CategoryTheory.Functor.isMittagLefflerTower_of_epi`: towers with epimorphic transitions,
  with $`m = n`, in a balanced category with equalizers.
* {forward}`CategoryTheory.Functor.IsProZero.isMittagLefflerTower`: pro-zero towers.
* {forward}`CategoryTheory.Functor.isMittagLefflerTower_of_isArtinianObject`: towers of Artinian
  objects.
* {forward}`CategoryTheory.Functor.isMittagLefflerTower_of_isIso_of_le`: towers whose transitions
  are isomorphisms from some index on, in a category with equalizers.
* {forward}`CategoryTheory.Functor.IsMittagLefflerTower.of_epi`: quotients of Mittag–Leffler towers,
  in a balanced category with equalizers.

## References

* [Stacks, Tag 02N0](https://stacks.math.columbia.edu/tag/02N0)
-/

public section

namespace CategoryTheory

open Limits Opposite

universe v u

namespace Functor

variable {C : Type u} [Category.{v} C] [HasImages C]

/-- A tower {lean}`F : ℕᵒᵖ ⥤ C` is *Mittag–Leffler* when the images of the composite transitions
$`F k \longrightarrow F n` into each term stabilise: for every $`n` there is $`m \ge n` such that
for every $`k \ge m` the image of $`F k \longrightarrow F n` is the image of
$`F m \longrightarrow F n`. -/
def IsMittagLefflerTower (F : ℕᵒᵖ ⥤ C) : Prop :=
  ∀ n, ∃ m, ∃ (hnm : n ≤ m), ∀ k (hmk : m ≤ k),
    imageSubobject (F.map (homOfLE (hnm.trans hmk)).op) =
      imageSubobject (F.map (homOfLE hnm).op)

/-- Unfolds {name}`IsMittagLefflerTower`. -/
theorem isMittagLefflerTower_iff (F : ℕᵒᵖ ⥤ C) :
    F.IsMittagLefflerTower ↔ ∀ n, ∃ m, ∃ (hnm : n ≤ m), ∀ k (hmk : m ≤ k),
      imageSubobject (F.map (homOfLE (hnm.trans hmk)).op) =
        imageSubobject (F.map (homOfLE hnm).op) :=
  Iff.rfl

variable {F : ℕᵒᵖ ⥤ C}

/-- The images of the composite transitions into $`F n` decrease as the source index grows. -/
theorem imageSubobject_map_homOfLE_le {n k k' : ℕ} (hnk : n ≤ k) (hkk' : k ≤ k') :
    imageSubobject (F.map (homOfLE (hnk.trans hkk')).op) ≤
      imageSubobject (F.map (homOfLE hnk).op) :=
  (imageSubobject_congr (F.map_homOfLE_op_comp_map_homOfLE_op hnk hkk').symm).trans_le
    (imageSubobject_comp_le _ _)

/-- *Towers with epimorphic transitions are Mittag–Leffler*, with $`m = n`: in a balanced
category with equalizers every composite transition is an epimorphism, whose image is
everything. -/
theorem isMittagLefflerTower_of_epi [Balanced C] [HasEqualizers C]
    (hF : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) : F.IsMittagLefflerTower := fun n ↦
  ⟨n, le_rfl, fun k hk ↦ by
    have := epi_map_homOfLE_op hF hk
    have := epi_map_homOfLE_op hF (le_refl n)
    exact ((imageSubobject_eq_top_iff_epi _).2 inferInstance).trans
      ((imageSubobject_eq_top_iff_epi _).2 inferInstance).symm⟩

/-- *Pro-zero towers are Mittag–Leffler*: the composite transitions into $`F n` vanish from some
index on, and then their images are zero. -/
theorem IsProZero.isMittagLefflerTower [HasZeroMorphisms C] [HasZeroObject C]
    (hF : F.IsProZero) : F.IsMittagLefflerTower := fun n ↦ by
  obtain ⟨m, hnm, hm⟩ := (isProZero_iff_forall_exists_le F).1 hF n
  refine ⟨m, hnm, fun k hmk ↦ ?_⟩
  calc imageSubobject (F.map (homOfLE (hnm.trans hmk)).op)
      _ = imageSubobject (F.map (homOfLE hmk).op ≫ F.map (homOfLE hnm).op) :=
        imageSubobject_congr (F.map_homOfLE_op_comp_map_homOfLE_op hnm hmk).symm
      _ = ⊥ :=
        (imageSubobject_congr (f := F.map (homOfLE hmk).op ≫ F.map (homOfLE hnm).op)
          (g := 0) (by rw [hm, comp_zero])).trans imageSubobject_zero
      _ = imageSubobject (F.map (homOfLE hnm).op) :=
        ((imageSubobject_congr (g := 0) hm).trans imageSubobject_zero).symm

/-- *Towers of Artinian objects are Mittag–Leffler*: for fixed {lean}`n`, the images of the
composite transitions $`F k \longrightarrow F n` form a descending chain of subobjects of the
Artinian object $`F n`. -/
theorem isMittagLefflerTower_of_isArtinianObject (hF : ∀ n, IsArtinianObject (F.obj (op n))) :
    F.IsMittagLefflerTower := fun n ↦ by
  let f : ℕ →o (Subobject (F.obj (op n)))ᵒᵈ :=
    ⟨fun k ↦ OrderDual.toDual (imageSubobject (F.map (homOfLE (Nat.le_add_right n k)).op)),
      fun k k' hkk' ↦
        imageSubobject_map_homOfLE_le (Nat.le_add_right n k) (Nat.add_le_add_left hkk' n)⟩
  obtain ⟨k₀, hk₀⟩ := antitone_chain_condition_of_isArtinianObject f
  refine ⟨n + k₀, Nat.le_add_right n k₀, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_add_right n k₀ |>.trans hk)
  have hj : imageSubobject (F.map (homOfLE (Nat.le_add_right n k₀)).op) =
      imageSubobject (F.map (homOfLE (Nat.le_add_right n j)).op) :=
    OrderDual.toDual_inj.1 (hk₀ j (by lia))
  exact hj.symm

/-- *Towers whose transitions are eventually isomorphisms are Mittag–Leffler*: with
$`m = \max(n, N)`, every composite transition $`F k \longrightarrow F m` with $`k \ge m` is an
isomorphism, so precomposing with it does not change the image in $`F n`. -/
theorem isMittagLefflerTower_of_isIso_of_le [HasEqualizers C] (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    F.IsMittagLefflerTower := fun n ↦ by
  refine ⟨max n N, le_max_left n N, fun k hmk ↦ ?_⟩
  have hF : F.rightOp.IsEventuallyConstantFrom N :=
    isEventuallyConstantFrom_of_isIso_map_succ fun j hj ↦ by
      have := h j hj
      -- On `ℕ`, `Order.succ j` is `j + 1` by definition.
      exact (inferInstance : IsIso (F.map (homOfLE (Nat.le_add_right j 1)).op).op)
  have := (isIso_op_iff _).1 (hF.isIso_map (homOfLE hmk) (homOfLE (le_max_right n N)))
  exact (imageSubobject_congr
    (F.map_homOfLE_op_comp_map_homOfLE_op (le_max_left n N) hmk).symm).trans
    (imageSubobject_iso_comp _ _)

/-- *A quotient of a Mittag–Leffler tower is Mittag–Leffler*: if $`\alpha : F \longrightarrow G` is
a levelwise epimorphism of towers in a balanced category with equalizers and {lean}`F` is
Mittag–Leffler, so is {lean}`G`. -/
theorem IsMittagLefflerTower.of_epi [Balanced C] [HasEqualizers C]
    {F G : ℕᵒᵖ ⥤ C} (hF : F.IsMittagLefflerTower) (α : F ⟶ G) [∀ n, Epi (α.app n)] :
    G.IsMittagLefflerTower := fun n ↦ by
  obtain ⟨m, hnm, hm⟩ := hF n
  refine ⟨m, hnm, fun k hmk ↦ ?_⟩
  calc imageSubobject (G.map (homOfLE (hnm.trans hmk)).op)
      _ = imageSubobject (α.app (op k) ≫ G.map (homOfLE (hnm.trans hmk)).op) :=
        (imageSubobject_comp_eq_of_epi _ _).symm
      _ = imageSubobject (F.map (homOfLE (hnm.trans hmk)).op ≫ α.app (op n)) :=
        imageSubobject_congr (α.naturality _).symm
      _ = imageSubobject (F.map (homOfLE hnm).op ≫ α.app (op n)) :=
        by rw [← Subobject.exists_obj_imageSubobject, hm k hmk,
          Subobject.exists_obj_imageSubobject]
      _ = imageSubobject (α.app (op m) ≫ G.map (homOfLE hnm).op) :=
        imageSubobject_congr (α.naturality _)
      _ = imageSubobject (G.map (homOfLE hnm).op) := imageSubobject_comp_eq_of_epi _ _

end Functor

end CategoryTheory
