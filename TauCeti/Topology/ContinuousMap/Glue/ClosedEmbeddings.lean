/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.UnionLift
public import Mathlib.Topology.ContinuousMap.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing continuous maps along two closed embeddings

Let $`i : X_1 \to Y` and $`j : X_2 \to Y` be closed embeddings whose ranges cover $`Y`. Continuous
maps $`a : C(X_1, Z)` and $`b : C(X_2, Z)` that agree wherever $`i(x) = j(p)` glue to a continuous
map on $`Y`, {forward}`ContinuousMap.glueClosedEmbeddings`, restricting to $`a` along $`i` and to
$`b` along $`j`. It is the only such map ({forward}`ContinuousMap.eq_glueClosedEmbeddings`), since a
continuous map on $`Y` is determined by its restrictions to the two pieces
({forward}`ContinuousMap.ext_of_range_union_range`). Consequently two spaces covered by closed
embeddings of the same two pieces, with the same points of the pieces identified, are homeomorphic
({forward}`Homeomorph.ofIsClosedEmbeddings`).

This is the universal property of a space recorded as the union of two closed pieces, as in
{name (scope := "TauCeti.LowDimTopology.DehnSurgery.Filling")}`TauCeti.DehnFilling` and
{name (scope := "TauCeti.Topology.Surgery.Basic")}`TauCeti.SphereSurgery`. Mathlib's
{name (scope := "Mathlib.Topology.ContinuousMap.Basic")}`ContinuousMap.liftCover` needs a cover by
neighbourhoods of every point, which two closed sets need not be.

## Main definitions

* {forward}`ContinuousMap.glueClosedEmbeddings`: the glued map, with the evaluation lemmas
  {forward}`ContinuousMap.glueClosedEmbeddings_apply_left` and
  {forward}`ContinuousMap.glueClosedEmbeddings_apply_right`.
* {forward}`Homeomorph.ofIsClosedEmbeddings`: the homeomorphism between two spaces glued from the
  same two pieces along the same identifications.

## Main results

* {forward}`ContinuousMap.ext_of_range_union_range`: continuous maps agreeing along two maps whose
  ranges cover are equal.
* {forward}`ContinuousMap.eq_glueClosedEmbeddings`: uniqueness of the glued map.
-/

public section

noncomputable section

open Set Topology

namespace ContinuousMap

variable {X₁ X₂ Y Z : Type*} [TopologicalSpace Y] {i : X₁ → Y} {j : X₂ → Y}

/-- *Continuous maps agreeing along two maps whose ranges cover are equal.* -/
theorem ext_of_range_union_range [TopologicalSpace Z] {f g : C(Y, Z)}
    (hij : range i ∪ range j = univ) (hi : ∀ x, f (i x) = g (i x)) (hj : ∀ p, f (j p) = g (j p)) :
    f = g := by
  ext y
  obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hij.symm ▸ mem_univ y
  exacts [hi x, hj p]

variable [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- The function underlying {forward}`ContinuousMap.glueClosedEmbeddings`: {lean}`a` on the range of
{lean}`i` and {lean}`b` on the range of {lean}`j`, glued over the cover of {lean}`Y` by the two
ranges. -/
private def glueFun {a : X₁ → Z} {b : X₂ → Z} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p) : Y → Z :=
  liftCover (fun k ↦ cond k (range i) (range j))
    (fun k ↦ match k with
      | true => a ∘ hi.toHomeomorph.symm
      | false => b ∘ hj.toHomeomorph.symm)
    (by
      have key (y : Y) (hy : y ∈ range i) (hy' : y ∈ range j) :
          a (hi.toHomeomorph.symm ⟨y, hy⟩) = b (hj.toHomeomorph.symm ⟨y, hy'⟩) :=
        hab _ _ ((congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨y, hy⟩)).trans
          (congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply ⟨y, hy'⟩)).symm)
      rintro (_ | _) (_ | _) y hk hk'
      exacts [rfl, (key y hk' hk).symm, key y hk hk', rfl])
    (union_eq_iUnion.symm.trans hij)

private theorem glueFun_apply_left {a : X₁ → Z} {b : X₂ → Z} (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p)
    (x : X₁) : glueFun hi hj hij hab (i x) = a x :=
  (liftCover_of_mem (i := true) (mem_range_self x)).trans
    (congrArg a (IsEmbedding.toHomeomorph_symm_apply _ x))

private theorem glueFun_apply_right {a : X₁ → Z} {b : X₂ → Z} (hi : IsEmbedding i)
    (hj : IsEmbedding j) (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p)
    (p : X₂) : glueFun hi hj hij hab (j p) = b p :=
  (liftCover_of_mem (i := false) (mem_range_self p)).trans
    (congrArg b (IsEmbedding.toHomeomorph_symm_apply _ p))

variable [TopologicalSpace Z]

/-- *Gluing along two closed embeddings.* Continuous maps {lean}`a` and {lean}`b` on the sources of
closed embeddings {lean}`i` and {lean}`j` whose ranges cover {lean}`Y`, agreeing wherever
$`i(x) = j(p)`, glue to a continuous map on {lean}`Y`
({forward}`ContinuousMap.eq_glueClosedEmbeddings`). -/
def glueClosedEmbeddings (a : C(X₁, Z)) (b : C(X₂, Z)) (hi : IsClosedEmbedding i)
    (hj : IsClosedEmbedding j) (hij : range i ∪ range j = univ)
    (hab : ∀ x p, i x = j p → a x = b p) : C(Y, Z) where
  toFun := glueFun hi.isEmbedding hj.isEmbedding hij hab
  continuous_toFun := by
    have hI : ContinuousOn (glueFun hi.isEmbedding hj.isEmbedding hij hab) (range i) := by
      rw [← image_univ, hi.isInducing.continuousOn_image_iff]
      exact (continuous_congr (glueFun_apply_left _ _ hij hab)).2 a.continuous |>.continuousOn
    have hJ : ContinuousOn (glueFun hi.isEmbedding hj.isEmbedding hij hab) (range j) := by
      rw [← image_univ, hj.isInducing.continuousOn_image_iff]
      exact (continuous_congr (glueFun_apply_right _ _ hij hab)).2 b.continuous |>.continuousOn
    rw [← continuousOn_univ, ← hij]
    exact hI.union_of_isClosed hJ hi.isClosed_range hj.isClosed_range

variable (a : C(X₁, Z)) (b : C(X₂, Z)) (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
  (hij : range i ∪ range j = univ) (hab : ∀ x p, i x = j p → a x = b p)

/-- The glued map restricts to {lean}`a` along {lean}`i`. -/
@[simp]
theorem glueClosedEmbeddings_apply_left (x : X₁) :
    glueClosedEmbeddings a b hi hj hij hab (i x) = a x :=
  glueFun_apply_left hi.isEmbedding hj.isEmbedding hij hab x

/-- The glued map restricts to {lean}`b` along {lean}`j`. -/
@[simp]
theorem glueClosedEmbeddings_apply_right (p : X₂) :
    glueClosedEmbeddings a b hi hj hij hab (j p) = b p :=
  glueFun_apply_right hi.isEmbedding hj.isEmbedding hij hab p

variable {a b hi hj hij hab} in
/-- *Uniqueness of the glued map*: a continuous map on {lean}`Y` restricting to {lean}`a` along
{lean}`i` and to {lean}`b` along {lean}`j` is {name}`ContinuousMap.glueClosedEmbeddings`. -/
theorem eq_glueClosedEmbeddings {f : C(Y, Z)} (hfi : ∀ x, f (i x) = a x)
    (hfj : ∀ p, f (j p) = b p) : f = glueClosedEmbeddings a b hi hj hij hab :=
  ext_of_range_union_range hij (by simpa using hfi) (by simpa using hfj)

end ContinuousMap

namespace Homeomorph

variable {X₁ X₂ Y Y' : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
  [TopologicalSpace Y'] {i : X₁ → Y} {j : X₂ → Y} {i' : X₁ → Y'} {j' : X₂ → Y'}

/-- *Two spaces glued from the same closed pieces along the same identifications are homeomorphic.*
If closed embeddings {lean}`i`, {lean}`j` cover {lean}`Y`, closed embeddings {lean}`i'`, {lean}`j'`
cover {lean}`Y'`, and $`i(x) = j(p)` exactly when $`i'(x) = j'(p)`, then {lean}`Y ≃ₜ Y'`, by a
homeomorphism carrying {lean}`i` to {lean}`i'` and {lean}`j` to {lean}`j'`. -/
def ofIsClosedEmbeddings (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hij : range i ∪ range j = univ) (hi' : IsClosedEmbedding i') (hj' : IsClosedEmbedding j')
    (hij' : range i' ∪ range j' = univ) (h : ∀ x p, i x = j p ↔ i' x = j' p) : Y ≃ₜ Y' :=
  let f := ContinuousMap.glueClosedEmbeddings ⟨i', hi'.continuous⟩ ⟨j', hj'.continuous⟩ hi hj hij
    fun x p ↦ (h x p).1
  let f' := ContinuousMap.glueClosedEmbeddings ⟨i, hi.continuous⟩ ⟨j, hj.continuous⟩ hi' hj' hij'
    fun x p ↦ (h x p).2
  { toFun := f
    invFun := f'
    left_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hij.symm ▸ mem_univ y <;> simp [f, f']
    right_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ | ⟨p, rfl⟩ := hij'.symm ▸ mem_univ y <;> simp [f, f']
    continuous_toFun := f.continuous
    continuous_invFun := f'.continuous }

variable (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j) (hij : range i ∪ range j = univ)
  (hi' : IsClosedEmbedding i') (hj' : IsClosedEmbedding j') (hij' : range i' ∪ range j' = univ)
  (h : ∀ x p, i x = j p ↔ i' x = j' p)

/-- The homeomorphism {name}`Homeomorph.ofIsClosedEmbeddings` carries {lean}`i` to {lean}`i'`. -/
@[simp]
theorem ofIsClosedEmbeddings_apply_left (x : X₁) :
    ofIsClosedEmbeddings hi hj hij hi' hj' hij' h (i x) = i' x :=
  ContinuousMap.glueClosedEmbeddings_apply_left (Z := Y') ⟨i', hi'.continuous⟩
    ⟨j', hj'.continuous⟩ hi hj hij (fun x p ↦ (h x p).1) x

/-- The homeomorphism {name}`Homeomorph.ofIsClosedEmbeddings` carries {lean}`j` to {lean}`j'`. -/
@[simp]
theorem ofIsClosedEmbeddings_apply_right (p : X₂) :
    ofIsClosedEmbeddings hi hj hij hi' hj' hij' h (j p) = j' p :=
  ContinuousMap.glueClosedEmbeddings_apply_right (Z := Y') ⟨i', hi'.continuous⟩
    ⟨j', hj'.continuous⟩ hi hj hij (fun x p ↦ (h x p).1) p

/-- The inverse of the homeomorphism {name}`Homeomorph.ofIsClosedEmbeddings` carries {lean}`i'` to
{lean}`i`. -/
@[simp]
theorem ofIsClosedEmbeddings_symm_apply_left (x : X₁) :
    (ofIsClosedEmbeddings hi hj hij hi' hj' hij' h).symm (i' x) = i x :=
  (Homeomorph.symm_apply_eq _).2 (ofIsClosedEmbeddings_apply_left hi hj hij hi' hj' hij' h x).symm

/-- The inverse of the homeomorphism {name}`Homeomorph.ofIsClosedEmbeddings` carries {lean}`j'` to
{lean}`j`. -/
@[simp]
theorem ofIsClosedEmbeddings_symm_apply_right (p : X₂) :
    (ofIsClosedEmbeddings hi hj hij hi' hj' hij' h).symm (j' p) = j p :=
  (Homeomorph.symm_apply_eq _).2 (ofIsClosedEmbeddings_apply_right hi hj hij hi' hj' hij' h p).symm

end Homeomorph
