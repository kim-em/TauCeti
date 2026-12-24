/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.Subfunctor.Equalizer
public import TauCeti.Algebra.Category.Grp.Adjunctions
import scripts.DocRoles

set_option doc.verso true

/-!
# The relation locus of maps of functors

Let $`f_1, \ldots, f_k : W \longrightarrow Y` be maps of functors $`C \to \operatorname{Type}_w` and
$`c_1, \ldots, c_k` integers. The _relation locus_
{forward}`CategoryTheory.Subfunctor.relationLocus`, written
$`\operatorname{relationLocus}(s, c, f) \subseteq W`, consists of the points $`x \in W(A)` with
$`\sum_i c_i [f_i(x)] = 0` in the free abelian group on $`Y(A)`; it is the largest subfunctor on
whose free abelian functor
$`\sum_i c_i \mathbb{Z}[f_i] : \mathbb{Z}[W] \longrightarrow \mathbb{Z}[Y]` vanishes.

## Main definitions and results

* {forward}`CategoryTheory.Subfunctor.relationLocus`: the subfunctor of $`W` where
  $`\sum_i c_i [f_i(x)] = 0`, a {name}`CategoryTheory.Subfunctor.equalizer` of transposes under
  {name}`AddCommGrpCat.adj`, with {forward}`CategoryTheory.Subfunctor.relationLocus_obj_def` and
  {forward}`CategoryTheory.Subfunctor.mem_relationLocus_iff`.
* {forward}`CategoryTheory.Subfunctor.le_relationLocus_iff`: a subfunctor $`S` lies in the relation
  locus exactly when $`\sum_i c_i \mathbb{Z}[f_i]` vanishes on $`\mathbb{Z}[S]`; in particular
  {forward}`CategoryTheory.Subfunctor.whiskerRight_relationLocus_ι_comp_sum_eq_zero`.

## References

* grh-lean, https://github.com/lsernau/grh-lean, file
  grh/src/Lib/Cohomology/Etale/DenseSubfunctors.lean (declarations the source's relation locus
  definition and the source's lemma that the sum vanishes on the relation locus); Apache 2.0,
  Copyright 2026 Anthropic, PBC.
* https://github.com/TauCetiProject/TauCeti/pull/50218 (closed): the relation locus is adapted
  from it.
-/

public section

universe w v u u'

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C]

variable {W Y : C ⥤ Type w} {ι : Type u'}

/-- The _relation locus_ of maps $`f_i : W \longrightarrow Y` and integers $`c_i` ($`i \in s`): the
subfunctor of {lean}`W` of the points $`x \in W(A)` with $`\sum_i c_i [f_i(x)] = 0` in the free
abelian group on $`Y(A)`. It is the equalizer of the transposes of
$`\left(\sum_i c_i \mathbb{Z}[f_i]\right) \circ \mathbb{Z}[\iota_{\top}]` and $`0` under the
free-forgetful adjunction. -/
def relationLocus (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) : Subfunctor W :=
  Subfunctor.equalizer
    ((AddCommGrpCat.adj.whiskerRight C).homEquiv _ _
      (Functor.whiskerRight (⊤ : Subfunctor W).ι AddCommGrpCat.free ≫
        ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free))
    ((AddCommGrpCat.adj.whiskerRight C).homEquiv _ _ 0)

/-- A point $`x \in W(A)` lies in the relation locus exactly when $`\sum_i c_i [f_i(x)] = 0`. -/
@[simp]
lemma mem_relationLocus_iff (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) {A : C}
    (x : W.obj A) :
    x ∈ (relationLocus s c f).obj A ↔ ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0 := by
  -- `mem_equalizer_iff` is stated for a point of the domain `(⊤ : Subfunctor W).toFunctor` of the
  -- two maps, as membership of its value; we apply it to the point `⟨x, trivial⟩`, whose value is
  -- `x` by the projection `Subtype.val` of `Subtype.mk`.
  rw [relationLocus]
  refine (mem_equalizer_iff _ _ (⟨x, trivial⟩ : (⊤ : Subfunctor W).toFunctor.obj A)).trans ?_
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Functor.whiskeringRight_obj_obj, Functor.whiskeringRight_obj_map,
    Adjunction.whiskerRight_unit_app_app, NatTrans.comp_app, Functor.whiskerRight_app,
    NatTrans.app_zero, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, ConcreteCategory.comp_apply,
    AddCommGrpCat.zero_apply]
  rw [AddCommGrpCat.adj_unit_app_apply, ← ConcreteCategory.comp_apply, ← Functor.whiskerRight_app,
    ← NatTrans.comp_app, whiskerRight_ι_free_comp_app_freeMk,
    AddCommGrpCat.sum_zsmul_whiskerRight_free_app_freeMk]

/-- The value of the relation locus at {lean}`A` is the set of points $`x \in W(A)` with
$`\sum_i c_i [f_i(x)] = 0`. -/
lemma relationLocus_obj_def (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) (A : C) :
    (relationLocus s c f).obj A =
      {x | ∑ i ∈ s, c i • AddCommGrpCat.freeMk ((f i).app A x) = 0} :=
  Set.ext fun x ↦ mem_relationLocus_iff s c f x

/-- A subfunctor $`S \subseteq W` lies in the relation locus exactly when
$`\sum_i c_i \mathbb{Z}[f_i]` vanishes on $`\mathbb{Z}[S]`. -/
theorem le_relationLocus_iff (S : Subfunctor W) (s : Finset ι) (c : ι → ℤ) (f : ι → (W ⟶ Y)) :
    S ≤ relationLocus s c f ↔ Functor.whiskerRight S.ι AddCommGrpCat.free ≫
      ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 := by
  -- the equalizer's universal property for `S ⊆ ⊤`, transported along the adjunction
  have h := range_le_equalizer_iff
    ((AddCommGrpCat.adj.whiskerRight C).homEquiv _ _
      (Functor.whiskerRight (⊤ : Subfunctor W).ι AddCommGrpCat.free ≫
        ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free))
    ((AddCommGrpCat.adj.whiskerRight C).homEquiv _ _ 0) (homOfLe (le_top : S ≤ ⊤))
  rw [homOfLe_ι, range_ι, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left, Equiv.apply_eq_iff_eq] at h
  rw [relationLocus, h, Functor.whiskeringRight_obj_map, Limits.comp_zero, ← Category.assoc,
    ← Functor.whiskerRight_comp, homOfLe_ι]

/-- The map $`\sum_i c_i \mathbb{Z}[f_i] : \mathbb{Z}[W] \longrightarrow \mathbb{Z}[Y]` vanishes on
$`\mathbb{Z}[\operatorname{relationLocus}(s, c, f)]`. -/
@[reassoc (attr := simp)]
theorem whiskerRight_relationLocus_ι_comp_sum_eq_zero (s : Finset ι) (c : ι → ℤ)
    (f : ι → (W ⟶ Y)) :
    Functor.whiskerRight (relationLocus s c f).ι AddCommGrpCat.free ≫
      ∑ i ∈ s, c i • Functor.whiskerRight (f i) AddCommGrpCat.free = 0 :=
  (le_relationLocus_iff _ s c f).mp le_rfl

end CategoryTheory.Subfunctor
