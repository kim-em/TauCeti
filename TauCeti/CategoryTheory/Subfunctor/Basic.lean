/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Tactic.DSimpPercent

set_option doc.verso true

/-!
# The distributive lattice of subfunctors, and restriction along a functor

The subfunctors of a functor $`F : C \longrightarrow \mathrm{Type}_w` form a distributive lattice,
since their suprema and infima are computed objectwise as unions and intersections of sets. The
inclusions of nested subfunctors compose
({forward}`CategoryTheory.Subfunctor.homOfLe_comp_homOfLe`).

A subfunctor $`U` of $`F` restricts along a functor $`\varphi : C' \longrightarrow C` to the
subfunctor {forward_lean}`CategoryTheory.Subfunctor.whiskerLeft φ U` of $`\varphi \ggg F`, with
values $`U(\varphi(c'))`.

Given a natural transformation $`q : L \longrightarrow E` of {lean}`Type`-valued functors,
{forward_lean}`CategoryTheory.Subfunctor.graph q` is the graph subfunctor of $`E \otimes L`
consisting of pairs $`(e, l)` with $`q_A(l) = e`, used as a witness relation for witnessed chains
in functor cohomology.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, file
  src/Lib/Cohomology/Etale/Basic.lean (its declaration for whiskering a subfunctor); Apache 2.0,
  Copyright 2026 Anthropic, PBC. {forward}`CategoryTheory.Subfunctor.whiskerLeft` is adapted from
  it.
-/

public section

namespace CategoryTheory.Subfunctor

variable {C : Type*} [Category* C] {F : C ⥤ Type*}

/-- The subfunctors of a functor form a distributive lattice: suprema and infima are computed
objectwise as unions and intersections. -/
instance instDistribLattice : DistribLattice (Subfunctor F) :=
  DistribLattice.ofInfSupLe fun _ _ _ _ ↦ (inf_sup_left (α := Set _) _ _ _).le

/-- The inclusions $`A \longrightarrow B \longrightarrow D` of nested subfunctors compose to the
inclusion $`A \longrightarrow D`. -/
@[reassoc]
lemma homOfLe_comp_homOfLe {A B D : Subfunctor F} (h : A ≤ B) (h' : B ≤ D) :
    homOfLe h ≫ homOfLe h' = homOfLe (h.trans h') :=
  rfl

/-- The restriction of a subfunctor {lean}`U` of {lean}`F` along {lean}`φ : C' ⥤ C`, as a subfunctor
of {lean}`φ ⋙ F`. -/
def whiskerLeft {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F) :
    Subfunctor (φ ⋙ F) where
  obj A := U.obj (φ.obj A)
  map f := U.map (φ.map f)

/-- The values of a restricted subfunctor are those of the original one. -/
@[simp]
lemma whiskerLeft_obj {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F) (A : C') :
    (U.whiskerLeft φ).obj A = U.obj (φ.obj A) :=
  (rfl)

/-- An element lies in the restricted subfunctor exactly when it lies in the original one. -/
lemma mem_whiskerLeft_obj_iff {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F)
    {A : C'} (x : F.obj (φ.obj A)) : x ∈ (U.whiskerLeft φ).obj A ↔ x ∈ U.obj (φ.obj A) :=
  Iff.rfl

/-- Restricting a supremum of subfunctors is the supremum of the restrictions. -/
lemma whiskerLeft_iSup {C' : Type*} [Category* C'] (φ : C' ⥤ C) {ι : Sort*}
    (U : ι → Subfunctor F) : (⨆ i, U i).whiskerLeft φ = ⨆ i, (U i).whiskerLeft φ := by
  ext A : 2
  simp only [whiskerLeft_obj, iSup_obj]

/-- An element lies in the restriction of {lean}`⨆ i, U i` iff it lies in some $`U(i)`. -/
lemma mem_whiskerLeft_iSup_obj_iff {C' : Type*} [Category* C'] (φ : C' ⥤ C) {ι : Sort*}
    (U : ι → Subfunctor F) {A : C'} (x : F.obj (φ.obj A)) :
    x ∈ ((⨆ i, U i).whiskerLeft φ).obj A ↔ ∃ i, x ∈ (U i).obj (φ.obj A) := by
  rw [mem_whiskerLeft_obj_iff, iSup_obj, Set.mem_iUnion]

/-- Restricting {lean}`U.toFunctor` along {lean}`φ` is naturally isomorphic to
{lean}`(U.whiskerLeft φ).toFunctor`. Use this to transport between the two functors in modules where
they are not definitionally equal. -/
def whiskerLeftToFunctorIso {C' : Type*} [Category* C'] (φ : C' ⥤ C) (U : Subfunctor F) :
    φ ⋙ U.toFunctor ≅ (U.whiskerLeft φ).toFunctor :=
  Iso.refl _

/-- The forward component of {name}`whiskerLeftToFunctorIso` preserves the underlying element. -/
@[simp]
lemma whiskerLeftToFunctorIso_hom_app_val {C' : Type*} [Category* C'] (φ : C' ⥤ C)
    (U : Subfunctor F) (A : C') (x : U.obj (φ.obj A)) :
    dsimp% only [Functor.comp_obj, toFunctor_obj]
      ((U.whiskerLeftToFunctorIso φ).hom.app A x).val = x.val :=
  (rfl)

/-- The inverse component of {name}`whiskerLeftToFunctorIso` preserves the underlying element. -/
@[simp]
lemma whiskerLeftToFunctorIso_inv_app_val {C' : Type*} [Category* C'] (φ : C' ⥤ C)
    (U : Subfunctor F) (A : C') (x : (U.whiskerLeft φ).obj A) :
    dsimp% only [Functor.comp_obj, toFunctor_obj]
      ((U.whiskerLeftToFunctorIso φ).inv.app A x).val = x.val :=
  (rfl)


section Graph

universe w

open MonoidalCategory

/-- The graph subfunctor of $`q : L \longrightarrow E` inside $`E \otimes L`, consisting of pairs
$`(e, l)` with $`q_B(l) = e`. -/
def graph {E L : C ⥤ Type w} (q : L ⟶ E) : Subfunctor (E ⊗ L) where
  obj B := { p : E.obj B × L.obj B | q.app B p.snd = p.fst }
  map g p hp := by
    simp only [Set.mem_preimage] at hp ⊢
    exact (NatTrans.naturality_apply q g p.snd).trans (congrArg (E.map g) hp)

/-- Membership in {lean}`(Subfunctor.graph q).obj B` holds iff {lean}`q.app B p.snd = p.fst`. -/
@[simp]
lemma mem_graph_obj {E L : C ⥤ Type w} (q : L ⟶ E) {B : C} (p : E.obj B × L.obj B) :
    p ∈ (graph q).obj B ↔ q.app B p.snd = p.fst :=
  Iff.rfl

end Graph

/-- A commuting square {lean}`v₁ ≫ φ.whiskerLeft q = q' ≫ v` sends sections of
{lean}`Subfunctor.graph q'` into {lean}`Subfunctor.graph q`. -/
lemma mem_graph_of_comm {C' : Type*} [Category* C'] (φ : C' ⥤ C)
    {E L : C ⥤ Type w} {E' L' : C' ⥤ Type w}
    {v : E' ⟶ φ ⋙ E} {q : L ⟶ E} {q' : L' ⟶ E'} {v₁ : L' ⟶ φ ⋙ L}
    (hw : v₁ ≫ φ.whiskerLeft q = q' ≫ v) (D : C') (e' : E'.obj D) (l' : L'.obj D)
    (hl' : (e', l') ∈ (graph q').obj D) :
    (v.app D e', v₁.app D l') ∈ (graph q).obj (φ.obj D) :=
  (mem_graph_obj q _).mpr <|
    (ConcreteCategory.congr_hom (NatTrans.congr_app hw D) l').trans
      (congrArg (v.app D) ((mem_graph_obj q' _).mp hl'))

end CategoryTheory.Subfunctor
