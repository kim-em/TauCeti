/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.CategoryTheory.Subfunctor.Basic

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

set_option doc.verso true

/-!
# Families of ideals and closed-locus quotients for functors to rings

For a functor $`\iota : C \longrightarrow \mathrm{CommRingCat}`, a _family of ideals_ $`I` of
$`\iota` ({forward}`CategoryTheory.IdealFamily`) assigns an ideal $`I.\operatorname{ideal}(c)` of
$`\iota(c)` to each $`c : C` such that the extension of $`I.\operatorname{ideal}(a)` along
$`\iota(f)` is $`I.\operatorname{ideal}(b)` for every $`f : a \longrightarrow b`.

## Main definitions and results

* {forward}`CategoryTheory.killingMaps`, for $`\iota` and an ideal $`I` of $`\iota(c)`: the
  subfunctor of the corepresentable functor $`\operatorname{Hom}(c, -)` of morphisms sending $`I`
  to $`\bot`, with {forward}`CategoryTheory.mem_killingMaps_iff`,
  {forward}`CategoryTheory.killingMaps_antitone`, and
  {forward}`CategoryTheory.IdealFamily.mem_killingMaps_iff_ideal_eq_bot`.
* {forward}`CategoryTheory.IdealFamily.ideal_eq_bot_of_hom` and
  {forward}`CategoryTheory.IdealFamily.ideal_eq_top_of_hom`: propagation of
  $`I.\operatorname{ideal}(a) = \bot` and $`I.\operatorname{ideal}(a) = \top` along morphisms
  $`f : a \longrightarrow b`.
* {forward}`CategoryTheory.IdealFamily.whiskerLeft`
  ({forward}`CategoryTheory.IdealFamily.whiskerLeft_ideal`),
  {forward}`CategoryTheory.IdealFamily.botLocus`
  ({forward}`CategoryTheory.IdealFamily.mem_botLocus_iff`,
  {forward}`CategoryTheory.IdealFamily.botLocus_whiskerLeft`,
  {forward}`CategoryTheory.IdealFamily.preimage_botLocus_eq_killingMaps`), and
  {forward}`CategoryTheory.IdealFamily.topLocus`
  ({forward}`CategoryTheory.IdealFamily.mem_topLocus_iff`,
  {forward}`CategoryTheory.IdealFamily.topLocus_whiskerLeft`): pull-back and closed/open locus
  subfunctors of the constant functor on $`C` with value {name}`PUnit`.
* {forward}`CategoryTheory.IdealFamily.exists_notMem_eq_top` and
  {forward}`CategoryTheory.IdealFamily.exists_notMem_map_eq_zero_or_eq_top`: if
  $`I.\operatorname{ideal}(c) \not\le m`, some $`a \notin m` forces
  $`I.\operatorname{ideal}(d) = \top` along every morphism $`f : c \longrightarrow d` inverting
  $`a`; combined with local vanishing when $`I.\operatorname{ideal}(c) \le m`, a section vanishes
  or lands where $`I = \top` on a Zariski neighbourhood of $`m`.
* {forward}`CategoryTheory.IdealFamily.zerosKer`
  ({forward}`CategoryTheory.IdealFamily.mem_zerosKer_iff`),
  {forward}`CategoryTheory.IdealFamily.zerosCoeff`,
  {forward}`CategoryTheory.IdealFamily.toZerosCoeff`
  ({forward}`CategoryTheory.IdealFamily.toZerosCoeff_app_eq_zero_iff`,
  {forward}`CategoryTheory.IdealFamily.toZerosCoeff_app_eq_iff`,
  {forward}`CategoryTheory.IdealFamily.toZerosCoeff_app_surjective`,
  {forward}`CategoryTheory.IdealFamily.epi_toZerosCoeff`,
  {forward}`CategoryTheory.IdealFamily.toZerosCoeff_app_bijective`),
  {forward}`CategoryTheory.IdealFamily.zerosCoeffDesc`
  ({forward}`CategoryTheory.IdealFamily.zerosCoeffDesc_app_toZerosCoeff_app`,
  {forward}`CategoryTheory.IdealFamily.toZerosCoeff_comp_zerosCoeffDesc`),
  {forward}`CategoryTheory.IdealFamily.subsingleton_zerosCoeff_of_eq_top`, and
  {forward}`CategoryTheory.IdealFamily.nsmul_zerosCoeff_eq_zero`: the quotient
  $`I.\operatorname{zerosCoeff}(G)` of $`G : C \longrightarrow \mathrm{AddCommGrpCat}` by sections
  killed on the locus $`I = \bot`, its universal property, bijectivity where
  $`I.\operatorname{ideal}(d) = \bot`, vanishing where $`I.\operatorname{ideal}(c) = \top` when $`G`
  vanishes on zero rings, and preservation of $`m`-torsion at $`c`.

## References

* J. S. Milne, _Étale Cohomology_, Princeton University Press, 1980, Chapter VI.
* ShortProof: grh-lean, https://github.com/lsernau/grh-lean at commit
  cf8d57980d503952316f62ee86a46790e7d60e8c, Apache 2.0, Copyright 2026 Anthropic, PBC, file
  [src/Lib/Cohomology/TorsionTheories.lean](https://github.com/lsernau/grh-lean/blob/cf8d57980d503952316f62ee86a46790e7d60e8c/src/Lib/Cohomology/TorsionTheories.lean)
  (the source's definitions of ideal families, killing maps, whiskering, the bottom and top loci
  and the closed-locus quotient with its comparison map, and its lemmas on the existence of a
  non-member forcing the top ideal and on the bijectivity of the comparison map).
-/

public section

open CategoryTheory

universe w w' v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- A _family of ideals_ for {lean}`ι : C ⥤ CommRingCat`: an ideal $`\operatorname{ideal}(c)` of
$`\iota(c)` at each object $`c : C` such that the extension of $`\operatorname{ideal}(a)` along
$`\iota(f)` (the ideal of $`\iota(b)` it generates) is $`\operatorname{ideal}(b)` for every
$`f : a \longrightarrow b`. -/
@[ext]
structure IdealFamily (ι : C ⥤ CommRingCat.{w'}) where
  /-- The ideal $`\operatorname{ideal}(c)` of the ring {lean}`ι.obj c`. -/
  ideal (c : C) : Ideal (ι.obj c)
  /-- For every morphism $`f : a \longrightarrow b`, the image of $`\operatorname{ideal}(a)`
  generates $`\operatorname{ideal}(b)`. -/
  map_eq {a b : C} (f : a ⟶ b) : (ideal a).map (ι.map f).hom = ideal b

attribute [simp] IdealFamily.map_eq

/-- For an ideal {lean}`I` of {lean}`ι.obj c`, the subfunctor of
{lean}`coyoneda.obj (Opposite.op c)` of morphisms $`f : c \longrightarrow d` whose ring map sends
{lean}`I` to $`\bot`. -/
def killingMaps (ι : C ⥤ CommRingCat.{w'}) {c : C} (I : Ideal (ι.obj c)) :
    Subfunctor (coyoneda.obj (Opposite.op c)) where
  obj d := {f : c ⟶ d | I.map (ι.map f).hom = ⊥}
  map {d d'} g := fun f hf ↦ by
    simp_all [← Ideal.map_map]

/-- A morphism $`f : c \longrightarrow d` lies in {lean}`killingMaps ι I` iff {lean}`ι.map f` sends
{lean}`I` to $`\bot`. -/
@[simp]
lemma mem_killingMaps_iff {ι : C ⥤ CommRingCat.{w'}} {c d : C} (I : Ideal (ι.obj c))
    (f : c ⟶ d) : f ∈ (killingMaps ι I).obj d ↔ I.map (ι.map f).hom = ⊥ := by rfl

/-- Larger ideals have smaller subfunctors of killing maps. -/
lemma killingMaps_antitone {ι : C ⥤ CommRingCat.{w'}} {c : C} :
    Antitone (killingMaps ι (c := c)) := fun _ _ h _ f hf ↦
  (mem_killingMaps_iff _ f).2
    (le_bot_iff.mp ((Ideal.map_mono h).trans ((mem_killingMaps_iff _ f).1 hf).le))

namespace IdealFamily

variable {ι : C ⥤ CommRingCat.{w'}} (I : IdealFamily ι)

/-- If {lean}`I.ideal a = ⊥`, then {lean}`I.ideal b = ⊥` for any morphism
$`f : a \longrightarrow b`. -/
lemma ideal_eq_bot_of_hom {a b : C} (f : a ⟶ b) (h : I.ideal a = ⊥) : I.ideal b = ⊥ := by
  rw [← I.map_eq f, h, Ideal.map_bot]

/-- If {lean}`I.ideal a = ⊤`, then {lean}`I.ideal b = ⊤` for any morphism
$`f : a \longrightarrow b`. -/
lemma ideal_eq_top_of_hom {a b : C} (f : a ⟶ b) (h : I.ideal a = ⊤) : I.ideal b = ⊤ := by
  rw [← I.map_eq f, h, Ideal.map_top]

/-- For a family of ideals {lean}`I`, a morphism $`f : c \longrightarrow d` kills {lean}`I.ideal c`
iff {lean}`I.ideal d = ⊥`. -/
lemma mem_killingMaps_iff_ideal_eq_bot {c d : C} (f : c ⟶ d) :
    f ∈ (killingMaps ι (I.ideal c)).obj d ↔ I.ideal d = ⊥ := by
  rw [mem_killingMaps_iff, I.map_eq f]

/-- Pull-back of a family of ideals along a functor {lean}`φ : C' ⥤ C`. -/
def whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) : IdealFamily (φ ⋙ ι) where
  ideal c := I.ideal (φ.obj c)
  map_eq f := I.map_eq (φ.map f)

/-- The ideal of {lean}`I.whiskerLeft φ` at {lean}`c` is {lean}`I.ideal (φ.obj c)`. -/
@[simp]
lemma whiskerLeft_ideal {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) (c : C') :
    (I.whiskerLeft φ).ideal c = I.ideal (φ.obj c) := by rfl

/-- Subfunctor of {lean}`(Functor.const C).obj PUnit` non-empty exactly where {lean}`I.ideal` is
$`\bot` at the object $`c`. -/
def botLocus : Subfunctor ((Functor.const C).obj PUnit.{w + 1}) where
  obj c := {_x : PUnit.{w + 1} | I.ideal c = ⊥}
  map {a b} f := fun _ hx ↦ by
    simp only [Functor.const_obj_obj, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    exact I.ideal_eq_bot_of_hom f hx

/-- The unique point lies in {lean}`I.botLocus` at {lean}`c` iff {lean}`I.ideal c = ⊥`. -/
@[simp]
lemma mem_botLocus_iff {c : C} (x : PUnit.{w + 1}) :
    x ∈ (I.botLocus.{w}).obj c ↔ I.ideal c = ⊥ := by rfl

/-- Subfunctor of {lean}`(Functor.const C).obj PUnit` non-empty exactly where {lean}`I.ideal` is
$`\top` at the object $`c`. -/
def topLocus : Subfunctor ((Functor.const C).obj PUnit.{w + 1}) where
  obj c := {_x : PUnit.{w + 1} | I.ideal c = ⊤}
  map {a b} f := fun _ hx ↦ by
    simp only [Functor.const_obj_obj, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    exact I.ideal_eq_top_of_hom f hx

/-- The unique point lies in {lean}`I.topLocus` at {lean}`c` iff {lean}`I.ideal c = ⊤`. -/
@[simp]
lemma mem_topLocus_iff {c : C} (x : PUnit.{w + 1}) :
    x ∈ (I.topLocus.{w}).obj c ↔ I.ideal c = ⊤ := by rfl

/-- {name}`botLocus` commutes with whiskering along a functor {lean}`φ : C' ⥤ C`. -/
lemma botLocus_whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) :
    (I.whiskerLeft φ).botLocus.{w} = (I.botLocus.{w}).whiskerLeft φ := by
  ext c x; rw [Subfunctor.whiskerLeft_obj]
  exact (mem_botLocus_iff (I.whiskerLeft φ) x).trans (I.mem_botLocus_iff x).symm

/-- {name}`topLocus` commutes with whiskering along a functor {lean}`φ : C' ⥤ C`. -/
lemma topLocus_whiskerLeft {C' : Type u'} [Category.{v'} C'] (φ : C' ⥤ C) :
    (I.whiskerLeft φ).topLocus.{w} = (I.topLocus.{w}).whiskerLeft φ := by
  ext c x; rw [Subfunctor.whiskerLeft_obj]
  exact (mem_topLocus_iff (I.whiskerLeft φ) x).trans (I.mem_topLocus_iff x).symm

/-- If {lean}`m` is an ideal of {lean}`ι.obj c` not containing {lean}`I.ideal c`, some $`a \notin m`
forces {lean}`I.ideal` to be $`\top` at $`d` along every morphism $`f : c \longrightarrow d` for
which $`\iota(f)(a)` is a unit. -/
lemma exists_notMem_eq_top {c : C} {m : Ideal (ι.obj c)} (h : ¬I.ideal c ≤ m) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → I.ideal d = ⊤ := by
  obtain ⟨a, haI, ham⟩ := not_le_iff_exists_mem_notMem.mp h
  exact ⟨a, ham, fun d f hf ↦
    Ideal.eq_top_of_isUnit_mem _ ((I.map_eq f).le (Ideal.mem_map_of_mem _ haI)) hf⟩

/-- Subgroup of sections of {lean}`G.obj c` killed by every $`f : c \longrightarrow d` with
{lean}`I.ideal` equal to $`\bot` at $`d`. -/
def zerosKer (G : C ⥤ AddCommGrpCat.{w}) (c : C) : AddSubgroup (G.obj c) where
  carrier := {x : G.obj c | ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0}
  zero_mem' _ f _ := map_zero (G.map f).hom
  add_mem' hx hy d f hd := by rw [map_add, hx d f hd, hy d f hd, add_zero]
  neg_mem' hx d f hd := by rw [map_neg, hx d f hd, neg_zero]

/-- Membership in {lean}`I.zerosKer G c`: vanishing along every $`f : c \longrightarrow d` with
{lean}`I.ideal` equal to $`\bot` at $`d`. -/
@[simp]
lemma mem_zerosKer_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    x ∈ I.zerosKer G c ↔ ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0 := by rfl

/-- Quotient of {lean}`G : C ⥤ AddCommGrpCat` modulo sections killed on all objects where
$`I = \bot`. -/
def zerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : C ⥤ AddCommGrpCat.{w} where
  obj c := AddCommGrpCat.of (G.obj c ⧸ I.zerosKer G c)
  map {a b} f := AddCommGrpCat.ofHom
    (QuotientAddGroup.map (I.zerosKer G a) (I.zerosKer G b) (G.map f).hom (by
      intro x hx
      rw [AddSubgroup.mem_comap, I.mem_zerosKer_iff]
      intro d g hd
      rw [← Functor.map_comp_apply]
      exact (I.mem_zerosKer_iff G x).mp hx d (f ≫ g) hd))
  map_id _ := by ext x; simp
  map_comp _ _ := by
    ext x
    simp

@[local simp]
private lemma zerosCoeff_map_mk (G : C ⥤ AddCommGrpCat.{w}) {a b : C} (f : a ⟶ b) (x : G.obj a) :
    (I.zerosCoeff G).map f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (G.map f x) := by
  dsimp [zerosCoeff]
  exact QuotientAddGroup.map_mk (I.zerosKer G a) (I.zerosKer G b) (G.map f).hom _ x

/-- The canonical quotient morphism {lean}`G ⟶ I.zerosCoeff G`. -/
def toZerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : G ⟶ I.zerosCoeff G where
  app c := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (I.zerosKer G c))
  naturality {_ _} f := by
    ext x
    exact (I.zerosCoeff_map_mk G f x).symm

private lemma toZerosCoeff_app_apply (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    (I.toZerosCoeff G).app c x = QuotientAddGroup.mk x :=
  rfl

/-- {lean}`(I.toZerosCoeff G).app c x = 0` iff {lean}`x` dies along every $`f : c \longrightarrow d`
with {lean}`I.ideal` equal to $`\bot` at $`d`. -/
lemma toZerosCoeff_app_eq_zero_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x : G.obj c) :
    (I.toZerosCoeff G).app c x = 0 ↔ ∀ (d : C) (f : c ⟶ d), I.ideal d = ⊥ → G.map f x = 0 := by
  rw [I.toZerosCoeff_app_apply]
  exact (QuotientAddGroup.eq_zero_iff x).trans (I.mem_zerosKer_iff G x)

/-- Two sections of {lean}`G.obj c` have the same image under {lean}`(I.toZerosCoeff G).app c` iff
their difference lies in {lean}`I.zerosKer G c`. -/
lemma toZerosCoeff_app_eq_iff (G : C ⥤ AddCommGrpCat.{w}) {c : C} (x y : G.obj c) :
    (I.toZerosCoeff G).app c x = (I.toZerosCoeff G).app c y ↔ x - y ∈ I.zerosKer G c := by
  rw [← sub_eq_zero, ← map_sub, toZerosCoeff_app_eq_zero_iff, mem_zerosKer_iff]

/-- Each component of {lean}`I.toZerosCoeff G` is surjective. -/
lemma toZerosCoeff_app_surjective (G : C ⥤ AddCommGrpCat.{w}) (c : C) :
    Function.Surjective ((I.toZerosCoeff G).app c) := fun y ↦ by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  exact ⟨x, I.toZerosCoeff_app_apply G x⟩

/-- The canonical quotient natural transformation {lean}`I.toZerosCoeff G` is an epimorphism. -/
instance epi_toZerosCoeff (G : C ⥤ AddCommGrpCat.{w}) : Epi (I.toZerosCoeff G) :=
  have (c : C) : Epi ((I.toZerosCoeff G).app c) :=
    ConcreteCategory.epi_of_surjective _ (I.toZerosCoeff_app_surjective G c)
  NatTrans.epi_of_epi_app (I.toZerosCoeff G)

/-- Universal property of {lean}`I.zerosCoeff G`: a natural transformation
$`\alpha : G \longrightarrow H` vanishing on {lean}`I.zerosKer G` descends to a natural
transformation {lean}`I.zerosCoeff G ⟶ H`. -/
def zerosCoeffDesc {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) : I.zerosCoeff G ⟶ H where
  app c := AddCommGrpCat.ofHom
    (QuotientAddGroup.lift (I.zerosKer G c) (α.app c).hom
      (fun x hx ↦ AddMonoidHom.mem_ker.mpr (h c x hx)))
  naturality {a b} f := by
    dsimp [zerosCoeff]
    ext x
    simp [QuotientAddGroup.map_mk, QuotientAddGroup.lift_mk]

private lemma zerosCoeffDesc_app_mk {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) (c : C) (x : G.obj c) :
    (I.zerosCoeffDesc α h).app c (QuotientAddGroup.mk x) = α.app c x :=
  rfl

/-- Evaluating {lean}`I.zerosCoeffDesc α h` on the image of {lean}`I.toZerosCoeff G` recovers
{lean}`α`. -/
@[simp]
lemma zerosCoeffDesc_app_toZerosCoeff_app {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) (c : C) (x : G.obj c) :
    (I.zerosCoeffDesc α h).app c ((I.toZerosCoeff G).app c x) = α.app c x := by
  rw [I.toZerosCoeff_app_apply, I.zerosCoeffDesc_app_mk]

/-- Composing {lean}`I.toZerosCoeff G` with {lean}`I.zerosCoeffDesc α h` recovers {lean}`α`. -/
@[reassoc (attr := simp)]
lemma toZerosCoeff_comp_zerosCoeffDesc {G H : C ⥤ AddCommGrpCat.{w}} (α : G ⟶ H)
    (h : ∀ c x, x ∈ I.zerosKer G c → α.app c x = 0) :
    I.toZerosCoeff G ≫ I.zerosCoeffDesc α h = α := by
  ext c x
  simp

/-- At an object {lean}`d` with {lean}`I.ideal d = ⊥`, {lean}`(I.toZerosCoeff G).app d` is
bijective. -/
lemma toZerosCoeff_app_bijective (G : C ⥤ AddCommGrpCat.{w}) {d : C} (h_bot : I.ideal d = ⊥) :
    Function.Bijective ((I.toZerosCoeff G).app d) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, I.toZerosCoeff_app_surjective G d⟩
  simpa using (I.toZerosCoeff_app_eq_zero_iff G x).mp hx d (𝟙 d) h_bot

/-- If {lean}`G` vanishes on objects whose ring is subsingleton, then {lean}`(I.zerosCoeff G).obj c`
is subsingleton whenever {lean}`I.ideal c = ⊤`. -/
lemma subsingleton_zerosCoeff_of_eq_top {G : C ⥤ AddCommGrpCat.{w}}
    (hG : ∀ d : C, Subsingleton (ι.obj d) → Subsingleton (G.obj d)) {c : C}
    (h_top : I.ideal c = ⊤) : Subsingleton ((I.zerosCoeff G).obj c) := by
  have hzero (y : (I.zerosCoeff G).obj c) : y = 0 := by
    obtain ⟨x, rfl⟩ := I.toZerosCoeff_app_surjective G c y
    refine (I.toZerosCoeff_app_eq_zero_iff G x).mpr fun d f hd ↦ ?_
    have h_top_d : I.ideal d = ⊤ := I.ideal_eq_top_of_hom f h_top
    have h_sub : Subsingleton (ι.obj d) :=
      (Submodule.subsingleton_iff (ι.obj d)).mp (subsingleton_of_bot_eq_top (hd.symm.trans h_top_d))
    exact (hG d h_sub).elim _ _
  exact subsingleton_of_forall_eq 0 hzero

/-- If {lean}`G.obj c` is {lean}`m`-torsion, then {lean}`(I.zerosCoeff G).obj c` is
{lean}`m`-torsion. -/
theorem nsmul_zerosCoeff_eq_zero (G : C ⥤ AddCommGrpCat.{w}) (m : ℕ) (c : C)
    (hm : ∀ x : G.obj c, m • x = 0) (y : (I.zerosCoeff G).obj c) : m • y = 0 := by
  obtain ⟨x, rfl⟩ := I.toZerosCoeff_app_surjective G c y; rw [← map_nsmul, hm x, map_zero]

/-- If {lean}`x : G.obj c` vanishes on a Zariski neighbourhood of an ideal {lean}`m` whenever
{lean}`I.ideal c ≤ m`, then {lean}`x` either vanishes or lands where $`I = \top` on a Zariski
neighbourhood of {lean}`m`. -/
theorem exists_notMem_map_eq_zero_or_eq_top (G : C ⥤ AddCommGrpCat.{w})
    {c : C} {x : G.obj c} (m : Ideal (ι.obj c))
    (hvanish : I.ideal c ≤ m →
      ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → G.map f x = 0) :
    ∃ a ∉ m, ∀ (d : C) (f : c ⟶ d), IsUnit (ι.map f a) → G.map f x = 0 ∨ I.ideal d = ⊤ := by
  by_cases hI : I.ideal c ≤ m
  · obtain ⟨a, ha, hzero⟩ := hvanish hI
    exact ⟨a, ha, fun d f hf ↦ Or.inl (hzero d f hf)⟩
  · obtain ⟨a, ha, htop⟩ := I.exists_notMem_eq_top hI
    exact ⟨a, ha, fun d f hf ↦ Or.inr (htop d f hf)⟩

/-- Under any morphism {lean}`(y : coyoneda.obj (Opposite.op c) ⟶ (Functor.const C).obj PUnit)`, the
preimage of {lean}`I.botLocus` is {lean}`killingMaps ι (I.ideal c)`. -/
@[simp]
theorem preimage_botLocus_eq_killingMaps (c : C)
    (y : coyoneda.obj (Opposite.op c) ⟶ (Functor.const C).obj PUnit.{v + 1}) :
    (I.botLocus.{v}).preimage y = killingMaps ι (I.ideal c) := by
  ext d f
  simp [I.mem_botLocus_iff, I.mem_killingMaps_iff_ideal_eq_bot]

end IdealFamily

end CategoryTheory
