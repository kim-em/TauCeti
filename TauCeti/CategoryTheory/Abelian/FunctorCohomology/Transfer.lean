/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
public import TauCeti.CategoryTheory.Subfunctor.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Transfer quotient and norm map for functor cohomology

Given a finite family of morphisms $`f : \iota \to (V' \longrightarrow V'')` of functors from $`C`
to $`\operatorname{Type}_w` over $`V` (so $`f i \gg p' = p` for $`p : V' \longrightarrow V` and
$`p' : V'' \longrightarrow V`), we construct the transfer quotient $`Q` of $`\mathbb{Z}[V']` by the
differences of _permuted pairs_ in $`V' \times_V V'` ($`\operatorname{fiberPairFunctor}(p)`,
{forward}`CategoryTheory.permutedPairs` of $`f` and $`p`), together with
$`m : \mathbb{Z}[V'] \longrightarrow Q`
({forward (full := CategoryTheory.transferProj)}`transferProj`),
$`l : Q \longrightarrow \mathbb{Z}[V]`
({forward (full := CategoryTheory.transferDescent)}`transferDescent`), and
$`\nu : Q \longrightarrow \mathbb{Z}[V'']`
({forward (full := CategoryTheory.transferNorm)}`transferNorm`). They satisfy
$`m \gg l = \mathbb{Z}[p]`, $`m \gg \nu = \sum_i \mathbb{Z}[f(i)]`, and
$`\nu \gg \mathbb{Z}[p'] = \operatorname{card}(\iota) \cdot l` (inducing the corresponding transfer
relation
{forward (full := CategoryTheory.precomp_transferNorm_comp_free)}`precomp_transferNorm_comp_free` on
$`\operatorname{Ext}^n(-, F)`), while fibre differences vanish locally on
{forward_lean (ns := CategoryTheory)}`permutedPairs f p` and generators in
{name (full := CategoryTheory.Subfunctor.range)}`Subfunctor.range` of $`p` lie in the image of
$`l`.

## Provenance

Adapted from the source's definition of permuted pairs and the source's lemma on the existence of a
transfer map (the source file src/Lib/Cohomology/Etale/RelativeChains.lean) in
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC), using Mathlib's
{name (full := CategoryTheory.Limits.Types.PullbackObj)}`Types.PullbackObj`,
{name}`AddCommGrpCat.free`, {name (full := CategoryTheory.Subfunctor)}`Subfunctor`,
{name (full := CategoryTheory.Limits.cokernel)}`cokernel`, and $`\operatorname{Ext}`.
-/

public section

open CategoryTheory Limits Abelian

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {V V' V'' : C ⥤ Type w}

/-- The subfunctor of $`V' \times_V V'` consisting of _permuted pairs_: pairs $`(w_0, w_1)` in a
fibre of {lean}`p` whose tuples $`(f i c w_1)_i` and $`(f i c w_0)_i` agree up to a permutation of
{lean}`ι`.
-/
def permutedPairs {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) :
    Subfunctor (fiberPairFunctor p) where
  obj c := { x : (fiberPairFunctor p).obj c |
    ∃ e : ι ≃ ι, ∀ i : ι, (f i).app c x.val.snd = (f (e i)).app c x.val.fst }
  map g := fun x ⟨e, he⟩ ↦ ⟨e, fun i ↦
    (NatTrans.naturality_apply (f i) g x.val.snd).trans
      ((congrArg (V''.map g) (he i)).trans (NatTrans.naturality_apply (f (e i)) g x.val.fst).symm)⟩

/-- Membership characterization for {lean}`permutedPairs f p`. -/
@[simp]
theorem mem_permutedPairs_iff {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) {c : C}
    (x : (fiberPairFunctor p).obj c) :
    x ∈ (permutedPairs f p).obj c ↔
      ∃ e : ι ≃ ι, ∀ i : ι, (f i).app c x.val.snd = (f (e i)).app c x.val.fst :=
  Iff.rfl

section Transfer

variable {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V)

/-- The difference morphism
$`\mathbb{Z}[\operatorname{permutedPairs}(f, p)] \longrightarrow \mathbb{Z}[V']` sending
$`[(w_0, w_1)] \mapsto [w_0] - [w_1]`. -/
noncomputable def transferDiff :
    (permutedPairs f p).toFunctor ⋙ AddCommGrpCat.free ⟶ V' ⋙ AddCommGrpCat.free :=
  Functor.whiskerRight ((permutedPairs f p).ι ≫ fiberPairFst p) AddCommGrpCat.free -
    Functor.whiskerRight ((permutedPairs f p).ι ≫ fiberPairSnd p) AddCommGrpCat.free

/-- On a generator {lean}`FreeAddCommGroup.of y`, {lean}`transferDiff f p` sends $`[y]` to
{lean}`FreeAddCommGroup.of y.val.val.fst - FreeAddCommGroup.of y.val.val.snd`. -/
theorem transferDiff_app_of {c : C} (y : ((permutedPairs f p).toFunctor).obj c) :
    (transferDiff f p).app c (FreeAddCommGroup.of y) =
      FreeAddCommGroup.of y.val.val.fst - FreeAddCommGroup.of y.val.val.snd := by
  -- Holds definitionally by unfolding `transferDiff`, `whiskerRight`, and `AddCommGrpCat.free.map`
  -- on `FreeAddCommGroup.of` (defeq to `AddCommGrpCat.freeMk`), while keeping `fiberPairFst`/
  -- `fiberPairSnd` unexposed so simpa finishes via `fiberPairFst_app`/`fiberPairSnd_app`.
  have h : (transferDiff f p).app c (FreeAddCommGroup.of y) =
      FreeAddCommGroup.of (((permutedPairs f p).ι ≫ fiberPairFst p).app c y) -
        FreeAddCommGroup.of (((permutedPairs f p).ι ≫ fiberPairSnd p).app c y) := rfl
  simpa [NatTrans.comp_app, ConcreteCategory.comp_apply] using h

/-- The transfer quotient $`Q = \operatorname{coker}(\operatorname{transferDiff}(f, p))` of
$`\mathbb{Z}[V']` by permuted-pair differences. -/
noncomputable def transferQuot : C ⥤ AddCommGrpCat.{w} := cokernel (transferDiff f p)

/-- The quotient epimorphism $`m : \mathbb{Z}[V'] \longrightarrow Q`. -/
noncomputable def transferProj : V' ⋙ AddCommGrpCat.free ⟶ transferQuot f p :=
  cokernel.π (transferDiff f p)

instance : Epi (transferProj f p) := inferInstanceAs (Epi (cokernel.π (transferDiff f p)))

/-- {lean}`transferProj f p` annihilates {lean}`transferDiff f p`. -/
@[reassoc (attr := simp)]
theorem transferDiff_comp_transferProj : transferDiff f p ≫ transferProj f p = 0 :=
  cokernel.condition (transferDiff f p)

/-- $`\mathbb{Z}[p]` annihilates {lean}`transferDiff f p` because {lean}`p` agrees on both entries
of a fibre pair. -/
@[reassoc (attr := simp)]
theorem transferDiff_comp_free :
    transferDiff f p ≫ Functor.whiskerRight p AddCommGrpCat.free = 0 := by
  rw [transferDiff, Preadditive.sub_comp, ← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp,
    Category.assoc, Category.assoc, fiberPairFst_comp, sub_self]

/-- The descent morphism $`l : Q \longrightarrow \mathbb{Z}[V]` induced by $`\mathbb{Z}[p]`. -/
noncomputable def transferDescent : transferQuot f p ⟶ V ⋙ AddCommGrpCat.free :=
  cokernel.desc _ (Functor.whiskerRight p AddCommGrpCat.free) (transferDiff_comp_free f p)

/-- First transfer identity: $`m \gg l = \mathbb{Z}[p]`. -/
@[reassoc (attr := simp)] theorem transferProj_comp_transferDescent :
    transferProj f p ≫ transferDescent f p = Functor.whiskerRight p AddCommGrpCat.free :=
  cokernel.π_desc _ _ _

/-- $`\sum_i \mathbb{Z}[f(i)]` annihilates {lean}`transferDiff f p` because permuted pairs reorder
the summands.
-/
theorem transferDiff_comp_sum_free [Fintype ι] :
    transferDiff f p ≫ ∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free = 0 := by
  refine NatTrans.ext (funext fun c ↦ AddCommGrpCat.hom_ext <|
    FreeAddCommGroup.lift.symm.injective (funext fun y ↦ ?_))
  obtain ⟨e, he⟩ := y.property
  let ev : (((permutedPairs f p).toFunctor ⋙ AddCommGrpCat.free).obj c ⟶
      (V'' ⋙ AddCommGrpCat.free).obj c) →+ ((V'' ⋙ AddCommGrpCat.free).obj c) :=
    (AddMonoidHom.eval (FreeAddCommGroup.of y)).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  have h1 : ev ((transferDiff f p ≫ ∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free).app c) =
      0 := by
    rw [transferDiff, Preadditive.sub_comp, Preadditive.comp_sum, Preadditive.comp_sum,
      NatTrans.app_sub, NatTrans.app_sum, NatTrans.app_sum, map_sub, map_sum, map_sum, sub_eq_zero]
    -- Holds definitionally by unfolding `ev`, `AddCommGrpCat.homAddEquiv`, `AddMonoidHom.eval`,
    -- and `AddCommGrpCat.free.map` on `FreeAddCommGroup.of`, independent of `fiberPairFst`/
    -- `fiberPairSnd` so those remain unexposed.
    have hev (g : (permutedPairs f p).toFunctor ⟶ V'') :
        ev ((Functor.whiskerRight g AddCommGrpCat.free).app c) =
          FreeAddCommGroup.of (g.app c y) := rfl
    exact (Fintype.sum_equiv e _ _ fun i ↦ by
      rw [← Functor.whiskerRight_comp, ← Functor.whiskerRight_comp, hev, hev]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Subfunctor.ι_app,
        fiberPairFst_app, fiberPairSnd_app]
      exact congrArg FreeAddCommGroup.of (he i)).symm
  -- `FreeAddCommGroup.lift.symm g y` is definitionally `g (FreeAddCommGroup.of y) = ev g`.
  exact h1

/-- The transfer norm morphism $`\nu : Q \longrightarrow \mathbb{Z}[V'']` induced by
$`\sum_i \mathbb{Z}[f(i)]`.
-/
noncomputable def transferNorm [Fintype ι] : transferQuot f p ⟶ V'' ⋙ AddCommGrpCat.free :=
  cokernel.desc _ (∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free)
    (transferDiff_comp_sum_free f p)

/-- Second transfer identity: $`m \gg \nu = \sum_i \mathbb{Z}[f(i)]`. -/
@[reassoc (attr := simp)] theorem transferProj_comp_transferNorm [Fintype ι] :
    transferProj f p ≫ transferNorm f p = ∑ i : ι, Functor.whiskerRight (f i) AddCommGrpCat.free :=
  cokernel.π_desc _ _ _

/-- Third transfer identity: if $`f i \gg p' = p` for all $`i`, then
$`\nu \gg \mathbb{Z}[p'] = |\iota| \cdot l`. -/
@[reassoc]
theorem transferNorm_comp_free [Fintype ι] {p' : V'' ⟶ V} (hf : ∀ i : ι, f i ≫ p' = p) :
    transferNorm f p ≫ Functor.whiskerRight p' AddCommGrpCat.free =
      Fintype.card ι • transferDescent f p := by
  refine (cancel_epi (transferProj f p)).mp ?_
  rw [transferProj_comp_transferNorm_assoc, Preadditive.sum_comp, Linear.comp_smul,
    transferProj_comp_transferDescent]
  simp_rw [← Functor.whiskerRight_comp, hf, Finset.sum_const, Finset.card_univ]

/-- On $`\operatorname{Ext}^n(-, F)`, pulling back along $`\mathbb{Z}[p']` followed by
{lean}`transferNorm f p` equals {lean}`Fintype.card ι` times pulling back along
{lean}`transferDescent f p`. -/
theorem precomp_transferNorm_comp_free [HasExt.{t} (C ⥤ AddCommGrpCat.{w})] [Fintype ι]
    {p' : V'' ⟶ V} (hf : ∀ i : ι, f i ≫ p' = p) (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : Ext.{t} (V ⋙ AddCommGrpCat.free) F n) :
    (Ext.mk₀ (transferNorm f p)).comp
        ((Ext.mk₀ (Functor.whiskerRight p' AddCommGrpCat.free)).comp x (zero_add n)) (zero_add n) =
      Fintype.card ι • (Ext.mk₀ (transferDescent f p)).comp x (zero_add n) := by
  -- `Ext.addEquiv₀.symm g` is definitionally `Ext.mk₀ g`, and
  -- `(Ext.bilinearComp _ _ _ 0 n n (zero_add n)).flip x α` is definitionally
  -- `α.comp x (zero_add n)`.
  have hsmul : Ext.mk₀ (Fintype.card ι • transferDescent f p) =
      Fintype.card ι • Ext.mk₀ (transferDescent f p) :=
    map_nsmul Ext.addEquiv₀.symm (Fintype.card ι) (transferDescent f p)
  rw [← Ext.comp_assoc _ _ x rfl (zero_add n) (zero_add n), Ext.mk₀_comp_mk₀,
    transferNorm_comp_free f p hf, hsmul]
  exact map_nsmul ((Ext.bilinearComp _ _ _ 0 n n (zero_add n)).flip x) (Fintype.card ι)
    (Ext.mk₀ (transferDescent f p))

/-- Any fibre pair $`(w_0, w_1)` landing in {lean}`permutedPairs f p` after
$`g : c \longrightarrow d` has $`[w_0] - [w_1]` killed in {lean}`transferQuot f p` after {lean}`g`.
-/
theorem transferProj_sub_map_eq_zero_of_mem_permutedPairs {c d : C}
    (x : (fiberPairFunctor p).obj c) (g : c ⟶ d)
    (hg : (fiberPairFunctor p).map g x ∈ (permutedPairs f p).obj d) :
    (transferQuot f p).map g ((transferProj f p).app c
      (FreeAddCommGroup.of x.val.fst - FreeAddCommGroup.of x.val.snd)) = 0 := by
  have hnat := NatTrans.naturality_apply (transferProj f p) g
    (FreeAddCommGroup.of x.val.fst - FreeAddCommGroup.of x.val.snd)
  have hcond := ConcreteCategory.congr_hom
    (NatTrans.congr_app (transferDiff_comp_transferProj f p) d)
    (FreeAddCommGroup.of ⟨(fiberPairFunctor p).map g x, hg⟩)
  have hmap : (V' ⋙ AddCommGrpCat.free).map g
      (FreeAddCommGroup.of x.val.fst - FreeAddCommGroup.of x.val.snd) =
      (transferDiff f p).app d (FreeAddCommGroup.of ⟨(fiberPairFunctor p).map g x, hg⟩) := by
    rw [transferDiff_app_of]
    exact map_sub _ _ _
  exact hnat.symm.trans ((congrArg ((transferProj f p).app d) hmap).trans
    (hcond.trans (by rw [NatTrans.app_zero]; exact AddMonoidHom.zero_apply _)))

/-- Every generator $`[y]` with {lean}`y ∈ (Subfunctor.range p).obj c` lies in the image of
{lean}`(transferDescent f p).app c`. -/
theorem mem_range_transferDescent_of_mem_range {c : C} {y : V.obj c}
    (hy : y ∈ (Subfunctor.range p).obj c) :
    FreeAddCommGroup.of y ∈ Set.range ((transferDescent f p).app c) := by
  obtain ⟨w, rfl⟩ := hy
  exact ⟨(transferProj f p).app c (FreeAddCommGroup.of w), ConcreteCategory.congr_hom
    (NatTrans.congr_app (transferProj_comp_transferDescent f p) c) (FreeAddCommGroup.of w)⟩

end Transfer

end CategoryTheory
