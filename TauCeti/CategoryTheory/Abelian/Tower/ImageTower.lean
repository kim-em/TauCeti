/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Functor.InverseSystem
public import TauCeti.CategoryTheory.Preadditive.Tower.Lim
import TauCeti.CategoryTheory.Functor.MittagLefflerTower
import TauCeti.CategoryTheory.Subobject.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# The image towers of a tower and Boardman's $`Q` and $`RQ`

Let $`A : \mathbb{N}^{\mathrm{op}} \longrightarrow C` be a tower
$`A^0 \leftarrow A^1 \leftarrow A^2 \leftarrow \cdots` in an abelian category, with transitions
$`i : A^{s+1} \longrightarrow A^s`. For each $`s`, the images
$`\operatorname{Im}^r A^s = im(i^r : A^{s+r} \longrightarrow A^s)` decrease with $`r` and form the
_image tower_ $`r \mapsto \operatorname{Im}^r A^s` ({forward}`CategoryTheory.Functor.imageTower`),
with the inclusions as transitions. The transition $`i : A^{s+1} \longrightarrow A^s` maps
$`\operatorname{Im}^r A^{s+1}` into
$`\operatorname{Im}^{r+1} A^s \subseteq \operatorname{Im}^r A^s`, which gives morphisms of towers
$`\operatorname{imageTower}(A, s + 1) \longrightarrow \operatorname{imageTower}(A, s)`
({forward}`CategoryTheory.Functor.imageTowerMap`).

With countable products, put $`Q^s = \lim_r \operatorname{Im}^r A^s` and
$`RQ^s = \lim^1_r \operatorname{Im}^r A^s`, the kernel and cokernel of the product–difference maps
({name}`CategoryTheory.Functor.towerLim`, {name}`CategoryTheory.Functor.towerLimOne`). They form
towers $`s \mapsto Q^s` and $`s \mapsto RQ^s` ({forward}`CategoryTheory.Functor.boardmanQ`,
{forward}`CategoryTheory.Functor.boardmanRQ`). These are the terms of Boardman's double-tower
sequence
$`0 \longrightarrow \lim^1_s Q^s \longrightarrow \lim^1_s A^s \longrightarrow \lim_s RQ^s \longrightarrow 0`
(Helle–Rognes, the sequence (3.1)), which is not proved here.

We prove:

* if $`A` is pro-zero, for instance zero from some index on, then every image tower is pro-zero, so
  $`Q^s = RQ^s = 0` ({forward}`CategoryTheory.Functor.IsProZero.isZero_boardmanQ_obj`,
  {forward}`CategoryTheory.Functor.IsProZero.isZero_boardmanRQ_obj`), and the outer terms
  $`\lim^1_s Q^s` and $`\lim_s RQ^s` vanish
  ({forward}`CategoryTheory.Functor.IsProZero.isZero_towerLimOne_boardmanQ`,
  {forward}`CategoryTheory.Functor.IsProZero.isZero_towerLim_boardmanRQ`);
* if the transitions of $`A` are epimorphisms, the image towers have isomorphisms as transitions, so
  $`RQ^s = 0` ({forward}`CategoryTheory.Functor.isZero_boardmanRQ_obj_of_epi`) and
  $`\lim_s RQ^s = 0` ({forward}`CategoryTheory.Functor.isZero_towerLim_boardmanRQ_of_epi`);
* if the transitions of $`A` are epimorphisms, every $`\operatorname{Im}^r A^s` is all of $`A^s`, so
  $`Q \cong A` ({forward}`CategoryTheory.Functor.boardmanQIsoOfEpi`) and
  $`\lim^1_s Q^s \cong \lim^1_s A^s`
  ({forward}`CategoryTheory.Functor.boardmanQTowerLimOneIsoOfEpi`). Hence the transitions of $`Q`
  are isomorphisms if those of $`A` are
  ({forward}`CategoryTheory.Functor.isIso_boardmanQ_map_of_isIso`), and $`\lim^1_s Q^s = 0` if they
  are split epimorphisms
  ({forward}`CategoryTheory.Functor.isZero_towerLimOne_boardmanQ_of_isSplitEpi`).

* if the transitions of $`A` are monomorphisms, $`i^r` maps $`A^{s+r}` isomorphically onto
  $`\operatorname{Im}^r A^s`, so the image tower at $`s` is the shifted tower $`r \mapsto A^{s+r}`
  ({name}`CategoryTheory.Functor.towerShift`,
  {forward}`CategoryTheory.Functor.towerShiftIsoImageTower`), hence $`Q^s \cong \lim_r A^{s+r}` and
  $`RQ^s \cong \lim^1_r A^{s+r}` ({forward}`CategoryTheory.Functor.boardmanQObjIsoOfMono`,
  {forward}`CategoryTheory.Functor.boardmanRQObjIsoOfMono`), and the transitions
  $`Q^{s+1} \longrightarrow Q^s` and $`RQ^{s+1} \longrightarrow RQ^s` are induced by the transitions
  of $`A` ({forward}`CategoryTheory.Functor.boardmanQ_map_succ_eq_of_mono`,
  {forward}`CategoryTheory.Functor.boardmanRQ_map_succ_eq_of_mono`).

In a replete category, if the transitions $`Q^{s+1} \longrightarrow Q^s` are epimorphisms, every
projection $`\lim_s Q^s \longrightarrow Q^s` is an epimorphism (Helle–Rognes, Lemma 3.15 (c)): this
is {name (scope := "TauCeti.CategoryTheory.Limits.Replete")}`TauCeti.IsReplete.epi_π_app` for the
tower {forward}`CategoryTheory.Functor.boardmanQ` of $`A`.

## References

* G. O. Helle and J. Rognes, *Boardman's whole-plane obstruction group for Cartan–Eilenberg
  systems*, Documenta Math. 24 (2019), the sequence (3.1) and Lemma 3.15 (c).
-/

public section

noncomputable section

namespace CategoryTheory.Functor

open Limits Opposite

variable {C : Type*} [Category* C] [Abelian C] (A : ℕᵒᵖ ⥤ C)

/-- The image $`\operatorname{Im}^r A^s` of $`i^r : A^{s+r} \longrightarrow A^s`, as a subobject of
$`A^s`. -/
abbrev towerImage (s r : ℕ) : Subobject (A.obj (op s)) :=
  imageSubobject (A.towerIter s r)

/-- The images $`\operatorname{Im}^r A^s` decrease with $`r`. -/
lemma towerImage_antitone (s : ℕ) : Antitone (A.towerImage s) := fun _ _ h ↦
  imageSubobject_map_homOfLE_le (Nat.le_add_right s _) (Nat.add_le_add_left h s)

/-- The _image tower_ $`r \mapsto \operatorname{Im}^r A^s` of a tower {lean}`A` at {lean}`s`, with
the inclusions as transitions. -/
@[expose, simps]
def imageTower (s : ℕ) : ℕᵒᵖ ⥤ C where
  obj r := (A.towerImage s r.unop : C)
  map f := Subobject.ofLE _ _ (A.towerImage_antitone s (leOfHom f.unop))
  map_id _ := Subobject.ofLE_refl _
  map_comp _ _ := (Subobject.ofLE_comp_ofLE _ _ _ _ _).symm

/-- The square $`i^r_{s+1} \gg i = i \gg i^r_s` of composite transitions. -/
def towerIterSq (s r : ℕ) : Arrow.mk (A.towerIter (s + 1) r) ⟶ Arrow.mk (A.towerIter s r) :=
  Arrow.homMk' (A.map (homOfLE (by lia : s + r ≤ s + 1 + r)).op)
    (A.map (homOfLE (Nat.le_succ s)).op) (by
      simp only [towerIter, map_homOfLE_op_comp_map_homOfLE_op])

omit [Abelian C] in
/-- The left side of {name}`towerIterSq` is the transition $`A^{s+1+r} \longrightarrow A^{s+r}`. -/
@[simp]
lemma towerIterSq_left (s r : ℕ) :
    (A.towerIterSq s r).left = A.map (homOfLE (by lia : s + r ≤ s + 1 + r)).op := by
  rfl

omit [Abelian C] in
/-- The right side of {name}`towerIterSq` is the transition $`i : A^{s+1} \longrightarrow A^s`. -/
@[simp]
lemma towerIterSq_right (s r : ℕ) :
    (A.towerIterSq s r).right = A.map (homOfLE (Nat.le_succ s)).op := by
  rfl

/-- The morphism $`\operatorname{Im}^r A^{s+1} \longrightarrow \operatorname{Im}^r A^s` induced by
$`i : A^{s+1} \longrightarrow A^s`. -/
def imageTowerMapApp (s r : ℕ) : (A.towerImage (s + 1) r : C) ⟶ (A.towerImage s r : C) :=
  imageSubobjectMap (A.towerIterSq s r)

@[reassoc (attr := simp)]
lemma imageTowerMapApp_arrow (s r : ℕ) :
    A.imageTowerMapApp s r ≫ (A.towerImage s r).arrow =
      (A.towerImage (s + 1) r).arrow ≫ A.map (homOfLE (Nat.le_succ s)).op :=
  imageSubobjectMap_arrow _

/-- The morphism of image towers
$`(r \mapsto \operatorname{Im}^r A^{s+1}) \longrightarrow (r \mapsto \operatorname{Im}^r A^s)`
induced by the transition $`i : A^{s+1} \longrightarrow A^s`. -/
def imageTowerMap (s : ℕ) : A.imageTower (s + 1) ⟶ A.imageTower s where
  app r := A.imageTowerMapApp s r.unop
  naturality _ r' _ := by
    apply (cancel_mono (A.towerImage s r'.unop).arrow).1
    -- The objects of `imageTower` are the `towerImage`s only after unfolding `imageTower`, so
    -- rewriting with `imageTower_map` leaves a goal that is ill-typed at reducible transparency, on
    -- which `rw`/`simp` with `Category.assoc` fail. `change` restates the goal with `towerImage`s.
    change (Subobject.ofLE _ _ _ ≫ A.imageTowerMapApp s _) ≫ _ =
      (A.imageTowerMapApp s _ ≫ Subobject.ofLE _ _ _) ≫ _
    rw [Category.assoc, Category.assoc, imageTowerMapApp_arrow, Subobject.ofLE_arrow_assoc,
      Subobject.ofLE_arrow, imageTowerMapApp_arrow]

/-- The components of {name}`imageTowerMap` are the morphisms {name}`imageTowerMapApp`. -/
@[simp]
lemma imageTowerMap_app (s : ℕ) (r : ℕᵒᵖ) :
    (A.imageTowerMap s).app r = A.imageTowerMapApp s r.unop := by
  rfl

variable [HasCountableProducts C]

/-- Boardman's tower $`s \mapsto Q^s = \lim_r \operatorname{Im}^r A^s`, with the transitions induced
by those of {lean}`A`. -/
@[expose]
def boardmanQ : ℕᵒᵖ ⥤ C :=
  ofOpSequence (X := fun s ↦ (A.imageTower s).towerLim) fun s ↦ towerLimMap (A.imageTowerMap s)

/-- Boardman's tower $`s \mapsto RQ^s = \lim^1_r \operatorname{Im}^r A^s`, with the transitions
induced by those of {lean}`A`. -/
@[expose]
def boardmanRQ : ℕᵒᵖ ⥤ C :=
  ofOpSequence (X := fun s ↦ (A.imageTower s).towerLimOne) fun s ↦
    towerLimOneMap (A.imageTowerMap s)

@[simp]
lemma boardmanQ_obj (s : ℕ) : A.boardmanQ.obj (op s) = (A.imageTower s).towerLim :=
  rfl

@[simp]
lemma boardmanRQ_obj (s : ℕ) : A.boardmanRQ.obj (op s) = (A.imageTower s).towerLimOne :=
  rfl

/-- The transition $`Q^{s+1} \longrightarrow Q^s` is induced by the morphism of image towers. -/
@[simp]
lemma boardmanQ_map_succ (s : ℕ) :
    A.boardmanQ.map (homOfLE (Nat.le_succ s)).op = towerLimMap (A.imageTowerMap s) :=
  ofOpSequence_map_homOfLE_succ _ _

/-- The transition $`RQ^{s+1} \longrightarrow RQ^s` is induced by the morphism of image towers. -/
@[simp]
lemma boardmanRQ_map_succ (s : ℕ) :
    A.boardmanRQ.map (homOfLE (Nat.le_succ s)).op = towerLimOneMap (A.imageTowerMap s) :=
  ofOpSequence_map_homOfLE_succ _ _

variable {A}

omit [HasCountableProducts C] in
/-- If {lean}`A` is pro-zero, every image tower $`r \mapsto \operatorname{Im}^r A^s` is pro-zero:
$`\operatorname{Im}^r A^s` is the image of $`i^r`, which vanishes for large $`r`. -/
theorem IsProZero.isProZero_imageTower (hA : A.IsProZero) (s : ℕ) :
    (A.imageTower s).IsProZero := by
  refine (isProZero_iff_forall_exists_le _).2 fun r ↦ ?_
  obtain ⟨m, hsm, hm⟩ := (isProZero_iff_forall_exists_le A).1 hA s
  refine ⟨max r (m - s), le_max_left _ _, ?_⟩
  -- `Im^{r'} A^s = 0` for `r' = max r (m - s)`, since `i^{r'}` factors through `A^m ⟶ A^s = 0`.
  have hzero : A.towerIter s (max r (m - s)) = 0 := by
    rw [towerIter, ← A.map_homOfLE_op_comp_map_homOfLE_op hsm
      (by lia : m ≤ s + max r (m - s)), hm, comp_zero]
  have hbot : A.towerImage s (max r (m - s)) = ⊥ := by
    simp only [towerImage, hzero, imageSubobject_zero]
  rw [← Subobject.mk_arrow (A.towerImage s (max r (m - s))), Subobject.mk_eq_bot_iff_zero] at hbot
  apply (cancel_mono (A.towerImage s r).arrow).1
  exact (Subobject.ofLE_arrow _).trans (hbot.trans zero_comp.symm)

/-- If {lean}`A` is pro-zero, then $`Q^s = \lim_r \operatorname{Im}^r A^s = 0`. -/
theorem IsProZero.isZero_boardmanQ_obj (hA : A.IsProZero) (s : ℕ) :
    IsZero (A.boardmanQ.obj (op s)) :=
  (hA.isProZero_imageTower s).isZero_towerLim

/-- If {lean}`A` is pro-zero, then $`RQ^s = \lim^1_r \operatorname{Im}^r A^s = 0`. -/
theorem IsProZero.isZero_boardmanRQ_obj (hA : A.IsProZero) (s : ℕ) :
    IsZero (A.boardmanRQ.obj (op s)) :=
  (hA.isProZero_imageTower s).isZero_towerLimOne

omit [HasCountableProducts C] in
/-- If the transitions of {lean}`A` are epimorphisms, the transitions of the image towers are
isomorphisms: $`\operatorname{Im}^{r+1} A^s = \operatorname{Im}^r A^s`, since $`i^{r+1}` is an
epimorphism followed by $`i^r`. -/
theorem isIso_imageTower_map_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s r : ℕ) : IsIso ((A.imageTower s).map (homOfLE (Nat.le_succ r)).op) := by
  have := hA (s + r)
  have h : A.towerImage s (r + 1) = A.towerImage s r :=
    (imageSubobject_congr (A.towerIter_succ s r).symm).trans (imageSubobject_comp_eq_of_epi _ _)
  exact (Subobject.isoOfEq _ _ h).isIso_hom

/-- If the transitions of {lean}`A` are epimorphisms, then
$`RQ^s = \lim^1_r \operatorname{Im}^r A^s = 0`. -/
theorem isZero_boardmanRQ_obj_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsZero (A.boardmanRQ.obj (op s)) :=
  isZero_towerLimOne_of_isSplitEpi fun r ↦
    have := isIso_imageTower_map_of_epi hA s r
    inferInstance

/-- If {lean}`A` is pro-zero, then $`\lim^1_s Q^s = 0`. -/
theorem IsProZero.isZero_towerLimOne_boardmanQ (hA : A.IsProZero) :
    IsZero A.boardmanQ.towerLimOne :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦ hA.isZero_boardmanQ_obj s.unop)).isZero_towerLimOne

/-- If {lean}`A` is pro-zero, then $`\lim_s RQ^s = 0`. -/
theorem IsProZero.isZero_towerLim_boardmanRQ (hA : A.IsProZero) : IsZero A.boardmanRQ.towerLim :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦ hA.isZero_boardmanRQ_obj s.unop)).isZero_towerLim

omit [HasCountableProducts C] in
/-- If the transitions of {lean}`A` are epimorphisms, every image $`\operatorname{Im}^r A^s` is all
of $`A^s`: the inclusion $`\operatorname{Im}^r A^s \longrightarrow A^s` is an isomorphism, since
$`i^r` is an epimorphism. -/
theorem isIso_towerImage_arrow_of_epi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s r : ℕ) : IsIso (A.towerImage s r).arrow :=
  have := epi_map_homOfLE_op hA (Nat.le_add_right s r)
  (Subobject.isIso_arrow_iff_eq_top _).2 ((imageSubobject_eq_top_iff_epi _).2 inferInstance)

omit [HasCountableProducts C] in
/-- If the transitions of {lean}`A` are epimorphisms, the image tower
$`r \mapsto \operatorname{Im}^r A^s` is isomorphic to the constant tower on $`A^s`, by the
inclusions $`\operatorname{Im}^r A^s \longrightarrow A^s`. -/
def imageTowerIsoConstOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.imageTower s ≅ (Functor.const ℕᵒᵖ).obj (A.obj (op s)) :=
  NatIso.ofComponents
    (fun r ↦ @asIso _ _ _ _ (A.towerImage s r.unop).arrow
      (isIso_towerImage_arrow_of_epi hA s r.unop))
    fun _ ↦ (Subobject.ofLE_arrow _).trans (Category.comp_id _).symm

omit [HasCountableProducts C] in
/-- The components of {name}`imageTowerIsoConstOfEpi` are the inclusions
$`\operatorname{Im}^r A^s \longrightarrow A^s`. -/
@[simp]
lemma imageTowerIsoConstOfEpi_hom_app (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) (r : ℕᵒᵖ) :
    (A.imageTowerIsoConstOfEpi hA s).hom.app r = (A.towerImage s r.unop).arrow := by
  rfl

omit [HasCountableProducts C] in
/-- Under the isomorphisms with the constant towers, the morphism of image towers induced by $`i` is
$`i` itself. -/
@[reassoc]
lemma imageTowerMap_comp_imageTowerIsoConstOfEpi_hom
    (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.imageTowerMap s ≫ (A.imageTowerIsoConstOfEpi hA s).hom =
      (A.imageTowerIsoConstOfEpi hA (s + 1)).hom ≫
        (Functor.const ℕᵒᵖ).map (A.map (homOfLE (Nat.le_succ s)).op) := by
  ext r
  simp only [NatTrans.comp_app, imageTowerMap_app, imageTowerIsoConstOfEpi_hom_app,
    Functor.const_map_app]
  exact A.imageTowerMapApp_arrow s r.unop

/-- If the transitions of {lean}`A` are epimorphisms, then
$`Q^s = \lim_r \operatorname{Im}^r A^s \cong A^s`: the image tower at {lean}`s` is isomorphic to the
constant tower on $`A^s`. -/
def boardmanQObjIsoOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.boardmanQ.obj (op s) ≅ A.obj (op s) :=
  towerLimMapIso (A.imageTowerIsoConstOfEpi hA s) ≪≫ towerLimConstIso _

/-- The isomorphism $`Q^s \cong A^s` is the projection
$`Q^s = \lim_r \operatorname{Im}^r A^s \longrightarrow \operatorname{Im}^n A^s` to any term,
followed by the inclusion $`\operatorname{Im}^n A^s \longrightarrow A^s`. -/
@[reassoc]
lemma boardmanQObjIsoOfEpi_hom (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s n : ℕ) :
    (boardmanQObjIsoOfEpi hA s).hom =
      kernel.ι (A.imageTower s).towerDifference ≫ Pi.π _ n ≫ (A.towerImage s n).arrow := by
  have h := towerLimMap_ι_π (A.imageTowerIsoConstOfEpi hA s).hom n
  rw [imageTowerIsoConstOfEpi_hom_app, ← towerLimConstIso_hom] at h
  exact h

/-- If the transitions of {lean}`A` are epimorphisms, Boardman's tower $`Q` is isomorphic to
{lean}`A`. -/
def boardmanQIsoOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) : A.boardmanQ ≅ A :=
  NatIso.ofComponents (fun s ↦ boardmanQObjIsoOfEpi hA s.unop) fun f ↦
    (NatTrans.ofOpSequence (F := A.boardmanQ) (G := A)
      (fun s ↦ (boardmanQObjIsoOfEpi hA s).hom) fun s ↦ by
        rw [boardmanQ_map_succ, boardmanQObjIsoOfEpi_hom hA s 0,
          boardmanQObjIsoOfEpi_hom hA (s + 1) 0]
        -- The objects of `imageTower` are the `towerImage`s only after unfolding `imageTower`,
        -- so `rw`/`simp` cannot rewrite with `imageTowerMapApp_arrow` or `Category.assoc` here;
        -- the steps are composed as terms, which are checked up to definitional unfolding.
        exact (towerLimMap_ι_π_assoc _ 0 _).trans <|
          (congrArg (kernel.ι _ ≫ Pi.π _ 0 ≫ ·) (A.imageTowerMapApp_arrow s 0)).trans <|
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)
      |>.naturality f

/-- The components of {name}`boardmanQIsoOfEpi` are the isomorphisms {name}`boardmanQObjIsoOfEpi`.
-/
@[simp]
lemma boardmanQIsoOfEpi_hom_app (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕᵒᵖ) :
    (boardmanQIsoOfEpi hA).hom.app s = (boardmanQObjIsoOfEpi hA s.unop).hom := by
  rfl

/-- The inverse components of {name}`boardmanQIsoOfEpi` are the inverses of
{name}`boardmanQObjIsoOfEpi`. -/
@[simp]
lemma boardmanQIsoOfEpi_inv_app (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕᵒᵖ) :
    (boardmanQIsoOfEpi hA).inv.app s = (boardmanQObjIsoOfEpi hA s.unop).inv := by
  rfl

/-- If the transitions of {lean}`A` are epimorphisms, then $`\lim^1_s Q^s \cong \lim^1_s A^s`. -/
def boardmanQTowerLimOneIsoOfEpi (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    A.boardmanQ.towerLimOne ≅ A.towerLimOne :=
  towerLimOneMapIso (boardmanQIsoOfEpi hA)

/-- The isomorphism $`\lim^1_s Q^s \cong \lim^1_s A^s` is induced by the isomorphism of towers
$`Q \cong A`. -/
@[simp]
lemma boardmanQTowerLimOneIsoOfEpi_hom (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) :
    (boardmanQTowerLimOneIsoOfEpi hA).hom = towerLimOneMap (boardmanQIsoOfEpi hA).hom := by
  rfl

/-- If the transitions of {lean}`A` are isomorphisms, so are the transitions
$`Q^{s+1} \longrightarrow Q^s`. -/
theorem isIso_boardmanQ_map_of_isIso (hA : ∀ n, IsIso (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) : IsIso (A.boardmanQ.map (homOfLE (Nat.le_succ s)).op) := by
  rw [← NatIso.naturality_2 (boardmanQIsoOfEpi fun n ↦ inferInstance)]
  infer_instance

/-- If the transitions of {lean}`A` are split epimorphisms, then $`\lim^1_s Q^s = 0`. -/
theorem isZero_towerLimOne_boardmanQ_of_isSplitEpi
    (hA : ∀ n, IsSplitEpi (A.map (homOfLE (Nat.le_succ n)).op)) : IsZero A.boardmanQ.towerLimOne :=
  (isZero_towerLimOne_of_isSplitEpi hA).of_iso (boardmanQTowerLimOneIsoOfEpi fun _ ↦ inferInstance)

/-- If the transitions of {lean}`A` are epimorphisms, then $`\lim_s RQ^s = 0`. -/
theorem isZero_towerLim_boardmanRQ_of_epi
    (hA : ∀ n, Epi (A.map (homOfLE (Nat.le_succ n)).op)) : IsZero A.boardmanRQ.towerLim :=
  (isProZero_of_isZero (Functor.isZero _ fun s ↦
    isZero_boardmanRQ_obj_of_epi hA s.unop)).isZero_towerLim

section Mono

omit [HasCountableProducts C] in
/-- If the transitions of {lean}`A` are monomorphisms, the tower $`r \mapsto A^{s+r}` is isomorphic
to the image tower $`r \mapsto \operatorname{Im}^r A^s`, by the isomorphisms
$`A^{s+r} \longrightarrow \operatorname{Im}^r A^s` through which $`i^r` factors. -/
def towerShiftIsoImageTower (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.towerShift s ≅ A.imageTower s :=
  NatIso.ofComponents
    -- The ascription states the target as `Im^r A^s`, not as the term of `imageTower`, so that
    -- instance search finds `isIso_factorThruImageSubobject_of_mono`.
    (fun r ↦ haveI := mono_map_homOfLE_op hA (Nat.le_add_right s r.unop)
      (asIso (factorThruImageSubobject (A.towerIter s r.unop)) : _ ≅ (A.towerImage s r.unop : C)))
    fun {r r'} f ↦ by
      apply (cancel_mono (A.towerImage s r'.unop).arrow).1
      -- As in `imageTowerMap`, the objects of `imageTower` are the `towerImage`s only after
      -- unfolding `imageTower`, on which `simp` cannot reassociate. `change` restates the goal
      -- with `towerImage`s.
      change ((A.towerShift s).map f ≫ factorThruImageSubobject (A.towerIter s r'.unop)) ≫ _ =
        (factorThruImageSubobject (A.towerIter s r.unop) ≫ Subobject.ofLE _ _ _) ≫ _
      simp [map_homOfLE_op_comp_map_homOfLE_op]

omit [HasCountableProducts C] in
/-- The components of {name}`towerShiftIsoImageTower` are the factorisations of $`i^r` through its
image. -/
@[simp]
lemma towerShiftIsoImageTower_hom_app (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) (r : ℕᵒᵖ) :
    (A.towerShiftIsoImageTower hA s).hom.app r = factorThruImageSubobject (A.towerIter s r.unop) :=
  (rfl)

omit [HasCountableProducts C] in
/-- Under the isomorphisms {name}`towerShiftIsoImageTower`, the morphism of image towers induced by
$`i` is the morphism of shifted towers given by the transitions of {lean}`A`. -/
@[reassoc]
lemma towerShiftMap_comp_towerShiftIsoImageTower_hom
    (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.towerShiftMap s ≫ (A.towerShiftIsoImageTower hA s).hom =
      (A.towerShiftIsoImageTower hA (s + 1)).hom ≫ A.imageTowerMap s := by
  ext r
  apply (cancel_mono (A.towerImage s r.unop).arrow).1
  -- As in `imageTowerMap`, `change` restates the goal with `towerImage`s so that `simp` can
  -- reassociate.
  change ((A.towerShiftMap s).app r ≫ factorThruImageSubobject (A.towerIter s r.unop)) ≫ _ =
    (factorThruImageSubobject (A.towerIter (s + 1) r.unop) ≫ A.imageTowerMapApp s r.unop) ≫ _
  simp [map_homOfLE_op_comp_map_homOfLE_op]

/-- If the transitions of {lean}`A` are monomorphisms, then
$`Q^s = \lim_r \operatorname{Im}^r A^s \cong \lim_r A^{s+r}`. -/
def boardmanQObjIsoOfMono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.boardmanQ.obj (op s) ≅ (A.towerShift s).towerLim :=
  towerLimMapIso (A.towerShiftIsoImageTower hA s).symm

/-- The isomorphism $`Q^s \cong \lim_r A^{s+r}` is induced by the isomorphism of towers
{name}`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanQObjIsoOfMono_hom (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanQObjIsoOfMono hA s).hom = towerLimMap (A.towerShiftIsoImageTower hA s).inv :=
  (rfl)

/-- The inverse of $`Q^s \cong \lim_r A^{s+r}` is induced by the isomorphism of towers
{name}`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanQObjIsoOfMono_inv (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanQObjIsoOfMono hA s).inv = towerLimMap (A.towerShiftIsoImageTower hA s).hom :=
  (rfl)

/-- If the transitions of {lean}`A` are monomorphisms, then
$`RQ^s = \lim^1_r \operatorname{Im}^r A^s \cong \lim^1_r A^{s+r}`. -/
def boardmanRQObjIsoOfMono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.boardmanRQ.obj (op s) ≅ (A.towerShift s).towerLimOne :=
  towerLimOneMapIso (A.towerShiftIsoImageTower hA s).symm

/-- The isomorphism $`RQ^s \cong \lim^1_r A^{s+r}` is induced by the isomorphism of towers
{name}`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanRQObjIsoOfMono_hom (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanRQObjIsoOfMono hA s).hom = towerLimOneMap (A.towerShiftIsoImageTower hA s).inv :=
  (rfl)

/-- The inverse of $`RQ^s \cong \lim^1_r A^{s+r}` is induced by the isomorphism of towers
{name}`towerShiftIsoImageTower`. -/
@[simp]
lemma boardmanRQObjIsoOfMono_inv (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    (boardmanRQObjIsoOfMono hA s).inv = towerLimOneMap (A.towerShiftIsoImageTower hA s).hom :=
  (rfl)

omit [HasCountableProducts C] in
/-- Under the isomorphisms {name}`towerShiftIsoImageTower`, the morphism of image towers induced by
$`i` is the morphism of shifted towers given by the transitions of {lean}`A`. -/
lemma imageTowerMap_eq_of_mono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op)) (s : ℕ) :
    A.imageTowerMap s = (A.towerShiftIsoImageTower hA (s + 1)).inv ≫ A.towerShiftMap s ≫
      (A.towerShiftIsoImageTower hA s).hom := by
  rw [towerShiftMap_comp_towerShiftIsoImageTower_hom, Iso.inv_hom_id_assoc]

/-- If the transitions of {lean}`A` are monomorphisms, the transition $`Q^{s+1} \longrightarrow Q^s`
is, under the isomorphisms {name}`boardmanQObjIsoOfMono`, the morphism on {name}`lim` induced by the
transitions $`A^{s+1+r} \longrightarrow A^{s+r}`. -/
lemma boardmanQ_map_succ_eq_of_mono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) :
    A.boardmanQ.map (homOfLE (Nat.le_succ s)).op =
      (boardmanQObjIsoOfMono hA (s + 1)).hom ≫ towerLimMap (A.towerShiftMap s) ≫
        (boardmanQObjIsoOfMono hA s).inv := by
  rw [boardmanQ_map_succ, imageTowerMap_eq_of_mono hA, towerLimMap_comp, towerLimMap_comp,
    boardmanQObjIsoOfMono_hom, boardmanQObjIsoOfMono_inv]
  -- The two sides differ only in writing `Q^s` as `lim_r Im^r A^s` or as `boardmanQ.obj (op s)`
  -- (`boardmanQ_obj`), which are equal by definition.
  rfl

/-- If the transitions of {lean}`A` are monomorphisms, the transition
$`RQ^{s+1} \longrightarrow RQ^s` is, under the isomorphisms {name}`boardmanRQObjIsoOfMono`, the
morphism on $`\lim^1` induced by the transitions $`A^{s+1+r} \longrightarrow A^{s+r}`. -/
lemma boardmanRQ_map_succ_eq_of_mono (hA : ∀ n, Mono (A.map (homOfLE (Nat.le_succ n)).op))
    (s : ℕ) :
    A.boardmanRQ.map (homOfLE (Nat.le_succ s)).op =
      (boardmanRQObjIsoOfMono hA (s + 1)).hom ≫ towerLimOneMap (A.towerShiftMap s) ≫
        (boardmanRQObjIsoOfMono hA s).inv := by
  rw [boardmanRQ_map_succ, imageTowerMap_eq_of_mono hA, towerLimOneMap_comp, towerLimOneMap_comp,
    boardmanRQObjIsoOfMono_hom, boardmanRQObjIsoOfMono_inv]
  -- The two sides differ only in writing `RQ^s` as `lim¹_r Im^r A^s` or as
  -- `boardmanRQ.obj (op s)` (`boardmanRQ_obj`), which are equal by definition.
  rfl

end Mono

end CategoryTheory.Functor
