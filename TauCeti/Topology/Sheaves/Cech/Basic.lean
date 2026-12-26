/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Flasque
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.DegreeZero

import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
import TauCeti.CategoryTheory.Sites.IsSheafFor
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.AddCommGrp
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Čech complexes of flasque sheaves, and degree zero Čech cohomology

Let $`F` be a flasque sheaf of abelian groups on a topological space $`X`. This file proves that for
every finite open cover $`U` of $`X` the augmented Čech complex
$`0 \longrightarrow F(X) \longrightarrow \check{C}^0(U, F) \longrightarrow \check{C}^1(U, F) \longrightarrow \cdots`
is exact: flasque sheaves have no higher Čech cohomology for finite covers. This is the Čech
counterpart of the acyclicity of flasque sheaves for derived-functor cohomology
({name (scope := "TauCeti.Topology.Sheaves.Flasque.Basic")}`TauCeti.Topology.subsingleton_H'_succ_of_isFlasque`).
The finite-cover results supply the injective Čech acyclicity used in Cartan's criterion
({name (scope := "TauCeti.Topology.Sheaves.Cartan")}`TauCeti.Topology.subsingleton_H'_succ_of_isCechAcyclicOn`)
and, on compact spaces, the vanishing of cover-colimit Čech cohomology of flasque sheaves of modules
({name (scope := "TauCeti.Topology.Sheaves.Cech.Flasque")}`TauCeti.Topology.isZero_cechCohomology_succ_of_isFlasque`).

The proof is by induction on the number of members of the cover, applied more generally to the
restricted presheaves $`V \mapsto F(Y \cap V)` for opens $`Y` contained in the union of the members.
For a cover by two opens $`V(0)`, $`V(1)`, exactness reduces to the Mayer–Vietoris sequence
$`0 \longrightarrow F(Y) \longrightarrow F(Y \cap V 0) \oplus F(Y \cap V 1) \longrightarrow F(Y \cap V 0 \cap V 1) \longrightarrow 0`,
which is exact on the left by the sheaf condition and on the right because $`F` is flasque. A cover
by the opens $`U(a)` and $`U(i)`, $`i \in s`, refines the two-member cover by $`U(a)` and
$`\bigcup_{i \in s} U(i)`, so it is acyclic once its restrictions to these two opens and to their
intersection are ({name}`TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff_of_fin_two`). The
restrictions to $`U(a)` and to $`U(a) \cap \bigcup_{i \in s} U(i)` have a member containing
everything; the restriction to $`\bigcup_{i \in s} U(i)` is compared with the smaller cover by the
$`U(i)`, $`i \in s`, which is acyclic by induction
({name}`TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff_of_quasiIso_prod`).

For an arbitrary sheaf, with values in any category with the required products and homology, and any
open cover of $`X`, the sheaf condition alone identifies the degree $`0` Čech cohomology with the
global sections; for a sheaf of abelian groups, hence with the degree $`0` sheaf cohomology
$`H^0(X, F)`.

## Main results

* {forward}`TopCat.Sheaf.isSheafFor_ofArrows_prod`: for any sheaf $`F`, a family of opens $`V(i)`
  and an open $`Y` contained in their union, the presheaf $`V \mapsto F(Y \cap V)` satisfies the
  sheaf condition for the family $`V(i)`.
* {forward}`TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque`: for a flasque sheaf $`F`, a
  finite family of opens $`U(i)` and an open $`Y` contained in their union, the augmented Čech
  complex of $`V \mapsto F(Y \cap V)` for $`U` is exact.
* {forward}`TopCat.Sheaf.quasiIso_cechAugmentation_of_isFlasque`: a flasque sheaf has an exact
  augmented Čech complex for every finite open cover.
* {forward}`TauCeti.Topology.quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top`: for any sheaf and any
  open cover of $`X`, the augmentation of the Čech complex is a quasi-isomorphism in degree $`0`.
* {forward}`TauCeti.Topology.homologyZeroCechIso`: the degree $`0` Čech cohomology of a sheaf for an
  open cover of $`X` is isomorphic to its degree $`0` sheaf cohomology, naturally in the sheaf
  ({forward}`TauCeti.Topology.homologyMap_comp_homologyZeroCechIso_hom`) and induced by the
  augmentation
  ({forward}`TauCeti.Topology.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom`); this is
  {name}`TauCeti.CategoryTheory.homologyZeroCechIso` for the cover, which covers the terminal open
  ({name}`Opens.coversTop_iff`).

## References

* R. Hartshorne, _Algebraic Geometry_, Proposition III.4.3.
* The Stacks Project, Lemma 20.11.4 (tag 01EW).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite TauCeti.CategoryTheory

universe w u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u})

/-- *Gluing over an open contained in a union.* For a sheaf {lean}`F`, a family of opens $`V(i)` and
an open {lean}`Y` contained in their union, the underlying presheaf of sets of
$`V \mapsto F(Y \cap V)` satisfies the sheaf condition for the family $`V i \le \top`: sections over
the opens $`Y \cap V i` that agree on the pairwise intersections glue uniquely to a section over
{lean}`Y`. -/
theorem isSheafFor_ofArrows_prod (Y : Opens X) {ι : Type*} (V : ι → Opens X)
    (hY : Y ≤ ⨆ i, V i) :
    (Presieve.ofArrows V fun _ ↦ homOfLE le_top).IsSheafFor
      (((prod.functor.obj Y).op ⋙ F.presheaf) ⋙ CategoryTheory.forget AddCommGrpCat) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  rw [Presieve.Arrows.compatible_homOfLE_iff] at hx
  refine F.existsUnique_gluing' (fun i ↦ Y ⨯ V i) (Y ⨯ ⊤)
    (fun i ↦ (prod.functor.obj Y).map (homOfLE le_top)) ?_ x fun i j ↦ ?_
  · simp only [CompleteLattice.prod_eq_inf, inf_top_eq, ← inf_iSup_eq]
    exact le_inf le_rfl hY
  · -- the two restrictions agree on `Y ∩ V i ∩ V j`, which contains `(Y ∩ V i) ∩ (Y ∩ V j)`
    have h : (Y ⨯ V i) ⊓ (Y ⨯ V j) ≤ (Y ⨯ (V i ⊓ V j)) := by
      simp only [CompleteLattice.prod_eq_inf]
      exact le_inf (inf_le_left.trans inf_le_left) (inf_le_inf inf_le_right inf_le_right)
    rw [show (Y ⨯ V i).infLELeft (Y ⨯ V j) =
        homOfLE h ≫ (prod.functor.obj Y).map (homOfLE inf_le_left) from Subsingleton.elim _ _,
      show (Y ⨯ V i).infLERight (Y ⨯ V j) =
        homOfLE h ≫ (prod.functor.obj Y).map (homOfLE inf_le_right) from Subsingleton.elim _ _,
      op_comp, op_comp, F.presheaf.map_comp, F.presheaf.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    exact congrArg _ (hx i j)

variable [F.presheaf.IsFlasque]

/-- *Two-member covers.* For a flasque sheaf {lean}`F`, opens {lean}`V 0`, {lean}`V 1` and an open
{lean}`Y` contained in their union, the augmented Čech complex of $`V \mapsto F(Y \cap V)` for the
family {lean}`V 0`, {lean}`V 1` is exact: sections over $`Y \cap V 0` and $`Y \cap V 1` agreeing on
$`Y \cap V 0 \cap V 1` glue uniquely, and every section over $`Y \cap V 0 \cap V 1` extends to
$`Y \cap V 0` because {lean}`F` is flasque. -/
private lemma quasiIso_cechAugmentation_fin_two (Y : Opens X) (V : Fin 2 → Opens X)
    (hY : Y ≤ V 0 ⊔ V 1) :
    QuasiIso (cechAugmentation V isTerminalTop ((prod.functor.obj Y).op ⋙ F.presheaf)) := by
  rw [quasiIso_cechAugmentation_fin_two_iff_isSheafFor_and_surjective]
  refine ⟨F.isSheafFor_ofArrows_prod Y V (hY.trans (sup_le (le_iSup V 0) (le_iSup V 1))),
    fun z ↦ ?_⟩
  -- a section over `Y ∩ V 0 ∩ V 1` extends to `Y ∩ V 0`, as `F` is flasque
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective _).1 (TopCat.Presheaf.IsFlasque.epi
    (F := F.presheaf) ((prod.functor.obj Y).map (homOfLE inf_le_left : V 0 ⊓ V 1 ⟶ V 0)).op) z
  exact ⟨(y, 0), by simpa using hy⟩

/-- For a flasque sheaf {lean}`F`, a nonempty finite set {lean}`s` of indices of opens $`U(i)` and
an open {lean}`Y` contained in the union of the $`U(i)` with $`i \in s`, the augmented Čech complex
of $`V \mapsto F(Y \cap V)` for the subfamily indexed by {lean}`s` is exact. -/
private lemma quasiIso_cechAugmentation_prod_finset {ι : Type u} (U : ι → Opens X)
    {s : Finset ι} (hs : s.Nonempty) (Y : Opens X) (hY : Y ≤ s.sup U) :
    QuasiIso (cechAugmentation (fun i : s ↦ U i) isTerminalTop
      ((prod.functor.obj Y).op ⋙ F.presheaf)) := by
  induction hs using Finset.Nonempty.cons_induction generalizing Y with
  | singleton a =>
    exact quasiIso_cechAugmentation_prod_of_hom _ isTerminalTop _ Y
      (i₀ := ⟨a, Finset.mem_singleton_self a⟩) (homOfLE (by simpa using hY))
  | cons a s ha _ ih =>
    -- the cover refines the two-member cover by `U a` and `⋃_{i ∈ s} U i`
    let W : Finset.cons a s ha → Opens X := fun i ↦ U i
    let V : Fin 2 → Opens X := ![U a, s.sup U]
    let Q := (prod.functor.obj Y).op ⋙ F.presheaf
    have ha' : a ∈ Finset.cons a s ha := Finset.mem_cons_self a s
    have hW (k : Finset.cons a s ha) : ∃ i, Nonempty (W k ⟶ V i) := by
      obtain ⟨k, hk⟩ := k
      rcases Finset.mem_cons.1 hk with rfl | hk
      · exact ⟨0, ⟨𝟙 _⟩⟩
      · exact ⟨1, ⟨homOfLE (Finset.le_sup (f := U) hk)⟩⟩
    refine (quasiIso_cechAugmentation_iff_of_fin_two isTerminalTop Q V hW
      (quasiIso_cechAugmentation_prod_of_hom W isTerminalTop Q (V 0) (i₀ := ⟨a, ha'⟩) (𝟙 _)) ?_
      (quasiIso_cechAugmentation_prod_of_hom W isTerminalTop Q (V 0 ⨯ V 1) (i₀ := ⟨a, ha'⟩)
        prod.fst)).2
      (quasiIso_cechAugmentation_fin_two F Y V (by simpa [V, Finset.sup_cons] using hY))
    -- the restriction to `⋃_{i ∈ s} U i` is compared with the cover by the `U i`, `i ∈ s`
    let W' : s → Opens X := fun i ↦ U i
    -- restricting to `V 1` and then to `Y` is restricting to `Y ∩ V 1`
    let e := Functor.isoWhiskerRight (NatIso.op (prod.functorLeftComp Y (V 1))) F.presheaf
    refine (quasiIso_cechAugmentation_iff_of_quasiIso_prod W isTerminalTop
      ((prod.functor.obj (V 1)).op ⋙ Q) W' (fun n b ↦ ?_) (fun n b ↦ ?_)).2 ?_
    · exact (quasiIso_cechAugmentation_iff_of_iso _ _ _ (Functor.isoWhiskerLeft _ e ≪≫
        Functor.isoWhiskerRight (NatIso.op (prod.functorLeftComp _ _)) F.presheaf)).2
        (ih _ (leOfHom (prod.fst ≫ prod.snd)))
    · exact quasiIso_cechAugmentation_prod_of_hom W isTerminalTop _ _
        (i₀ := ⟨b 0, Finset.mem_cons_of_mem (b 0).property⟩) (Pi.π _ 0)
    · exact (quasiIso_cechAugmentation_iff_of_iso _ _ _ e).2 (ih _ (leOfHom prod.snd))

/-- *Flasque sheaves are acyclic for finite covers, restricted to an open.* Let {lean}`F` be a
flasque sheaf of abelian groups on {lean}`X`, let $`U(i)` be a finite family of opens, and let
{lean}`Y` be an open contained in their union. Then the augmented Čech complex of the presheaf
$`V \mapsto F(Y \cap V)` for the family {lean}`U` is exact; that is, the cover of {lean}`Y` by the
opens $`Y \cap U i` is acyclic for {lean}`F`. -/
theorem quasiIso_cechAugmentation_prod_of_isFlasque {ι : Type u} [Finite ι] (U : ι → Opens X)
    (Y : Opens X) (hY : Y ≤ ⨆ i, U i) :
    QuasiIso (cechAugmentation U isTerminalTop ((prod.functor.obj Y).op ⋙ F.presheaf)) := by
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    -- an empty family only covers the empty open, over which every section group is zero
    have hzero (V : Opens X) : IsZero (((prod.functor.obj Y).op ⋙ F.presheaf).obj (op V)) :=
      (isZero_zero _).of_iso ((isZero_zero _).isoIsTerminal (F.isTerminalOfEqEmpty
        (eq_bot_iff.2 ((leOfHom prod.fst).trans (hY.trans (by rw [iSup_of_empty])))))).symm
    have hL : IsZero ((cechComplexFunctor U).obj ((prod.functor.obj Y).op ⋙ F.presheaf)) :=
      Functor.map_isZero _ (Functor.isZero _ fun V ↦ hzero V.unop)
    have := (Functor.map_isZero (CochainComplex.single₀ _) (hzero ⊤)).isIso hL
      (cechAugmentation U isTerminalTop ((prod.functor.obj Y).op ⋙ F.presheaf))
    infer_instance
  | inr _ =>
    have := Fintype.ofFinite ι
    exact (quasiIso_cechAugmentation_congr isTerminalTop _
      ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ 𝟙 _⟩ ⟨Subtype.val, fun _ ↦ 𝟙 _⟩).2
      (quasiIso_cechAugmentation_prod_finset F U Finset.univ_nonempty Y
        (by rwa [Finset.sup_univ_eq_iSup]))

/-- *Flasque sheaves are acyclic for finite covers.* For a flasque sheaf {lean}`F` of abelian groups
on {lean}`X` and a finite family of opens $`U(i)` covering {lean}`X`, the augmented Čech complex
$`0 \longrightarrow F(X) \longrightarrow \check{C}^0(U, F) \longrightarrow \check{C}^1(U, F) \longrightarrow \cdots`
is exact: {lean}`F` has no Čech cohomology for {lean}`U` in positive degrees, and its degree $`0`
Čech cohomology is $`F(X)`. -/
theorem quasiIso_cechAugmentation_of_isFlasque {ι : Type u} [Finite ι] (U : ι → Opens X)
    (hU : ⨆ i, U i = ⊤) : QuasiIso (cechAugmentation U isTerminalTop F.presheaf) :=
  (quasiIso_cechAugmentation_iff_of_iso _ _ _
    (Functor.isoWhiskerRight (NatIso.op isTerminalTop.prodLeftUnitor) F.presheaf)).2
    (quasiIso_cechAugmentation_prod_of_isFlasque F U ⊤ hU.ge)

end TopCat.Sheaf

namespace TauCeti.Topology

variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X) (hU : ⨆ i, U i = ⊤)

include hU

/-- A sheaf on {lean}`X` satisfies the sheaf condition for a family of opens covering {lean}`X`, in
the form used by the augmentation of the Čech complex. -/
theorem isSheafFor_ofArrows_of_iSup_eq_top {A : Type*} [Category* A]
    (F : Sheaf (Opens.grothendieckTopology X) A) (E : Aᵒᵖ) :
    (Presieve.ofArrows U fun i ↦ isTerminalTop.from (U i)).IsSheafFor
      (F.obj ⋙ coyoneda.obj E) :=
  isSheafFor_ofArrows_of_coversTop U isTerminalTop ((Opens.coversTop_iff X U).2 hU) F E

/-- For a sheaf on {lean}`X` and a family of opens covering {lean}`X`, the augmentation of the Čech
complex is a quasi-isomorphism in degree $`0`: the degree $`0` Čech cohomology is the object of
global sections. -/
theorem quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top {A : Type*} [Category* A] [Preadditive A]
    [HasProducts.{w} A] [HasZeroObject A] [CategoryWithHomology A]
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    QuasiIsoAt (cechAugmentation U isTerminalTop F.obj) 0 :=
  quasiIsoAt_cechAugmentation_zero_of_coversTop U isTerminalTop ((Opens.coversTop_iff X U).2 hU) F

variable [HasProducts.{w} AddCommGrpCat.{u}]

/-- The degree $`0` Čech cohomology of a sheaf for a cover of {lean}`X` is the group of global
sections, which is also the degree $`0` sheaf cohomology: the identification
{name}`TauCeti.CategoryTheory.homologyZeroCechIso` for the family {lean}`U` covering the terminal
open. -/
def homologyZeroCechIso (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    ((cechComplexFunctor U).obj F.obj).homology 0 ≅
      AddCommGrpCat.of (_root_.CategoryTheory.Sheaf.H.{u} F 0) :=
  CategoryTheory.homologyZeroCechIso U isTerminalTop ((Opens.coversTop_iff X U).2 hU) F

/-- The identification for an open cover is that for the family covering the terminal open. -/
theorem homologyZeroCechIso_def (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    homologyZeroCechIso U hU F =
      CategoryTheory.homologyZeroCechIso U isTerminalTop ((Opens.coversTop_iff X U).2 hU) F :=
  (rfl)

/-- The identification of degree $`0` Čech cohomology with degree $`0` sheaf cohomology is induced
by the augmentation $`F(X) \longrightarrow \check{C}(U, F)`: composed with it, it is the
identification of the global sections $`F(X)` with $`H^0(F)`. -/
@[reassoc (attr := simp)]
theorem homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    HomologicalComplex.homologyMap (cechAugmentation U isTerminalTop F.obj) 0 ≫
        (homologyZeroCechIso U hU F).hom =
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℕ) 0 _).hom ≫
        ((_root_.CategoryTheory.Sheaf.H.equiv₀ F isTerminalTop).symm.toAddCommGrpIso).hom :=
  CategoryTheory.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom U isTerminalTop _ F

/-- The identification of degree $`0` Čech cohomology with degree $`0` sheaf cohomology is natural
in the sheaf. -/
@[reassoc (attr := simp)]
theorem homologyMap_comp_homologyZeroCechIso_hom
    {P Q : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (g : P ⟶ Q) :
    HomologicalComplex.homologyMap ((cechComplexFunctor U).map g.hom) 0 ≫
        (homologyZeroCechIso U hU Q).hom =
      (homologyZeroCechIso U hU P).hom ≫
        AddCommGrpCat.ofHom (_root_.CategoryTheory.Sheaf.H.map g 0) :=
  CategoryTheory.homologyMap_comp_homologyZeroCechIso_hom U isTerminalTop _ g

/-- Refinement maps commute with the degree-zero global-sections identification. -/
@[reassoc]
theorem homologyMap_cechComplexMap_comp_homologyZeroCechIso_hom
    {κ : Type w} (V : κ → Opens X) (hV : ⨆ i, V i = ⊤)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    HomologicalComplex.homologyMap (cechComplexMap F.obj φ) 0 ≫
        (homologyZeroCechIso U hU F).hom = (homologyZeroCechIso V hV F).hom :=
  CategoryTheory.homologyMap_cechComplexMap_comp_homologyZeroCechIso_hom U isTerminalTop _ V
    ((Opens.coversTop_iff X V).2 hV) F φ

end TauCeti.Topology
