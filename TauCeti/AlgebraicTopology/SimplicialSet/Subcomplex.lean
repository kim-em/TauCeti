/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.MorphismProperty.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# Subcomplexes transported along isomorphisms, and the empty subcomplex

An isomorphism $`e : X \cong Y` of simplicial sets carries a subcomplex $`A` of $`X` to the
subcomplex {forward_lean}`(A : SSet.Subcomplex X).preimage (e : X ≅ Y).inv` of $`Y`, and the
inclusions of the two subcomplexes are isomorphic arrows. Hence any class of morphisms that respects
isomorphisms, such as the (inner) anodyne extensions, contains one inclusion exactly when it
contains the other. Likewise, two monomorphisms into the same simplicial set with the same range
have isomorphic sources, compatibly with the monomorphisms, and for monomorphisms
$`i : A \longrightarrow B` and $`f : B \longrightarrow Z` the inclusion of the range of $`i \gg f`
into the range of $`f` is isomorphic, as an arrow, to $`i`.

The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a subfunctor,
so results about subfunctors of type-valued functors apply to subcomplexes.

The empty subcomplex $`\bot` has no simplices, so it is not {name}`Nonempty`; for instance, slices
and coslices over a diagram restricted to $`\bot` are the whole simplicial set.

A simplicial set covered by a family of subcomplexes is their union, so maps out of it are
determined by their restrictions to the members of the family; when the family is an increasing
sequence, compatible maps out of its members glue to a map out of the simplicial set.

## Main results

* {forward}`SSet.Subcomplex.isoOfPreimageEq`: for
  {forward_lean}`(A : SSet.Subcomplex X).preimage (e : X ≅ Y).inv = (B : SSet.Subcomplex Y)`, the
  restriction of $`e` to an isomorphism {forward_lean}`(A : SSet) ≅ B`, compatible with the
  inclusions.
* {forward}`SSet.Subcomplex.morphismProperty_ι_iff_of_preimage_eq`: for $`B` the preimage of $`A`
  under $`e^{-1}` and a class $`W` of morphisms respecting isomorphisms,
  {forward_lean (ns := SSet.Subcomplex)}`(W : CategoryTheory.MorphismProperty SSet) (A : SSet.Subcomplex X).ι ↔ W (B : SSet.Subcomplex Y).ι`.
* {forward}`SSet.Subcomplex.isoOfRangeEq`: for monomorphisms $`f : X \longrightarrow Z` and
  $`g : Y \longrightarrow Z` with the same range, the isomorphism $`X \cong Y` through which $`f`
  factors as $`g`.
* {forward}`SSet.Subcomplex.exists_comp_eq_iff_range_le`: a map factors through a monomorphism $`g`
  exactly when its range is contained in that of $`g`.
* {forward}`SSet.Subcomplex.lift_lift_ι_comp_lift`, {forward}`SSet.Subcomplex.lift_ι_comp_homOfLE`:
  the inclusions between subcomplexes contained in each other compose to the identity, also when one
  of them is an iterated subcomplex.
* {forward}`SSet.Subcomplex.morphismProperty_iff_homOfLE_of_range_eq`: for monomorphisms
  $`i : A \longrightarrow B` and $`f : B \longrightarrow Z` and a class $`W` of morphisms respecting
  isomorphisms, $`W(i)` holds exactly when $`W` holds for the inclusion of the range of $`i \gg f`
  into the range of $`f`.
* {forward}`SSet.Subcomplex.preimage_eq_subfunctor_preimage`: the preimage of a subcomplex is its
  preimage as a subfunctor.

* {forward}`SSet.Subcomplex.not_nonempty_bot`: the empty subcomplex $`\bot` is not nonempty.
* {forward}`SSet.Subcomplex.hom_ext_of_iSup_eq_top`,
  {forward}`SSet.Subcomplex.exists_ι_comp_eq_of_iSup_eq_top`: maps out of a simplicial set covered
  by subcomplexes, respectively by an increasing sequence of subcomplexes, are determined by,
  respectively glued from, their restrictions.
-/

public section

open CategoryTheory

universe u

namespace SSet.Subcomplex

variable {X Y Z : SSet.{u}}

/-- If an isomorphism $`e : X \cong Y` carries a subcomplex {lean}`A` of {lean}`X` to a subcomplex
{lean}`B` of {lean}`Y`, it restricts to an isomorphism between {lean}`A` and {lean}`B`. -/
def isoOfPreimageEq (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B) :
    (A : SSet) ≅ B where
  hom := homOfLE (by rw [← h, ← preimage_comp, e.hom_inv_id, preimage_id]) ≫ fromPreimage _ e.hom
  inv := homOfLE h.ge ≫ fromPreimage _ e.inv
  hom_inv_id := by
    rw [← cancel_mono A.ι]
    simp
  inv_hom_id := by
    rw [← cancel_mono B.ι]
    simp

section

variable (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B)

/-- The restriction of {lean}`e` to $`A \cong B` commutes with the inclusions and {lean}`e.hom`. -/
@[reassoc (attr := simp)]
lemma isoOfPreimageEq_hom_ι : (isoOfPreimageEq e h).hom ≫ B.ι = A.ι ≫ e.hom := by
  simp [isoOfPreimageEq]

/-- The restriction of {lean}`e` to $`A \cong B` commutes with the inclusions and {lean}`e.inv`. -/
@[reassoc (attr := simp)]
lemma isoOfPreimageEq_inv_ι : (isoOfPreimageEq e h).inv ≫ A.ι = B.ι ≫ e.inv := by
  simp [isoOfPreimageEq]

end

/-- If an isomorphism $`e : X \cong Y` carries a subcomplex {lean}`A` of {lean}`X` to a subcomplex
{lean}`B` of {lean}`Y`, then a class of morphisms respecting isomorphisms contains the inclusion of
{lean}`A` exactly when it contains the inclusion of {lean}`B`. -/
lemma morphismProperty_ι_iff_of_preimage_eq (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    (e : X ≅ Y) {A : X.Subcomplex} {B : Y.Subcomplex} (h : A.preimage e.inv = B) :
    W A.ι ↔ W B.ι :=
  W.arrow_mk_iso_iff (Arrow.isoMk (isoOfPreimageEq e h) e (isoOfPreimageEq_hom_ι e h))

section range

variable (f : X ⟶ Z) (g : Y ⟶ Z) [Mono f] [Mono g] (h : range f = range g)

/-- Two monomorphisms into the same simplicial set with the same range have isomorphic sources:
both sources are isomorphic to the common range. -/
noncomputable def isoOfRangeEq : X ≅ Y :=
  asIso (toRange f) ≪≫ Subcomplex.eqToIso h ≪≫ (asIso (toRange g)).symm

/-- The isomorphism of sources of two monomorphisms with the same range is compatible with the
monomorphisms. -/
@[reassoc (attr := simp)]
lemma isoOfRangeEq_hom_comp : (isoOfRangeEq f g h).hom ≫ g = f := by
  have hg : inv (toRange g) ≫ g = (range g).ι := by
    rw [IsIso.inv_comp_eq, toRange_ι]
  simp only [isoOfRangeEq, Iso.trans_hom, asIso_hom, Subcomplex.eqToIso_hom, Iso.symm_hom,
    asIso_inv, Category.assoc, hg, homOfLE_ι, toRange_ι]

/-- The inverse of the isomorphism of sources of two monomorphisms with the same range is
compatible with the monomorphisms. -/
@[reassoc (attr := simp)]
lemma isoOfRangeEq_inv_comp : (isoOfRangeEq f g h).inv ≫ f = g := by
  rw [Iso.inv_comp_eq, isoOfRangeEq_hom_comp]

end range

/-- A map {lean}`f` factors through a monomorphism {lean}`g` exactly when the range of {lean}`f` is
contained in that of {lean}`g`. -/
lemma exists_comp_eq_iff_range_le (f : X ⟶ Z) (g : Y ⟶ Z) [Mono g] :
    (∃ a : X ⟶ Y, a ≫ g = f) ↔ range f ≤ range g := by
  refine ⟨?_, fun h ↦ ⟨lift f h ≫ inv (toRange g), ?_⟩⟩
  · rintro ⟨a, rfl⟩
    exact Subfunctor.range_comp_le a g
  · have hg : inv (toRange g) ≫ g = (range g).ι := by
      rw [IsIso.inv_comp_eq, toRange_ι]
    rw [Category.assoc, hg, lift_ι]

/-- If {lean}`A` lies in a subcomplex {lean}`C` of {lean}`B`, and {lean}`C` lies in {lean}`A`, then
the inclusions of {lean}`A` into {lean}`C` and of {lean}`C` into {lean}`A` compose to the identity.
-/
@[reassoc]
lemma lift_lift_ι_comp_lift {A B : X.Subcomplex} {C : (B : SSet).Subcomplex}
    (h : range A.ι ≤ B) (h' : range (lift A.ι h) ≤ C)
    (h'' : range (C.ι ≫ B.ι) ≤ A) : lift _ h' ≫ lift _ h'' = 𝟙 (A : SSet) := by
  rw [← cancel_mono A.ι, Category.assoc, lift_ι, lift_ι_assoc, lift_ι,
    Category.id_comp]

/-- The inclusions between two subcomplexes contained in each other compose to the identity. -/
@[reassoc]
lemma lift_ι_comp_homOfLE {A B : X.Subcomplex} (h : range A.ι ≤ B) (h' : B ≤ A) :
    lift A.ι h ≫ homOfLE h' = 𝟙 (A : SSet) := by
  rw [← cancel_mono A.ι, Category.assoc, homOfLE_ι, lift_ι, Category.id_comp]

/-- Let $`i : A \longrightarrow B` and $`f : B \longrightarrow Z` be monomorphisms of simplicial
sets, and let $`S \le T` be the ranges of $`i \gg f` and of {lean}`f`. Then a class of morphisms
respecting isomorphisms contains {lean}`i` exactly when it contains the inclusion of {name}`S` into
{lean}`T`: the two are isomorphic arrows, through {lean}`toRange (i ≫ f)` and {lean}`toRange f`. -/
lemma morphismProperty_iff_homOfLE_of_range_eq (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    {A B : SSet.{u}} (i : A ⟶ B) (f : B ⟶ Z) [Mono i] [Mono f] {S T : Z.Subcomplex} (hST : S ≤ T)
    (hS : range (i ≫ f) = S) (hT : range f = T) :
    W i ↔ W (homOfLE hST) := by
  subst hS hT
  refine W.arrow_mk_iso_iff (Arrow.isoMk (asIso (toRange (i ≫ f))) (asIso (toRange f)) ?_)
  rw [← cancel_mono (range f).ι]
  simp

/-- The preimage of a subcomplex along a morphism of simplicial sets is its preimage as a
subfunctor. -/
lemma preimage_eq_subfunctor_preimage (A : X.Subcomplex) (p : Y ⟶ X) :
    A.preimage p = Subfunctor.preimage A p :=
  Subfunctor.ext (funext fun n ↦ by rw [preimage_obj, Subfunctor.preimage_obj])

/-- {lean}`Subfunctor.fromPreimage A p` factors through {lean}`A.fromPreimage p` via
{name}`homOfLE`. -/
@[simp]
lemma homOfLE_fromPreimage (A : X.Subcomplex) (p : Y ⟶ X)
    (h : Subfunctor.preimage A p ≤ A.preimage p) :
    homOfLE h ≫ A.fromPreimage p = Subfunctor.fromPreimage A p :=
  hom_ext (by simp [Subfunctor.fromPreimage_ι])

/-- The empty subcomplex has no simplices: it has dimension $`< 0`. -/
@[simp]
lemma not_nonempty_bot : ¬ ((⊥ : X.Subcomplex) : SSet.{u}).Nonempty :=
  (notNonempty_iff_hasDimensionLT_zero _).2 inferInstance

open scoped Simplicial in
/-- A simplex lies in the range iff its representing map factors through the morphism. -/
lemma yonedaEquiv_mem_range_iff {U V : SSet.{u}} {d : ℕ} (f : U ⟶ V)
    (g : Δ[d] ⟶ V) :
    yonedaEquiv g ∈ (Subcomplex.range f).obj _ ↔ ∃ k, k ≫ f = g := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨yonedaEquiv.symm x, yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hx)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨yonedaEquiv k, (yonedaEquiv_comp _ _).symm⟩

/-- Maps out of a simplicial set covered by a family of subcomplexes are determined by their
restrictions to the members of the family. -/
lemma hom_ext_of_iSup_eq_top {ι : Sort*} {A : ι → X.Subcomplex} (hA : ⨆ i, A i = ⊤)
    {f g : X ⟶ Y} (h : ∀ i, (A i).ι ≫ f = (A i).ι ≫ g) : f = g := by
  ext m x
  have hx : x ∈ (⨆ i, A i).obj m := by rw [hA]; trivial
  rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  exact ConcreteCategory.congr_hom (congr_app (h i) m) ⟨x, hi⟩

/-- Maps out of the members of an increasing sequence of subcomplexes covering a simplicial set,
compatible with the inclusions, glue to a map out of the simplicial set. -/
lemma exists_ι_comp_eq_of_iSup_eq_top {A : ℕ →o X.Subcomplex} (hA : ⨆ n, A n = ⊤)
    (f : ∀ n, (A n : SSet.{u}) ⟶ Y)
    (hf : ∀ n, homOfLE (A.monotone n.le_succ) ≫ f (n + 1) = f n) :
    ∃ g : X ⟶ Y, ∀ n, (A n).ι ≫ g = f n := by
  have hf' (a b : ℕ) (hab : a ≤ b) : homOfLE (A.monotone hab) ≫ f b = f a := by
    induction b, hab using Nat.le_induction with
    | base => rw [homOfLE_refl, Category.id_comp]
    | succ b hab ih => rw [← ih, ← hf b, homOfLE_comp_assoc]
  -- The sequence is a filtered diagram of subcomplexes with union `⊤`, a colimit in `SSet`.
  let c := Preorder.colimitCoconeOfIsLUB A.monotone.functor (pt := ⊤)
    (by rw [← hA]; exact isLUB_iSup)
  let hc := Limits.isColimitOfPreserves Subcomplex.toSSetFunctor c.isColimit
  let s : Limits.Cocone (A.monotone.functor ⋙ Subcomplex.toSSetFunctor) :=
    { pt := Y
      ι := { app := f
             naturality := fun a b φ ↦ by
               rw [Functor.comp_map, toSSetFunctor_map, Functor.const_obj_map]
               exact (hf' a b (leOfHom φ)).trans (Category.comp_id _).symm } }
  refine ⟨(topIso X).inv ≫ hc.desc s, fun n ↦ ?_⟩
  -- The leg of the image of `c` at `n` is the inclusion of `A n` into `⊤`, which is `(A n).ι`
  -- followed by the inverse of `topIso X`.
  have hι : (A n).ι ≫ (topIso X).inv = homOfLE le_top := by
    rw [← cancel_mono (⊤ : X.Subcomplex).ι, Category.assoc, topIso_inv_ι, Category.comp_id,
      homOfLE_ι]
  have h := hc.fac s n
  rw [Functor.mapCocone_ι_app, toSSetFunctor_map] at h
  exact (Category.assoc _ _ _).symm.trans ((hι =≫ hc.desc s).trans h)

end SSet.Subcomplex
