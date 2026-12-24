/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Split.Dense
public import TauCeti.CategoryTheory.GrothendieckGroup.Triangulated.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Small
public import TauCeti.CategoryTheory.Triangulated.Dense
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Dense triangulated subcategories are classified by triangulated $`K_0`

Let $`C` be an essentially small pretriangulated category. A triangulated subcategory $`A` of $`C`,
closed under isomorphisms, is _dense_ if every object of $`C` is a retract (equivalently, by
{name}`CategoryTheory.Retract.exists_iso_biprod`, a direct summand) of an object of $`A`; in
Mathlib's language, $`\operatorname{retractClosure}(A) = \top`. Thomason's theorem says that such
subcategories are exactly the subgroups of triangulated $`K_0`:

* an object $`X` lies in $`A` exactly when its class lies in the image of $`K_0(A) \to K_0(C)`;
* the map $`K_0(A) \to K_0(C)` induced by the inclusion is injective;
* conversely, for every subgroup $`H` of $`K_0(C)`, the objects whose classes lie in $`H` form a
  dense triangulated subcategory, closed under isomorphisms, whose $`K_0` has image exactly $`H`.

Furthermore, the stable classes {forward}`TauCeti.StableClasses` of $`A` form an abelian group
canonically isomorphic to the quotient of {name}`TauCeti.TriangulatedK0` of $`C` by the range of
{name}`TauCeti.TriangulatedK0.map` along the inclusion {name}`CategoryTheory.ObjectProperty.ι` of
$`A` ({forward}`TauCeti.StableClasses.equivQuotientK0`).

Density cannot be dropped: for instance, in the bounded derived category of a field $`k`, the zero
subcategory is triangulated but not dense, and the nonzero object $`k \oplus k[1]` has class zero.

## Implementation notes

An equality of classes in $`K_0(C)` is not by itself an isomorphism of objects, so membership in
$`A` cannot be read off directly from $`K_0(C)`. Thomason passes instead through _stable_ classes:
two objects are identified when they become isomorphic after adding objects of $`A`. On the one
hand, when $`A` is dense, {forward}`TauCeti.StableClasses` of $`A` is an abelian group receiving
{forward}`TauCeti.StableClasses.fromK0`, an additive group homomorphism from
{name}`TauCeti.TriangulatedK0` of $`C` to {forward}`TauCeti.StableClasses` of $`A` with kernel the
range of {name}`TauCeti.TriangulatedK0.map` along the inclusion
{name}`CategoryTheory.ObjectProperty.ι` of $`A` ({forward}`TauCeti.StableClasses.ker_fromK0`), which
gives membership ({forward}`TauCeti.DenseClasses.membership_iff`) and the quotient identification
{forward}`TauCeti.StableClasses.equivQuotientK0`. On the other hand, for injectivity of
$`K_0(A) \to K_0(C)`, we record the stable class of $`X` together with a correction in $`K_0(A)`, in
the abelian group
$`(\operatorname{SplitK0}(C) \times K_0(A)) / \{([B], -[B]) : B \in \operatorname{split} K_0(A)\}`.
In this group:

* every object $`X` has an inverse, since density provides $`X'` with $`X \boxplus X'` in $`A`;
* an element $`(0, a)` vanishes only when $`a = 0`, because split $`K_0` of $`A` injects into split
  $`K_0` of $`C` ({name}`TauCeti.SplitK0.map_ι_injective_of_retractClosure_eq_top`);
* the stable class $`X \mapsto ([X], 0)` is additive on distinguished triangles. When the third
  vertex of the triangle lies in $`A`, adding a complement of the middle vertex produces a triangle
  with all vertices in $`A`, whose relation holds in $`K_0(A)`; the general case reduces to this one
  by adding a complement of the third vertex.

The induced homomorphism out of $`K_0(C)` restricts on $`K_0(A)` to the injective map
$`a \mapsto (0, a)`, which gives injectivity ({forward}`TauCeti.DenseClasses.map_injective`).

## Main definitions

* {forward}`TauCeti.TriangulatedK0.classSubcategory` of $`H`: the objects whose class lies in the
  subgroup $`H` of triangulated $`K_0`. It is a dense triangulated subcategory closed under
  isomorphisms.
* {forward}`TauCeti.TriangulatedK0.classSubcategoryOrderIso`: the order isomorphism between strictly
  full dense triangulated subcategories of $`C` and subgroups of
  $`\operatorname{TriangulatedK0}(C)`.
* {forward}`TauCeti.StableClasses.fromK0`: the canonical additive group homomorphism from
  {name}`TauCeti.TriangulatedK0` of $`C` to {forward}`TauCeti.StableClasses` of $`A`, for a dense
  strictly full triangulated subcategory $`A`.
* {forward}`TauCeti.StableClasses.equivQuotientK0`: the additive group isomorphism between
  {forward}`TauCeti.StableClasses` of $`A` and the quotient of {name}`TauCeti.TriangulatedK0` of
  $`C` by the range of {name}`TauCeti.TriangulatedK0.map` along the inclusion
  {name}`CategoryTheory.ObjectProperty.ι` of $`A`.

## Main results

* {forward}`TauCeti.DenseClasses.membership_iff`: for a dense triangulated subcategory $`A` closed
  under isomorphisms, $`X` lies in $`A` if and only if $`[X]` lies in the image of $`K_0(A)`.
* {forward}`TauCeti.DenseClasses.map_injective`: for such $`A`, the map $`K_0(A) \to K_0(C)` is
  injective.
* {forward}`TauCeti.TriangulatedK0.retractClosure_classSubcategory_eq_top`: the subcategory attached
  to a subgroup is dense.
* {forward}`TauCeti.TriangulatedK0.classSubcategory_range_map_ι` and
  {forward}`TauCeti.TriangulatedK0.range_map_ι_classSubcategory`: the two assignments
  $`A \mapsto im K_0(A)` and $`H \mapsto \operatorname{classSubcategory}(H)` are mutually inverse.
* {forward}`TauCeti.DenseClasses.classification`: every subgroup of triangulated $`K_0` determines a
  unique dense triangulated subcategory, closed under isomorphisms, whose objects are those with
  class in the subgroup.
* {forward}`TauCeti.StableClasses.ker_fromK0`: the kernel of
  {forward}`TauCeti.StableClasses.fromK0` is the range of {name}`TauCeti.TriangulatedK0.map` along
  the inclusion {name}`CategoryTheory.ObjectProperty.ι` of $`A`.

## References

* R. W. Thomason, _The classification of triangulated subcategories_, Compositio Mathematica
  *105* (1997), 1–27, Lemma 2.2, Theorem 2.1 and Corollary 2.3.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w w' w'' v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace StableClasses

variable [EssentiallySmall.{w} C]

/-- *Comparison homomorphism from triangulated $`K_0` to stable classes* (Thomason 1997, Lemma 2.2):
when {lean}`A` is a strictly full dense triangulated subcategory of {lean}`C`, the stable class map
$`X \mapsto mk A X` descends to a homomorphism {lean}`TriangulatedK0 C →+ StableClasses A`. -/
noncomputable def fromK0 (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hdense : A.retractClosure = ⊤) : TriangulatedK0 C →+ StableClasses A :=
  let _ : AddCommGroup (StableClasses A) := addCommGroup A hdense
  TriangulatedK0.lift
    { obj := mk A
      map_distTriang := fun _ hT =>
        mk_distTriang hT (by rw [hdense]; trivial) (by rw [hdense]; trivial) }

/-- {name}`TauCeti.StableClasses.fromK0` sends the $`K_0`-class of an object to its stable class. -/
@[simp]
theorem fromK0_of (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hdense : A.retractClosure = ⊤) (X : C) :
    fromK0 A hdense (TriangulatedK0.of X) = mk A X :=
  let _ : AddCommGroup (StableClasses A) := addCommGroup A hdense
  TriangulatedK0.lift_of _ X

/-- The comparison homomorphism {name}`TauCeti.StableClasses.fromK0` is surjective. -/
theorem fromK0_surjective (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hdense : A.retractClosure = ⊤) : Function.Surjective (fromK0 A hdense) :=
  Function.Surjective.of_comp (g := TriangulatedK0.of) <| by
    simpa only [Function.comp_def, fromK0_of] using mk_surjective (A := A)

/-- The comparison homomorphism {name}`TauCeti.StableClasses.fromK0` vanishes on the image of
{lean}`TriangulatedK0.map A.ι`. -/
@[simp]
theorem fromK0_comp_map_ι (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    [EssentiallySmall.{w'} A.FullSubcategory] (hdense : A.retractClosure = ⊤) :
    (fromK0 A hdense).comp (TriangulatedK0.map A.ι) = 0 := by
  ext X
  simp [X.property]

/-- Evaluating {name}`TauCeti.StableClasses.fromK0` on the image of {lean}`TriangulatedK0.map A.ι`
gives $`0`. -/
@[simp]
theorem fromK0_map_ι (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    [EssentiallySmall.{w'} A.FullSubcategory] (hdense : A.retractClosure = ⊤)
    (x : TriangulatedK0 A.FullSubcategory) :
    fromK0 A hdense (TriangulatedK0.map A.ι x) = 0 :=
  DFunLike.congr_fun (fromK0_comp_map_ι A hdense) x

/-- *Kernel of {name}`TauCeti.StableClasses.fromK0`*: an element of {lean}`TriangulatedK0 C` has
zero stable class modulo a strictly full dense triangulated subcategory {lean}`A` if and only if it
lies in the range of {lean}`TriangulatedK0.map A.ι`. -/
@[simp]
theorem ker_fromK0 (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    [EssentiallySmall.{w'} A.FullSubcategory] (hdense : A.retractClosure = ⊤) :
    (fromK0 A hdense).ker = (TriangulatedK0.map A.ι).range := by
  refine le_antisymm (fun x hx => ?_)
    ((AddMonoidHom.range_le_ker_iff _ _).2 (fromK0_comp_map_ι A hdense))
  obtain ⟨X, rfl⟩ := TriangulatedK0.of_surjective x
  have hX : A X := by simpa only [AddMonoidHom.mem_ker, fromK0_of, mk_eq_zero_iff] using hx
  exact (TriangulatedK0.mem_range_map_ι_iff A).2 ⟨X, hX, rfl⟩

/-- *Quotient identification of stable classes* (Thomason 1997, Lemma 2.2): for a strictly full
dense triangulated subcategory {lean}`A` of {lean}`C`, the group of stable classes
{lean}`TauCeti.StableClasses A` is canonically isomorphic to
{lean}`TriangulatedK0 C ⧸ (TriangulatedK0.map A.ι).range`. -/
noncomputable def equivQuotientK0 (A : ObjectProperty C) [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms] [EssentiallySmall.{w'} A.FullSubcategory]
    (hdense : A.retractClosure = ⊤) :
    StableClasses A ≃+ TriangulatedK0 C ⧸ (TriangulatedK0.map A.ι).range :=
  let _ : AddCommGroup (StableClasses A) := addCommGroup A hdense
  ((QuotientAddGroup.quotientAddEquivOfEq (ker_fromK0 A hdense).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (fromK0 A hdense)
      (fromK0_surjective A hdense))).symm

/-- The inverse of {name}`TauCeti.StableClasses.equivQuotientK0` sends the coset of {lean}`x` to
{lean}`fromK0 A hdense x`. -/
@[simp]
theorem equivQuotientK0_symm_mk (A : ObjectProperty C) [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms] [EssentiallySmall.{w'} A.FullSubcategory]
    (hdense : A.retractClosure = ⊤) (x : TriangulatedK0 C) :
    (equivQuotientK0 A hdense).symm (QuotientAddGroup.mk x) = fromK0 A hdense x := by
  let _ : AddCommGroup (StableClasses A) := addCommGroup A hdense
  simp only [equivQuotientK0, AddEquiv.symm_symm, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk,
    TauCeti.QuotientAddGroup.quotientKerEquivOfSurjective_apply_mk]

/-- {name}`TauCeti.StableClasses.equivQuotientK0` sends the stable class of {lean}`X` to the coset
of {lean}`TriangulatedK0.of X`. -/
@[simp]
theorem equivQuotientK0_mk (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    [EssentiallySmall.{w'} A.FullSubcategory] (hdense : A.retractClosure = ⊤) (X : C) :
    equivQuotientK0 A hdense (mk A X) = QuotientAddGroup.mk (TriangulatedK0.of X) := by
  let _ : AddCommGroup (StableClasses A) := addCommGroup A hdense
  rw [← fromK0_of A hdense X, ← equivQuotientK0_symm_mk A hdense (TriangulatedK0.of X)]
  exact (equivQuotientK0 A hdense).apply_symm_apply _

end StableClasses

namespace DenseClasses

variable [EssentiallySmall.{w} C]

/-- *Thomason's membership criterion*: for a dense triangulated subcategory {lean}`A` closed under
isomorphisms, an object {lean}`X` lies in {lean}`A` if and only if its class in triangulated $`K_0`
lies in the image of $`K_0(A) \to K_0(C)`. -/
theorem membership_iff (A : ObjectProperty C) [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms] [EssentiallySmall.{w'} A.FullSubcategory]
    (hdense : A.retractClosure = ⊤) (X : C) :
    A X ↔ TriangulatedK0.of X ∈ (TriangulatedK0.map A.ι).range := by
  rw [← StableClasses.ker_fromK0 A hdense]
  simp only [AddMonoidHom.mem_ker, StableClasses.fromK0_of, StableClasses.mk_eq_zero_iff]

end DenseClasses

namespace TriangulatedK0

section Dense

variable (A : ObjectProperty C) [A.IsClosedUnderIsomorphisms]

variable [A.IsTriangulated] [EssentiallySmall.{w} C] [EssentiallySmall.{w'} A.FullSubcategory]

/-- The relations of the stable group: a split class $`s` of {lean}`A` is identified with its image
in split $`K_0` of {lean}`C`, corrected by its class in triangulated $`K_0` of {lean}`A`. -/
private noncomputable def stableRel :
    SplitK0 A.FullSubcategory →+ SplitK0 C × TriangulatedK0 A.FullSubcategory :=
  (SplitK0.map A.ι).prod (-fromSplit A.FullSubcategory)

/-- The stable group of {lean}`C` relative to {lean}`A`: stable classes of objects of {lean}`C`
together with a correction in triangulated $`K_0` of {lean}`A`. -/
private abbrev StableK0 :=
  (SplitK0 C × TriangulatedK0 A.FullSubcategory) ⧸ (stableRel A).range

/-- The stable class of a split class of {lean}`C`. -/
private noncomputable def toStable₁ : SplitK0 C →+ StableK0 A :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.inl _ _)

/-- The correction term attached to a class of triangulated $`K_0` of {lean}`A`. -/
private noncomputable def toStable₂ : TriangulatedK0 A.FullSubcategory →+ StableK0 A :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.inr _ _)

omit [A.IsClosedUnderIsomorphisms] in
/-- An element of the stable group vanishes exactly when it is the image of a relation. -/
private lemma toStable₁_add_toStable₂_eq_zero_iff (s : SplitK0 C)
    (a : TriangulatedK0 A.FullSubcategory) :
    toStable₁ A s + toStable₂ A a = 0 ↔ ∃ t, stableRel A t = (s, a) := by
  rw [toStable₁, toStable₂, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_add,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  simp

omit [A.IsClosedUnderIsomorphisms] in
/-- The defining relation of the stable group. -/
private lemma toStable₁_map (s : SplitK0 A.FullSubcategory) :
    toStable₁ A (SplitK0.map A.ι s) = toStable₂ A (fromSplit _ s) := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← map_neg, toStable₁_add_toStable₂_eq_zero_iff]
  exact ⟨s, rfl⟩

omit [A.IsClosedUnderIsomorphisms] in
/-- On an object of {lean}`A`, the stable class is the correction term of its class in $`K_0(A)`. -/
private lemma toStable₁_of_prop {X : C} (hX : A X) :
    toStable₁ A (SplitK0.of X) = toStable₂ A (of (⟨X, hX⟩ : A.FullSubcategory)) := by
  rw [← fromSplit_of, ← toStable₁_map, SplitK0.map_of, ObjectProperty.ι_obj]

/-- The correction term is injective: this is where density enters, through
{name}`SplitK0.map_ι_injective_of_retractClosure_eq_top`. -/
private lemma toStable₂_injective (hA : A.retractClosure = ⊤) :
    Function.Injective (toStable₂ A) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨s, hs⟩ := (toStable₁_add_toStable₂_eq_zero_iff A 0 a).1 (by rw [map_zero, zero_add, ha])
  simp only [stableRel, AddMonoidHom.prod_apply, Prod.mk.injEq] at hs
  obtain rfl : s = 0 :=
    SplitK0.map_ι_injective_of_retractClosure_eq_top A hA (by rw [hs.1, map_zero])
  simpa using hs.2.symm

/-- The stable class is additive on a distinguished triangle whose third vertex lies in {lean}`A`:
adding a complement $`Y'` of the middle vertex produces a distinguished triangle with all three
vertices in {lean}`A`, whose relation holds in $`K_0(A)`. -/
private lemma toStable₁_of_distTriang_of_prop₃ (hA : A.retractClosure = ⊤) {T : Triangle C}
    (hT : T ∈ distTriang C) (h₃ : A T.obj₃) :
    toStable₁ A (SplitK0.of T.obj₂) =
      toStable₁ A (SplitK0.of T.obj₁) + toStable₁ A (SplitK0.of T.obj₃) := by
  obtain ⟨Y', hY'⟩ := A.exists_prop_biprod_of_retractClosure_eq_top hA T.obj₂
  have hS := Triangle.biprod_distinguished hT (contractible_distinguished Y')
  have hS₂ : A (T.biprod (contractibleTriangle Y')).obj₂ := hY'
  have hS₃ : A (T.biprod (contractibleTriangle Y')).obj₃ :=
    A.prop_biprod_of_isClosedUnderBinaryProducts h₃ A.prop_zero
  have hS₁ := A.ext_of_isTriangulatedClosed₁ _ hS hS₂ hS₃
  have h := congrArg (toStable₂ A) (of_fullSubcategory_distTriang A hS hS₁ hS₂ hS₃)
  rw [map_add, ← toStable₁_of_prop, ← toStable₁_of_prop, ← toStable₁_of_prop] at h
  simp only [Triangle.biprod_obj₁, Triangle.biprod_obj₂, Triangle.biprod_obj₃,
    contractibleTriangle_obj₁, contractibleTriangle_obj₂, contractibleTriangle_obj₃,
    SplitK0.of_biprod, SplitK0.of_zero, add_zero, map_add] at h
  rw [add_right_comm] at h
  exact add_right_cancel h

/-- *The stable class is additive on distinguished triangles*: adding a complement $`Z'` of the
third vertex reduces to {name}`toStable₁_of_distTriang_of_prop₃`. -/
private lemma toStable₁_of_distTriang (hA : A.retractClosure = ⊤) {T : Triangle C}
    (hT : T ∈ distTriang C) :
    toStable₁ A (SplitK0.of T.obj₂) =
      toStable₁ A (SplitK0.of T.obj₁) + toStable₁ A (SplitK0.of T.obj₃) := by
  obtain ⟨Z', hZ'⟩ := A.exists_prop_biprod_of_retractClosure_eq_top hA T.obj₃
  have h := toStable₁_of_distTriang_of_prop₃ A hA
    (Triangle.biprod_distinguished hT (contractible_distinguished₁ Z')) hZ'
  simp only [Triangle.biprod_obj₁, Triangle.biprod_obj₂, Triangle.biprod_obj₃, Triangle.mk_obj₁,
    Triangle.mk_obj₂, Triangle.mk_obj₃, SplitK0.of_biprod, SplitK0.of_zero, add_zero,
    map_add] at h
  rw [← add_assoc] at h
  exact add_right_cancel h

/-- The homomorphism from triangulated $`K_0` of {lean}`C` to the stable group induced by the stable
class. -/
private noncomputable def toStable (hA : A.retractClosure = ⊤) :
    TriangulatedK0 C →+ StableK0 A :=
  lift
    { obj := fun X => toStable₁ A (SplitK0.of X)
      map_distTriang := fun _ hT => toStable₁_of_distTriang A hA hT }

private lemma toStable_of (hA : A.retractClosure = ⊤) (X : C) :
    toStable A hA (of X) = toStable₁ A (SplitK0.of X) :=
  lift_of _ X

/-- On $`K_0(A)`, the homomorphism to the stable group is the correction term. -/
private lemma toStable_comp_map (hA : A.retractClosure = ⊤) :
    (toStable A hA).comp (map A.ι) = toStable₂ A :=
  hom_ext fun X => by
    rw [AddMonoidHom.comp_apply, map_of, toStable_of]
    exact toStable₁_of_prop A X.property

end Dense

end TriangulatedK0

namespace DenseClasses

variable [EssentiallySmall.{w} C]

/-- *Thomason's injectivity theorem*: for a dense triangulated subcategory {lean}`A` closed under
isomorphisms, the homomorphism $`K_0(A) \to K_0(C)` induced by the inclusion is injective. -/
theorem map_injective (A : ObjectProperty C) [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms] [EssentiallySmall.{w'} A.FullSubcategory]
    (hdense : A.retractClosure = ⊤) :
    Function.Injective (TriangulatedK0.map A.ι) := by
  have h := TriangulatedK0.toStable₂_injective A hdense
  rw [← TriangulatedK0.toStable_comp_map A hdense, AddMonoidHom.coe_comp] at h
  exact h.of_comp

end DenseClasses

namespace TriangulatedK0

section Classification

variable [EssentiallySmall.{w} C]

/-- The objects of {lean}`C` whose class in triangulated $`K_0` lies in the subgroup {lean}`H`. This
is a dense triangulated subcategory closed under isomorphisms
({forward}`retractClosure_classSubcategory_eq_top`), and every such subcategory arises in this way
({forward}`classSubcategory_range_map_ι`). -/
def classSubcategory (H : AddSubgroup (TriangulatedK0 C)) : ObjectProperty C :=
  fun X => of X ∈ H

variable (H : AddSubgroup (TriangulatedK0 C))

@[simp]
lemma prop_classSubcategory_iff (X : C) : classSubcategory H X ↔ of X ∈ H := Iff.rfl

instance : (classSubcategory H).IsClosedUnderIsomorphisms where
  of_iso e h := by rwa [prop_classSubcategory_iff, ← of_congr e]

instance : (classSubcategory H).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, by simp⟩
  isStableUnderShiftBy n := ⟨fun X hX => by
    rw [ObjectProperty.prop_shift_iff, prop_classSubcategory_iff, of_shift]
    exact AddSubgroup.zsmul_mem _ hX _⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ => by
    rw [prop_classSubcategory_iff, of_distTriang hT]
    exact add_mem h₁ h₃

/-- *The subcategory attached to a subgroup is dense*: every object $`X` is a retract of
$`X \boxplus X[1]`, whose class $`[X] - [X]` vanishes. -/
@[simp]
theorem retractClosure_classSubcategory_eq_top : (classSubcategory H).retractClosure = ⊤ :=
  eq_top_iff.2 fun X _ => ((classSubcategory H).prop_retractClosure_iff_exists_biprod X).2
    ⟨X⟦(1 : ℤ)⟧, by simp [zero_mem]⟩

/-- The image of $`K_0` of the subcategory attached to a subgroup {lean}`H` is {lean}`H` itself. -/
@[simp]
theorem range_map_ι_classSubcategory
    [EssentiallySmall.{w'} (classSubcategory H).FullSubcategory] :
    (map (classSubcategory H).ι).range = H := by
  ext x
  rw [mem_range_map_ι_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (prop_classSubcategory_iff H X).1 hX
  · intro hx
    obtain ⟨X, rfl⟩ := of_surjective x
    exact ⟨X, (prop_classSubcategory_iff H X).2 hx, rfl⟩

/-- *Thomason's classification*, in the other direction: a dense triangulated subcategory
closed under isomorphisms is the subcategory attached to the image of its $`K_0`. -/
theorem classSubcategory_range_map_ι (A : ObjectProperty C) [A.IsTriangulated]
    [A.IsClosedUnderIsomorphisms] [EssentiallySmall.{w'} A.FullSubcategory]
    (hA : A.retractClosure = ⊤) : classSubcategory (map A.ι).range = A := by
  ext X
  exact (prop_classSubcategory_iff _ X).trans (DenseClasses.membership_iff A hA X).symm

/-- For strictly full triangulated subcategories {lean}`A` and {lean}`B` with {lean}`B` dense and
closed under isomorphisms, {lean}`(map A.ι).range ≤ (map B.ι).range` if and only if $`A \le B`. -/
theorem range_map_ι_le_iff {A B : ObjectProperty C} [A.IsTriangulated]
    [EssentiallySmall.{w'} A.FullSubcategory] [B.IsTriangulated]
    [B.IsClosedUnderIsomorphisms] [EssentiallySmall.{w''} B.FullSubcategory]
    (hB : B.retractClosure = ⊤) :
    (map A.ι).range ≤ (map B.ι).range ↔ A ≤ B := by
  constructor
  · intro h X hAX
    exact (DenseClasses.membership_iff B hB X).2
      (h ((mem_range_map_ι_iff A).2 ⟨X, hAX, rfl⟩))
  · intro h x hx
    rw [mem_range_map_ι_iff] at hx ⊢
    obtain ⟨X, hAX, rfl⟩ := hx
    exact ⟨X, h X hAX, rfl⟩

/-- *Thomason's classification as an order isomorphism* (Thomason 1997, Theorem 2.1): strictly full
dense triangulated subcategories of {lean}`C`, ordered by inclusion, correspond order-isomorphically
to subgroups of {lean}`TriangulatedK0 C`. -/
noncomputable def classSubcategoryOrderIso :
    {A : ObjectProperty C // A.IsTriangulated ∧ A.IsClosedUnderIsomorphisms ∧
      A.retractClosure = ⊤} ≃o AddSubgroup (TriangulatedK0 C) where
  toFun A :=
    have _ := A.property.1
    (map A.val.ι).range
  invFun H := ⟨classSubcategory H, inferInstance, inferInstance,
    retractClosure_classSubcategory_eq_top H⟩
  left_inv A := by
    rcases A with ⟨A, htri, hiso, hdense⟩
    exact Subtype.ext (classSubcategory_range_map_ι A hdense)
  right_inv H := range_map_ι_classSubcategory H
  map_rel_iff' {A B} := by
    have _ := A.property.1
    have _ := B.property.1
    have _ := B.property.2.1
    exact range_map_ι_le_iff B.property.2.2

/-- {name}`TauCeti.TriangulatedK0.classSubcategoryOrderIso` sends a strictly full dense triangulated
subcategory {lean}`A` to the range of {name}`TauCeti.TriangulatedK0.map` along the inclusion
{lean}`A.val.ι`. -/
theorem classSubcategoryOrderIso_apply
    (A : {A : ObjectProperty C // A.IsTriangulated ∧ A.IsClosedUnderIsomorphisms ∧
      A.retractClosure = ⊤}) :
    classSubcategoryOrderIso A = letI := A.property.1; (map A.val.ι).range :=
  (rfl)

/-- An element of {lean}`TriangulatedK0 C` lies in the subgroup attached to {lean}`A` under
{name}`TauCeti.TriangulatedK0.classSubcategoryOrderIso` if and only if it is the class of an object
in {lean}`A`. -/
@[simp]
theorem mem_classSubcategoryOrderIso_iff
    (A : {A : ObjectProperty C // A.IsTriangulated ∧ A.IsClosedUnderIsomorphisms ∧
      A.retractClosure = ⊤}) {x : TriangulatedK0 C} :
    x ∈ classSubcategoryOrderIso A ↔ ∃ X : C, A.val X ∧ of X = x := by
  have _ := A.property.1
  exact mem_range_map_ι_iff A.val

/-- The inverse of {name}`TauCeti.TriangulatedK0.classSubcategoryOrderIso` sends a subgroup
{lean}`H` to {lean}`TauCeti.TriangulatedK0.classSubcategory H`. -/
@[simp]
theorem classSubcategoryOrderIso_symm_apply_coe (H : AddSubgroup (TriangulatedK0 C)) :
    ((classSubcategoryOrderIso (C := C)).symm H : ObjectProperty C) = classSubcategory H :=
  (rfl)

end Classification

end TriangulatedK0

namespace DenseClasses

variable [EssentiallySmall.{w} C]

/-- *Thomason's classification*: every subgroup {lean}`H` of triangulated $`K_0` determines a unique
dense triangulated subcategory, closed under isomorphisms, whose objects are those with class in
{lean}`H`. -/
theorem classification (H : AddSubgroup (TriangulatedK0 C)) :
    ∃! A : ObjectProperty C, A.IsTriangulated ∧ A.IsClosedUnderIsomorphisms ∧
      A.retractClosure = ⊤ ∧ ∀ X : C, A X ↔ TriangulatedK0.of X ∈ H :=
  ⟨TriangulatedK0.classSubcategory H,
    ⟨inferInstance, inferInstance, TriangulatedK0.retractClosure_classSubcategory_eq_top H,
      TriangulatedK0.prop_classSubcategory_iff H⟩,
    fun _ ⟨_, _, _, h⟩ => funext fun X => propext (h X)⟩

end DenseClasses

end TauCeti
