/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.ZFSet
public import TauCeti.SetTheory.Forcing.BName.Check
public import TauCeti.SetTheory.Forcing.BName.FilterQuotient
public import TauCeti.SetTheory.Forcing.BName.Separated
import scripts.DocRoles

set_option doc.verso true

/-!
# The two-valued universe of names is the universe of sets

Over the two-element algebra {lean}`Prop`, a Boolean-weighted name $`x` denotes the set
{lean}`∀ x : TauCeti.Forcing.BName.{0, 0} Prop, x.toZFSet = ZFSet.mk (x.val {⊤})`
({name}`TauCeti.Forcing.BName.toZFSet`), and Boolean equality and membership of names are equality
and membership of the sets they denote. This file extends that atomic agreement to all formulas of
set theory.

Every nonempty domain $`D` of two-valued names is full, since a supremum in {lean}`Prop` is attained
({name}`TauCeti.Forcing.BName.isFull_of_nonempty`), and the principal filter of $`\top`, written
{lean}`Order.PFilter.principal True` throughout, is an ultrafilter of {lean}`Prop`. So Łoś's theorem
({name}`TauCeti.Forcing.BName.FilterQuotient.realize_mk_iff_truth_mem`) applies to the quotient of
$`D` by this filter, which is the quotient by Boolean equality. Sending the class of a name to the
set it denotes embeds this quotient into {name}`ZFSet`, with image the sets denoted by the names of
$`D`. Hence the Boolean value of a formula, which is a proposition, holds exactly when the formula
is satisfied in the substructure of {name}`ZFSet` on the sets denoted by $`D`, at the sets denoted
by the assigned names. When $`D` denotes every set, for example when it contains the canonical
names, this is satisfaction in {name}`ZFSet` itself; in particular the Boolean value of every axiom
of ZFC is true. The universe of sets is that of the child-index universe $`w` of the names.

The separated quotient of the two-valued universe, by Boolean equality $`\top`, is therefore the
universe of sets: {forward}`TauCeti.Forcing.SeparatedBName.equivZFSet` identifies the two, and turns
the Boolean values of formulas over separated names into satisfaction in {name}`ZFSet`. In general
the separated quotient still carries the intermediate truth values of the algebra, when it has any
({name}`TauCeti.Forcing.SeparatedBName.exists_eqVal_eq`): separation identifies names of Boolean
equality $`\top` but does not make the Boolean values two-valued, unlike the quotient by an
ultrafilter of {name}`TauCeti.Forcing.BName.FilterQuotient`. In {lean}`Prop` there are no
intermediate values, and the descended Boolean values are already satisfaction in {name}`ZFSet`.

## Main declarations

* {forward}`TauCeti.Forcing.BName.FilterQuotient.toZFSet`: the embedding of the quotient of a domain
  by the ultrafilter $`\{\top\}` into the universe of sets.
* {forward}`TauCeti.Forcing.BName.truth_iff_realize_closure`: agreement of the two-valued Boolean
  value of a formula over an arbitrary nonempty domain with its satisfaction in the substructure of
  the sets the domain denotes.
* {forward}`TauCeti.Forcing.BName.truth_iff_realize`: agreement of the two-valued Boolean value of a
  formula over a domain denoting every set with its satisfaction in {name}`ZFSet`, with the forms
  {forward}`TauCeti.Forcing.BName.truth_iff_realize_formula` and
  {forward}`TauCeti.Forcing.BName.truth_iff_realize_sentence` for formulas and sentences, and
  {forward}`TauCeti.Forcing.BName.truth_of_mem_zfc` for the axioms of ZFC.
* {forward}`TauCeti.Forcing.SeparatedBName.equivZFSet`: the separated two-valued universe is the
  universe of sets, carrying Boolean equality and membership to equality and membership
  ({forward}`TauCeti.Forcing.SeparatedBName.eqVal_iff_equivZFSet_eq`,
  {forward}`TauCeti.Forcing.SeparatedBName.memVal_iff_equivZFSet_mem`), with
  {forward}`TauCeti.Forcing.SeparatedBName.truth_iff_realize` and its forms for formulas and
  sentences, and {forward}`TauCeti.Forcing.SeparatedBName.truth_iff_realize_closure` for an
  arbitrary nonempty domain of separated names.

## References

* John L. Bell, _Set Theory: Boolean-Valued Models and Independence Proofs_, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1 (the two-valued case of the
  Boolean-valued universe).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe w

namespace TauCeti.Forcing

open FirstOrder Language BoundedFormula Set Substructure
open Order.PFilter (mem_principal_true isPrime_principal_true)

namespace BName

/-! ### The two-valued filter quotient -/

namespace FilterQuotient

variable (D : Set (BName.{0, w} Prop))

/-- The quotient of a domain {lean}`D` of two-valued names by the ultrafilter $`\{\top\}`, that is
by Boolean equality, embeds into the universe of sets: the class of a name is sent to the set it
denotes. The filter is written {lean}`Order.PFilter.principal True`, the simp normal form of
{lean}`Order.PFilter.principal (⊤ : Prop)`, so that {forward}`toZFSet_mk` applies as a simp lemma;
the whole file uses this form. -/
def toZFSet : FilterQuotient D (.principal True) ↪[Language.set] ZFSet.{w} where
  toFun := lift (fun x ↦ x.val.toZFSet) fun _ _ h ↦
    toZFSet_eq_toZFSet_iff.2 (mem_principal_true.1 h)
  inj' q r := by
    induction q using ind
    induction r using ind
    rw [lift_mk, lift_mk, toZFSet_eq_toZFSet_iff, mk_eq_mk]
    exact mem_principal_true.2
  map_fun' f := isEmptyElim f
  map_rel' R xs := by
    obtain ⟨xs, rfl⟩ := (mk_surjective (F := .principal True)).comp_left xs
    cases R
    rw [ZFSet.relMap_mem]
    simp only [Function.comp_apply, lift_mk]
    exact (toZFSet_mem_toZFSet_iff.trans mem_principal_true.symm).trans (relMap_mk _ xs).symm

variable {D}

/-- The class of a name is sent to the set the name denotes. -/
@[simp]
theorem toZFSet_mk (x : D) : toZFSet D (mk _ x) = x.val.toZFSet :=
  lift_mk _ _ x

/-- The sets denoted by the names of {lean}`D` are the image of the quotient. -/
theorem range_toZFSet : range (toZFSet D) = BName.toZFSet '' D := by
  rw [← mk_surjective.range_comp, image_eq_range]
  exact congrArg range (funext toZFSet_mk)

end FilterQuotient

/-! ### Agreement of two-valued truth with satisfaction in the universe of sets -/

variable {D : Set (BName.{0, w} Prop)} {α : Type*} {n : ℕ}

/-- Over a nonempty domain, the two-valued Boolean value of a formula is its satisfaction at the
images of the classes of the assigned names under any surjective embedding of the quotient by
$`\{\top\}`. -/
private theorem truth_iff_realize_embedding {M : Type*} [Language.set.Structure M]
    (hD : D.Nonempty) (f : FilterQuotient D (.principal True) ↪[Language.set] M)
    (hf : Function.Surjective f) (φ : Language.set.BoundedFormula α n) (v : α → D)
    (xs : Fin n → D) :
    truth D φ v xs ↔ φ.Realize (f ∘ FilterQuotient.mk _ ∘ v) (f ∘ FilterQuotient.mk _ ∘ xs) := by
  let e : FilterQuotient D (.principal True) ≃[Language.set] M :=
    ⟨Equiv.ofBijective f ⟨f.injective, hf⟩, f.map_fun', f.map_rel'⟩
  refine mem_principal_true.symm.trans ?_
  rw [← FilterQuotient.realize_mk_iff_truth_mem (isFull_of_nonempty hD) isPrime_principal_true]
  exact (StrongHomClass.realize_boundedFormula e φ).symm

/-- *The two-valued Boolean value is truth in the sets denoted by the domain.* Over a nonempty
domain {lean}`D` of two-valued names, the Boolean value of a bounded formula of set theory holds
exactly when the formula is satisfied in the substructure of {name}`ZFSet` on the sets denoted by
the names of {lean}`D`, at the sets denoted by the assigned names. -/
theorem truth_iff_realize_closure (hD : D.Nonempty) (φ : Language.set.BoundedFormula α n)
    (v : α → D) (xs : Fin n → D) :
    truth D φ v xs ↔ φ.Realize (M := closure Language.set (toZFSet '' D))
      (fun a ↦ ⟨(v a).val.toZFSet, subset_closure (mem_image_of_mem _ (v a).property)⟩)
      fun i ↦ ⟨(xs i).val.toZFSet, subset_closure (mem_image_of_mem _ (xs i).property)⟩ := by
  have hmem (q) : FilterQuotient.toZFSet D q ∈ closure Language.set (toZFSet '' D) := by
    rw [mem_closure_iff_of_isRelational, ← FilterQuotient.range_toZFSet]
    exact mem_range_self q
  refine (truth_iff_realize_embedding hD ((FilterQuotient.toZFSet D).codRestrict _ hmem) ?_ φ v
    xs).trans (iff_of_eq ?_)
  · rintro ⟨z, hz⟩
    rw [mem_closure_iff_of_isRelational, ← FilterQuotient.range_toZFSet] at hz
    obtain ⟨q, rfl⟩ := hz
    exact ⟨q, Subtype.ext (Embedding.codRestrict_apply _ _ q)⟩
  · congr 1 <;> funext <;> exact Subtype.ext (FilterQuotient.toZFSet_mk _)

/-- *The two-valued Boolean value is truth in the universe of sets.* Over a domain {lean}`D` of
two-valued names denoting every set, the Boolean value of a bounded formula of set theory holds
exactly when the formula is satisfied in {name}`ZFSet` at the sets denoted by the assigned names. -/
theorem truth_iff_realize (hD : SurjOn toZFSet D univ) (φ : Language.set.BoundedFormula α n)
    (v : α → D) (xs : Fin n → D) :
    truth D φ v xs ↔ φ.Realize (fun a ↦ (v a).val.toZFSet) fun i ↦ (xs i).val.toZFSet := by
  obtain ⟨d, hd, -⟩ := hD (mem_univ ∅)
  refine (truth_iff_realize_embedding ⟨d, hd⟩ (FilterQuotient.toZFSet D) ?_ φ v xs).trans
    (iff_of_eq ?_)
  · rw [← range_eq_univ, FilterQuotient.range_toZFSet]
    exact hD.image_eq_of_mapsTo (mapsTo_univ _ _)
  · congr 1 <;> funext <;> exact FilterQuotient.toZFSet_mk _

/-- *The two-valued Boolean value is truth in the universe of sets*, for formulas: over a
domain of two-valued names denoting every set, the Boolean value of a formula holds exactly when
the formula is satisfied in {name}`ZFSet` at the sets denoted by the assigned names. -/
theorem truth_iff_realize_formula (hD : SurjOn toZFSet D univ) (φ : Language.set.Formula α)
    (v : α → D) : truth D φ v finZeroElim ↔ φ.Realize fun a ↦ (v a).val.toZFSet := by
  rw [Formula.Realize, truth_iff_realize hD]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- *The two-valued Boolean value is truth in the universe of sets*, for sentences: over a
domain of two-valued names denoting every set, the Boolean value of a sentence holds exactly when
the sentence holds in {name}`ZFSet`. -/
theorem truth_iff_realize_sentence (hD : SurjOn toZFSet D univ) (φ : Language.set.Sentence) :
    truth D φ isEmptyElim finZeroElim ↔ ZFSet.{w} ⊨ φ := by
  rw [Sentence.Realize, truth_iff_realize_formula hD]
  exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))

/-- Over a domain of two-valued names denoting every set, the Boolean value of every axiom of ZFC
is true. -/
theorem truth_of_mem_zfc (hD : SurjOn toZFSet D univ) {φ : Language.set.Sentence}
    (hφ : φ ∈ Theory.zfc) : truth D φ isEmptyElim finZeroElim :=
  (truth_iff_realize_sentence hD φ).2 (Theory.realize_sentence_of_mem Theory.zfc hφ)

end BName

/-! ### The separated two-valued universe -/

namespace SeparatedBName

/-- In the two-element algebra, separated names are sets: the separated name of a name $`x`
corresponds to the set {name}`TauCeti.Forcing.BName.toZFSet` of $`x` it denotes, and a set
{forward_lean}`ZFSet.mk y` to the separated name of the canonical name of $`y`. -/
noncomputable def equivZFSet : SeparatedBName.{0, w} Prop ≃ ZFSet.{w} where
  toFun := lift BName.toZFSet fun _ _ h ↦ BName.toZFSet_eq_toZFSet_iff.2 (by simpa using h)
  invFun z := mk z.out.toBName
  left_inv a := by
    induction a using ind with
    | h x =>
      rw [lift_mk, mk_eq_mk]
      simpa using BName.toZFSet_eq_toZFSet_iff.1 (BName.rightInverse_toBName_out x.toZFSet)
  right_inv z := by rw [lift_mk]; exact BName.rightInverse_toBName_out z

@[simp]
theorem equivZFSet_mk (x : BName.{0, w} Prop) : equivZFSet (mk x) = x.toZFSet :=
  lift_mk _ _ x

/-- The set corresponding to the separated name of a name is the set the name denotes. -/
theorem equivZFSet_comp_mk : equivZFSet ∘ mk = (BName.toZFSet : BName.{0, w} Prop → ZFSet.{w}) :=
  funext equivZFSet_mk

/-- Over the two-element algebra, Boolean membership of separated names is membership of the sets
they correspond to. -/
@[simp]
theorem memVal_iff_equivZFSet_mem {a b : SeparatedBName.{0, w} Prop} :
    memVal a b ↔ equivZFSet a ∈ equivZFSet b := by
  induction a using ind
  induction b using ind
  rw [memVal_mk_mk, equivZFSet_mk, equivZFSet_mk, BName.toZFSet_mem_toZFSet_iff]

/-- Over the two-element algebra, Boolean equality of separated names is equality of the sets
they correspond to. -/
@[simp]
theorem eqVal_iff_equivZFSet_eq {a b : SeparatedBName.{0, w} Prop} :
    eqVal a b ↔ equivZFSet a = equivZFSet b := by
  induction a using ind
  induction b using ind
  rw [eqVal_mk_mk, equivZFSet_mk, equivZFSet_mk, BName.toZFSet_eq_toZFSet_iff]

/-- The set represented by a pre-set corresponds to the separated name of its canonical name. -/
@[simp]
theorem _root_.PSet.equivZFSet_symm_mk (y : PSet.{w}) :
    equivZFSet.symm (ZFSet.mk y) = mk (y.toBName : BName.{0, w} Prop) := by
  rw [Equiv.symm_apply_eq, equivZFSet_mk, PSet.toZFSet_toBName]

variable {S : Set (SeparatedBName.{0, w} Prop)} {α : Type*} {n : ℕ}

/-- The sets denoted by the names whose separated names lie in {lean}`S` are the sets corresponding
to the members of {lean}`S`. -/
private theorem image_toZFSet_preimage_mk :
    BName.toZFSet '' (mk ⁻¹' S) = equivZFSet '' S := by
  rw [← equivZFSet_comp_mk, image_comp, image_preimage_eq S mk_surjective]

/-- Satisfaction in the substructure on a set of sets only depends on the set. -/
private theorem realize_closure_congr {T T' : Set ZFSet.{w}} (h : T = T')
    (φ : Language.set.BoundedFormula α n) {f : α → ZFSet.{w}} {g : Fin n → ZFSet.{w}}
    (hf : ∀ a, f a ∈ closure Language.set T) (hg : ∀ i, g i ∈ closure Language.set T)
    (hf' : ∀ a, f a ∈ closure Language.set T') (hg' : ∀ i, g i ∈ closure Language.set T') :
    φ.Realize (M := closure Language.set T) (fun a ↦ ⟨f a, hf a⟩) (fun i ↦ ⟨g i, hg i⟩) ↔
      φ.Realize (M := closure Language.set T') (fun a ↦ ⟨f a, hf' a⟩) fun i ↦ ⟨g i, hg' i⟩ := by
  subst h
  rfl

/-- *Two-valued truth over separated names is truth in the sets they correspond to.* Over a nonempty
domain {lean}`S` of separated two-valued names, the Boolean value of a bounded formula of set theory
holds exactly when the formula is satisfied in the substructure of {name}`ZFSet` on the sets
corresponding to the members of {lean}`S`, at the sets corresponding to the assigned separated
names. -/
theorem truth_iff_realize_closure (hS : S.Nonempty) (φ : Language.set.BoundedFormula α n)
    (v : α → S) (xs : Fin n → S) :
    truth S φ v xs ↔ φ.Realize (M := closure Language.set (equivZFSet '' S))
      (fun a ↦ ⟨equivZFSet (v a).val, subset_closure (mem_image_of_mem _ (v a).property)⟩)
      fun i ↦ ⟨equivZFSet (xs i).val, subset_closure (mem_image_of_mem _ (xs i).property)⟩ := by
  obtain ⟨v₀, rfl⟩ := (mk_surjective.restrictPreimage _).comp_left v
  obtain ⟨xs₀, rfl⟩ := (mk_surjective.restrictPreimage _).comp_left xs
  refine (iff_of_eq (truth_restrict (mapsTo_preimage mk S) mk_surjective.surjOn_preimage φ v₀
    xs₀)).trans ?_
  rw [BName.truth_iff_realize_closure (hS.preimage mk_surjective)]
  simp only [Function.comp_apply, restrictPreimage_coe, equivZFSet_mk]
  exact realize_closure_congr image_toZFSet_preimage_mk φ _ _ _ _

/-- *The separated two-valued universe is the universe of sets*: the Boolean value of a bounded
formula of set theory over all separated names holds exactly when the formula is satisfied in
{name}`ZFSet` at the corresponding sets. -/
theorem truth_iff_realize (φ : Language.set.BoundedFormula α n)
    (v : α → (univ : Set (SeparatedBName.{0, w} Prop))) (xs : Fin n → univ) :
    truth univ φ v xs ↔
      φ.Realize (fun a ↦ equivZFSet (v a).val) fun i ↦ equivZFSet (xs i).val := by
  obtain ⟨v₀, rfl⟩ := (mk_surjective.restrictPreimage _).comp_left v
  obtain ⟨xs₀, rfl⟩ := (mk_surjective.restrictPreimage _).comp_left xs
  refine (iff_of_eq (truth_restrict (mapsTo_preimage mk univ) mk_surjective.surjOn_preimage φ v₀
    xs₀)).trans ?_
  rw [BName.truth_iff_realize (BName.surjOn_toZFSet fun _ _ ↦ mem_preimage.2 (mem_univ _))]
  simp only [Function.comp_apply, restrictPreimage_coe, equivZFSet_mk]

/-- *The separated two-valued universe is the universe of sets*, for formulas: the Boolean value of
a formula over all separated names holds exactly when the formula is satisfied in {name}`ZFSet` at
the corresponding sets. -/
theorem truth_iff_realize_formula (φ : Language.set.Formula α)
    (v : α → (univ : Set (SeparatedBName.{0, w} Prop))) :
    truth univ φ v finZeroElim ↔ φ.Realize fun a ↦ equivZFSet (v a).val := by
  rw [Formula.Realize, truth_iff_realize]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

/-- *The separated two-valued universe is the universe of sets*, for sentences: the Boolean value
of a sentence over all separated names holds exactly when the sentence holds in {name}`ZFSet`. -/
theorem truth_iff_realize_sentence (φ : Language.set.Sentence) :
    truth (univ : Set (SeparatedBName.{0, w} Prop)) φ isEmptyElim finZeroElim ↔ ZFSet.{w} ⊨ φ := by
  rw [Sentence.Realize, truth_iff_realize_formula]
  exact iff_of_eq (congrArg (Formula.Realize φ) (Subsingleton.elim _ _))

end SeparatedBName

end TauCeti.Forcing
