/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.FieldTheory.ExtensionClass
public import TauCeti.FieldTheory.IntermediateField.Isomorphic
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Number fields ordered by discriminant

Fix a field $`A` of characteristic zero; for counting, $`A` is an algebraic closure of
$`\mathbb{Q}`. The _embedded number fields_ of $`A` are the intermediate fields
$`\mathbb{Q} \subseteq K \subseteq A` that are finite-dimensional over $`\mathbb{Q}`. Ordered by the
absolute value $`|\operatorname{Disc}(K)|` of the discriminant they form an arithmetic family, which
is Northcott by Hermite's theorem ({name}`NumberField.finite_of_discr_bdd`). Number fields up to
$`\mathbb{Q}`-isomorphism are the finite extension classes {lean}`TauCeti.FiniteExtensionClass ℚ`,
and ordered by $`|\operatorname{Disc}(K)|` they form the family of number fields up to isomorphism;
an embedded field maps to its class. This is the carrier of the discriminant-ordered field counts of
Davenport–Heilbronn and Bhargava–Shankar–Tsimerman, which count cubic fields _up to isomorphism_.

A class carries its degree $`n = [K : \mathbb{Q}]` ({name}`TauCeti.FiniteExtensionClass.finrank`)
and its automorphism weight $`n / \#\operatorname{Aut}(K/\mathbb{Q})`
({name}`TauCeti.FiniteExtensionClass.autWeight`), a natural number because
$`\#\operatorname{Aut}(K/\mathbb{Q})` divides $`n`. When $`A` is separably closed (equivalently, as
$`A` has characteristic zero, algebraically closed), a class has exactly as many embedded
representatives as its weight: the $`n` embeddings $`K \to A` fall into images, each the image of
exactly $`\#\operatorname{Aut}(K/\mathbb{Q})` embeddings
({name}`IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed`). Summing over a set
of classes, the number of embedded fields in that set below a discriminant cutoff is the weighted
number of classes. A non-Galois cubic field thus has three conjugate embedded copies in an algebraic
closure of $`\mathbb{Q}` but is a single class, so counting embedded fields is not counting number
fields.

## Main definitions

* {forward}`TauCeti.NumberFieldFamily.Embedded`: the finite-dimensional intermediate fields of
  $`A / \mathbb{Q}`.
* {forward}`TauCeti.NumberFieldFamily.embeddedFamily`: the embedded fields ordered by
  $`|\operatorname{Disc}|`.
* {forward}`TauCeti.NumberFieldFamily.Embedded.toFiniteExtensionClass`: the
  $`\mathbb{Q}`-isomorphism class of an embedded field.
* {forward}`TauCeti.NumberFieldFamily.isoFamily`: the isomorphism classes of number fields ordered
  by $`|\operatorname{Disc}|`.
* {forward}`TauCeti.NumberFieldFamily.ofDegree`: the embedded fields of degree $`n`.

## Main results

* {forward}`TauCeti.NumberFieldFamily.natCard_fiber_toFiniteExtensionClass`: over a separably closed
  $`A`, the class of $`K` has exactly $`w(K)` embedded representatives.
* {forward}`TauCeti.NumberFieldFamily.count_toFiniteExtensionClass_preimage` and
  {forward}`TauCeti.NumberFieldFamily.count_ofDegree`: the embedded fields in a set of classes, up
  to a discriminant cutoff, number the sum of the weights of those classes; in particular for the
  fields of degree $`n`.

## References

* M. Bhargava, A. Shankar, J. Tsimerman, *On the Davenport–Heilbronn theorems and second order
  terms*, Invent. Math. 193 (2013), Theorems 1 and 3.
-/

public section

namespace TauCeti

namespace NumberFieldFamily

open Module NumberField

variable (A : Type*) [Field A] [CharZero A]

/-- *Embedded number fields* of {lean}`A`: the intermediate fields
$`\mathbb{Q} \subseteq K \subseteq A` that are finite-dimensional over $`\mathbb{Q}`. This is the
carrier of Mathlib's Hermite theorem {name}`NumberField.finite_of_discr_bdd`. -/
abbrev Embedded : Type _ :=
  {K : IntermediateField ℚ A // FiniteDimensional ℚ K}

variable {A}

/-- An embedded number field is a number field. -/
instance Embedded.instNumberField (K : Embedded A) : NumberField K.val :=
  @NumberField.mk _ _ inferInstance K.property

/-- The bottom intermediate field $`\mathbb{Q}` as an embedded number field. -/
instance Embedded.instBot : Bot (Embedded A) :=
  ⟨⟨⊥, inferInstance⟩⟩

/-- The bottom embedded number field is the bottom intermediate field. -/
@[simp]
theorem Embedded.val_bot : (⊥ : Embedded A).val = ⊥ := (rfl)

/-- An embedded number field has degree one exactly when it is the bottom field $`\mathbb{Q}`. -/
theorem Embedded.finrank_eq_one_iff {K : Embedded A} : finrank ℚ K.val = 1 ↔ K = ⊥ := by
  rw [IntermediateField.finrank_eq_one_iff, ← Subtype.val_inj, Embedded.val_bot]

variable (A) in
/-- *Number fields embedded in {lean}`A`, ordered by discriminant.* The height of an embedded field
$`K` is $`|\operatorname{Disc}(K)|`; finiteness of the height sublevels is Hermite's theorem. -/
noncomputable def embeddedFamily : ArithmeticFamily (Embedded A) where
  height K := |(discr K.val : ℝ)|
  northcott := ⟨fun X ↦ (finite_of_discr_bdd A ⌊X⌋₊).subset fun K hK ↦
    -- the integer `|Disc(K)|` is at most `X`, hence at most `⌊X⌋₊`
    (Int.le_floor.mpr (by rwa [Int.cast_abs])).trans (Int.floor_toNat X ▸ Int.self_le_toNat _)⟩

/-- The height of an embedded field is the absolute value of its discriminant. -/
@[simp]
theorem height_embeddedFamily (K : Embedded A) :
    (embeddedFamily A).height K = |(discr K.val : ℝ)| := (rfl)

/-- The bottom field $`\mathbb{Q}` has discriminant $`1`, so height $`1`. -/
theorem height_embeddedFamily_bot : (embeddedFamily A).height ⊥ = 1 := by
  rw [height_embeddedFamily, discr_eq_discr_of_algEquiv (K := (⊥ : Embedded A).val)
    (IntermediateField.botEquiv ℚ A), discr_rat]
  simp

/-- Every embedded field has height at least $`1`. -/
theorem one_le_height_embeddedFamily (K : Embedded A) : 1 ≤ (embeddedFamily A).height K := by
  rw [height_embeddedFamily, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero K.val)

/-- The $`\mathbb{Q}`-isomorphism class of an embedded number field, as a finite extension class of
$`\mathbb{Q}`. -/
noncomputable def Embedded.toFiniteExtensionClass (K : Embedded A) : FiniteExtensionClass ℚ :=
  haveI := K.property
  FiniteExtensionClass.mk ℚ K.val

/-- The class of an embedded field is the class {lean}`FiniteExtensionClass.mk ℚ K` of the field. -/
theorem Embedded.toFiniteExtensionClass_eq_mk (K : Embedded A) :
    K.toFiniteExtensionClass = FiniteExtensionClass.mk ℚ K.val := (rfl)

/-- Two embedded fields have the same class exactly when they are $`\mathbb{Q}`-isomorphic. -/
@[simp]
theorem Embedded.toFiniteExtensionClass_eq_iff {K L : Embedded A} :
    K.toFiniteExtensionClass = L.toFiniteExtensionClass ↔ Nonempty (K.val ≃ₐ[ℚ] L.val) :=
  haveI := K.property
  haveI := L.property
  FiniteExtensionClass.mk_eq_mk_iff K.val L.val

/-- The class of an embedded field has the degree of the field. -/
@[simp]
theorem Embedded.finrank_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.finrank = finrank ℚ K.val :=
  haveI := K.property
  FiniteExtensionClass.finrank_mk K.val

/-- The class of an embedded field has the automorphism count of the field. -/
@[simp]
theorem Embedded.natCardAut_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.natCardAut = Nat.card (K.val ≃ₐ[ℚ] K.val) := by
  rw [toFiniteExtensionClass_eq_mk, FiniteExtensionClass.natCardAut_mk]

/-- The class of an embedded field has weight
$`[K : \mathbb{Q}] / \#\operatorname{Aut}(K/\mathbb{Q})`. -/
@[simp]
theorem Embedded.autWeight_toFiniteExtensionClass (K : Embedded A) :
    K.toFiniteExtensionClass.autWeight = finrank ℚ K.val / Nat.card (K.val ≃ₐ[ℚ] K.val) := by
  rw [toFiniteExtensionClass_eq_mk, FiniteExtensionClass.autWeight_mk]

/-- *Number fields up to isomorphism, ordered by discriminant.* The carrier is the type
{lean}`TauCeti.FiniteExtensionClass ℚ` of $`\mathbb{Q}`-isomorphism classes of finite extensions of
$`\mathbb{Q}`, that is of number fields, with height $`|\operatorname{Disc}(K)|`. Each class of
height at most $`X` is represented by an embedded field of {lean}`AlgebraicClosure ℚ` of height at
most $`X`, so the family is Northcott. -/
noncomputable def isoFamily : ArithmeticFamily (FiniteExtensionClass ℚ) where
  height c := c.lift
    (fun L _ _ _ ↦ haveI := NumberField.of_module_finite ℚ L; |(discr L : ℝ)|)
    fun L₁ L₂ _ _ _ _ _ _ e ↦ by
      have := NumberField.of_module_finite ℚ L₁
      have := NumberField.of_module_finite ℚ L₂
      rw [discr_eq_discr_of_ringEquiv _ e.toRingEquiv]
  northcott := ⟨fun X ↦
    (((embeddedFamily (AlgebraicClosure ℚ)).finite_height_le X).image
      Embedded.toFiniteExtensionClass).subset fun c hc ↦ by
        induction c using FiniteExtensionClass.induction_on_intermediateField with
        | h M =>
          rw [Set.mem_ofPred_eq, FiniteExtensionClass.lift_mk] at hc
          exact ⟨⟨M, inferInstance⟩, hc, rfl⟩⟩

/-- The height of the class of a number field {lean}`L` is $`|\operatorname{Disc}(L)|`. -/
@[simp]
theorem height_isoFamily_mk (L : Type*) [Field L] [NumberField L] :
    isoFamily.height (FiniteExtensionClass.mk ℚ L) = |(discr L : ℝ)| := by
  obtain ⟨M, _, _, _, hM⟩ := FiniteExtensionClass.exists_mk (FiniteExtensionClass.mk ℚ L)
  obtain ⟨e⟩ := (FiniteExtensionClass.mk_eq_mk_iff L M).1 hM
  have := NumberField.of_module_finite ℚ M
  rw [hM]
  refine (FiniteExtensionClass.lift_mk _ _ M).trans ?_
  rw [discr_eq_discr_of_ringEquiv _ e.toRingEquiv]

/-- The height of the class of an embedded field is the height of the field. -/
@[simp]
theorem height_isoFamily_toFiniteExtensionClass (K : Embedded A) :
    isoFamily.height K.toFiniteExtensionClass = (embeddedFamily A).height K :=
  height_isoFamily_mk K.val

/-- Each class has finitely many embedded representatives, since they share its height. -/
instance tendstoCofinite_toFiniteExtensionClass :
    Filter.TendstoCofinite (Embedded.toFiniteExtensionClass (A := A)) :=
  ⟨Filter.Tendsto.cofinite_of_finite_preimage_singleton fun c ↦
    ((embeddedFamily A).finite_height_le (isoFamily.height c)).subset fun K hK ↦ by
      obtain rfl : K.toFiniteExtensionClass = c := hK
      exact (height_isoFamily_toFiniteExtensionClass K).ge⟩

/-- The embedded family is the pullback of the isomorphism-class family along the class map, so
counting embedded fields is counting classes with the number of their representatives. -/
theorem comap_toFiniteExtensionClass_isoFamily :
    isoFamily.comap Embedded.toFiniteExtensionClass = embeddedFamily A :=
  ArithmeticFamily.ext <| funext fun K ↦ by
    rw [ArithmeticFamily.height_comap, height_isoFamily_toFiniteExtensionClass]

variable (A) in
/-- *The embedded number fields of degree {lean}`n`*, as a subfamily of {name}`embeddedFamily`. -/
def ofDegree (n : ℕ) : Set (Embedded A) :=
  {K | finrank ℚ K.val = n}

/-- An embedded field lies in {lean}`ofDegree A n` exactly when $`[K : \mathbb{Q}] = n`. -/
@[simp]
theorem mem_ofDegree {n : ℕ} {K : Embedded A} : K ∈ ofDegree A n ↔ finrank ℚ K.val = n :=
  Iff.rfl

/-- The only embedded field of degree one is $`\mathbb{Q}`. -/
theorem ofDegree_one : ofDegree A 1 = {⊥} := by
  ext K
  rw [mem_ofDegree, Embedded.finrank_eq_one_iff, Set.mem_singleton_iff]

/-- Up to any cutoff $`X \ge 1` there is exactly one embedded field of degree one, namely
$`\mathbb{Q}`. -/
theorem count_ofDegree_one {X : ℝ} (hX : 1 ≤ X) :
    (embeddedFamily A).count (ofDegree A 1) X = 1 := by
  rw [ArithmeticFamily.count_eq_ncard, ofDegree_one, Set.ncard_eq_one]
  refine ⟨⊥, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨rfl, ?_⟩, fun K hK ↦ hK.1⟩⟩
  rwa [height_embeddedFamily_bot]

/-- The embedded fields of degree {lean}`n` are the representatives of the classes of degree
{lean}`n`. -/
theorem toFiniteExtensionClass_preimage_setOf_finrank_eq (n : ℕ) :
    Embedded.toFiniteExtensionClass ⁻¹' {c | c.finrank = n} = ofDegree A n := by
  ext K
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Embedded.finrank_toFiniteExtensionClass, mem_ofDegree]

/-- *Embedded representatives of a class.* Over a separably closed field {lean}`A`, such as an
algebraic closure of $`\mathbb{Q}`, the class of a number field $`K` has exactly
$`w(K) = [K : \mathbb{Q}] / \#\operatorname{Aut}(K/\mathbb{Q})` embedded representatives. -/
theorem natCard_fiber_toFiniteExtensionClass [IsSepClosed A] (c : FiniteExtensionClass ℚ) :
    Nat.card {K : Embedded A // K.toFiniteExtensionClass = c} = c.autWeight := by
  induction c using FiniteExtensionClass.induction_on with
  | h L =>
    -- the representatives of the class of `L` are the intermediate fields isomorphic to `L`,
    -- which are automatically finite-dimensional
    let e : {K : Embedded A // K.toFiniteExtensionClass = FiniteExtensionClass.mk ℚ L} ≃
        {M : IntermediateField ℚ A // Nonempty (L ≃ₐ[ℚ] M)} :=
      (Equiv.subtypeEquivRight fun K ↦ by
        have := K.property
        exact (FiniteExtensionClass.mk_eq_mk_iff K.val L).trans
          ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩).trans
        (Equiv.subtypeSubtypeEquivSubtype fun ⟨e⟩ ↦ e.toLinearEquiv.finiteDimensional)
    have h := IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed ℚ L A
    rw [← FiniteExtensionClass.finrank_mk (K := ℚ) L,
      ← FiniteExtensionClass.autWeight_mul_natCardAut,
      FiniteExtensionClass.natCardAut_mk, ← Nat.card_coe_set_eq] at h
    rw [Nat.card_congr e]
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

/-- *Embedded and isomorphism-class counts of number fields.* Over a separably closed field
{lean}`A`, the embedded number fields whose class lies in a set {lean}`S`, with
$`|\operatorname{Disc}(K)| \le X`, number the sum of the weights
$`w(K) = [K : \mathbb{Q}] / \#\operatorname{Aut}(K/\mathbb{Q})` of the classes in {lean}`S` with
$`|\operatorname{Disc}(K)| \le X`. -/
theorem count_toFiniteExtensionClass_preimage [IsSepClosed A] (S : Set (FiniteExtensionClass ℚ))
    (X : ℝ) :
    (embeddedFamily A).count (Embedded.toFiniteExtensionClass ⁻¹' S) X =
      isoFamily.weightedCount (S.indicator FiniteExtensionClass.autWeight) X := by
  rw [← comap_toFiniteExtensionClass_isoFamily, ArithmeticFamily.count_comap]
  simp_rw [natCard_fiber_toFiniteExtensionClass]

/-- *Embedded and isomorphism-class counts in degree {lean}`n`.* Over a separably closed field
{lean}`A`,
$`\#\{K \subseteq A : [K : \mathbb{Q}] = n, |\operatorname{Disc}(K)| \le X\} = \sum w(K)`, the sum
over the classes of number fields of degree {lean}`n` with $`|\operatorname{Disc}(K)| \le X`. -/
theorem count_ofDegree [IsSepClosed A] (n : ℕ) (X : ℝ) :
    (embeddedFamily A).count (ofDegree A n) X =
      isoFamily.weightedCount
        ({c | c.finrank = n}.indicator FiniteExtensionClass.autWeight) X := by
  rw [← toFiniteExtensionClass_preimage_setOf_finrank_eq]
  exact count_toFiniteExtensionClass_preimage _ X

end NumberFieldFamily

end TauCeti
