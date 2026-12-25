/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugation on a CM field is place-independent

{module}`TauCeti.NumberTheory.NumberField.ComplexConjugation.Basic` attaches a conjugation
{name (full := TauCeti.NumberField.complexConjugationAt)}`complexConjugationAt` to a complex place
$`w` of $`L` lying above a real place of $`K`. The place is genuinely part of the input: in a
general Galois extension the elements attached to different ramified places are conjugate
({name (full := TauCeti.NumberField.complexConjugationAt_smul)}`complexConjugationAt_smul`), and
conjugate elements can differ.

An algebraic CM field is a case where that dependence disappears. If $`K` is CM and algebraic over
$`\mathbb{Q}`, with maximal real subfield $`K^+`, then $`K / K^+` is a totally complex quadratic
extension, so

* every infinite place of $`K` is ramified over $`K^+` — the hypothesis on ramification is automatic
  ({name}`NumberField.InfinitePlace.isRamified_maximalRealSubfield_iff`), and
* the conjugation attached to any place is Mathlib's
  {name (full := NumberField.IsCMField.complexConj)}`IsCMField.complexConj`
  ({forward (full := TauCeti.NumberField.complexConjugationAt_eq_complexConj)}`complexConjugationAt_eq_complexConj`),

hence any two places give the same element
({forward (full := TauCeti.NumberField.complexConjugationAt_eq_complexConjugationAt)}`complexConjugationAt_eq_complexConjugationAt`).
This is what lets a CM field carry a place-free complex conjugation, and Mathlib's
{name (full := NumberField.IsCMField.complexConj)}`IsCMField.complexConj` is the element it names:
on a CM field the place index may simply be dropped, and any statement about
{forward_lean (ns := TauCeti.NumberField)}`complexConjugationAt` there transfers to
{name (full := NumberField.IsCMField.complexConj)}`complexConj`. The extension over $`\mathbb{Q}`
need not be finite.

Suppose a field admits a complex embedding and one automorphism acts as conjugation at every
complex embedding. The field is totally real exactly when this automorphism is the identity. For
a field algebraic over ℚ and a rational automorphism, the field is CM exactly when the
automorphism is nontrivial. A totally complex algebraic field is also CM if every element has a
conjugate in all embeddings at once.

## Main results

* {forward}`TauCeti.NumberField.complexConjugationAt_eq_complexConj`: the conjugation at any place
  is {name (full := NumberField.IsCMField.complexConj)}`IsCMField.complexConj`.
* {forward}`TauCeti.NumberField.complexConjugationAt_eq_complexConjugationAt`: consequently it does
  not depend on the place.
* {forward}`TauCeti.NumberField.isTotallyReal_iff_eq_one_of_forall_isConj` characterizes total
  reality by triviality of an automorphism inducing conjugation at all complex embeddings.
* {forward}`TauCeti.NumberField.isCMField_iff_ne_one_of_forall_isConj` characterizes the CM property
  of an algebraic extension of ℚ by nontriviality of such a rational automorphism.
* {forward}`TauCeti.NumberField.isCMField_of_forall_isConj`: a field algebraic over $`\mathbb{Q}`
  with one automorphism conjugating every complex embedding, not the identity, is CM. Mathlib's
  {name}`NumberField.IsCMField.of_forall_isConj` assumes that the field is Galois over $`\mathbb{Q}`
  and totally complex; this criterion assumes only that the field is algebraic over $`\mathbb{Q}`
  and has one automorphism, not the identity, conjugating every complex embedding.
* {forward}`TauCeti.NumberField.isCMField_of_forall_exists_conj`: a totally complex field algebraic
  over $`\mathbb{Q}` is CM if every element has, in the field, a conjugate in all complex embeddings
  at once.
* {forward}`AlgEquiv.commute_complexConj`: on an algebraic CM field, complex conjugation commutes
  with every automorphism over $`\mathbb{Q}`, without a finiteness or Galois hypothesis.
* {forward}`RingHom.star_comp`: on a CM field, every ring endomorphism of $`\mathbb{C}` commutes
  with complex conjugation on embeddings.

## Provenance

David Kurniadi Angdinata formalized Ribet's signature criteria for newform coefficient fields in
[LeanBridge](https://github.com/CBirkbeck/LeanBridge/blob/ac7c63720660d7eb627d0436dbf087afd2a1bf5a/LeanBridge/ForMathlib/NumberTheory/ModularForms/Newform/CoefficientFieldCM.lean#L215-L230)
(Apache-2.0). Here the totally real criterion applies to any field $`K` admitting a complex
embedding and any $`\sigma : \operatorname{Gal}(K/k)` inducing conjugation at every embedding. The
CM criterion specializes to extensions algebraic over ℚ and characterizes the CM property by
$`\sigma \ne 1`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §12.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped ComplexConjugate

namespace TauCeti.NumberField

section General

open NumberField.ComplexEmbedding

/-- If an automorphism induces conjugation at every complex embedding, an embeddable field
is totally real exactly when that automorphism is the identity. -/
theorem isTotallyReal_iff_eq_one_of_forall_isConj {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Nonempty (K →+* ℂ)] {σ : Gal(K/k)} (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) :
    IsTotallyReal K ↔ σ = 1 := by
  constructor
  · intro _
    obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
    exact (hσ φ).ext (IsTotallyReal.complexEmbedding_isReal φ).isConjGal_one
  · rintro rfl
    exact ⟨fun w ↦ InfinitePlace.isReal_iff.mpr (isConj_one_iff.mp (hσ w.embedding))⟩

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]

open IntermediateField in
/-- *A field with a single nontrivial conjugation of all its complex embeddings is CM.* If {lean}`K`
is algebraic over $`\mathbb{Q}` and one automorphism $`\sigma \ne 1` of {lean}`K` satisfies
{lean}`∀ φ : K →+* ℂ, IsConj φ σ` for every embedding $`\varphi`, a ring homomorphism from {lean}`K`
to $`\mathbb{C}`, then {lean}`K` is a CM field. Mathlib's
{name}`NumberField.IsCMField.of_forall_isConj` proves this for {lean}`K` Galois over $`\mathbb{Q}`
and totally complex; neither assumption is needed. -/
theorem isCMField_of_forall_isConj {σ : Gal(K/ℚ)} (hσ1 : σ ≠ 1)
    (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) : IsCMField K := by
  have : IsTotallyComplex K := ⟨fun w ↦ isComplex_iff.mpr ((isConj_ne_one_iff (hσ _)).mp hσ1)⟩
  let φ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, orderOf_isConj_two_of_ne_one (hσ φ) hσ1]
  have : Finite (Subgroup.zpowers σ) := Nat.finite_of_card_ne_zero (by positivity)
  let L := FixedPoints.subfield (Subgroup.zpowers σ) K
  have : IsTotallyReal L := ⟨fun w ↦ by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := K)
    dsimp only
    rw [← mk_embedding W, comap_mk, isReal_mk_iff]
    exact ComplexEmbedding.IsConj.isReal_comp
      (σ := IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers σ) L K ⟨σ, Subgroup.mem_zpowers σ⟩)
      (hσ W.embedding)⟩
  have : Algebra.IsQuadraticExtension L K := ⟨by
    rw [← IsGaloisGroup.card_eq_finrank (Subgroup.zpowers σ), hσ']⟩
  exact IsCMField.ofCMExtension L K

/-- If a rational automorphism induces conjugation at every complex embedding of an algebraic
field, that field is CM exactly when the automorphism is nontrivial. -/
theorem isCMField_iff_ne_one_of_forall_isConj {σ : Gal(K/ℚ)}
    (hσ : ∀ φ : K →+* ℂ, IsConj φ σ) : IsCMField K ↔ σ ≠ 1 := by
  refine ⟨fun _ ↦ ?_, fun h ↦ isCMField_of_forall_isConj h hσ⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  exact (isConj_ne_one_iff (hσ φ)).mpr (IsTotallyComplex.complexEmbedding_not_isReal φ)

/-- *A totally complex field with a conjugation of its elements is CM.* If {lean}`K` is algebraic
over $`\mathbb{Q}` and totally complex, and every $`x \in K` has some $`y \in K` with
$`\varphi(y) = \operatorname{conj}(\varphi(x))` for every complex embedding $`\varphi` of {lean}`K`,
then {lean}`K` is a CM field. The map $`x \mapsto y` is an automorphism of {lean}`K` conjugating
every embedding, which is not the identity because the embeddings are not real
({name}`isCMField_of_forall_isConj`). This generalizes the theorem of the same name from
grh-lean (https://github.com/lsernau/grh-lean), [src/Lib/General/NumberTheory/CMFields.lean][grhCMFields-38]
(Apache 2.0, Copyright 2026 Anthropic, PBC), from number fields to algebraic fields.

[grhCMFields-38]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/NumberTheory/CMFields.lean#L38
-/
theorem isCMField_of_forall_exists_conj [IsTotallyComplex K]
    (h : ∀ x : K, ∃ y : K, ∀ φ : K →+* ℂ, φ y = conj (φ x)) : IsCMField K := by
  choose f hf using h
  let φ₀ : K →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hf_inv : Function.Involutive f := fun x ↦ φ₀.injective (by
    rw [hf, hf, Complex.conj_conj])
  -- `f` is a ring endomorphism, as one embedding `φ₀` detects equalities.
  let σ : K →+* K :=
    { toFun := f
      map_one' := φ₀.injective (by rw [hf, map_one, map_one])
      map_mul' := fun x y ↦ φ₀.injective (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := φ₀.injective (by rw [hf, map_zero, map_zero])
      map_add' := fun x y ↦ φ₀.injective (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  have hσσ : σ.comp σ = RingHom.id K := RingHom.ext fun x ↦ hf_inv x
  let τ : Gal(K/ℚ) := (RingEquiv.ofRingHom σ σ hσσ hσσ).toRatAlgEquiv
  have hτ (φ : K →+* ℂ) : IsConj φ τ := by
    ext x
    have hτx : (τ : K →+* K) x = f x := by
      simp only [τ, σ, RingHom.coe_coe, RingEquiv.coe_toRatAlgEquiv, RingEquiv.ofRingHom_apply,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, hτx]
    exact (hf x φ).symm
  refine isCMField_of_forall_isConj ((isConj_ne_one_iff (hτ φ₀)).2 ?_) hτ
  exact isComplex_mk_iff.mp (IsTotallyComplex.isComplex (InfinitePlace.mk φ₀))

end General

variable (K : Type*) [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]

local notation3 "K⁺" => NumberField.maximalRealSubfield K

/-- *On a CM field the conjugation at any place is {name}`IsCMField.complexConj`.* The simp normal
form is the canonical {name (full := NumberField.IsCMField.complexConj)}`complexConj`, so the
place-dependent {name}`complexConjugationAt` rewrites to it. -/
@[simp]
theorem complexConjugationAt_eq_complexConj (w : InfinitePlace K) (hw : w.IsRamified K⁺) :
    complexConjugationAt K⁺ w hw = NumberField.IsCMField.complexConj K :=
  (eq_complexConjugationAt _ _ (NumberField.IsCMField.isConj_complexConj K w.embedding)).symm

/-- *On a CM field the conjugation does not depend on the place.* In general two ramified
places give conjugate elements, which need not be equal. -/
theorem complexConjugationAt_eq_complexConjugationAt (w w' : InfinitePlace K)
    (hw : w.IsRamified K⁺) (hw' : w'.IsRamified K⁺) :
    complexConjugationAt K⁺ w hw = complexConjugationAt K⁺ w' hw' := by
  simp

end TauCeti.NumberField

namespace AlgEquiv

/-- Complex conjugation of an algebraic CM field commutes with every rational automorphism. -/
theorem commute_complexConj {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K]
    [IsCMField K] (g : Gal(K/ℚ)) :
    Commute g ((IsCMField.complexConj K).restrictScalars ℚ) := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  apply AlgEquiv.ext
  intro x
  apply φ.injective
  exact (IsCMField.complexEmbedding_complexConj K (φ.comp g.toRingHom) x).trans
    (IsCMField.complexEmbedding_complexConj K φ (g x)).symm

end AlgEquiv

namespace RingHom

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [NumberField.IsCMField K]

/-- On a CM field, every ring endomorphism {lean}`σ` of $`\mathbb{C}` commutes with complex
conjugation on the image of an embedding: {lean}`conj ∘ σ ∘ φ = σ ∘ conj ∘ φ` (Milne, _Complex
Multiplication_, p.13, footnote 3). -/
theorem star_comp (σ : ℂ →+* ℂ) (φ : K →+* ℂ) : star (σ.comp φ) = σ.comp (star φ) := by
  ext x
  have h := NumberField.IsCMField.complexEmbedding_complexConj K (σ.comp φ) x
  simpa only [star_apply, comp_apply, Complex.star_def,
    NumberField.IsCMField.complexEmbedding_complexConj K φ x] using h.symm

end RingHom

end
