/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Reflex.Basic
public import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.IntermediateField
import scripts.DocRoles

set_option doc.verso true

/-!
# The reflex field is a CM field

Let $`\Phi` be a CM type on a nonempty finite product $`E` of CM number fields, or more generally on
a finite-dimensional $`\mathbb{Q}`-algebra $`E` with a complex embedding on which every automorphism
$`\sigma` of $`\mathbb{C}` commutes with complex conjugation
({name}`TauCeti.CMType.StarCompCommute`). Its reflex field $`E^* \subseteq \mathbb{C}` is a CM
field.

Complex conjugation $`\iota` maps the type trace of $`\Phi` to that of the complementary type
$`\iota\Phi`, which has the same reflex field, so $`\iota` restricts to an automorphism of $`E^*`.
For $`\sigma \in \operatorname{Aut}(\mathbb{C})` the type trace of $`\sigma\Phi` is
$`\sigma \circ \operatorname{typeTrace}_\Phi`, and $`\iota(\sigma\Phi) = \sigma(\iota\Phi)`, so
$`\sigma` and $`\iota` agree after composing in either order on the type traces, hence on all of
$`E^*`. Every complex embedding of $`E^*` extends to an automorphism of $`\mathbb{C}`, so the
restriction of $`\iota` is the complex conjugation of every complex embedding of $`E^*`. It is not
the identity, since $`\iota\Phi \ne \Phi` and $`\iota` fixes $`E^*` pointwise only if it preserves
$`\Phi` ({name}`TauCeti.CMType.mem_fixingSubgroup_reflexField_iff`). Hence $`E^*` is totally
complex, and CM by {name}`TauCeti.NumberField.IsCMField.of_forall_isConj`.

## Main definitions

* {forward}`TauCeti.CMType.reflexFieldConj`: for a CM type $`\Phi`, complex conjugation
  restricted to the reflex field of $`\Phi`.

## Main results

* {forward}`TauCeti.CMType.reflexFieldConj_apply_apply`: complex conjugation on $`E^*` is an
  involution.
* {forward}`TauCeti.CMType.apply_conj_eq_conj_apply`: every
  $`\sigma \in \operatorname{Aut}(\mathbb{C})` commutes with complex conjugation on the reflex
  field.
* {forward}`TauCeti.CMType.isConj_reflexFieldConj`: complex conjugation on $`E^*` is the conjugation
  of every complex embedding of $`E^*`.
* {forward}`TauCeti.CMType.isCMField_reflexField`: the reflex field is a CM field, an instance.
* {forward}`TauCeti.CMType.complexConj_reflexField_apply`: its complex conjugation is
  {forward}`TauCeti.CMType.reflexFieldConj`.
* {forward}`TauCeti.CMType.reflexField_isCMField`: the reflex field of a CM type on a nonempty
  finite product of CM number fields is a CM number field.

## References

* J. S. Milne, _Complex Multiplication_, Proposition 1.18, p.14.
-/

public section

open NumberField ComplexConjugate ComplexEmbedding

namespace TauCeti.CMType

variable {E : Type*} [CommRing E]

section FiniteEmbeddings

variable [Finite (E →+* ℂ)]

/-- Complex conjugation maps the reflex field into itself: it sends the type trace of {lean}`Φ` to
that of $`\iota\Phi`, which has the same reflex field. -/
theorem conj_mem_reflexField (Φ : CMType E) {x : ℂ} (hx : x ∈ Φ.reflexField) :
    conj x ∈ Φ.reflexField := by
  rw [← Φ.reflexField_star, ← Φ.reflexField_map_conj]
  simpa only [AlgEquiv.toAlgHom_apply, AlgEquiv.restrictScalars_apply, Complex.conjAe_coe] using
    (Φ.reflexField.map_mem_map (Complex.conjAe.restrictScalars ℚ : ℂ →ₐ[ℚ] ℂ)).mpr hx

/-- *Complex conjugation on the reflex field*, the automorphism $`x \mapsto \operatorname{conj}(x)`
of $`E^*`. -/
noncomputable def reflexFieldConj (Φ : CMType E) : Gal(Φ.reflexField/ℚ) :=
  Φ.reflexField.restrictConj (Φ.reflexField_map_conj.trans Φ.reflexField_star)

@[simp]
theorem coe_reflexFieldConj_apply (Φ : CMType E) (x : Φ.reflexField) :
    (Φ.reflexFieldConj x : ℂ) = conj (x : ℂ) :=
  Φ.reflexField.coe_restrictConj_apply _ x

/-- Complex conjugation on the reflex field is an involution. -/
@[simp]
theorem reflexFieldConj_apply_apply (Φ : CMType E) (x : Φ.reflexField) :
    Φ.reflexFieldConj (Φ.reflexFieldConj x) = x :=
  Φ.reflexField.restrictConj_apply_apply _ x

/-- Every automorphism {lean}`σ` of $`\mathbb{C}` commutes with complex conjugation on the reflex
field: on a type trace both $`\sigma \circ \iota` and $`\iota \circ \sigma` give the type trace of
$`\sigma(\iota\Phi) = \iota(\sigma\Phi)`. -/
theorem apply_conj_eq_conj_apply [StarCompCommute E] (Φ : CMType E) (σ : RingAut ℂ) {x : ℂ}
    (hx : x ∈ Φ.reflexField) : σ (conj x) = conj (σ x) := by
  rw [Φ.reflexField_def] at hx
  refine IntermediateField.apply_conj_eq_conj_apply_of_mem_adjoin σ.toRingHom ?_ hx
  rintro _ ⟨a, rfl⟩
  simpa using (congrArg (typeTrace · a) (star_smul σ Φ)).symm

/-- Complex conjugation on the reflex field is the conjugation of every complex embedding {lean}`ρ`
of the reflex field: $`\operatorname{conj} \circ \rho = \rho \circ \iota`, since {lean}`ρ` extends
to an automorphism of $`\mathbb{C}`. -/
theorem isConj_reflexFieldConj [StarCompCommute E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (Φ : CMType E) (ρ : Φ.reflexField →+* ℂ) : IsConj ρ Φ.reflexFieldConj :=
  Φ.reflexField.isConj_of_forall_map_conj Φ.coe_reflexFieldConj_apply
    (fun σ _ hx ↦ Φ.apply_conj_eq_conj_apply σ hx) ρ

/-- Complex conjugation is not the identity on the reflex field of a CM type on a ring with a
complex embedding: it would then preserve {lean}`Φ`, whereas $`\iota\Phi` is the complement of
{lean}`Φ`. -/
theorem reflexFieldConj_ne_one [Nonempty (E →+* ℂ)] (Φ : CMType E) : Φ.reflexFieldConj ≠ 1 := by
  intro h
  have hfix : (Complex.conjAe.restrictScalars ℚ : ℂ ≃ₐ[ℚ] ℂ) ∈ Φ.reflexField.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    simpa using congrArg Subtype.val (AlgEquiv.ext_iff.mp h ⟨x, hx⟩)
  obtain ⟨φ⟩ := ‹Nonempty (E →+* ℂ)›
  have := (Φ.mem_fixingSubgroup_reflexField_iff _).mp hfix φ
  rw [show ((Complex.conjAe.restrictScalars ℚ : ℂ ≃ₐ[ℚ] ℂ) : ℂ →+* ℂ).comp φ = star φ from
    RingHom.ext fun _ ↦ by simp [RingHom.star_apply], star_mem_iff] at this
  exact (iff_not_self this.symm).elim

end FiniteEmbeddings

section FiniteDimensional

variable [Algebra ℚ E] [FiniteDimensional ℚ E] [StarCompCommute E] [Nonempty (E →+* ℂ)]

/-- The reflex field of a CM type on a finite-dimensional $`\mathbb{Q}`-algebra with a complex
embedding, on which automorphisms of $`\mathbb{C}` commute with complex conjugation, is totally
complex. -/
instance isTotallyComplex_reflexField (Φ : CMType E) : IsTotallyComplex Φ.reflexField :=
  ⟨fun w ↦ InfinitePlace.isComplex_iff.mpr <|
    (isConj_ne_one_iff (Φ.isConj_reflexFieldConj w.embedding)).mp Φ.reflexFieldConj_ne_one⟩

/-- *The reflex field is a CM field.* For a CM type on a finite-dimensional $`\mathbb{Q}`-algebra
with a complex embedding, on which automorphisms of $`\mathbb{C}` commute with complex conjugation,
such as a nonzero finite product of CM fields, the reflex field is a CM field, with complex
conjugation {name}`TauCeti.CMType.reflexFieldConj`. -/
instance isCMField_reflexField (Φ : CMType E) : IsCMField Φ.reflexField :=
  TauCeti.NumberField.IsCMField.of_forall_isConj _ Φ.isConj_reflexFieldConj

/-- The complex conjugation {name}`NumberField.IsCMField.complexConj` of the CM field $`E^*` is
{name}`TauCeti.CMType.reflexFieldConj`, the restriction of complex conjugation of $`\mathbb{C}`. -/
@[simp]
theorem complexConj_reflexField_apply (Φ : CMType E) (x : Φ.reflexField) :
    NumberField.IsCMField.complexConj Φ.reflexField x = Φ.reflexFieldConj x :=
  Subtype.ext <| by
    simpa only [AlgHom.coe_toRingHom, IntermediateField.coe_val, coe_reflexFieldConj_apply] using
      NumberField.IsCMField.complexEmbedding_complexConj _ (Φ.reflexField.val : _ →+* ℂ) x

end FiniteDimensional

/-- *The reflex field of a CM type on a CM algebra is a CM number field.* For a nonempty finite
product $`E = \prod_i F(i)` of CM number fields and a CM type {lean}`Φ` on $`E`, the reflex field
$`E^*` is a number field and a CM field. -/
theorem reflexField_isCMField {ι : Type*} [Finite ι] [Nonempty ι] (F : ι → Type*)
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsCMField (F i)] (Φ : CMType (∀ i, F i)) :
    NumberField Φ.reflexField ∧ IsCMField Φ.reflexField := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F i →+* ℂ))
  have : Nonempty ((∀ i, F i) →+* ℂ) := ⟨φ.comp (Pi.evalRingHom F i)⟩
  exact ⟨inferInstance, inferInstance⟩

end TauCeti.CMType
