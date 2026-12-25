/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex conjugations in the absolute Galois group

Let $`F` be a field and $`v` an infinite place of $`F`. An element $`c` of the absolute Galois group
$`G_F = \operatorname{Gal}(F^{\mathrm{alg}}/F)` is a _complex conjugation at $`v`_ if
$`\iota \circ c = \operatorname{conj} \circ \iota` for some embedding $`\iota` (a ring homomorphism
from $`F^{\mathrm{alg}}` to $`\mathbb{C}`) lying above $`v`, that is, Mathlib's
{name}`NumberField.ComplexEmbedding.IsConj` of $`\iota` and $`c` for an $`\iota` whose restriction
to $`F` defines $`v`.
This is a predicate rather than a chosen element, so that no statement depends on a choice of
$`\iota`; the elements it describes are the images of the nontrivial element of
$`\operatorname{Gal}(\mathbb{C}/\mathbb{R})` under the embeddings of decomposition groups at $`v`.

Complex conjugations exist exactly at the real places. Each has order two, and at a real place they
form a single conjugacy class of $`G_F`: changing $`\iota` to $`\iota \circ \sigma` replaces $`c` by
$`\sigma^{-1} c \sigma`, and any two embeddings above a real place differ in this way. Every complex
conjugation acts on the roots of unity by inversion, so the $`\mathcal{l}`-adic cyclotomic character
takes the value $`-1` on it. These are the inputs to the oddness of two-dimensional Galois
representations.

## Main definitions

* {forward}`TauCeti.GaloisRep.IsComplexConjugation` of $`v` and $`c`: $`c \in G_F` is a complex
  conjugation at the infinite place $`v`.

## Main results

* {forward}`TauCeti.GaloisRep.IsComplexConjugation.isReal`: complex conjugations live at real
  places.
* {forward}`TauCeti.GaloisRep.exists_isComplexConjugation`: every real place has a complex
  conjugation.
* {forward}`TauCeti.GaloisRep.IsComplexConjugation.mul_self`,
  {forward}`TauCeti.GaloisRep.IsComplexConjugation.map_mul_self`,
  {forward}`TauCeti.GaloisRep.IsComplexConjugation.ne_one`,
  {forward}`TauCeti.GaloisRep.IsComplexConjugation.orderOf_eq_two`: a complex conjugation is an
  involution of order exactly two.
* {forward}`TauCeti.GaloisRep.IsComplexConjugation.inv_mul_mul`: the conjugate
  $`\sigma^{-1} c \sigma` of a complex conjugation at $`v` is again a complex conjugation at $`v`.
* {forward}`TauCeti.GaloisRep.IsComplexConjugation.isComplexConjugation_iff_isConj`: the complex
  conjugations at $`v` are exactly the conjugates of any one of them.
* {forward}`TauCeti.GaloisRep.IsComplexConjugation.localCyclotomicCharacter_eq_neg_one`,
  {forward}`TauCeti.GaloisRep.IsComplexConjugation.localModularCyclotomicCharacter_eq_neg_one`:
  $`\chi_{\mathcal{l}}(c) = -1`, and $`\chi_N(c) = -1` mod $`N`.
* {forward}`TauCeti.GaloisRep.isComplexConjugation_iff_mem_complexConjugations`: over $`\mathbb{Q}`,
  these are the complex conjugations {name}`TauCeti.NumberField.complexConjugations` of
  $`\mathbb{Q}^{\mathrm{alg}}`.

## References

* J.-P. Serre, _Sur les représentations modulaires de degré 2 de Gal(ℚ-bar/ℚ)_,
  Duke Math. J. 54 (1987), 179–230, (1.3.8).
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.GaloisRep

variable {F : Type*} [Field F]

/-- $`c \in G_F` is a *complex conjugation at the infinite place {lean}`v`*: there is an embedding
$`\iota` (a ring homomorphism from $`F^{\mathrm{alg}}` to $`\mathbb{C}`) above {lean}`v` with
$`\iota \circ c = \operatorname{conj} \circ \iota`. -/
def IsComplexConjugation (v : InfinitePlace F) (c : Field.absoluteGaloisGroup F) : Prop :=
  ∃ ι : AlgebraicClosure F →+* ℂ,
    InfinitePlace.mk (ι.comp (algebraMap F (AlgebraicClosure F))) = v ∧ ComplexEmbedding.IsConj ι c

variable {v : InfinitePlace F} {c c' : Field.absoluteGaloisGroup F}

/-- Unfolding lemma for {name}`IsComplexConjugation`. -/
theorem isComplexConjugation_iff :
    IsComplexConjugation v c ↔ ∃ ι : AlgebraicClosure F →+* ℂ,
      InfinitePlace.mk (ι.comp (algebraMap F (AlgebraicClosure F))) = v ∧
        ComplexEmbedding.IsConj ι c :=
  Iff.rfl

/-- *Complex conjugations live at real places*: the embedding of {lean}`F` under an embedding
$`\iota` of $`F^{\mathrm{alg}}` conjugated by an element fixing {lean}`F` is real. -/
theorem IsComplexConjugation.isReal (h : IsComplexConjugation v c) : v.IsReal := by
  obtain ⟨ι, rfl, hι⟩ := h
  exact isReal_mk_iff.mpr hι.isReal_comp

/-- There are no complex conjugations at a complex place. -/
theorem not_isComplexConjugation_of_isComplex (hv : v.IsComplex) : ¬IsComplexConjugation v c :=
  fun h ↦ not_isReal_iff_isComplex.mpr hv h.isReal

/-- A complex conjugation is an involution. -/
theorem IsComplexConjugation.mul_self (h : IsComplexConjugation v c) : c * c = 1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hι)

/-- A complex conjugation acts by an involution under every monoid homomorphism, for instance
under a representation of $`G_F`. -/
theorem IsComplexConjugation.map_mul_self {N H : Type*} [MulOneClass N] [FunLike H
    (Field.absoluteGaloisGroup F) N] [MonoidHomClass H (Field.absoluteGaloisGroup F) N] (f : H)
    (h : IsComplexConjugation v c) : f c * f c = 1 := by
  rw [← map_mul, h.mul_self, map_one]

/-- A complex conjugation is its own inverse. -/
theorem IsComplexConjugation.inv_eq (h : IsComplexConjugation v c) : c⁻¹ = c :=
  inv_eq_of_mul_eq_one_left h.mul_self

/-- A complex conjugation is not the identity: $`F^{\mathrm{alg}}` is algebraically closed, so it
has no real embedding. -/
theorem IsComplexConjugation.ne_one (h : IsComplexConjugation v c) : c ≠ 1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact (ComplexEmbedding.isConj_ne_one_iff hι).mpr
    (IsTotallyComplex.complexEmbedding_not_isReal ι)

/-- *A complex conjugation has order two.* -/
theorem IsComplexConjugation.orderOf_eq_two (h : IsComplexConjugation v c) : orderOf c = 2 := by
  obtain ⟨ι, -, hι⟩ := id h
  exact ComplexEmbedding.orderOf_isConj_two_of_ne_one hι h.ne_one

/-- *Changing the embedding conjugates the complex conjugation*: if {lean}`c` is the conjugation of
$`\iota`, then $`\sigma^{-1} c \sigma` is the conjugation of $`\iota \circ \sigma`, which lies above
the same place. -/
theorem IsComplexConjugation.inv_mul_mul (h : IsComplexConjugation v c)
    (σ : Field.absoluteGaloisGroup F) : IsComplexConjugation v (σ⁻¹ * c * σ) := by
  obtain ⟨ι, rfl, hι⟩ := h
  refine ⟨_, ?_, hι.comp σ⟩
  congr 1
  ext x
  exact congrArg ι (AlgEquiv.commutes (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) x)

/-- *Every real place has a complex conjugation*: extend the real embedding of {lean}`F` attached to
{lean}`v` to $`F^{\mathrm{alg}}`; the resulting place of $`F^{\mathrm{alg}}` is complex above a real
place, hence ramified, and Mathlib's {name}`NumberField.InfinitePlace.exists_isConj_of_isRamified`
supplies its conjugation. -/
theorem exists_isComplexConjugation (hv : v.IsReal) : ∃ c, IsComplexConjugation v c := by
  have : CharZero F := v.embedding.charZero
  let := v.embedding.toAlgebra
  let ι : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  have hι : InfinitePlace.mk ((ι : AlgebraicClosure F →+* ℂ).comp (algebraMap F _)) = v := by
    have : (ι : AlgebraicClosure F →+* ℂ).comp (algebraMap F _) = v.embedding :=
      RingHom.ext fun x ↦ ι.commutes x
    rw [this, mk_embedding]
  obtain ⟨c, hc⟩ := exists_isConj_of_isRamified (k := F) (φ := (ι : AlgebraicClosure F →+* ℂ))
    (isRamified_iff.mpr ⟨IsTotallyComplex.isComplex _, by rw [comap_mk, hι]; exact hv⟩)
  exact ⟨c, ι, hι, hc⟩

/-- *Complex conjugations at a place are conjugate.* Two embeddings of $`F^{\mathrm{alg}}` above the
real place {lean}`v` agree on {lean}`F`, so they differ by an element $`\sigma \in G_F`, which
conjugates one complex conjugation into the other. -/
theorem IsComplexConjugation.isConj (h : IsComplexConjugation v c)
    (h' : IsComplexConjugation v c') : IsConj c c' := by
  have : CharZero F := v.embedding.charZero
  obtain ⟨ι, hιv, hι⟩ := h
  obtain ⟨ι', hι'v, hι'⟩ := h'
  -- The restrictions of `ι` and `ι'` to `F` define the same real place, so they are equal.
  have heq : ι.comp (algebraMap F _) = ι'.comp (algebraMap F _) := by
    rcases mk_eq_iff.mp (hιv.trans hι'v.symm) with h | h
    · exact h
    · rwa [ComplexEmbedding.isReal_iff.mp hι.isReal_comp] at h
  obtain ⟨σ, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := F) ι ι' heq
  exact isConj_iff.mpr ⟨σ, (hι.comp σ.symm).ext hι'⟩

/-- *The complex conjugations at {lean}`v` form one conjugacy class*: given one complex conjugation
{lean}`c` at {lean}`v`, the others are exactly the conjugates of {lean}`c`. -/
theorem IsComplexConjugation.isComplexConjugation_iff_isConj (h : IsComplexConjugation v c) :
    IsComplexConjugation v c' ↔ IsConj c c' := by
  refine ⟨h.isConj, fun hc ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := isConj_iff.mp hc
  simpa using h.inv_mul_mul σ⁻¹

/-- *Complex conjugation has cyclotomic character $`-1`*: $`\chi_{\mathcal{l}}(c) = -1`, since
{lean}`c` inverts every root of unity. -/
theorem IsComplexConjugation.localCyclotomicCharacter_eq_neg_one (ℓ : ℕ) [Fact ℓ.Prime]
    (h : IsComplexConjugation v c) : localCyclotomicCharacter ℓ F c = -1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact localCyclotomicCharacter_eq_neg_one_of_isConj ℓ hι

/-- *Complex conjugation has cyclotomic character $`-1` mod {lean}`N`*: $`\chi_N(c) = -1`, since
{lean}`c` inverts every root of unity. -/
theorem IsComplexConjugation.localModularCyclotomicCharacter_eq_neg_one (N : ℕ) [NeZero (N : F)]
    (h : IsComplexConjugation v c) : localModularCyclotomicCharacter F N c = -1 := by
  obtain ⟨ι, -, hι⟩ := h
  exact localModularCyclotomicCharacter_eq_neg_one_of_isConj N hι

/-- Over $`\mathbb{Q}`, the complex conjugations at the infinite place are the complex conjugations
{name}`TauCeti.NumberField.complexConjugations` of $`\mathbb{Q}^{\mathrm{alg}}`: every embedding of
$`\mathbb{Q}^{\mathrm{alg}}` lies above the unique infinite place of $`\mathbb{Q}`. -/
theorem isComplexConjugation_iff_mem_complexConjugations {v : InfinitePlace ℚ}
    {c : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} :
    IsComplexConjugation v c ↔
      c ∈ TauCeti.NumberField.complexConjugations (AlgebraicClosure ℚ) := by
  rw [TauCeti.NumberField.mem_complexConjugations_iff]
  exact ⟨fun ⟨ι, _, hι⟩ ↦ ⟨ι, hι⟩, fun ⟨ι, hι⟩ ↦ ⟨ι, Subsingleton.elim _ _, hι⟩⟩

end TauCeti.GaloisRep
