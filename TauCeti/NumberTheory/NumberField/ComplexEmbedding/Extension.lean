/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PrimitiveElement
public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Codomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The complex embeddings lying over a complex embedding

For a field extension $`E/F` and a complex embedding $`\sigma`, a ring homomorphism from $`F` to
$`\mathbb{C}`, the complex embeddings of $`E` lying over $`\sigma` (Mathlib's
{name}`NumberField.ComplexEmbedding.Extension` of $`E` and $`\sigma`) are exactly the
$`F`-algebra homomorphisms from $`E` to $`\mathbb{C}`, where $`\mathbb{C}` is an $`F`-algebra
through $`\sigma` ({name}`NumberField.ComplexEmbedding.Codomain` of $`\sigma`). Since
$`\mathbb{C}` is algebraically closed and $`F` has characteristic zero, a finite extension $`E/F`
therefore has exactly $`[E : F]` complex embeddings over each complex embedding of $`F`. This is
the fibre count behind sums over the embeddings of $`E` that extend a given embedding of $`F`.

## Main definitions

* {forward}`NumberField.ComplexEmbedding.Extension.equivAlgHom`: the embeddings of $`E` over
  $`\sigma` are the $`F`-algebra homomorphisms from $`E` to
  {name}`NumberField.ComplexEmbedding.Codomain` of $`\sigma` (over $`F`).

## Main results

* {forward}`NumberField.ComplexEmbedding.natCard_extension`: there are
  $`\operatorname{finrank}(F, E)` of them.
* {forward}`NumberField.ComplexEmbedding.natCard_comp_algebraMap_eq`: the same count, phrased with
  the complex embeddings of $`E` whose restriction to $`F` is $`\sigma`.
* {forward}`NumberField.ComplexEmbedding.finite_setOf_comp_algebraMap_eq`: in particular, the set of
  these embeddings is finite.
* {forward}`NumberField.ComplexEmbedding.card_filter_comp_algebraMap_eq`: the same count for an
  extension $`E` that is a number field, phrased with the finite set of all complex embeddings of
  $`E`.
* {forward}`NumberField.ComplexEmbedding.sum_comp_algebraMap`: summing a function of the restriction
  to $`F` over the complex embeddings of $`E` gives $`[E : F]` times the sum over those of $`F`.
* {forward}`NumberField.ComplexEmbedding.sum_filter_comp_algebraMap_eq_conjugate`: complex
  conjugation reindexes a sum over the embeddings above $`\sigma` as a sum over those above
  $`\operatorname{conj}(\sigma)`.
* {forward}`NumberField.ComplexEmbedding.sum_filter_comp_algebraMap_eq_tower`: in a tower $`L/E/F`,
  a sum over the embeddings of $`L` above $`\sigma` splits as a sum over the embeddings $`\tau` of
  $`E` above $`\sigma` of the sums over the embeddings of $`L` above $`\tau`.
-/

public noncomputable section

open Module Finset

namespace NumberField.ComplexEmbedding

variable {F : Type*} (E : Type*) [Field F] [Field E] [Algebra F E] (σ : F →+* ℂ)

/-- The complex embeddings of {lean}`E` lying over {lean}`σ : F →+* ℂ` are the {lean}`F`-algebra
homomorphisms from {lean}`E` to $`\mathbb{C}`, regarded as an {lean}`F`-algebra through {lean}`σ`.
-/
def Extension.equivAlgHom : ComplexEmbedding.Extension E σ ≃ (E →ₐ[F] Codomain σ) where
  toFun τ :=
    { (Codomain.equiv σ).symm.toRingHom.comp τ.val with
      commutes' x := (Codomain.equiv σ).injective (by
        simpa using congr($(Extension.comp_eq τ) x)) }
  invFun φ := ⟨(Codomain.equiv σ).toRingHom.comp φ.toRingHom,
    liesOver_iff.mpr (RingHom.ext fun x ↦ by simp)⟩
  left_inv τ := Subtype.ext (RingHom.ext fun x ↦ by simp)
  right_inv φ := AlgHom.ext fun x ↦ by simp

variable {E σ}

@[simp]
theorem Extension.equivAlgHom_apply (τ : ComplexEmbedding.Extension E σ) (x : E) :
    Codomain.equiv σ (Extension.equivAlgHom E σ τ x) = τ.val x := by
  simp [Extension.equivAlgHom]

@[simp]
theorem Extension.equivAlgHom_symm_apply (φ : E →ₐ[F] Codomain σ) (x : E) :
    ((Extension.equivAlgHom E σ).symm φ).val x = Codomain.equiv σ (φ x) := by
  simp [Extension.equivAlgHom]

variable (E σ)

/-- A finite extension $`E/F` has exactly $`[E : F]` complex embeddings lying over each complex
embedding {lean}`σ` of {lean}`F`. -/
theorem natCard_extension [FiniteDimensional F E] :
    Nat.card (ComplexEmbedding.Extension E σ) = finrank F E := by
  have : CharZero F := σ.charZero
  have : IsAlgClosed (Codomain σ) := Complex.isAlgClosed
  rw [Nat.card_congr (Extension.equivAlgHom E σ),
    AlgHom.natCard_of_splits F E _ fun _ ↦ IsAlgClosed.splits _]

/-- A finite extension $`E/F` has exactly $`[E : F]` complex embeddings whose restriction to
{lean}`F` is a given complex embedding {lean}`σ`. -/
theorem natCard_comp_algebraMap_eq [FiniteDimensional F E] :
    Nat.card {τ : E →+* ℂ // τ.comp (algebraMap F E) = σ} = finrank F E :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ liesOver_iff)).symm.trans
    (natCard_extension E σ)

/-- A finite extension $`E/F` has only finitely many complex embeddings whose restriction to
{lean}`F` is a given complex embedding {lean}`σ`, although it may have infinitely many complex
embeddings. -/
theorem finite_setOf_comp_algebraMap_eq [FiniteDimensional F E] :
    {τ : E →+* ℂ | τ.comp (algebraMap F E) = σ}.Finite := by
  have : CharZero F := σ.charZero
  refine Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero ?_)
  rw [Set.coe_ofPred, natCard_comp_algebraMap_eq]
  exact finrank_pos.ne'

variable {E} [NumberField E]

open scoped Classical in
/-- An extension $`E/F` of a number field has exactly $`[E : F]` complex embeddings whose
restriction to {lean}`F` is a given complex embedding {lean}`σ`. -/
theorem card_filter_comp_algebraMap_eq :
    #{τ : E →+* ℂ | τ.comp (algebraMap F E) = σ} = finrank F E := by
  have : CharZero F := σ.charZero
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  rw [← natCard_extension E σ, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [liesOver_iff]

/-- Summing a function of the restriction $`\tau|F` over the complex embeddings $`\tau` of an
extension $`E/F` of a number field gives $`[E : F]` times the sum over the complex embeddings of
{lean}`F`. -/
theorem sum_comp_algebraMap [Fintype (F →+* ℂ)] {M : Type*} [AddCommMonoid M]
    (g : (F →+* ℂ) → M) :
    ∑ τ : E →+* ℂ, g (τ.comp (algebraMap F E)) = finrank F E • ∑ σ : F →+* ℂ, g σ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun τ : E →+* ℂ ↦ τ.comp (algebraMap F E)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.1 hτ).2], Finset.sum_const,
    card_filter_comp_algebraMap_eq]

open scoped Classical in
/-- Complex conjugation maps the complex embeddings of {lean}`E` over {lean}`σ` bijectively onto
those over the conjugate of {lean}`σ`, so a sum over the latter is a sum over the former. -/
theorem sum_filter_comp_algebraMap_eq_conjugate {M : Type*} [AddCommMonoid M]
    (w : (E →+* ℂ) → M) :
    ∑ τ with τ.comp (algebraMap F E) = conjugate σ, w τ =
      ∑ τ with τ.comp (algebraMap F E) = σ, w (conjugate τ) := by
  refine Finset.sum_nbij' conjugate conjugate ?_ ?_ ?_ ?_ ?_
  all_goals intro τ hτ
  all_goals simp_all

open scoped Classical in
/-- In a tower $`L/E/F`, the complex embeddings of {lean}`L` above {lean}`σ` are partitioned by
their restrictions to {lean}`E`, which are the embeddings of {lean}`E` above {lean}`σ`, so a sum
over the former is an iterated sum. -/
theorem sum_filter_comp_algebraMap_eq_tower {L : Type*} [Field L] [Algebra E L] [Algebra F L]
    [IsScalarTower F E L] [NumberField L] {M : Type*} [AddCommMonoid M] (w : (L →+* ℂ) → M) :
    ∑ τ with τ.comp (algebraMap F E) = σ, ∑ ρ with ρ.comp (algebraMap E L) = τ, w ρ =
      ∑ ρ with ρ.comp (algebraMap F L) = σ, w ρ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : L →+* ℂ ↦ ρ.comp (algebraMap E L))
    (t := {τ : E →+* ℂ | τ.comp (algebraMap F E) = σ}) fun ρ hρ ↦ ?_]
  · refine Finset.sum_congr rfl fun τ hτ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    rw [IsScalarTower.algebraMap_eq F E L, ← RingHom.comp_assoc]
    constructor
    · exact fun h ↦ ⟨by rw [h, hτ], h⟩
    · exact fun h ↦ h.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hρ]

end NumberField.ComplexEmbedding
