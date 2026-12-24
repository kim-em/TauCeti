/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.PrimitiveElement
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting the intermediate fields isomorphic to a given field

Let $`E / K` and $`\Omega / K` be field extensions. Every $`K`-embedding $`\varphi` from $`E` to
$`\Omega` is an isomorphism onto its image, the {name}`AlgHom.fieldRange` of $`\varphi`, and the
intermediate fields of $`\Omega / K` arising this way are exactly those $`K`-isomorphic to $`E`.
Two embeddings with the same image differ by a unique $`K`-automorphism of $`E`, so the embeddings
are partitioned by their images into fibres that are torsors under $`\operatorname{Aut}_K(E)`.
Counting gives

$`\#\{M : \operatorname{IntermediateField}(K, \Omega) \mid M \simeq_{K} E\} \cdot \#\operatorname{Aut}_K(E) = \#\operatorname{Hom}_K(E, \Omega)`.

For a finite separable extension $`E / K` and a separably closed $`\Omega`, the right-hand side is
$`[E : K]`. This is the form in which Serre's mass formula regroups the totally ramified extensions
of a local field inside a separable closure along their isomorphism classes.

## Main definitions

* {forward}`IntermediateField.algHomFieldRangeEquiv` $`M`: the $`K`-embeddings of $`E` into
  $`\Omega` with image $`M` are the $`K`-isomorphisms $`E \simeq_{K} M`.
* {forward}`IntermediateField.algEquivSetoid` $`K` $`\Omega`: $`K`-isomorphism of intermediate
  fields of $`\Omega / K`.

## Main results

* {forward}`IntermediateField.ncard_isomorphic_mul_natCard_algEquiv`: the number of intermediate
  fields of $`\Omega / K` that are $`K`-isomorphic to $`E`, times the number of $`K`-automorphisms
  of $`E`, is the number of $`K`-embeddings of $`E` into $`\Omega`. No finiteness hypothesis is
  needed, since {name}`Nat.card` and {name}`Set.ncard` take the value $`0` on infinite types and
  sets on both sides at once.
* {forward}`IntermediateField.ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed`: for $`E / K`
  finite separable and $`\Omega` separably closed, the same product is $`[E : K]`.
* {forward}`IntermediateField.setOf_isomorphic_eq_singleton_of_normal`: a normal intermediate field
  is $`K`-isomorphic to no other intermediate field.
* {forward}`IntermediateField.exists_subset_existsUnique_algEquiv`: every set of intermediate fields
  has a subset containing a unique $`K`-isomorphic representative of each of its members.
* {forward}`IntermediateField.eq_bot_of_algEquiv_bot` and
  {forward}`IntermediateField.eq_top_of_algEquiv_top`: an intermediate field $`K`-isomorphic to
  $`\bot`, or in a finite extension to $`\top`, is equal to it.
-/

public section
noncomputable section

namespace IntermediateField

variable {K E Ω : Type*} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]

/-- The {lean}`K`-embeddings of {lean}`E` into {lean}`Ω` whose image is the intermediate field
{lean}`M` correspond to the {lean}`K`-isomorphisms from {lean}`E` onto {lean}`M`: an embedding is
sent to its corestriction, and an isomorphism $`e` to {name}`AlgHom.comp` of {lean}`M.val` and $`e`.
-/
def algHomFieldRangeEquiv (M : IntermediateField K Ω) :
    {φ : E →ₐ[K] Ω // φ.fieldRange = M} ≃ (E ≃ₐ[K] M) where
  toFun φ := φ.val.equivFieldRange.trans (equivOfEq φ.property)
  invFun e := ⟨M.val.comp e.toAlgHom, by
    ext x
    simp only [AlgHom.mem_fieldRange, AlgHom.coe_comp, Function.comp_apply, coe_val]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (e y).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩
  left_inv φ := by
    ext x
    simp
  right_inv e := by
    ext x
    simp

/-- {name}`algHomFieldRangeEquiv` corestricts an embedding to its image. -/
@[simp]
theorem coe_algHomFieldRangeEquiv_apply (M : IntermediateField K Ω)
    (φ : {φ : E →ₐ[K] Ω // φ.fieldRange = M}) (x : E) :
    (algHomFieldRangeEquiv M φ x : Ω) = φ.val x := by
  simp [algHomFieldRangeEquiv]

/-- The inverse of {name}`algHomFieldRangeEquiv` composes an isomorphism onto {lean}`M` with the
inclusion of {lean}`M`. -/
@[simp]
theorem coe_algHomFieldRangeEquiv_symm_apply (M : IntermediateField K Ω) (e : E ≃ₐ[K] M) :
    ((algHomFieldRangeEquiv M).symm e : E →ₐ[K] Ω) = M.val.comp e.toAlgHom :=
  (rfl)

variable (K E Ω) in
/-- *The orbit count for embeddings.* The intermediate fields of $`\Omega / K` that are
{lean}`K`-isomorphic to {lean}`E`, counted with the {lean}`K`-automorphisms of {lean}`E`, account
for every {lean}`K`-embedding of {lean}`E` into {lean}`Ω` exactly once: an embedding is determined
by its image $`M` together with an isomorphism $`E \simeq_{K} M`, and each such $`M` admits exactly
$`\#\operatorname{Aut}_K(E)` of them. -/
theorem ncard_isomorphic_mul_natCard_algEquiv :
    {M : IntermediateField K Ω | Nonempty (E ≃ₐ[K] M)}.ncard * Nat.card (E ≃ₐ[K] E) =
      Nat.card (E →ₐ[K] Ω) := by
  let S := {M : IntermediateField K Ω | Nonempty (E ≃ₐ[K] M)}
  -- The image of an embedding is isomorphic to `E`, so the embeddings fibre over `S`.
  let range : (E →ₐ[K] Ω) → S := fun φ ↦ ⟨φ.fieldRange, ⟨φ.equivFieldRange⟩⟩
  -- Each fibre is `E ≃ₐ[K] M`, which composing with a chosen `E ≃ₐ[K] M` identifies with
  -- `E ≃ₐ[K] E`.
  let fibre (M : S) : {φ // range φ = M} ≃ (E ≃ₐ[K] E) :=
    ((Equiv.subtypeEquivRight fun φ ↦ Subtype.ext_iff).trans
      (algHomFieldRangeEquiv M.val)).trans
      (AlgEquiv.refl.equivCongr M.property.some.symm)
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr <| ((Equiv.sigmaEquivProd S (E ≃ₐ[K] E)).symm.trans
    (Equiv.sigmaCongrRight fun M ↦ (fibre M).symm)).trans (Equiv.sigmaFiberEquiv range)

variable (K E Ω) in
/-- *The orbit count in a separably closed field.* For a finite separable extension $`E / K` and a
separably closed {lean}`Ω`, the intermediate fields of $`\Omega / K` that are {lean}`K`-isomorphic
to {lean}`E`, counted with the {lean}`K`-automorphisms of {lean}`E`, number $`[E : K]`. -/
theorem ncard_isomorphic_mul_natCard_algEquiv_of_isSepClosed [IsSepClosed Ω]
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    {M : IntermediateField K Ω | Nonempty (E ≃ₐ[K] M)}.ncard * Nat.card (E ≃ₐ[K] E) =
      Module.finrank K E := by
  rw [ncard_isomorphic_mul_natCard_algEquiv, AlgHom.natCard_of_splits K E Ω fun x ↦
    IsSepClosed.splits_codomain _ (Algebra.IsSeparable.isSeparable K x)]

/-- A normal intermediate field is the only intermediate field {lean}`K`-isomorphic to it: every
{lean}`K`-embedding of a normal extension into {lean}`Ω` has the same image. -/
theorem setOf_isomorphic_eq_singleton_of_normal (L : IntermediateField K Ω) [Normal K L] :
    {M : IntermediateField K Ω | Nonempty (L ≃ₐ[K] M)} = {L} := by
  ext M
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨AlgEquiv.refl⟩⟩
  rw [Set.mem_singleton_iff, ← ((algHomFieldRangeEquiv M).symm e).property]
  exact AlgHom.fieldRange_of_normal _

/-- An intermediate field {lean}`K`-isomorphic to $`\bot` is $`\bot`. -/
theorem eq_bot_of_algEquiv_bot {M : IntermediateField K Ω}
    (e : M ≃ₐ[K] (⊥ : IntermediateField K Ω)) : M = ⊥ :=
  finrank_eq_one_iff.1 (e.toLinearEquiv.finrank_eq.trans IntermediateField.finrank_bot)

/-- In a finite extension, an intermediate field {lean}`K`-isomorphic to $`\top` is $`\top`. -/
theorem eq_top_of_algEquiv_top [FiniteDimensional K Ω] {M : IntermediateField K Ω}
    (e : M ≃ₐ[K] (⊤ : IntermediateField K Ω)) : M = ⊤ :=
  eq_of_le_of_finrank_eq le_top e.toLinearEquiv.finrank_eq

variable (K Ω) in
/-- The relation of being {lean}`K`-isomorphic, on the intermediate fields of $`\Omega / K`. -/
def algEquivSetoid : Setoid (IntermediateField K Ω) where
  r M N := Nonempty (M ≃ₐ[K] N)
  iseqv := ⟨fun _ ↦ ⟨.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

@[simp]
theorem algEquivSetoid_apply {M N : IntermediateField K Ω} :
    algEquivSetoid K Ω M N ↔ Nonempty (M ≃ₐ[K] N) :=
  Iff.rfl

/-- Two intermediate fields have the same class exactly when they are {lean}`K`-isomorphic. -/
theorem mk_algEquivSetoid_eq_iff {M N : IntermediateField K Ω} :
    Quotient.mk (algEquivSetoid K Ω) M = Quotient.mk (algEquivSetoid K Ω) N ↔
      Nonempty (M ≃ₐ[K] N) :=
  Quotient.eq

/-- Every set {lean}`S` of intermediate fields of $`\Omega / K` has a subset $`R \subseteq S`
containing a unique {lean}`K`-isomorphic representative of each member of {lean}`S`. -/
theorem exists_subset_existsUnique_algEquiv (S : Set (IntermediateField K Ω)) :
    ∃ R ⊆ S, ∀ L ∈ S, ∃! M, M ∈ R ∧ Nonempty (L ≃ₐ[K] M) := by
  let s : Setoid S := (algEquivSetoid K Ω).comap Subtype.val
  refine ⟨Set.range fun c : Quotient s ↦ (c.out : IntermediateField K Ω), ?_,
    fun L hL ↦ ⟨(Quotient.mk s ⟨L, hL⟩).out,
      ⟨⟨_, rfl⟩, Setoid.symm' s (Quotient.mk_out (s := s) ⟨L, hL⟩)⟩, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩
    exact c.out.property
  · rintro _ ⟨⟨c, rfl⟩, he⟩
    have hc : c = Quotient.mk s ⟨L, hL⟩ := by
      rw [← Quotient.out_eq c]
      exact Quotient.sound (Setoid.symm' s he)
    rw [hc]

end IntermediateField
