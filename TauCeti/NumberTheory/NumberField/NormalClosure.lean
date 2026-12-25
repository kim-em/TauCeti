/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.FieldTheory.Galois.SubfieldDictionary
public import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.FieldTheory.IntermediateField.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal closures of a number field

The subfield dictionary of a number field $`K` is read off the set of embeddings
($`\mathbb{Q}`-algebra maps from $`K` to $`M`) into a field $`M` large enough to contain every
conjugate of $`K`, rather than off an unnamed ambient field.
{forward (full := TauCeti.NumberField.NormalClosureData)}`NormalClosureData` for $`K` and $`M` is
the data exhibiting such an $`M`: a chosen embedding of $`K` into a Galois extension
$`M / \mathbb{Q}` whose embedded images generate $`M`.

The action on those embeddings, and the facts the dictionary rests on — transitivity over a normal
extension, faithfulness when the images generate, and the count of embeddings for a finite separable
extension — are general field theory and live in {module}`TauCeti.FieldTheory.Normal.Embeddings`,
with the underlying postcomposition action in {module}`TauCeti.Algebra.GroupAction.AlgHom`; the
subfield dictionary of an embedded field is {name}`AlgHom.intermediateFieldEquivSubgroup` in
{module}`TauCeti.FieldTheory.Galois.SubfieldDictionary`. This file supplies the number-field
packaging, so that a consumer with a
{forward (full := TauCeti.NumberField.NormalClosureData)}`NormalClosureData` can feed the generation
half of {forward (full := TauCeti.NumberField.NormalClosureData.isNormalClosure)}`isNormalClosure`,
the {forward (full := TauCeti.NumberField.NormalClosureData.embedding)}`embedding` of
$`d`, and the Galois property
{forward (full := TauCeti.NumberField.NormalClosureData.isGalois)}`NormalClosureData.isGalois` to
those general results.

## Main definitions

* {forward}`TauCeti.NumberField.NormalClosureData`: data exhibiting $`M` as a normal closure of a
  number field $`K` over $`\mathbb{Q}`.

## Main results

* {forward}`TauCeti.NumberField.NormalClosureData.isGalois`: such an $`M` is Galois over
  $`\mathbb{Q}`.

* {forward}`IntermediateField.exists_common_galois_model`: two embedded number fields admit copies
  in one finite Galois overfield that preserve their inclusion relation.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §2 and §9.
-/

public section

open scoped NumberField

namespace TauCeti.NumberField

/-- Data exhibiting {lean}`M` as a *normal closure* of a number field {lean}`K` over $`\mathbb{Q}`:
a chosen embedding of {lean}`K` into {lean}`M`, together with Mathlib's
{lean}`IsNormalClosure ℚ K M`.

{name}`IsNormalClosure` carries both halves that the dictionary needs — the minimal polynomials of
{lean}`K` split in {lean}`M`, and the embedded images generate {lean}`M`. The generation half is
what gives the permutation representation on {lean}`K →ₐ[ℚ] M` a trivial kernel; without it
{lean}`M` could be strictly larger than the compositum of the conjugates of {lean}`K`. No separate
Galois assumption on $`M / \mathbb{Q}` is required: {lean}`NumberField M` supplies finiteness and
separability, and the splitting half of
{forward (full := TauCeti.NumberField.NormalClosureData.isNormalClosure)}`isNormalClosure` supplies
normality.

The general consequences are stated in {module}`TauCeti.FieldTheory.Normal.Embeddings` and are used
directly: the second component of {name}`Iff.mp` applied to
{name}`Algebra.IsAlgebraic.isNormalClosure_iff` and
{forward (full := TauCeti.NumberField.NormalClosureData.isNormalClosure)}`isNormalClosure` of $`d`
feeds {name}`TauCeti.FieldTheory.eq_one_of_forall_smul_eq` and
{name}`TauCeti.FieldTheory.faithfulSMul_of_normalClosure_eq_top`, after which
{name}`smul_left_injective'` gives injectivity of the permutation representation;
{forward (full := TauCeti.NumberField.NormalClosureData.embedding)}`embedding` of $`d` feeds
{name}`MulAction.orbit_eq_univ` and supplies the {name}`Nonempty` hypothesis of
{name}`AlgHom.card_of_normal`. -/
@[ext]
structure NormalClosureData (K M : Type*) [Field K] [NumberField K] [Field M]
    [NumberField M] where
  /-- The chosen embedding of {lean}`K` into the closure. -/
  embedding : K →ₐ[ℚ] M
  /-- {lean}`M` is a normal closure of {lean}`K` over $`\mathbb{Q}`, in Mathlib's sense. -/
  isNormalClosure : IsNormalClosure ℚ K M

variable {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]

/-- *A normal closure of a number field is Galois over $`\mathbb{Q}`.* This is the hypothesis under
which {name}`AlgHom.intermediateFieldEquivSubgroup` applies to {lean}`d.embedding`, giving the
subfields of {lean}`K` as the subgroups of $`\operatorname{Gal}(M/\mathbb{Q})` containing the
stabilizer of {lean}`d.embedding`. -/
theorem NormalClosureData.isGalois (d : NormalClosureData K M) : IsGalois ℚ M :=
  -- Normality is the splitting half of `isNormalClosure`; separability is automatic in
  -- characteristic zero.
  have := d.isNormalClosure
  { to_normal := IsNormalClosure.normal (K := K) }

end TauCeti.NumberField

namespace IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Two number fields in a common extension of {lean}`K` have isomorphic copies in a finite Galois
extension of {lean}`K` with the same inclusion relation. -/
theorem exists_common_galois_model (E F : IntermediateField K Ω)
    [NumberField E] [NumberField F] :
    ∃ (N : IntermediateField K (AlgebraicClosure K)) (_ : NumberField N) (_ : IsGalois K N)
      (E' F' : IntermediateField K N), Nonempty (E ≃ₐ[K] E') ∧ Nonempty (F ≃ₐ[K] F') ∧
        (E ≤ F ↔ E' ≤ F') := by
  have : CharZero K := (algebraMap K E).charZero
  have : NumberField K := NumberField.of_tower ℚ E K
  let S := E ⊔ F
  let N := normalClosure K S (AlgebraicClosure K)
  let f := (normalClosure.algHomEquiv K S (AlgebraicClosure K)).symm
    (IsAlgClosed.lift : S →ₐ[K] AlgebraicClosure K)
  have hE : E ≤ S := le_sup_left
  have hF : F ≤ S := le_sup_right
  refine ⟨N, NumberField.of_module_finite K N, inferInstance,
    (restrict hE).map f, (restrict hF).map f,
    ⟨(restrictAlgEquiv hE).trans ((restrict hE).equivMap f)⟩,
    ⟨(restrictAlgEquiv hF).trans ((restrict hF).equivMap f)⟩, ?_⟩
  rw [map_le_map_iff, ← lift_le_lift_iff (a := restrict hE) (b := restrict hF),
    lift_restrict, lift_restrict]

end IntermediateField

end
