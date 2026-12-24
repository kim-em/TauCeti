/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.FieldTheory.SeparableDegree
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree above the range of a field embedding

An $`F`-algebra map $`f` from $`K` to $`L` of fields is injective, so it identifies $`K` with the
intermediate field {name}`AlgHom.fieldRange` of $`f`. This file records that the two therefore
support the same degree: $`[L : \operatorname{fieldRange}(f)] = [L : K]`, whenever $`L` is a
$`K`-algebra through $`f`.

Both dimensions are needed in practice. A degree over $`K` is what an abstract extension supplies,
while a degree over {name}`AlgHom.fieldRange` of $`f` is what any argument comparing two subfields
of $`L` — a tower, or a relative degree — must work with, since those subfields are intermediate
fields of one extension rather than separate types.

The $`K`-algebra structure on $`L` is a hypothesis rather than {name}`RingHom.toAlgebra` applied to
{name}`AlgHom.toRingHom` of $`f`, because the structure the caller already has need only agree with
$`f`, and for a fixed pair $`K`, $`L` different embeddings $`f` induce different structures, so none
can be registered globally.

## Main results

* {forward}`AlgHom.fieldRange_eq_bot`: an $`F`-algebra map out of $`F` has range $`\bot`.
* {forward}`AlgHom.finrank_fieldRange`: $`[L : \operatorname{fieldRange}(f)] = [L : K]`.
* {forward}`AlgHom.apply_equivFieldRange_symm_apply`: $`f` inverts the inverse
  ({name}`AlgEquiv.symm`) of {name}`AlgHom.equivFieldRange` of $`f`.
* {forward}`AlgHom.finiteDimensional_of_fieldRange`, {forward}`AlgHom.isSeparable_of_fieldRange`,
  and {forward}`AlgHom.linearIndependent_fieldRange`: finiteness and separability over the range
  transfer to the source, and linear independence over the source transfers to the range.
* {forward}`AlgHom.finSepDegree_fieldRange` and {forward}`AlgHom.finInsepDegree_fieldRange`: the
  same for the separable and inseparable degrees. These are the {name}`AlgHom.fieldRange` of $`f`
  cases of the general transports in {module}`TauCeti.FieldTheory.SeparableDegree`, which is where a
  caller holding some other surjectively-presented intermediate field should look.
-/

public section

namespace AlgHom

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]

/-- *The range of an {lean}`F`-algebra map out of {lean}`F` is $`\bot`.* Its image is the image of
{lean}`algebraMap F L`. So, for instance, the subgroup of $`\operatorname{Gal}(L/F)` fixing it is
everything
({name (scope := "Mathlib.FieldTheory.Galois.Basic")}`IntermediateField.fixingSubgroup_bot`). -/
@[simp]
theorem fieldRange_eq_bot (f : F →ₐ[F] L) : f.fieldRange = ⊥ := by
  ext y
  simp only [mem_fieldRange, IntermediateField.mem_bot, Set.mem_range]
  exact exists_congr fun x ↦ by rw [← f.commutes x, Algebra.algebraMap_self, RingHom.id_apply]

/-- {lean}`f` undoes the inverse of its range restriction {lean}`f.equivFieldRange`. -/
@[simp]
theorem apply_equivFieldRange_symm_apply (f : K →ₐ[F] L) (z : f.fieldRange) :
    f (f.equivFieldRange.symm z) = z := by
  rw [← equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply]

/-- *The degree above the range of a field embedding equals the degree above its source.* Stated for
an arbitrary {lean}`K`-algebra structure on {lean}`L` whose structure map is {lean}`f`, rather than
for {lean}`f.toRingHom.toAlgebra`, so that it applies to a structure the caller already has. -/
theorem finrank_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z) :
    Module.finrank f.fieldRange L = Module.finrank K L := by
  -- transport along `f.equivFieldRange`, the range restriction of `f`, which is the identity
  -- on `L`; both squares commute because `h` says the structure map is `f`
  have hsquare : (algebraMap f.fieldRange L).comp f.equivFieldRange.toRingEquiv.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap K L) := by
    ext z
    exact (AlgHom.equivFieldRange_apply_coe f z).trans (h z).symm
  exact (Algebra.finrank_eq_of_equiv_equiv f.equivFieldRange.toRingEquiv (RingEquiv.refl L)
    hsquare).symm

/-- *Finiteness above the range of a field embedding transfers to its source.* The range restriction
{lean}`f.equivFieldRange` is onto, so {lean}`f.fieldRange` is finite over {lean}`K`, and the tower
{lean}`K → f.fieldRange → L` carries finiteness the rest of the way.

The counterpart of {name}`finrank_fieldRange` for the property rather than the number: a caller who
knows only that {lean}`L` is finite over the _range_ — which is the form an intermediate field
usually arrives in — gets finiteness over {lean}`K` itself, and with it the
{name}`Algebra.IsAlgebraic` side condition the separable and inseparable tower laws take. -/
theorem finiteDimensional_of_fieldRange (f : K →ₐ[F] L) [Algebra K L]
    (h : ∀ z, algebraMap K L z = f z) [FiniteDimensional f.fieldRange L] :
    FiniteDimensional K L :=
  Module.Finite.of_equiv_equiv f.equivFieldRange.toRingEquiv.symm (RingEquiv.refl L) <| by
    ext z
    simp [h]

/-- *The separable degree above the range of a field embedding equals the one above its
source.* The {lean}`f.fieldRange` case of {name}`Field.finSepDegree_eq_of_surjective`. -/
theorem finSepDegree_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z) :
    Field.finSepDegree f.fieldRange L = Field.finSepDegree K L := by
  let _ : Algebra K f.fieldRange := (f.equivFieldRange).toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K f.fieldRange L :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      rw [RingHom.algebraMap_toAlgebra]
      exact (h z).trans (AlgHom.equivFieldRange_apply_coe f z).symm
  exact Field.finSepDegree_eq_of_surjective fun r ↦
    ⟨f.equivFieldRange.symm r, by
      rw [RingHom.algebraMap_toAlgebra]; exact f.equivFieldRange.apply_symm_apply r⟩

/-- *The inseparable degree above the range of a field embedding equals the one above its
source.* The {lean}`f.fieldRange` case of {name}`Field.finInsepDegree_eq_of_surjective`. -/
theorem finInsepDegree_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z) :
    Field.finInsepDegree f.fieldRange L = Field.finInsepDegree K L := by
  let _ : Algebra K f.fieldRange := (f.equivFieldRange).toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower K f.fieldRange L :=
    IsScalarTower.of_algebraMap_eq fun z ↦ by
      rw [RingHom.algebraMap_toAlgebra]
      exact (h z).trans (AlgHom.equivFieldRange_apply_coe f z).symm
  exact Field.finInsepDegree_eq_of_surjective fun r ↦
    ⟨f.equivFieldRange.symm r, by
      rw [RingHom.algebraMap_toAlgebra]; exact f.equivFieldRange.apply_symm_apply r⟩

/-- *Separability above the range of a field embedding transfers to its source.* The range
restriction {lean}`f.equivFieldRange` is an isomorphism {lean}`K ≃ₐ[F] f.fieldRange` over {lean}`L`,
and separability only depends on the subfield of {lean}`L` the scalars land in.

The counterpart of {name}`AlgHom.finiteDimensional_of_fieldRange` for separability: a caller who
knows only that {lean}`L` is separable over the _range_ — the form in which an intermediate field
usually arrives — gets separability over {lean}`K` itself, which is what the theorems stated for an
abstract extension take as an instance. -/
theorem isSeparable_of_fieldRange (f : K →ₐ[F] L) [Algebra K L] (h : ∀ z, algebraMap K L z = f z)
    [Algebra.IsSeparable f.fieldRange L] : Algebra.IsSeparable K L :=
  Algebra.IsSeparable.of_equiv_equiv f.equivFieldRange.toRingEquiv.symm (RingEquiv.refl L) <| by
    ext z
    simp [h]

/-- *Linear independence over the source of a field embedding transfers to its range.* -/
theorem linearIndependent_fieldRange (f : K →ₐ[F] L) [Algebra K L]
    (h : ∀ z, algebraMap K L z = f z) {ι : Type*} {v : ι → L} (hv : LinearIndependent K v) :
    LinearIndependent f.fieldRange v := by
  refine hv.map_of_injective_injective f.equivFieldRange.symm (AddMonoidHom.id L)
    (by simp) (by simp) fun c z ↦ ?_
  have hc : (f.equivFieldRange (f.equivFieldRange.symm c) : L) = (c : L) :=
    congrArg Subtype.val (f.equivFieldRange.apply_symm_apply c)
  rw [AlgHom.equivFieldRange_apply_coe, ← h] at hc
  simp [Algebra.smul_def, hc]

end AlgHom
