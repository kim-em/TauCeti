/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.Field
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.HilbertTower
import TauCeti.NumberTheory.NumberField.Global.Ideles.IdealExtension
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.ClassGroup.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The Principal Ideal Theorem

Every ideal of the ring of integers $`\mathcal{O} K` of a number field $`K` becomes principal in the
ring of integers of the Hilbert class field $`\operatorname{hilbertClassField}(K)`
({forward (full := TauCeti.ClassFieldTheory.isPrincipal_map_hilbertClassField)}`isPrincipal_map_hilbertClassField`).
Equivalently, extension of ideals induces the trivial homomorphism
$`\operatorname{ClassGroup}(\mathcal{O} K) \to \operatorname{ClassGroup}(\mathcal{O}(\operatorname{hilbertClassField}(K)))`
({forward (full := TauCeti.ClassFieldTheory.extendedHom_hilbertClassField_eq_one)}`extendedHom_hilbertClassField_eq_one`).

## Proof outline

Let $`H = \operatorname{hilbertClassField}(K)`, and let
$`H_2 = \operatorname{hilbertClassFieldOver}(K, H)` be the Hilbert class field of $`H` realized
inside {name}`SeparableClosure` of $`K`.

1. Because $`H / K` is Galois and unramified at all finite and infinite places, $`H_2 / K` is also
   finite, Galois, and everywhere unramified
   ({name (full := TauCeti.ClassFieldTheory.isGalois_hilbertClassFieldOver)}`isGalois_hilbertClassFieldOver`,
   {name (full := TauCeti.ClassFieldTheory.isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt)}`isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt`,
   {name (full := TauCeti.ClassFieldTheory.isUnramifiedAtInfinitePlaces_hilbertClassFieldOver)}`isUnramifiedAtInfinitePlaces_hilbertClassFieldOver`),
   and its maximal abelian subextension over $`K` is $`H`.
2. Applying the class-formation principal ideal theorem (Artin–Furtwängler transfer) to the tower
   $`K \subseteq H \subseteq H_2`
   ({name (full := TauCeti.ClassFieldTheory.ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified)}`ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified`)
   shows that every idele class of $`K`, extended to $`H`, lies in the idele-class norm group
   $`N_{H_2/H}(C_{H_2})`.
3. By global class field theory over $`H`, that norm group is the trivial-modulus ray subgroup of
   $`H`
   ({name (full := TauCeti.ClassFieldTheory.range_ideleClassNormMap_rayClassFieldOver)}`range_ideleClassNormMap_rayClassFieldOver`),
   so every extended idele class lies in
   $`\operatorname{raySubgroup}(\operatorname{Modulus.one}(H))`
   ({forward (full := TauCeti.ClassFieldTheory.ideleClassExtension_hilbertClassField_mem_raySubgroup)}`ideleClassExtension_hilbertClassField_mem_raySubgroup`).
4. Reading the trivial-modulus ray-class quotient on class groups
   ({name (full := TauCeti.GlobalNumberFields.extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup)}`extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup`)
   yields $`\operatorname{ClassGroup.extendedHom}(\mathcal{O} K, \mathcal{O} H) = 1`, and factoring
   through $`K`-embeddings gives principalization of ideals in
   $`\operatorname{hilbertClassField}(K)` and in every field $`L` admitting a $`K`-algebra
   homomorphism from $`\operatorname{hilbertClassField}(K)` (and of extended fractional ideals
   whenever $`L` is the fraction field of $`\mathcal{O} L`; in particular, in all ray class fields,
   the narrow Hilbert class field, and all ring class fields).

## Main results

* {forward}`TauCeti.ClassFieldTheory.ideleClassExtension_hilbertClassField_mem_raySubgroup`: every
  extended idele class in $`\operatorname{hilbertClassField}(K)` lies in the trivial-modulus ray
  subgroup.
* {forward}`TauCeti.ClassFieldTheory.extendedHom_hilbertClassField_eq_one`,
  {forward}`TauCeti.ClassFieldTheory.extendedHom_eq_one_of_algHom_hilbertClassField`,
  {forward}`TauCeti.ClassFieldTheory.extendedHom_rayClassField_eq_one`,
  {forward}`TauCeti.ClassFieldTheory.extendedHom_ringClassField_eq_one`: ideal-class extension is
  trivial into the Hilbert class field and any field into which it embeds over $`K`.
* {forward}`TauCeti.ClassFieldTheory.isPrincipal_map_hilbertClassField`: *the principal ideal
  theorem* — every ideal of $`\mathcal{O} K` becomes principal in
  $`\mathcal{O}(\operatorname{hilbertClassField}(K))`.
* {forward}`TauCeti.ClassFieldTheory.isPrincipal_map_of_algHom_hilbertClassField`,
  {forward}`TauCeti.ClassFieldTheory.isPrincipal_map_rayClassField`,
  {forward}`TauCeti.ClassFieldTheory.isPrincipal_map_ringClassField`: principalization of ideals in
  any extension receiving $`\operatorname{hilbertClassField}(K)`, and in ray and ring class fields.
* {forward}`TauCeti.ClassFieldTheory.isPrincipal_extendedHom_of_algHom_hilbertClassField`,
  {forward}`TauCeti.ClassFieldTheory.isPrincipal_extendedHom_rayClassField`,
  {forward}`TauCeti.ClassFieldTheory.isPrincipal_extendedHom_ringClassField`: principalization of
  extended fractional ideals.

## References

* E. Artin and J. Tate, _Class Field Theory_, Chapter XIII, §4.
* J. S. Milne, _Class Field Theory_, v4.03, Chapter V, Theorem 3.17.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §7, Theorem 7.6.
-/

public section

open IntermediateField IsDedekindDomain NumberField
open scoped nonZeroDivisors

namespace TauCeti.ClassFieldTheory

open GlobalNumberFields

/-! ### Idelic and class-group forms -/

/-- *Idelic form of the principal ideal theorem.* Every idele class of a number field {lean}`K`,
extended to its Hilbert class field $`H`, belongs to the trivial-modulus ray subgroup of $`H`. -/
theorem ideleClassExtension_hilbertClassField_mem_raySubgroup (K : Type) [Field K] [NumberField K]
    (c : IdeleClassGroup (𝓞 K) K) :
    ideleClassExtension K (hilbertClassField K) c ∈
      raySubgroup (Modulus.one (hilbertClassField K)) := by
  let H := hilbertClassField K
  let H₂ := hilbertClassFieldOver K H
  let _ := algebraRayClassFieldOver K (Modulus.one H)
  have := isScalarTower_right_rayClassFieldOver K (Modulus.one H)
  rw [← range_ideleClassNormMap_rayClassFieldOver K (Modulus.one H)]
  exact ideleClassExtension_mem_range_ideleClassNormMap_of_isGalois_of_unramified H₂
    (fun w ↦ isUnramifiedAt_hilbertClassFieldOver_of_isUnramifiedAt K H
      (isUnramifiedAt_hilbertClassField K _)) c

-- Not `@[simp]`: `hilbertClassField K` is an `abbrev` for `rayClassField (Modulus.one K)`, so
-- `extendedHom_rayClassField_eq_one` already simplifies this left-hand side.
/-- *Class-group form of the principal ideal theorem.* Extension of ideals from {lean}`𝓞 K` to the
ring of integers of {lean}`hilbertClassField K` induces the trivial homomorphism on ideal class
groups. -/
theorem extendedHom_hilbertClassField_eq_one (K : Type) [Field K] [NumberField K] :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (hilbertClassField K)) = 1 :=
  extendedHom_eq_one_iff_forall_ideleClassExtension_mem_raySubgroup.mpr
    (ideleClassExtension_hilbertClassField_mem_raySubgroup K)

/-- *Ideal classes principalize in any field receiving {lean}`hilbertClassField K`.* If a field
{lean}`L` (in any universe) admits a {lean}`K`-algebra homomorphism from
{lean}`hilbertClassField K`, then {lean}`ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1`. -/
theorem extendedHom_eq_one_of_algHom_hilbertClassField {K : Type} [Field K] [NumberField K]
    {L : Type*} [Field L] [Algebra K L] (ι : hilbertClassField K →ₐ[K] L) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 L) = 1 := by
  rw [← ClassGroup.map_comp_extendedHom (RingOfIntegers.mapAlgHom ι)
      (RingOfIntegers.mapAlgHom_injective ι),
    extendedHom_hilbertClassField_eq_one K, MonoidHom.comp_one]

/-- Ideal classes of {lean}`𝓞 K` become trivial in every ray class field of {lean}`K` (including the
ordinary and narrow Hilbert class fields). -/
@[simp]
theorem extendedHom_rayClassField_eq_one {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (rayClassField 𝔪)) = 1 :=
  extendedHom_eq_one_of_algHom_hilbertClassField
    (IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪))

/-- Ideal classes of {lean}`𝓞 K` become trivial in the ring class field of every order {lean}`O` of
{lean}`K`. -/
@[simp]
theorem extendedHom_ringClassField_eq_one {K : Type} [Field K] [NumberField K]
    (O : NumberFieldOrder K) :
    ClassGroup.extendedHom (𝓞 K) (𝓞 (ringClassField O)) = 1 :=
  extendedHom_eq_one_of_algHom_hilbertClassField
    (IntermediateField.inclusion (hilbertClassField_le_ringClassField O))

/-! ### Principalization of integral and fractional ideals -/

/-- Every ideal of {lean}`𝓞 K` becomes principal in {lean}`𝓞 L` for any field {lean}`L` admitting a
{lean}`K`-algebra homomorphism from {lean}`hilbertClassField K`. -/
theorem isPrincipal_map_of_algHom_hilbertClassField {K : Type} [Field K] [NumberField K]
    {L : Type*} [Field L] [Algebra K L] (ι : hilbertClassField K →ₐ[K] L)
    (I : Ideal (𝓞 K)) :
    (I.map (algebraMap (𝓞 K) (𝓞 L))).IsPrincipal :=
  (ClassGroup.extendedHom_eq_one_iff_forall_isPrincipal (𝓞 K) (𝓞 L)).mp
    (extendedHom_eq_one_of_algHom_hilbertClassField ι) I

/-- *The Principal Ideal Theorem* (Artin–Furtwängler): every ideal of {lean}`𝓞 K` becomes principal
in the ring of integers of the Hilbert class field of {lean}`K`. -/
theorem isPrincipal_map_hilbertClassField (K : Type) [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) :
    (I.map (algebraMap (𝓞 K) (𝓞 (hilbertClassField K)))).IsPrincipal :=
  isPrincipal_map_of_algHom_hilbertClassField (AlgHom.id K (hilbertClassField K)) I

/-- Every ideal of {lean}`𝓞 K` becomes principal in the ring of integers of any ray class field of
{lean}`K` (including the narrow Hilbert class field). -/
theorem isPrincipal_map_rayClassField {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K)
    (I : Ideal (𝓞 K)) :
    (I.map (algebraMap (𝓞 K) (𝓞 (rayClassField 𝔪)))).IsPrincipal :=
  isPrincipal_map_of_algHom_hilbertClassField
    (IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪)) I

/-- Every ideal of {lean}`𝓞 K` becomes principal in the ring of integers of the ring class field of
any order {lean}`O` of {lean}`K`. -/
theorem isPrincipal_map_ringClassField {K : Type} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (I : Ideal (𝓞 K)) :
    (I.map (algebraMap (𝓞 K) (𝓞 (ringClassField O)))).IsPrincipal :=
  isPrincipal_map_of_algHom_hilbertClassField
    (IntermediateField.inclusion (hilbertClassField_le_ringClassField O)) I

/-- Every fractional ideal of {lean}`𝓞 K` extends to a principal {lean}`𝓞 L`-submodule of {lean}`L`
for any field {lean}`L` that is the fraction field of {lean}`𝓞 L` and admits a {lean}`K`-algebra
homomorphism from {lean}`hilbertClassField K`. -/
theorem isPrincipal_extendedHom_of_algHom_hilbertClassField {K : Type} [Field K] [NumberField K]
    {L : Type*} [Field L] [IsFractionRing (𝓞 L) L] [Algebra K L]
    (ι : hilbertClassField K →ₐ[K] L) (I : FractionalIdeal (𝓞 K)⁰ K) :
    (FractionalIdeal.extendedHom L (𝓞 L) I : Submodule (𝓞 L) L).IsPrincipal :=
  (ClassGroup.extendedHom_eq_one_iff_forall_fractionalIdeal_isPrincipal (𝓞 K) (𝓞 L) K L).mp
    (extendedHom_eq_one_of_algHom_hilbertClassField ι) I

/-- Every fractional ideal of {lean}`𝓞 K` extends to a principal fractional ideal over the ring of
integers of any ray class field of {lean}`K` (including the ordinary and narrow Hilbert class
fields). -/
theorem isPrincipal_extendedHom_rayClassField {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K)
    (I : FractionalIdeal (𝓞 K)⁰ K) :
    (FractionalIdeal.extendedHom (rayClassField 𝔪) (𝓞 (rayClassField 𝔪)) I :
      Submodule (𝓞 (rayClassField 𝔪)) (rayClassField 𝔪)).IsPrincipal :=
  isPrincipal_extendedHom_of_algHom_hilbertClassField
    (IntermediateField.inclusion (hilbertClassField_le_rayClassField 𝔪)) I

/-- Every fractional ideal of {lean}`𝓞 K` extends to a principal fractional ideal over the ring of
integers of the ring class field of any order {lean}`O` of {lean}`K`. -/
theorem isPrincipal_extendedHom_ringClassField {K : Type} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (I : FractionalIdeal (𝓞 K)⁰ K) :
    (FractionalIdeal.extendedHom (ringClassField O) (𝓞 (ringClassField O)) I :
      Submodule (𝓞 (ringClassField O)) (ringClassField O)).IsPrincipal :=
  isPrincipal_extendedHom_of_algHom_hilbertClassField
    (IntermediateField.inclusion (hilbertClassField_le_ringClassField O)) I

end TauCeti.ClassFieldTheory

end
