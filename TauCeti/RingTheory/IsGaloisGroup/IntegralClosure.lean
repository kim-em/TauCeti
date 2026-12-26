/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.RingTheory.IntegralClosure.Transfer
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois groups of integral closures

If $`G` is a Galois group of an algebraic field extension $`M / L` and $`C` is an integrally closed
domain with fraction field $`L`, then $`G` is a Galois group of the integral closure $`B` of $`C` in
$`M` over $`C`, for any action of $`G` on $`B` compatible with its action on $`M`. The group $`G`
need not be finite.

Mathlib's {name}`IsGaloisGroup.of_isFractionRing` states this with $`M` a fraction field of $`B` and
$`B / C` integral; both follow from $`B` being the integral closure of $`C` in $`M`, which is how
the rings arise over a Dedekind base. The second statement is the form needed for a tower: for a
domain $`A` with fraction field $`K`, an algebraic extension $`L` of $`K`, an algebraic extension
$`M` of $`L`, and the integral closures $`C` and $`B` of $`A` in $`L` and in $`M`, a Galois group of
$`M / L` is a Galois group of $`B / C`. The third statement specializes the tower to a fixed field:
for a finite extension $`M / K` and a subgroup $`H` of $`\operatorname{Gal}(M/K)`, with $`C` the
integral closure of $`A` in $`M^H`, the subgroup $`H` is a Galois group of $`B / C`. The fourth
statement records the analogous result for the image of $`\operatorname{Gal}(M/L)` inside
$`\operatorname{Gal}(M/K)` under restriction of scalars.

## Main results

* {forward}`IsGaloisGroup.of_isIntegralClosure`: a Galois group of $`M / L` is a Galois group of the
  integral closure of $`C` in $`M` over $`C`.
* {forward}`IsGaloisGroup.of_isIntegralClosure_tower`: the same for the integral closures of a
  common base $`A` in $`L` and in $`M`.
* {forward}`IsGaloisGroup.of_isIntegralClosure_fixedField`: a subgroup $`H` of
  $`\operatorname{Gal}(M/K)` is a Galois group of the integral closures of a common base in $`M^H`
  and in $`M`.
* {forward}`TauCeti.IsIntegralClosure.isGaloisGroup_fixedField_and_faithfulSMul`: the same, bundled
  with the injectivity of $`C \to B`, as used to set up instances for the fixed-field integral
  closure.
* {forward}`IsGaloisGroup.of_isIntegralClosure_range_restrictScalarsHom`: the image of
  $`\operatorname{Gal}(M/L)` in $`\operatorname{Gal}(M/K)` under restriction of scalars is a Galois
  group of the integral closure of $`C` in $`M` over $`C`.
* {forward}`TauCeti.IsGaloisGroup.moduleFinite_of_isIntegrallyClosed`: conversely, starting from the
  rings, a domain $`B` with a finite Galois group over a Noetherian integrally closed domain $`A`
  embedding in $`B` is a finite $`A`-module.
-/

public section

/-- The action of $`\operatorname{Gal}(L/K)` on an integral closure {lean}`B` of {lean}`A` in
{lean}`L` commutes with the action of {lean}`A`, since it is the restriction of the action by
{lean}`K`-algebra automorphisms of {lean}`L`. -/
theorem IsIntegralClosure.smulCommClass (A K L B : Type*)
    [CommRing A] [CommRing B] [Field K] [Field L]
    [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsFractionRing A K] [IsIntegralClosure B A L] [Algebra.IsAlgebraic K L] :
    letI := IsIntegralClosure.MulSemiringAction A K L B
    SMulCommClass (L ≃ₐ[K] L) A B :=
  letI := IsIntegralClosure.MulSemiringAction A K L B
  ⟨fun σ a b ↦ map_smul (galRestrict A K L B σ) a b⟩

namespace IsGaloisGroup

section IntegrallyClosed

variable (G C B L M : Type*) [Group G] [CommRing C] [CommRing B]
  [Algebra C B] [Field L] [Field M] [Algebra C L] [Algebra L M] [Algebra.IsAlgebraic L M]
  [Algebra C M] [Algebra B M] [IsScalarTower C L M] [IsScalarTower C B M] [IsFractionRing C L]
  [IsIntegrallyClosed C] [IsIntegralClosure B C M] [MulSemiringAction G M] [MulSemiringAction G B]
  [SMulDistribClass G B M]

/-- *A Galois group of fields is a Galois group of integral closures.* If {lean}`G` is a Galois
group of an algebraic extension $`M / L`, where {lean}`L` is the fraction field of an integrally
closed domain {lean}`C`, then {lean}`G` is a Galois group of the integral closure of {lean}`C` in
{lean}`M` over {lean}`C`. The group {lean}`G` need not be finite. -/
theorem of_isIntegralClosure [IsGaloisGroup G L M] : IsGaloisGroup G C B :=
  have : IsDomain C := (IsFractionRing.injective C L).isDomain _
  have : IsDomain B := (IsIntegralClosure.algebraMap_injective B C M).isDomain _
  have : Algebra.IsAlgebraic C M := IsFractionRing.comap_isAlgebraic_iff.mpr ‹_›
  have : FaithfulSMul C M := .trans C L M
  have : IsFractionRing B M := IsIntegralClosure.isFractionRing_of_algebraic C B
    fun _ ↦ (FaithfulSMul.algebraMap_eq_zero_iff C M).mp
  have : Algebra.IsIntegral C B := IsIntegralClosure.isIntegral_algebra C M
  of_isFractionRing G C B L M

end IntegrallyClosed

section Tower

variable (G A K L M C B : Type*) [Group G] [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [Algebra.IsAlgebraic K L] [Field M] [Algebra L M] [Algebra.IsAlgebraic L M] [Algebra A M]
  [CommRing C] [Algebra A C]
  [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] [CommRing B] [Algebra A B]
  [Algebra B M] [IsScalarTower A B M] [IsIntegralClosure B A M] [Algebra C B] [Algebra C M]
  [IsScalarTower A C B] [IsScalarTower C L M] [IsScalarTower C B M]
  [MulSemiringAction G M] [MulSemiringAction G B] [SMulDistribClass G B M]

include A K in
/-- *Galois groups in a tower of integral closures.* Let {lean}`A` be a domain with fraction field
{lean}`K`, let {lean}`L` be an algebraic extension of {lean}`K` and {lean}`M` an algebraic extension
of {lean}`L`, and let {lean}`C` and {lean}`B` be the integral closures of {lean}`A` in {lean}`L` and
in {lean}`M`. A Galois group of $`M / L` is then a Galois group of {lean}`B` over {lean}`C`. -/
theorem of_isIntegralClosure_tower [IsGaloisGroup G L M] : IsGaloisGroup G C B :=
  have : IsDomain C := (IsIntegralClosure.algebraMap_injective C A L).isDomain _
  have : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr ‹_›
  have : FaithfulSMul A L := .trans A K L
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_algebraic A C
    fun _ ↦ (FaithfulSMul.algebraMap_eq_zero_iff A L).mp
  have : IsIntegrallyClosed C := (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mpr
    (IsIntegrallyClosedIn.of_isIntegralClosure A)
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A L
  have : IsScalarTower A C M := .of_algebraMap_eq' <| by
    rw [IsScalarTower.algebraMap_eq A B M, IsScalarTower.algebraMap_eq A C B,
      ← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq C B M]
  have : IsIntegralClosure B C M := IsIntegralClosure.tower_top (R := A)
  of_isIntegralClosure G C B L M

end Tower

section FixedField

open IntermediateField

variable (A : Type*) {K M : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field M] [Algebra K M] [FiniteDimensional K M] [Algebra A M]
  (H : Subgroup Gal(M/K)) [Algebra A (IntermediateField.fixedField H)]
  [IsScalarTower A K (IntermediateField.fixedField H)]
  (C B : Type*) [CommRing C] [Algebra A C] [Algebra C (IntermediateField.fixedField H)]
  [IsScalarTower A C (IntermediateField.fixedField H)]
  [IsIntegralClosure C A (IntermediateField.fixedField H)] [CommRing B]
  [Algebra A B] [Algebra B M] [IsScalarTower A B M] [IsIntegralClosure B A M] [Algebra C B]
  [Algebra C M] [IsScalarTower A C B] [IsScalarTower C (IntermediateField.fixedField H) M]
  [IsScalarTower C B M]
  [MulSemiringAction Gal(M/K) B] [SMulDistribClass Gal(M/K) B M]

include A K in
/-- *Fixed-field subgroups as Galois groups of integral closures.* Let {lean}`A` be a domain with
fraction field {lean}`K`, let $`M / K` be a finite extension, and let {lean}`H` be a subgroup of
$`\operatorname{Gal}(M/K)`. If {lean}`C` and {lean}`B` are the integral closures of {lean}`A` in the
fixed field $`M^H` and in {lean}`M`, then {lean}`H` is a Galois group of {lean}`B` over {lean}`C`.
The extension $`M / K` need not be Galois. -/
theorem of_isIntegralClosure_fixedField : IsGaloisGroup H C B :=
  have : IsGalois (IntermediateField.fixedField H) M := IsGalois.of_fixed_field M H
  have : IsGaloisGroup H (IntermediateField.fixedField H) M :=
    of_mulEquiv_algEquiv (subgroupEquivAlgEquiv H) fun _ _ ↦ rfl
  of_isIntegralClosure_tower H A K (IntermediateField.fixedField H) M C B

include A in
/-- The subgroup {lean}`H` is a Galois group of {lean}`B` over {lean}`C`, and {lean}`C` embeds in
{lean}`B`. -/
theorem _root_.TauCeti.IsIntegralClosure.isGaloisGroup_fixedField_and_faithfulSMul :
    IsGaloisGroup H C B ∧ FaithfulSMul C B := by
  have : FaithfulSMul C (IntermediateField.fixedField H) :=
    IsIntegralClosure.faithfulSMul A C (IntermediateField.fixedField H)
  have : FaithfulSMul C M := .trans C (IntermediateField.fixedField H) M
  exact ⟨IsGaloisGroup.of_isIntegralClosure_fixedField A H C B, .tower_bot C B M⟩

end FixedField

section RestrictScalars

variable (K L M C B : Type*) [Field K] [Field L] [Field M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois L M]
  [CommRing C] [CommRing B] [Algebra C B] [Algebra C L] [Algebra C M] [Algebra B M]
  [IsScalarTower C L M] [IsScalarTower C B M] [IsFractionRing C L] [IsIntegrallyClosed C]
  [IsIntegralClosure B C M] [MulSemiringAction Gal(M/K) B] [SMulDistribClass Gal(M/K) B M]

/-- *Restricted-scalars subgroups as Galois groups of integral closures.* Let
$`K \subseteq L \subseteq M` be a tower of fields with $`M / L` Galois, let {lean}`C` be an
integrally closed domain with fraction field {lean}`L`, and let {lean}`B` be the integral closure of
{lean}`C` in {lean}`M`. Then the image of $`\operatorname{Gal}(M/L)` in $`\operatorname{Gal}(M/K)`
under restriction of scalars is a Galois group of {lean}`B` over {lean}`C`. -/
theorem of_isIntegralClosure_range_restrictScalarsHom :
    IsGaloisGroup (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range C B :=
  have : IsGaloisGroup (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)).range L M :=
    range_restrictScalarsHom K L M
  of_isIntegralClosure _ C B L M

end RestrictScalars

end IsGaloisGroup

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra in
/-- If a finite group {lean}`G` is a Galois group of a domain {lean}`B` over a Noetherian integrally
closed domain {lean}`A` embedding in {lean}`B`, then {lean}`B` is a finite {lean}`A`-module. -/
theorem TauCeti.IsGaloisGroup.moduleFinite_of_isIntegrallyClosed (G A B : Type*) [Group G]
    [Finite G] [CommRing A] [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [MulSemiringAction G B] [IsGaloisGroup G A B] :
    Module.Finite A B := by
  have : IsDomain A := .of_faithfulSMul A B
  let := IsFractionRing.mulSemiringAction G B (FractionRing B)
  have := IsGaloisGroup.isGalois G (FractionRing A) (FractionRing B)
  have := IsGaloisGroup.finiteDimensional G (FractionRing A) (FractionRing B)
  have := Algebra.IsInvariant.isIntegral A B G
  -- `B` embeds `A`-linearly in the integral closure of `A` in `Frac B`, which is finite over `A`.
  have := IsIntegralClosure.finite A (FractionRing A) (FractionRing B)
    (integralClosure A (FractionRing B))
  exact TauCeti.IsIntegralClosure.finite_of_injective (C' := integralClosure A (FractionRing B))
    (IsScalarTower.toAlgHom A B (FractionRing B)) (IsFractionRing.injective B (FractionRing B))
