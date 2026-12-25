/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Correspondence
public import TauCeti.NumberTheory.LocalField.Units.Decomposition

import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import scripts.DocRoles

set_option doc.verso true

/-!
# Conductors of local class fields

Let $`K` be a nonarchimedean local field of characteristic zero. Local existence attaches to every
open subgroup $`N` of finite index in $`K^x` its class field, the finite abelian extension whose
norm group is $`N`. Since the conductor exponent of an extension is the least $`n` for which the
step $`U(K,n)` of the unit filtration consists of norms, the conductor exponent of the class field
of $`N` is the least $`n` with $`U(K,n) \subseteq N`
({forward (full := TauCeti.ClassFieldTheory.conductorExponent_localClassField_le_iff)}`conductorExponent_localClassField_le_iff`).

For a uniformizer $`\varpi` the subgroup $`U(K,n) \cdot \varpi^{\mathbb{Z}}` is open of finite index
({forward (full := TauCeti.ClassFieldTheory.unitFiltrationSupZpowers)}`unitFiltrationSupZpowers`),
and the steps of the unit filtration it contains are exactly those contained in $`U(K,n)`. Its class
field therefore has conductor exponent $`n`
({forward (full := TauCeti.ClassFieldTheory.conductorExponent_localClassField_unitFiltrationSupZpowers)}`conductorExponent_localClassField_unitFiltrationSupZpowers`),
with one exception: when the residue field has two elements, $`U(K,1) = U(K,0)`, so
$`U(K,1) \cdot \varpi^{\mathbb{Z}} = K^x` and its class field is $`K` itself, of conductor exponent
$`0`
({forward (full := TauCeti.ClassFieldTheory.conductorExponent_localClassField_unitFiltrationSupZpowers_one_eq_zero)}`conductorExponent_localClassField_unitFiltrationSupZpowers_one_eq_zero`).
Every conductor exponent other than $`1` is thus attained by an abelian extension of $`K`, and $`1`
is attained unless the residue field has two elements.

## Main definitions

* {forward}`TauCeti.ClassFieldTheory.unitFiltrationSupZpowers`: the subgroup
  $`U(K,n) \cdot \varpi^{\mathbb{Z}}` of $`K^x`, as an open subgroup of finite index.

## Main results

* {forward}`TauCeti.ClassFieldTheory.conductorExponent_localClassField_le_iff`: the conductor
  exponent of the class field of $`N` is at most $`n` exactly when $`U(K,n) \subseteq N`; in
  arbitrary characteristic,
  {forward (full := TauCeti.ClassFieldTheory.conductorExponent_localClassFieldPrimeToResidueCharacteristic_le_iff)}`conductorExponent_localClassFieldPrimeToResidueCharacteristic_le_iff`
  is the same statement for $`N` of index prime to the residue characteristic.
* {forward}`TauCeti.ClassFieldTheory.conductorExponent_localClassField_unitFiltrationSupZpowers`:
  the class field of $`U(K,n) \cdot \varpi^{\mathbb{Z}}` has conductor exponent $`n`, unless
  $`n = 1` and the residue field has two elements.

## References

* J.-P. Serre, _Local Fields_, Graduate Texts in Mathematics 67, Springer (1979), Chapter XV, §2.
* J. Neukirch, _Algebraic Number Theory_, Chapter V, §1.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open _root_.ValuativeRel

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- *The conductor of a local class field.* The conductor exponent of the class field of an open
subgroup {lean}`N` of finite index in $`K^x` is at most {lean}`n` exactly when
$`U(K,n) \subseteq N`: it is the least {lean}`n` with $`U(K,n) \subseteq N`. -/
theorem conductorExponent_localClassField_le_iff [CharZero K] (N : LocalNormSubgroups K)
    {n : ℕ} :
    conductorExponent K (classField K (localClassField N).val) ≤ n ↔
      unitFiltration K n ≤ N.val.toSubgroup := by
  rw [conductorExponent_le_iff, ← localNormSubgroup_def, localClassField_normSubgroup]

/-- The conductor exponent of the class field of an open subgroup {lean}`N` of $`K^x` whose index is
prime to the residue characteristic {lean}`p` is at most {lean}`n` exactly when
$`U(K,n) \subseteq N`. This holds in every characteristic. -/
theorem conductorExponent_localClassFieldPrimeToResidueCharacteristic_le_iff
    (p : ℕ) [CharP 𝓀[K] p] (N : LocalNormSubgroupsPrimeTo K p) {n : ℕ} :
    conductorExponent K (classField K (localClassFieldPrimeToResidueCharacteristic p N).val.val) ≤
        n ↔
      unitFiltration K n ≤ N.val.val.toSubgroup := by
  rw [conductorExponent_le_iff, ← localNormSubgroup_def,
    localClassFieldPrimeToResidueCharacteristic_normSubgroup]

/-- The subgroup $`U(K,n) \cdot \varpi^{\mathbb{Z}}` of $`K^x` attached to a uniformizer {lean}`ϖ`,
as an open subgroup of finite index: it contains the open subgroup $`U(K,n)`, and its index is
$`[U(K,0) : U(K,n)]` ({name}`index_unitFiltration_sup_zpowers`). -/
def unitFiltrationSupZpowers {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) (n : ℕ) :
    LocalNormSubgroups K :=
  ⟨⟨unitFiltration K n ⊔ Subgroup.zpowers ϖ,
      Subgroup.isOpen_mono le_sup_left (isOpen_unitFiltration n)⟩,
    Subgroup.finiteIndex_iff.mpr <| by
      rw [index_unitFiltration_sup_zpowers hϖ]
      exact Subgroup.relIndex_ne_zero⟩

/-- The subgroup underlying {lean}`unitFiltrationSupZpowers hϖ n` is
$`U(K,n) \cdot \varpi^{\mathbb{Z}}`. -/
@[simp]
theorem unitFiltrationSupZpowers_toSubgroup {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    (n : ℕ) :
    (unitFiltrationSupZpowers hϖ n).val.toSubgroup = unitFiltration K n ⊔ Subgroup.zpowers ϖ :=
  (rfl)

/-- The conductor exponent of the class field of $`U(K,n) \cdot \varpi^{\mathbb{Z}}` is at most
{lean}`m` exactly when $`U(K,m) \subseteq U(K,n)`. -/
theorem conductorExponent_localClassField_unitFiltrationSupZpowers_le_iff [CharZero K]
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) {m n : ℕ} :
    conductorExponent K (classField K (localClassField (unitFiltrationSupZpowers hϖ n)).val) ≤ m ↔
      unitFiltration K m ≤ unitFiltration K n := by
  rw [conductorExponent_localClassField_le_iff, unitFiltrationSupZpowers_toSubgroup,
    unitFiltration_le_unitFiltration_sup_zpowers_iff (by simp [hϖ])]

/-- *The class field of $`U(K,n) \cdot \varpi^{\mathbb{Z}}` has conductor exponent {lean}`n`.* The
exception $`n = 1` with a residue field of two elements is genuine: there
$`U(K,1) \cdot \varpi^{\mathbb{Z}} = K^x`
({forward}`conductorExponent_localClassField_unitFiltrationSupZpowers_one_eq_zero`). -/
theorem conductorExponent_localClassField_unitFiltrationSupZpowers [CharZero K] {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {n : ℕ} (h : n ≠ 1 ∨ Nat.card 𝓀[K] ≠ 2) :
    conductorExponent K (classField K (localClassField (unitFiltrationSupZpowers hϖ n)).val) =
      n :=
  eq_of_forall_ge_iff fun _ ↦ by
    rw [conductorExponent_localClassField_unitFiltrationSupZpowers_le_iff,
      unitFiltration_le_unitFiltration_iff h]

/-- When the residue field has two elements, $`U(K,1) = U(K,0)`, so
$`U(K,1) \cdot \varpi^{\mathbb{Z}}` is all of $`K^x`, and its class field has conductor exponent
$`0`. -/
theorem conductorExponent_localClassField_unitFiltrationSupZpowers_one_eq_zero [CharZero K] {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (h : Nat.card 𝓀[K] = 2) :
    conductorExponent K (classField K (localClassField (unitFiltrationSupZpowers hϖ 1)).val) =
      0 := by
  rw [← Nat.le_zero, conductorExponent_localClassField_unitFiltrationSupZpowers_le_iff,
    unitFiltration_one_eq_unitFiltration_zero_iff.mpr h]

end TauCeti.ClassFieldTheory
