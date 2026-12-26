/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import Mathlib.RingTheory.Filtration
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit filtration of a local ring

For a commutative local ring $`S` with maximal ideal $`\mathfrak{m}` and residue field $`k`, the
*unit filtration* is the decreasing sequence of subgroups of $`S^x` given by the principal unit
groups of the powers of $`\mathfrak{m}`:

$`\operatorname{unitFiltration}(S, i) = \operatorname{principalUnitGroup}(\mathfrak{m}^i) = \{u \in S^\times \mid (u : S) - 1 \in \mathfrak{m}^i\}`.

Because $`\mathfrak{m}^0 = \top`, the zeroth step {forward}`TauCeti.IsLocalRing.unitFiltration` of
$`S` at $`0` is the whole unit group $`\top`, as a subgroup of $`S^\times`, while
$`\operatorname{unitFiltration}(S, i) = 1 + \mathfrak{m}^i` for $`i \ge 1`. Since $`\mathfrak{m}` is
the Jacobson radical of $`S`, reduction modulo $`\mathfrak{m}` identifies the zeroth successive
quotient $`U_0 / U_1` with $`k^x`, and subtracting $`1` identifies each positive successive quotient
$`U_{n+1} / U_{n+2}` with the additive graded piece $`\mathfrak{m}^{n + 1} / \mathfrak{m}^{n + 2}`
(written $`\mathfrak{m}^{n + 1} / (\mathfrak{m} \cdot \top)` to match
{name (scope := "TauCeti.RingTheory.DiscreteValuationRing.Uniformizer")}`TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer`).
Without any finiteness or DVR assumption, this additive identification determines the torsion of
each positive graded piece: when $`k` has characteristic $`p`, every element satisfies $`x^p = 1`
and $`U_{n+1} / U_{n+2}` is a $`p`-group; when $`k` has characteristic zero, $`U_{n+1} / U_{n+2}` is
torsion-free.

## Main definitions

* {forward}`TauCeti.IsLocalRing.unitFiltration` (of $`S` at $`i`): the $`i`-th step
  $`\operatorname{principalUnitGroup}(\mathfrak{m}^i)` of the unit filtration of $`S^x`.
* $`\operatorname{UnitFiltrationGraded}(S, i)`: the successive quotient $`U_i / U_{i+1}`.
* {forward}`TauCeti.IsLocalRing.unitFiltrationGradedZeroEquivResidueFieldUnits`: the canonical
  isomorphism $`U_0 / U_1 \simeq_{*} (\operatorname{ResidueField}(S))^\times` induced by
  $`\operatorname{residue}(S)`.
* {forward}`TauCeti.IsLocalRing.unitFiltrationGradedSuccEquivMaximalIdealGraded`: the canonical
  isomorphism
  $`U_{n+1} / U_{n+2} \simeq_{*} \operatorname{Multiplicative}(\mathfrak{m}^{n + 1} / (\mathfrak{m} \cdot \top))`
  given by $`u \mapsto (u : S) - 1`.

## Main results

* {forward}`TauCeti.IsLocalRing.unitFiltration_zero`,
  {forward}`TauCeti.IsLocalRing.unitFiltration_one`, and
  {forward}`TauCeti.IsLocalRing.unitFiltration_antitone`: shallow steps and monotonicity.
* {forward}`TauCeti.IsLocalRing.iInf_unitFiltration_eq_bot`: over a Noetherian local ring, the unit
  filtration separates points ($`\inf_i U_i = \bot`).
* {forward}`TauCeti.IsLocalRing.unitFiltrationGraded_succ_pow_eq_one_of_charP`,
  {forward}`TauCeti.IsLocalRing.isPGroup_unitFiltrationGraded_succ`, and
  {forward}`TauCeti.IsLocalRing.eq_one_of_pow_eq_one_unitFiltrationGraded_succ_of_charZero`: torsion
  of the positive graded pieces determined by the residue characteristic.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §2.
-/

public section

open IsLocalRing

namespace TauCeti.IsLocalRing

section Basic

variable (S : Type*) [CommRing S] [IsLocalRing S]

/-- The {lean}`i`-th step of the *unit filtration* of a local ring {lean}`S`: the subgroup of units
$`u : S^x` with $`(u : S) - 1 \in \mathfrak{m}^i`. For $`i = 0` this is {lean}`(⊤ : Subgroup Sˣ)`,
and for $`i \ge 1` it is $`1 + \mathfrak{m}^i`. -/
def unitFiltration (i : ℕ) : Subgroup Sˣ :=
  (maximalIdeal S ^ i).principalUnitGroup

/-- Unfolds {name}`unitFiltration` to the principal unit group of $`\mathfrak{m}^i`. -/
theorem unitFiltration_def (i : ℕ) :
    unitFiltration S i = (maximalIdeal S ^ i).principalUnitGroup :=
  (rfl)

variable {S}

/-- Membership in {lean}`unitFiltration S i` is congruence to $`1` modulo $`\mathfrak{m}^i`. -/
@[simp]
theorem mem_unitFiltration_iff {i : ℕ} {u : Sˣ} :
    u ∈ unitFiltration S i ↔ (u : S) - 1 ∈ maximalIdeal S ^ i :=
  Ideal.mem_principalUnitGroup

/-- At depth $`1`, a unit lies in {lean}`unitFiltration S 1` exactly when its residue is $`1`. -/
theorem mem_unitFiltration_one_iff_residue_eq_one {u : Sˣ} :
    u ∈ unitFiltration S 1 ↔ residue S (u : S) = 1 := by
  rw [mem_unitFiltration_iff, pow_one, ← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

variable (S)

/-- The depth-zero step of the unit filtration is the whole unit group $`S^x`. -/
@[simp]
theorem unitFiltration_zero : unitFiltration S 0 = ⊤ := by
  rw [unitFiltration_def, pow_zero, Ideal.one_eq_top, Ideal.principalUnitGroup_top]

/-- The depth-one step of the unit filtration is the principal unit group of the maximal ideal. -/
theorem unitFiltration_one : unitFiltration S 1 = (maximalIdeal S).principalUnitGroup := by
  rw [unitFiltration_def, pow_one]

/-- The unit filtration is decreasing. -/
theorem unitFiltration_antitone : Antitone (unitFiltration S) :=
  (maximalIdeal S).principalUnitGroup_pow_antitone

/-- The {lean}`i`-th successive quotient $`U_i / U_{i+1}` of the unit filtration of a local ring
{lean}`S`. -/
abbrev UnitFiltrationGraded (i : ℕ) :=
  unitFiltration S i ⧸ (unitFiltration S (i + 1)).subgroupOf (unitFiltration S i)

/-- Over a Noetherian local ring, the unit filtration intersects in the trivial subgroup. -/
theorem iInf_unitFiltration_eq_bot [IsNoetherianRing S] :
    ⨅ i : ℕ, unitFiltration S i = ⊥ := by
  ext u
  rw [Subgroup.mem_iInf, Subgroup.mem_bot, Units.ext_iff, Units.val_one, ← sub_eq_zero,
    ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal S).ne_top,
    Ideal.mem_iInf]
  simp only [mem_unitFiltration_iff]

end Basic

section Graded

variable (S : Type*) [CommRing S] [IsLocalRing S]

/-- Reduction modulo the maximal ideal identifies the depth-zero graded piece $`U_0 / U_1` of the
unit filtration with the multiplicative group {lean}`(ResidueField S)ˣ`. -/
noncomputable def unitFiltrationGradedZeroEquivResidueFieldUnits :
    UnitFiltrationGraded S 0 ≃* (ResidueField S)ˣ :=
  (QuotientGroup.congr
    ((unitFiltration S 1).subgroupOf (unitFiltration S 0))
    (maximalIdeal S).principalUnitGroup
    ((MulEquiv.subgroupCongr (unitFiltration_zero S)).trans Subgroup.topEquiv)
    (by
      ext v
      simp [unitFiltration_one, Subgroup.mem_subgroupOf])).trans
    (Ideal.unitsQuotientPrincipalUnitGroupEquiv (ringJacobson_eq_maximalIdeal S).ge)

/-- Evaluates {name}`unitFiltrationGradedZeroEquivResidueFieldUnits` on the class of {lean}`u` via
{name}`Units.map` along {lean}`residue S`. -/
@[simp]
theorem unitFiltrationGradedZeroEquivResidueFieldUnits_mk (u : unitFiltration S 0) :
    unitFiltrationGradedZeroEquivResidueFieldUnits S (QuotientGroup.mk u) =
      Units.map (residue S).toMonoidHom (u : Sˣ) :=
  (MulEquiv.trans_apply ..).trans <|
    (congrArg _ (QuotientGroup.congr_mk ..)).trans <|
      Ideal.unitsQuotientPrincipalUnitGroupEquiv_mk
        (ringJacobson_eq_maximalIdeal S).ge (u : Sˣ)

/-- The underlying residue-field value of {name}`unitFiltrationGradedZeroEquivResidueFieldUnits` on
the class of {lean}`u` is $`\operatorname{residue}(S, u)`. -/
theorem coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk (u : unitFiltration S 0) :
    ((unitFiltrationGradedZeroEquivResidueFieldUnits S (QuotientGroup.mk u) :
        (ResidueField S)ˣ) : ResidueField S) =
      residue S ((u : Sˣ) : S) := by
  simp [unitFiltrationGradedZeroEquivResidueFieldUnits_mk]

/-- Subtracting $`1` identifies each positive graded piece $`U_{n+1} / U_{n+2}` of the unit
filtration with the multiplicative copy of the maximal-ideal graded piece
$`\mathfrak{m}^{n + 1} / (\mathfrak{m} \cdot \top)`. -/
noncomputable def unitFiltrationGradedSuccEquivMaximalIdealGraded (n : ℕ) :
    UnitFiltrationGraded S (n + 1) ≃*
      Multiplicative ((maximalIdeal S ^ (n + 1) : Ideal S) ⧸
        (maximalIdeal S • ⊤ : Submodule S (maximalIdeal S ^ (n + 1) : Ideal S))) :=
  (Ideal.principalUnitGroupPowQuotientEquiv (ringJacobson_eq_maximalIdeal S).ge n).trans
    (Submodule.quotEquivOfEq _ _
      (by simpa only [pow_succ] using
        (Ideal.smul_top_eq_comap_mul (maximalIdeal S ^ (n + 1))
          (maximalIdeal S)).symm)).toMultiplicative

/-- Evaluates {name}`unitFiltrationGradedSuccEquivMaximalIdealGraded` on the class of {lean}`u` as
the class of $`(u : S) - 1`. -/
@[simp]
theorem unitFiltrationGradedSuccEquivMaximalIdealGraded_mk (n : ℕ)
    (u : unitFiltration S (n + 1)) :
    unitFiltrationGradedSuccEquivMaximalIdealGraded S n (QuotientGroup.mk u) =
      Multiplicative.ofAdd
        (Submodule.Quotient.mk ⟨((u : Sˣ) : S) - 1, mem_unitFiltration_iff.mp u.property⟩) :=
  (MulEquiv.trans_apply ..).trans <|
    (congrArg _ (Ideal.principalUnitGroupPowQuotientEquiv_mk ..)).trans <|
      congrArg Multiplicative.ofAdd
        (Submodule.quotEquivOfEq_mk _ _
          (by simpa only [pow_succ] using
            (Ideal.smul_top_eq_comap_mul (maximalIdeal S ^ (n + 1)) (maximalIdeal S)).symm) _)

/-- When the residue field has characteristic {lean}`p`, every element of a positive graded piece
$`U_{n+1} / U_{n+2}` satisfies $`x^p = 1`. -/
theorem unitFiltrationGraded_succ_pow_eq_one_of_charP (p : ℕ) [CharP (ResidueField S) p]
    (n : ℕ) (x : UnitFiltrationGraded S (n + 1)) :
    x ^ p = 1 := by
  let e := unitFiltrationGradedSuccEquivMaximalIdealGraded S n
  apply e.injective
  apply Multiplicative.toAdd.injective
  rw [map_pow, map_one, toAdd_pow, toAdd_one]
  have hp : (p : S) ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  induction (e x).toAdd using Submodule.Quotient.induction_on with
  | _ a =>
    rw [← Nat.cast_smul_eq_nsmul S, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hp Submodule.mem_top

/-- For the residue characteristic {lean}`p`, every positive graded piece $`U_{n+1} / U_{n+2}` of
the unit filtration is a {lean}`p`-group. No finiteness or DVR assumption is needed. -/
theorem isPGroup_unitFiltrationGraded_succ (p : ℕ) [CharP (ResidueField S) p] (n : ℕ) :
    IsPGroup p (UnitFiltrationGraded S (n + 1)) := by
  rw [isPGroup_iff_pow_pow_eq_one]
  exact fun x ↦ ⟨1, by rw [pow_one, unitFiltrationGraded_succ_pow_eq_one_of_charP S p n x]⟩

variable {S} in
/-- In residue characteristic zero, every positive graded piece $`U_{n+1} / U_{n+2}` of the unit
filtration is torsion-free. -/
theorem eq_one_of_pow_eq_one_unitFiltrationGraded_succ_of_charZero [CharZero (ResidueField S)]
    {n k : ℕ} (hk : k ≠ 0) {x : UnitFiltrationGraded S (n + 1)} (hx : x ^ k = 1) :
    x = 1 := by
  let e := unitFiltrationGradedSuccEquivMaximalIdealGraded S n
  have hkm : (k : S) • (e x).toAdd = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← toAdd_pow, ← map_pow, hx, map_one, toAdd_one]
  have hu : IsUnit (k : S) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_natCast]
    exact Nat.cast_ne_zero.mpr hk
  exact e.injective (Multiplicative.toAdd.injective
    (by rw [hu.smul_eq_zero.mp hkm, map_one, toAdd_one]))

end Graded

end TauCeti.IsLocalRing
