/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
public import TauCeti.Algebra.Module.ZLattice.RootLattice
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.ConstantTerm
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The theta series of A₂

The root lattice {forward_lean (ns := TauCeti.IntegralLattice)}`A₂ = typeARootLattice 2` has rank
$`2`, level $`3`, and signed discriminant $`-3`. Through the general-level Hecke–Schoeneberg
theorem, the theta series of its real model bundles as a weight-one modular form
{forward (full := TauCeti.IntegralLattice.thetaFormRealModelTypeARootLatticeTwo)}`thetaFormRealModelTypeARootLatticeTwo`
on $`\Gamma_1(3)` lying in the character space $`M_1(\Gamma_0(3), \chi_{-3})` for the primitive
Kronecker character $`\chi_{-3} = (-3 / \cdot)`, with level, signed discriminant, and unique
nebentypus computed directly from the lattice.

Both this theta form and six times the normalized weight-one Eisenstein series for $`\chi_{-3}` are
weight-one modular forms on $`\Gamma_1(3)`. The index of $`\Gamma_1(3)` in
$`\operatorname{SL}(2, \mathbb{Z})` is eight, so the Sturm bound ($`\lfloor8 / 12\rfloor = 0`)
identifies them in $`M_1(\Gamma_1(3))` — and hence in $`M_1(\Gamma_0(3), \chi_{-3})` — from their
common constant coefficient one. Thus the number of vectors of rational norm $`2m` in $`A_2` is
$`6 \sum_{d \mid m} \chi_{-3}(d)` for every positive $`m`; in particular, its kissing number is six.
The norm-two count and kissing number for all ranks are provided by
{name (scope := "TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots")}`TauCeti.IntegralLattice.representationNumber_typeARootLattice_two`
and
{name (scope := "TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Roots")}`TauCeti.IntegralLattice.kissingNumber_typeARootLattice`
in the root-lattice API.

## Main definitions

* {forward}`TauCeti.IntegralLattice.thetaFormRealModelTypeARootLatticeTwo`: the theta series of the
  real model of $`A_2`, bundled as a weight-one modular form on $`\Gamma_1(3)`.

## Main statements

* {forward}`TauCeti.IntegralLattice.nebentypus_realModel_typeARootLattice_two_intCast`,
  {forward}`TauCeti.IntegralLattice.isPrimitive_nebentypus_realModel_typeARootLattice_two`: the
  nebentypus of the real model of $`A_2` is the primitive Kronecker character $`(-3 / \cdot)` modulo
  $`3`.
* {forward}`TauCeti.IntegralLattice.thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace`,
  {forward}`TauCeti.IntegralLattice.thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace_iff`:
  $`\Theta_{A_2}` lies in $`M_1(\Gamma_0(3), \chi_{-3})` ({name}`TauCeti.modFormCharSpace` for
  $`\chi_{-3}` at modulus $`3`), and $`\chi_{-3}` is its unique nebentypus.
* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_typeARootLattice_two_slash_of_mem_Gamma0`:
  $`\Theta_{A_2} \mid[1] A = (-3 / A 1 1) \cdot \Theta_{A_2}` for every $`A \in \Gamma_0(3)`.
* {forward}`TauCeti.IntegralLattice.thetaFormRealModelTypeARootLatticeTwo_eq_smul_normalizedCharE1MF`,
  {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_typeARootLattice_two`: equality of
  $`\Theta_{A_2}` with six times the normalized weight-one Eisenstein series of character
  $`\chi_{-3}`, as modular forms and as functions on $`\mathbb{H}`.
* {forward}`TauCeti.IntegralLattice.thetaSeries_realModel_typeARootLattice_two_eq_tsum`: the
  convergent expansion $`\Theta_{A_2}(\tau) = 1 + 6 \sum_{m \ge 1} (\sum_{d \mid m} (-3 / d)) q^m`.
* {forward}`TauCeti.IntegralLattice.representationNumber_typeARootLattice_two_mul`:
  $`r_{A_2}(2m) = 6 \sum_{d \mid m} (-3 / d)` for $`m \ne 0`.

## References

* W. Ebeling, _Lattices and Codes_, third edition, Chapter 3.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 2, §2.3.
-/

public noncomputable section

open Complex ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti.IntegralLattice

local instance : NeZero (-3 : ℤ).natAbs := ⟨by decide⟩

local notation "χ₋₃" => kroneckerChar ℂ (-3) (by decide) (by decide)

private theorem a2_character_parity :
    (1 : DirichletCharacter ℂ 1) (-1) * χ₋₃ (-1) = -1 := by
  rw [DirichletCharacter.modOne_eq_one', one_mul, kroneckerChar_neg_one]
  norm_num

private theorem a2_character_primitive : χ₋₃.IsPrimitive :=
  conductor_kroneckerChar_eq_natAbs_of_prime _ _ (by decide)

/-- The nebentypus of the real model of $`A_2` is the Kronecker character $`(-3 / \cdot)` modulo
$`3`: its value at every integer {lean}`a` is $`(-3 / a)`. -/
@[simp]
theorem nebentypus_realModel_typeARootLattice_two_intCast (R : Type*) [CommRing R] [NeZero (2 : R)]
    (a : ℤ) :
    ((isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr
      (isEven_typeARootLattice 2)).nebentypus R (by simp [finrank_carrier]) a =
      kroneckerSym (-3) a := by
  by_cases ha : IsCoprime a (ZLattice.level
    ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)))
  · rw [ZLattice.IsEven.nebentypus_intCast _ _ ha, signedDiscr_realModel_typeARootLattice_two]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm]),
      kroneckerSym_eq_zero_iff.mpr, Int.cast_zero]
    rw [level_realModel_typeARootLattice_two, Nat.cast_ofNat] at ha
    rwa [Ne, ← Int.isCoprime_iff_gcd_eq_one, IsCoprime.neg_left_iff, isCoprime_comm]

/-- The nebentypus of the real model of $`A_2` is primitive: its conductor $`3` is the level. -/
theorem isPrimitive_nebentypus_realModel_typeARootLattice_two (R : Type*) [CommRing R]
    [NeZero (2 : R)] :
    (((isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr
      (isEven_typeARootLattice 2)).nebentypus R (by simp [finrank_carrier])).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, ZLattice.IsEven.conductor_nebentypus,
    conductor_kroneckerChar_signedDiscr_realModel_typeARootLattice_two,
    level_realModel_typeARootLattice_two]

/-- The theta series of the real model of the root lattice $`A_2`, bundled as a weight-one modular
form on $`\Gamma_1(3)` via {name}`ZLattice.thetaFormOfLevel` and
{name}`level_realModel_typeARootLattice_two`. -/
def thetaFormRealModelTypeARootLatticeTwo :
    ModularForm ((CongruenceSubgroup.Gamma1 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 1 :=
  (ZLattice.thetaFormOfLevel
    ((isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr (isEven_typeARootLattice 2))
    (k := 1) (by simp [RealModelSpace.finrank_eq, finrank_carrier])).mcast rfl
    (by rw [level_realModel_typeARootLattice_two])

/-- The underlying function of the bundled $`A_2` theta form is the lattice theta series. -/
@[simp]
theorem coe_thetaFormRealModelTypeARootLatticeTwo :
    ⇑thetaFormRealModelTypeARootLatticeTwo =
      ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) := by
  dsimp only [thetaFormRealModelTypeARootLatticeTwo, ModularForm.coe_mcast]
  exact ZLattice.coe_thetaFormOfLevel _ _

/-- The bundled $`A_2` theta form is nonzero. -/
@[simp]
theorem thetaFormRealModelTypeARootLatticeTwo_ne_zero :
    thetaFormRealModelTypeARootLatticeTwo ≠ 0 :=
  ZLattice.ne_zero_of_coe_eq_thetaSeries _ coe_thetaFormRealModelTypeARootLatticeTwo

/-- *Modularity of $`\Theta_{A_2}` with character $`\chi_{-3}`*: the bundled $`A_2` theta form lies
in $`M_1(\Gamma_0(3), \chi_{-3})`, proved directly from the lattice invariants
$`\operatorname{level}(A_2) = 3` and $`\operatorname{signedDiscr}(A_2) = -3`. -/
theorem thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace :
    thetaFormRealModelTypeARootLatticeTwo ∈
      TauCeti.modFormCharSpace 1
        (MulChar.equivToUnitHom (χ₋₃.changeLevel (by decide))) :=
  ZLattice.mcast_thetaFormOfLevel_mem_modFormCharSpace _ _
    level_realModel_typeARootLattice_two fun _ ha ↦ by
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ ha, kroneckerChar_intCast,
        signedDiscr_realModel_typeARootLattice_two]

/-- $`\chi_{-3}` (at modulus $`3`) is the unique character in {name}`TauCeti.modFormCharSpace` for
the bundled $`A_2` theta form. -/
theorem thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace_iff
    (χ : (ZMod 3)ˣ →* ℂˣ) :
    thetaFormRealModelTypeARootLatticeTwo ∈ TauCeti.modFormCharSpace 1 χ ↔
      χ = MulChar.equivToUnitHom (χ₋₃.changeLevel (by decide)) :=
  ⟨fun h ↦ TauCeti.eq_of_mem_modFormCharSpace_of_ne_zero h
    thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace
    thetaFormRealModelTypeARootLatticeTwo_ne_zero,
    fun h ↦ h ▸ thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace⟩

/-- Under every matrix $`A \in \Gamma_0(3)`, the theta series of the real model of $`A_2` transforms
in weight one by the Kronecker symbol $`(-3 / d)` of its lower-right entry $`d`, i.e. {lean}`A 1 1`.
-/
theorem thetaSeries_realModel_typeARootLattice_two_slash_of_mem_Gamma0 {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 3) :
    ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2))
        ∣[(1 : ℤ)] A =
      (kroneckerSym (-3) (A 1 1) : ℂ) •
        ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) := by
  have hL : ZLattice.IsEven ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) :=
    (isEven_realModel_iff _ (isPosDef_typeARootLattice 2)).mpr (isEven_typeARootLattice 2)
  have hA' : A ∈ CongruenceSubgroup.Gamma0
      (ZLattice.level ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2))) := by
    rwa [level_realModel_typeARootLattice_two]
  simpa only [Nat.cast_one, signedDiscr_realModel_typeARootLattice_two] using
    hL.thetaSeries_slash_eq_kroneckerSym_smul_of_mem_Gamma0
      (k := 1) (by simp [RealModelSpace.finrank_eq, finrank_carrier]) hA'

private theorem a2_eisenstein_constant :
    (qExpansion 1 (EisensteinSeries.normalizedCharE1MF
      (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide))).coeff 0 = 1 / 6 := by
  rw [EisensteinSeries.qExpansion_normalizedCharE1MF_coeff_zero _ _ _
    a2_character_parity a2_character_primitive]
  rw [DirichletCharacter.generalizedBernoulli_one_kroneckerChar_neg_three]
  norm_num

private theorem a2_eisenstein_coeff {m : ℕ} (hm : m ≠ 0) :
    (qExpansion 1 (EisensteinSeries.normalizedCharE1MF
      (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide))).coeff m =
      ∑ d ∈ m.divisors, (kroneckerSym (-3) d : ℂ) := by
  rw [EisensteinSeries.qExpansion_normalizedCharE1MF_coeff _ _ _
    a2_character_parity a2_character_primitive hm, DirichletCharacter.twistedDivisorSum_apply]
  simp only [DirichletCharacter.modOne_eq_one', one_mul, pow_zero, mul_one,
    kroneckerChar_natCast]

private theorem a2_six_eisenstein_coeff (m : ℕ) :
    (qExpansion 1 ⇑((6 : ℂ) • EisensteinSeries.normalizedCharE1MF
      (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide))).coeff m =
      6 * (qExpansion 1 (EisensteinSeries.normalizedCharE1MF
        (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide))).coeff m := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3), PowerSeries.coeff_smul, smul_eq_mul]

/-- As weight-one modular forms on $`\Gamma_1(3)` (and hence in $`M_1(\Gamma_0(3), \chi_{-3})`), the
theta form of the real model of $`A_2` equals six times the normalized weight-one Eisenstein series
of character $`(-3 / \cdot)` with first coefficient one. -/
theorem thetaFormRealModelTypeARootLatticeTwo_eq_smul_normalizedCharE1MF :
    thetaFormRealModelTypeARootLatticeTwo =
      (6 : ℂ) • EisensteinSeries.normalizedCharE1MF
        (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide) := by
  have hindex : (CongruenceSubgroup.Gamma1 3).index = 8 := by
    rw [CongruenceSubgroup.Gamma1_index,
      CongruenceSubgroup.Gamma0_prime_index 3 Nat.prime_three, Nat.card_eq_fintype_card]
    decide
  rw [← sub_eq_zero]
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1, hindex]
  norm_num only [Int.cast_ofNat, one_mul, Int.toNat_natCast, Nat.reduceDiv]
  apply lt_of_lt_of_le (by norm_num : (0 : ℕ∞) < 1)
  apply PowerSeries.nat_le_order
  intro i hi
  have hi0 : i = 0 := by omega
  subst i
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3), map_sub,
    a2_six_eisenstein_coeff, coe_thetaFormRealModelTypeARootLatticeTwo,
    ZLattice.IsEven.qExpansion_thetaSeries_coeff_zero
      ((isEven_realModel_iff _ _).mpr (isEven_typeARootLattice 2)),
    a2_eisenstein_constant]
  norm_num

/-- The theta series of the real model of $`A_2` is six times the normalized weight-one
Eisenstein series of character $`(-3 / \cdot)` with first coefficient one, giving constant
coefficient one. -/
theorem thetaSeries_realModel_typeARootLattice_two :
    ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) =
      ⇑((6 : ℂ) • EisensteinSeries.normalizedCharE1MF
        (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide)) := by
  rw [← coe_thetaFormRealModelTypeARootLatticeTwo,
    thetaFormRealModelTypeARootLatticeTwo_eq_smul_normalizedCharE1MF]

/-- The classical expansion
$`\Theta_{A_2}(\tau) = 1 + 6 \sum_{m \ge 1} (\sum_{d \mid m} (-3 / d)) q^m`, where
$`q = \exp(2 \pi i \tau)`. -/
theorem thetaSeries_realModel_typeARootLattice_two_eq_tsum (τ : ℍ) :
    ZLattice.thetaSeries ((typeARootLattice 2).realModel (isPosDef_typeARootLattice 2)) τ =
      1 + 6 * ∑' m : ℕ, (∑ d ∈ (m + 1).divisors, (kroneckerSym (-3) d : ℂ)) *
        Function.Periodic.qParam 1 τ ^ (m + 1) := by
  let E := EisensteinSeries.normalizedCharE1MF
    (1 : DirichletCharacter ℂ 1) χ₋₃ (N := 3) (by decide)
  have hs := ModularForm.hasSum_qExpansion E one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3) τ
  have ht := hs.summable.sum_add_tsum_nat_add 1
  rw [hs.tsum_eq] at ht
  simp only [Finset.sum_range_one, pow_zero, mul_one] at ht
  have hcoeff (m : ℕ) : (qExpansion 1 E).coeff (m + 1) =
      ∑ d ∈ (m + 1).divisors, (kroneckerSym (-3) d : ℂ) :=
    a2_eisenstein_coeff (by omega)
  simp_rw [hcoeff] at ht
  rw [a2_eisenstein_constant] at ht
  rw [thetaSeries_realModel_typeARootLattice_two]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination -6 * ht

/-- The number of vectors of norm $`2m` in $`A_2` is six times the divisor sum of the Kronecker
character $`(-3 / \cdot)`, for every positive {lean}`m`. -/
theorem representationNumber_typeARootLattice_two_mul {m : ℕ} (hm : m ≠ 0) :
    ((typeARootLattice 2).representationNumber (2 * m) : ℤ) =
      6 * ∑ d ∈ m.divisors, kroneckerSym (-3) d := by
  have hcoeff := (isEven_typeARootLattice 2).qExpansion_thetaSeries_realModel_coeff
    (isPosDef_typeARootLattice 2) m
  rw [thetaSeries_realModel_typeARootLattice_two, a2_six_eisenstein_coeff,
    a2_eisenstein_coeff hm] at hcoeff
  exact_mod_cast hcoeff.symm

end TauCeti.IntegralLattice
