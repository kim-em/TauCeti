/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Different.Hilbert
public import TauCeti.NumberTheory.LocalField.Discriminant.Basic
public import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Squares
public import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.FieldTheory.Kummer.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramification of $`\mathbb{Q}_2(\sqrt{2})`

Adjoining a root of $`X^2 - 2` gives a totally ramified quadratic extension of $`\mathbb{Q}_2`. Its
root is a uniformizer, its residue field has two elements, and its different and discriminant
exponents are both three. The nonidentity automorphism sends $`\sqrt{2}` to $`-\sqrt{2}`, so its
displacement at the integral generator has valuation three. Consequently the lower ramification
groups are the whole Galois group through index two and trivial from index three.

This explicit filtration is useful for comparing lower numbering in the dyadic cyclotomic extension
with its quadratic subextension: the third lower group of $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is
trivial.

## Main definitions

* {forward}`TauCeti.DyadicSqrtTwo`: the local field $`\mathbb{Q}_2(\sqrt{2})`.
* {forward}`TauCeti.DyadicSqrtTwo.sqrtTwo`: its distinguished square root of two.
* {forward}`TauCeti.DyadicSqrtTwo.integerSqrtTwo`: the same generator in its ring of integers.

## Main results

* {forward}`TauCeti.DyadicSqrtTwo.sqrtTwo_sq` and {forward}`TauCeti.DyadicSqrtTwo.minpoly_sqrtTwo`:
  the generator equation and minimal polynomial.
* {forward}`TauCeti.DyadicSqrtTwo.adjoin_sqrtTwo_eq_top` and
  {forward}`TauCeti.DyadicSqrtTwo.adjoin_integerSqrtTwo_eq_top`: field and integral generation.
* {forward}`TauCeti.DyadicSqrtTwo.irreducible_integerSqrtTwo`: the generator is a uniformizer.
* {forward}`TauCeti.DyadicSqrtTwo.isEisensteinAt_X_sq_sub_two` and
  {forward}`TauCeti.DyadicSqrtTwo.isRoot_integerSqrtTwo`:
  the Eisenstein polynomial and its integral root.
* {forward}`TauCeti.DyadicSqrtTwo.finrank_eq_two`,
  {forward}`TauCeti.DyadicSqrtTwo.ramificationIndex_eq_two`,
  {forward}`TauCeti.DyadicSqrtTwo.absoluteRamificationIndex_eq_two`,
  {forward}`TauCeti.DyadicSqrtTwo.dyadicLevel_eq_two`,
  {forward}`TauCeti.DyadicSqrtTwo.inertiaDegree_eq_one`, and
  {forward}`TauCeti.DyadicSqrtTwo.natCard_residueField`: the degree, ramification, and residue
  invariants.
* {forward}`TauCeti.DyadicSqrtTwo.isTotallyRamified` and
  {forward}`TauCeti.DyadicSqrtTwo.not_isUnramified`: the ramification predicates.
* {forward}`TauCeti.DyadicSqrtTwo.apply_sqrtTwo_of_ne_one`,
  {forward}`TauCeti.DyadicSqrtTwo.addVal_smul_sub_integerSqrtTwo_of_ne_one`, and
  {forward}`TauCeti.DyadicSqrtTwo.lowerIndex_of_ne_one`: the nonidentity automorphism and its lower
  index.
* {forward}`TauCeti.DyadicSqrtTwo.lowerRamificationGroup_eq`: the complete lower filtration.
* {forward}`TauCeti.DyadicSqrtTwo.differentExponent_eq_three` and
  {forward}`TauCeti.DyadicSqrtTwo.discriminantExponent_eq_three`: both exponents are three.

## References

* J.-P. Serre, _Local Fields_, Chapter III, §6 and Chapter IV, §1.

## Formal sources

The construction is adapted from
{module -checked}`TauCeti.NumberTheory.LocalField.WorkedExamples.DyadicSqrt.Five.Basic` and
{module -checked}`TauCeti.NumberTheory.LocalField.WorkedExamples.NonGaloisCubic`.
-/

public section
noncomputable section

open Polynomial ValuativeRel IsLocalRing
open scoped IntermediateField

namespace TauCeti

/-- The local field $`\mathbb{Q}_2(\sqrt{2})`, obtained by adjoining a root of $`X^2 - 2` to
$`\mathbb{Q}_2`. -/
def DyadicSqrtTwo : Type := AdjoinRoot (X ^ 2 - C 2 : ℚ_[2][X])

namespace DyadicSqrtTwo

local instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ_[2][X])) :=
  ⟨by
    have h := X_pow_sub_C_irreducible_of_irreducible (R := ℤ_[2]) (K := ℚ_[2])
      PadicInt.irreducible_p two_ne_zero
    rw [map_natCast, Nat.cast_ofNat] at h
    exact h⟩

instance : Field DyadicSqrtTwo := inferInstanceAs (Field (AdjoinRoot (X ^ 2 - C 2 : ℚ_[2][X])))

instance : Algebra ℚ_[2] DyadicSqrtTwo :=
  inferInstanceAs (Algebra ℚ_[2] (AdjoinRoot (X ^ 2 - C 2 : ℚ_[2][X])))

private def powerBasis : PowerBasis ℚ_[2] DyadicSqrtTwo :=
  AdjoinRoot.powerBasis (Fact.out : Irreducible (X ^ 2 - C 2 : ℚ_[2][X])).ne_zero

instance : FiniteDimensional ℚ_[2] DyadicSqrtTwo := powerBasis.finite

instance : CharZero DyadicSqrtTwo :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[2] DyadicSqrtTwo).injective

instance : ValuativeRel DyadicSqrtTwo := algebraicExtensionValuativeRel ℚ_[2] DyadicSqrtTwo

instance : TopologicalSpace DyadicSqrtTwo :=
  algebraicExtensionNormedFieldTopology ℚ_[2] DyadicSqrtTwo

instance : ValuativeExtension ℚ_[2] DyadicSqrtTwo :=
  algebraicExtension_valuativeExtension ℚ_[2] DyadicSqrtTwo

instance : IsNonarchimedeanLocalField DyadicSqrtTwo :=
  finiteExtension_isNonarchimedeanLocalField ℚ_[2] DyadicSqrtTwo

/-- The square root $`\sqrt{2}` generating $`\mathbb{Q}_2(\sqrt{2})`, the class of {name}`X`. -/
def sqrtTwo : DyadicSqrtTwo := AdjoinRoot.root (X ^ 2 - C 2 : ℚ_[2][X])

/-- The defining equation of the generator $`\sqrt{2}`. -/
@[simp]
theorem sqrtTwo_sq : sqrtTwo ^ 2 = 2 :=
  (AdjoinRoot.root_X_pow_sub_C_pow 2 (2 : ℚ_[2])).trans (map_ofNat _ 2)

/-- The minimal polynomial of $`\sqrt{2}` over $`\mathbb{Q}_2` is $`X^2 - 2`. -/
@[simp]
theorem minpoly_sqrtTwo : minpoly ℚ_[2] sqrtTwo = X ^ 2 - C 2 := by
  exact (AdjoinRoot.minpoly_root
    (Fact.out : Irreducible (X ^ 2 - C 2 : ℚ_[2][X])).ne_zero).trans
    (by simp [leadingCoeff_X_pow_sub_C (by norm_num : 0 < (2 : ℕ))])

/-- $`\sqrt{2}` generates $`\mathbb{Q}_2(\sqrt{2})` as a field extension of $`\mathbb{Q}_2`. -/
theorem adjoin_sqrtTwo_eq_top : ℚ_[2]⟮sqrtTwo⟯ = ⊤ :=
  IntermediateField.adjoin_root_eq_top _

/-- The degree of $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is two. -/
@[simp]
theorem finrank_eq_two : Module.finrank ℚ_[2] DyadicSqrtTwo = 2 := by
  rw [powerBasis.finrank, powerBasis, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]

instance : Algebra.IsQuadraticExtension ℚ_[2] DyadicSqrtTwo := ⟨finrank_eq_two⟩

-- A direct instance: with the separable-closure instances in scope, searching for
-- `IsGalois` through `Algebra.IsSeparable` exceeds the typeclass heartbeat budget.
instance : IsGalois ℚ_[2] DyadicSqrtTwo :=
  have : Algebra.IsSeparable ℚ_[2] DyadicSqrtTwo := Algebra.IsSeparable.of_integral _ _
  Algebra.IsQuadraticExtension.isGalois _ _

private theorem integral_sqrtTwo : IsIntegral 𝒪[ℚ_[2]] sqrtTwo :=
  ⟨X ^ 2 - C 2, by monicity!, by simp [map_ofNat]⟩

/-- $`\sqrt{2}`, viewed as an element of the ring of integers. -/
def integerSqrtTwo : 𝒪[DyadicSqrtTwo] :=
  ⟨sqrtTwo, (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation ℚ_[2])) _).1 integral_sqrtTwo⟩

@[simp]
theorem coe_integerSqrtTwo : (integerSqrtTwo : DyadicSqrtTwo) = sqrtTwo := (rfl)

/-- The integer-ring inclusion sends $`2` to $`2` in $`\mathbb{Q}_2(\sqrt{2})`. -/
@[simp]
theorem coe_ofNat_two : ((2 : 𝒪[DyadicSqrtTwo]) : DyadicSqrtTwo) = 2 :=
  map_ofNat (Subring.subtype 𝒪[DyadicSqrtTwo]) 2

/-- The integer generator $`\sqrt{2}` is a root of $`X^2 - 2` over $`\mathcal{O}[\mathbb{Q}_2]`. -/
theorem isRoot_integerSqrtTwo :
    ((X ^ 2 - C 2 : 𝒪[ℚ_[2]][X]).map
      (algebraMap 𝒪[ℚ_[2]] 𝒪[DyadicSqrtTwo])).IsRoot integerSqrtTwo := by
  apply Subtype.ext
  simp [map_ofNat]

/-- The polynomial $`X^2 - 2` is Eisenstein over the integer ring of $`\mathbb{Q}_2`. -/
theorem isEisensteinAt_X_sq_sub_two :
    (X ^ 2 - C 2 : 𝒪[ℚ_[2]][X]).IsEisensteinAt 𝓂[ℚ_[2]] :=
  isEisensteinAt_X_pow_sub_C_of_irreducible (Padic.irreducible_natCast_self 2) (by decide)

/-- $`\sqrt{2}` is a uniformizer of the integer ring of $`\mathbb{Q}_2(\sqrt{2})`. -/
theorem irreducible_integerSqrtTwo : Irreducible integerSqrtTwo :=
  irreducible_of_eisenstein_adjoin_eq_top _ isEisensteinAt_X_sq_sub_two _ isRoot_integerSqrtTwo
    adjoin_sqrtTwo_eq_top

/-- The ramification index of $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is two. -/
@[simp]
theorem ramificationIndex_eq_two : ramificationIndex ℚ_[2] DyadicSqrtTwo = 2 := by
  simpa using ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top
    _ isEisensteinAt_X_sq_sub_two _ isRoot_integerSqrtTwo adjoin_sqrtTwo_eq_top

/-- The absolute ramification index of $`\mathbb{Q}_2(\sqrt{2})` is two. -/
@[simp high] -- Compute the index before the general valuation comparison changes its form.
theorem absoluteRamificationIndex_eq_two : absoluteRamificationIndex DyadicSqrtTwo 2 = 2 := by
  rw [absoluteRamificationIndex_tower ℚ_[2] 2 DyadicSqrtTwo, ramificationIndex_eq_two,
    absoluteRamificationIndex_padic, mul_one]

/-- The normalized valuation $`v_K(2)` of $`2` in $`K = \mathbb{Q}_2(\sqrt{2})` is the absolute
ramification index $`2`. -/
theorem dyadicLevel_eq_two (h2 : (2 : DyadicSqrtTwo) ≠ 0) :
    dyadicLevel DyadicSqrtTwo h2 = 2 := by
  rw [dyadicLevel_def]
  exact (absoluteRamificationIndex_eq_natCastValuation (K := DyadicSqrtTwo) (p := 2)).symm.trans
    absoluteRamificationIndex_eq_two

/-- The residue degree of $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is one. -/
@[simp]
theorem inertiaDegree_eq_one : inertiaDegree ℚ_[2] DyadicSqrtTwo = 1 :=
  inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top _ isEisensteinAt_X_sq_sub_two _
    isRoot_integerSqrtTwo
    adjoin_sqrtTwo_eq_top

/-- $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is totally ramified. -/
theorem isTotallyRamified : IsTotallyRamified ℚ_[2] DyadicSqrtTwo :=
  (isTotallyRamified_iff_inertiaDegree_eq_one _ _).2 inertiaDegree_eq_one

/-- The residue field of $`\mathbb{Q}_2(\sqrt{2})` has two elements. -/
@[simp high]
theorem natCard_residueField : Nat.card 𝓀[DyadicSqrtTwo] = 2 := by
  rw [TauCeti.natCard_residueField (K := ℚ_[2]), inertiaDegree_eq_one,
    Padic.natCard_residueField, pow_one]

/-- The extension $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is ramified. -/
theorem not_isUnramified : ¬IsUnramified ℚ_[2] DyadicSqrtTwo := by
  rw [isUnramified_iff_ramificationIndex_eq_one, ramificationIndex_eq_two]
  norm_num

/-- The ring of integers is $`\mathcal{O}[\mathbb{Q}_2][\sqrt{2}]`. -/
theorem adjoin_integerSqrtTwo_eq_top : Algebra.adjoin 𝒪[ℚ_[2]] {integerSqrtTwo} = ⊤ :=
  algebra_adjoin_eq_top_of_eisenstein_adjoin_eq_top
    isEisensteinAt_X_sq_sub_two isRoot_integerSqrtTwo adjoin_sqrtTwo_eq_top

/-- Every nonidentity automorphism sends $`\sqrt{2}` to $`-\sqrt{2}`. -/
@[simp]
theorem apply_sqrtTwo_of_ne_one {σ : DyadicSqrtTwo ≃ₐ[ℚ_[2]] DyadicSqrtTwo} (hσ : σ ≠ 1) :
    σ sqrtTwo = -sqrtTwo := by
  refine (AlgEquiv.apply_eq_or_eq_neg_of_sq_eq σ
    (c := (2 : ℚ_[2])) (by simpa only [map_ofNat] using sqrtTwo_sq)).resolve_left fun h ↦ hσ ?_
  exact AlgEquiv.coe_toAlgHom_injective (AdjoinRoot.algHom_ext h)

/-- The displacement of any nonidentity automorphism at the integral generator has valuation
three: $`v(-\sqrt{2} - \sqrt{2}) = v(2) + v(\sqrt{2}) = 2 + 1`. -/
@[simp]
theorem addVal_smul_sub_integerSqrtTwo_of_ne_one
    {σ : DyadicSqrtTwo ≃ₐ[ℚ_[2]] DyadicSqrtTwo} (hσ : σ ≠ 1) :
    IsDiscreteValuationRing.addVal 𝒪[DyadicSqrtTwo]
      (σ • integerSqrtTwo - integerSqrtTwo) = 3 := by
  have h : σ • integerSqrtTwo - integerSqrtTwo = -(2 * integerSqrtTwo) := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing, coe_integerSqrtTwo,
      apply_sqrtTwo_of_ne_one hσ, Subring.coe_neg, Subring.coe_mul, coe_ofNat_two]
    ring
  have htwo : (2 : 𝒪[DyadicSqrtTwo]) = algebraMap 𝒪[ℚ_[2]] 𝒪[DyadicSqrtTwo] 2 :=
    (map_ofNat _ 2).symm
  rw [h, AddValuation.map_neg, IsDiscreteValuationRing.addVal_mul, htwo,
    addVal_algebraMap, ← Nat.cast_ofNat (R := 𝒪[ℚ_[2]]),
    IsDiscreteValuationRing.addVal_uniformizer (Padic.irreducible_natCast_self 2),
    ramificationIndex_eq_two,
    IsDiscreteValuationRing.addVal_uniformizer irreducible_integerSqrtTwo]
  norm_num

/-- Every nonidentity automorphism has lower index three. -/
@[simp]
theorem lowerIndex_of_ne_one {σ : DyadicSqrtTwo ≃ₐ[ℚ_[2]] DyadicSqrtTwo} (hσ : σ ≠ 1) :
    TauCeti.IsLocalRing.lowerIndex 𝒪[DyadicSqrtTwo] σ = 3 := by
  rw [TauCeti.IsLocalRing.lowerIndex_eq_addVal_of_adjoin_singleton_eq_top
    adjoin_integerSqrtTwo_eq_top, addVal_smul_sub_integerSqrtTwo_of_ne_one hσ]

/-- The lower ramification groups are the whole Galois group through index two and trivial
from index three, including the negative-index convention. -/
@[simp]
theorem lowerRamificationGroup_eq (i : ℤ) :
    LocalFieldsRamification.lowerRamificationGroup ℚ_[2] DyadicSqrtTwo i =
      if i ≤ 2 then ⊤ else ⊥ := by
  classical
  ext σ
  rw [LocalFieldsRamification.mem_lowerRamificationGroup_iff_le_lowerIndex]
  by_cases hσ : σ = 1
  · subst σ
    simp
  · rw [lowerIndex_of_ne_one hσ]
    split_ifs with hi
    · simp only [Subgroup.mem_top, iff_true]
      norm_cast
      omega
    · simp only [Subgroup.mem_bot, hσ, iff_false, not_le]
      norm_cast
      omega

/-- The different exponent of $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is three. -/
@[simp]
theorem differentExponent_eq_three : differentExponent ℚ_[2] DyadicSqrtTwo = 3 := by
  have h := differentExponent_eq_of_lowerRamificationGroup_eq_at_zero_eq_bot
    ℚ_[2] DyadicSqrtTwo (t := 2) (by simp) (by simp)
  rw [LocalFieldsRamification.natCard_lowerRamificationGroup_zero,
    ramificationIndex_eq_two] at h
  exact h

/-- The local discriminant exponent of $`\mathbb{Q}_2(\sqrt{2})/\mathbb{Q}_2` is three. -/
@[simp]
theorem discriminantExponent_eq_three : discriminantExponent ℚ_[2] DyadicSqrtTwo = 3 := by
  rw [discriminantExponent_eq_inertiaDegree_mul_differentExponent, inertiaDegree_eq_one,
    differentExponent_eq_three, one_mul]

end DyadicSqrtTwo

end TauCeti
