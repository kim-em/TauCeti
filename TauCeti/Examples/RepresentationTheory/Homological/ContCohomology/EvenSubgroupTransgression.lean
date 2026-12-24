/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.TrivialAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Character
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Cyclic
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: prescribed restriction to $`2\mathbb{Z} \subset \mathbb{Z}` and the transgression

A Check of lifting through a finite central isogeny with prescribed restriction, in rank one with
$`q` trivial: $`G = \mathbb{Z}`, $`N = 2\mathbb{Z}` and $`\rho_N(2) = -1`. A lift of $`q`
restricting to $`\rho_N` on $`N` is a homomorphism $`\rho' : \mathbb{Z} \to D` with
$`\rho'(1)^2 = -1`. It exists for $`D = \mu_4` and not for $`D = \mu_2`, and correspondingly the
transgression of $`\chi = \rho_N` vanishes for $`\mu_4` and not for $`\mu_2`.

The cyclic groups are written additively, $`\mu_4 \cong \mathbb{Z}/4` and
$`\mu_2 \cong \mathbb{Z}/2` with $`-1` corresponding to $`2` and to $`1`, and $`\mathbb{Z}` acts
trivially. So $`\chi` is the character $`2k \mapsto 2k` of $`2\mathbb{Z}` into $`\mathbb{Z}/4`, the
restriction of reduction modulo $`4`, and the character $`2k \mapsto k` into $`\mathbb{Z}/2`. By the
character criterion
{name}`TauCeti.ContCohomology.discreteTransgression_eq_zero_iff_exists_extension`, the transgression
$`tg(\chi) \in H^2(\mathbb{Z} / 2\mathbb{Z}, D)` vanishes exactly when $`\chi` extends to
$`\mathbb{Z}`: reduction modulo $`4` extends the first, while every homomorphism
$`\mathbb{Z} \to \mathbb{Z}/2` kills $`2`.

Correspondingly $`tg(\chi)` is the class of $`-1` in
$`H^2(\mathbb{Z} / 2\mathbb{Z}, D) \simeq D / D^2`
({name}`TauCeti.ContCohomology.explicitH2CyclicEquiv`): by
{name}`TauCeti.ContCohomology.explicitH2CyclicEquiv_discreteTransgression_of_smul_eq_self` it is the
class of $`\chi(2)^{-1} = (-1)^{-1} = -1`, written $`-\chi(2)` additively. It is the class of $`2`
in $`(\mathbb{Z}/4) / 2 (\mathbb{Z}/4)`, which is zero, and of $`1` in $`\mathbb{Z}/2`, which is
not.

## Main results

* {forward}`TauCeti.Examples.EvenSubgroupTransgression.discreteTransgression_classZModFour`: the
  transgression of $`\chi` with values in $`\mu_4 \cong \mathbb{Z}/4` vanishes.
* {forward}`TauCeti.Examples.EvenSubgroupTransgression.discreteTransgression_classZModTwo_ne_zero`:
  the transgression of $`\chi` with values in $`\mu_2 \cong \mathbb{Z}/2` does not vanish.
* {forward}`TauCeti.Examples.EvenSubgroupTransgression.not_exists_extension_charZModTwo`: no
  homomorphism $`\mathbb{Z} \to \mathbb{Z}/2` restricts to $`\chi`, that is, no
  $`\rho' : \mathbb{Z} \to \mu_2` has $`\rho'(1)^2 = -1`.
* {forward (full := TauCeti.Examples.EvenSubgroupTransgression.explicitH2CyclicEquiv_discreteTransgression_classZModFour)}`explicitH2CyclicEquiv_discreteTransgression_classZModFour`
  and
  {forward (full := TauCeti.Examples.EvenSubgroupTransgression.explicitH2CyclicEquiv_discreteTransgression_classZModTwo)}`explicitH2CyclicEquiv_discreteTransgression_classZModTwo`
  (in the namespace TauCeti.Examples.EvenSubgroupTransgression): $`tg(\chi)` is the class of $`-1`
  in $`D / D^2`.
-/

public section

noncomputable section

open Multiplicative TauCeti.ContCohomology

namespace TauCeti.Examples.EvenSubgroupTransgression

/-- The subgroup $`2\mathbb{Z}` of $`\mathbb{Z}`, written multiplicatively. -/
abbrev evenSubgroup : Subgroup (Multiplicative ℤ) :=
  Subgroup.zpowers (ofAdd 2)

theorem two_dvd_toAdd (n : evenSubgroup) : (2 : ℤ) ∣ toAdd (n : Multiplicative ℤ) := by
  obtain ⟨_, k, rfl⟩ := n
  exact ⟨k, by simp [mul_comm]⟩

/-- The generator $`2` of $`2\mathbb{Z}`. -/
abbrev two : evenSubgroup :=
  ⟨ofAdd 2, Subgroup.mem_zpowers _⟩

/-! ### $`D = \mu_4 \cong \mathbb{Z}/4` -/

/-- The trivial action of $`\mathbb{Z}` on $`\mathbb{Z}/4`. -/
local instance trivialActionZModFour : DistribMulAction (Multiplicative ℤ) (ZMod 4) :=
  trivialZModAction 4 _

/-- The trivial action of $`\mathbb{Z}` on $`\mathbb{Z}/4` is continuous for the discrete
topologies. -/
local instance continuousSMulZModFour : ContinuousSMul (Multiplicative ℤ) (ZMod 4) :=
  ⟨continuous_of_discreteTopology⟩

theorem smul_eq_self_zModFour (g : Multiplicative ℤ) (m : ZMod 4) : g • m = m := rfl

/-- Reduction modulo $`4`, $`\mathbb{Z} \to \mathbb{Z}/4`. -/
def reduceFour : Multiplicative ℤ →* Multiplicative (ZMod 4) :=
  (Int.castAddHom (ZMod 4)).toMultiplicative

@[simp]
theorem reduceFour_apply (n : Multiplicative ℤ) : reduceFour n = ofAdd ((toAdd n : ℤ) : ZMod 4) :=
  (rfl)

/-- The character $`\chi : 2\mathbb{Z} \to \mu_4 \cong \mathbb{Z}/4`, $`2k \mapsto 2k`, with
$`\chi(2) = 2`, the element corresponding to $`-1 \in \mu_4`. -/
def charZModFour : evenSubgroup →ₜ* Multiplicative (ZMod 4) where
  toMonoidHom := reduceFour.comp evenSubgroup.subtype
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem charZModFour_apply (n : evenSubgroup) : charZModFour n = reduceFour n :=
  (rfl)

theorem charZModFour_two : charZModFour two = ofAdd 2 := by
  simp

/-- The class of {name}`charZModFour` in $`H^1(2\mathbb{Z}, \mathbb{Z}/4)`, invariant under
conjugation by $`\mathbb{Z}`. -/
def classZModFour : H1ConjInvariants (Multiplicative ℤ) (ZMod 4) evenSubgroup :=
  ⟨(H1EquivOfSmulEqSelf (fun (n : evenSubgroup) (m : ZMod 4) ↦ smul_eq_self_zModFour n m)).symm
      (Additive.ofMul charZModFour),
    mem_H1ConjInvariants_of_smul_eq_self_of_le_center smul_eq_self_zModFour
      (le_top.trans_eq CommGroup.center_eq_top.symm) _⟩

/-- *For $`D = \mu_4` the transgression of $`\chi` vanishes*: reduction modulo $`4` extends $`\chi`,
that is, $`\rho'(1) = i` has $`\rho'(1)^2 = -1`. -/
theorem discreteTransgression_classZModFour :
    discreteTransgression (Multiplicative ℤ) (ZMod 4) evenSubgroup classZModFour = 0 := by
  rw [discreteTransgression_eq_zero_iff_exists_extension smul_eq_self_zModFour]
  exact ⟨reduceFour, fun n ↦ by simp [classZModFour]⟩

/-! ### $`D = \mu_2 \cong \mathbb{Z}/2` -/

/-- The trivial action of $`\mathbb{Z}` on $`\mathbb{Z}/2`. -/
local instance trivialActionZModTwo : DistribMulAction (Multiplicative ℤ) (ZMod 2) :=
  trivialZModAction 2 _

/-- The trivial action of $`\mathbb{Z}` on $`\mathbb{Z}/2` is continuous for the discrete
topologies. -/
local instance continuousSMulZModTwo : ContinuousSMul (Multiplicative ℤ) (ZMod 2) :=
  ⟨continuous_of_discreteTopology⟩

theorem smul_eq_self_zModTwo (g : Multiplicative ℤ) (m : ZMod 2) : g • m = m := rfl

/-- The character $`\chi : 2\mathbb{Z} \to \mu_2 \cong \mathbb{Z}/2`, $`2k \mapsto k`, with
$`\chi(2) = 1`, the element corresponding to $`-1 \in \mu_2`. -/
def charZModTwo : evenSubgroup →ₜ* Multiplicative (ZMod 2) where
  toFun n := ofAdd (((toAdd (n : Multiplicative ℤ) / 2 : ℤ)) : ZMod 2)
  map_one' := by simp
  map_mul' n n' := by
    simp only [Subgroup.coe_mul, toAdd_mul, ← ofAdd_add, Int.add_ediv_of_dvd_left (two_dvd_toAdd n),
      Int.cast_add]
  continuous_toFun := continuous_of_discreteTopology

@[simp]
theorem charZModTwo_apply (n : evenSubgroup) :
    charZModTwo n = ofAdd ((toAdd (n : Multiplicative ℤ) / 2 : ℤ) : ZMod 2) :=
  (rfl)

theorem charZModTwo_two : charZModTwo two = ofAdd 1 := by
  simp

/-- The class of {name}`charZModTwo` in $`H^1(2\mathbb{Z}, \mathbb{Z}/2)`, invariant under
conjugation by $`\mathbb{Z}`. -/
def classZModTwo : H1ConjInvariants (Multiplicative ℤ) (ZMod 2) evenSubgroup :=
  ⟨(H1EquivOfSmulEqSelf (fun (n : evenSubgroup) (m : ZMod 2) ↦ smul_eq_self_zModTwo n m)).symm
      (Additive.ofMul charZModTwo),
    mem_H1ConjInvariants_of_smul_eq_self_of_le_center smul_eq_self_zModTwo
      (le_top.trans_eq CommGroup.center_eq_top.symm) _⟩

/-- *No $`\rho' : \mathbb{Z} \to \mu_2` restricts to $`\chi`*: every homomorphism
$`\mathbb{Z} \to \mathbb{Z}/2` kills $`2`, since $`x + x = 0` in $`\mathbb{Z}/2`, while
$`\chi(2) = 1`. -/
theorem not_exists_extension_charZModTwo :
    ¬ ∃ ψ : Multiplicative ℤ →* Multiplicative (ZMod 2),
      ∀ n : evenSubgroup, ψ n = charZModTwo n := by
  rintro ⟨ψ, hψ⟩
  have h := hψ two
  have htwo : ((two : evenSubgroup) : Multiplicative ℤ) = ofAdd 1 * ofAdd 1 := by
    rw [← ofAdd_add]; norm_num
  rw [charZModTwo_two, htwo, map_mul] at h
  generalize ψ (ofAdd 1) = x at h
  induction x using Multiplicative.rec with
  | ofAdd a => revert a h; decide

/-- *For $`D = \mu_2` the transgression of $`\chi` does not vanish.* -/
theorem discreteTransgression_classZModTwo_ne_zero :
    discreteTransgression (Multiplicative ℤ) (ZMod 2) evenSubgroup classZModTwo ≠ 0 := by
  rw [Ne, discreteTransgression_eq_zero_iff_exists_extension smul_eq_self_zModTwo]
  simpa [classZModTwo] using not_exists_extension_charZModTwo

/-! ### The transgression in $`H^2(\mathbb{Z} / 2\mathbb{Z}, D) \simeq D / D^2` -/

/-- The generator $`1 + 2\mathbb{Z}` of $`\mathbb{Z} / 2\mathbb{Z}`. -/
abbrev oneMod : Multiplicative ℤ ⧸ evenSubgroup :=
  ((ofAdd 1 : Multiplicative ℤ) : Multiplicative ℤ ⧸ evenSubgroup)

theorem mem_zpowers_oneMod (q : Multiplicative ℤ ⧸ evenSubgroup) :
    q ∈ Subgroup.zpowers oneMod := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    refine ⟨toAdd x, ?_⟩
    dsimp only
    rw [ ← QuotientGroup.mk_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

theorem oneMod_pow_two : oneMod ^ 2 = 1 := by
  rw [oneMod, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact ⟨1, by simp [← ofAdd_nsmul]⟩

theorem orderOf_oneMod : orderOf oneMod = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime oneMod_pow_two ?_
  rw [Ne, oneMod, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
  rintro ⟨k, hk⟩
  have h := congrArg toAdd hk
  simp only [← ofAdd_zsmul, toAdd_ofAdd, smul_eq_mul] at h
  omega

/-- $`\mathbb{Z} / 2\mathbb{Z}` is finite: it is generated by {name}`oneMod`, of order two. -/
instance finite_quotient_evenSubgroup : Finite (Multiplicative ℤ ⧸ evenSubgroup) :=
  haveI : Finite (Subgroup.zpowers oneMod) :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, oneMod_pow_two⟩).finite_zpowers
  Finite.of_equiv _ (Equiv.subtypeUnivEquiv mem_zpowers_oneMod)

/-- A choice of {name}`Fintype` structure on $`\mathbb{Z} / 2\mathbb{Z}`. -/
noncomputable local instance fintypeQuotientEvenSubgroup :
    Fintype (Multiplicative ℤ ⧸ evenSubgroup) :=
  Fintype.ofFinite _

attribute [local instance] TauCeti.continuousSMul_quotient_fixedPoints_of_discreteTopology

/-- *For $`D = \mu_4` the transgression of $`\chi` is the class of $`-1`*: under
$`H^2(\mathbb{Z} / 2\mathbb{Z}, \mathbb{Z}/4) \simeq (\mathbb{Z}/4) / 2 (\mathbb{Z}/4)`, $`tg(\chi)`
is the class of $`2`, the element corresponding to $`-1 \in \mu_4`; it is zero since
$`2 = 2 \cdot 1`. -/
theorem explicitH2CyclicEquiv_discreteTransgression_classZModFour :
    explicitH2CyclicEquiv (Multiplicative ℤ ⧸ evenSubgroup)
        (FixedPoints.addSubgroup evenSubgroup (ZMod 4)) oneMod mem_zpowers_oneMod
        (discreteTransgression (Multiplicative ℤ) (ZMod 4) evenSubgroup classZModFour) =
      QuotientAddGroup.mk ⟨⟨2, fun n ↦ smul_eq_self_zModFour n _⟩,
        fun q ↦ quotient_smul_fixedPoints_addSubgroup_eq_of_smul_eq smul_eq_self_zModFour q _⟩ := by
  rw [explicitH2CyclicEquiv_discreteTransgression_of_character smul_eq_self_zModFour (ofAdd 1)
    mem_zpowers_oneMod classZModFour charZModFour rfl, ← QuotientAddGroup.mk_neg]
  congr 1
  ext
  simpa [orderOf_oneMod, ← ofAdd_nsmul] using (by decide : (-2 : ZMod 4) = 2)

/-- *For $`D = \mu_2` the transgression of $`\chi` is the class of $`-1`*: under
$`H^2(\mathbb{Z} / 2\mathbb{Z}, \mathbb{Z}/2) \simeq (\mathbb{Z}/2) / 2 (\mathbb{Z}/2) = \mathbb{Z}/2`,
$`tg(\chi)` is the class of $`1`, the element corresponding to $`-1 \in \mu_2`. -/
theorem explicitH2CyclicEquiv_discreteTransgression_classZModTwo :
    explicitH2CyclicEquiv (Multiplicative ℤ ⧸ evenSubgroup)
        (FixedPoints.addSubgroup evenSubgroup (ZMod 2)) oneMod mem_zpowers_oneMod
        (discreteTransgression (Multiplicative ℤ) (ZMod 2) evenSubgroup classZModTwo) =
      QuotientAddGroup.mk ⟨⟨1, fun n ↦ smul_eq_self_zModTwo n _⟩,
        fun q ↦ quotient_smul_fixedPoints_addSubgroup_eq_of_smul_eq smul_eq_self_zModTwo q _⟩ := by
  rw [explicitH2CyclicEquiv_discreteTransgression_of_character smul_eq_self_zModTwo (ofAdd 1)
    mem_zpowers_oneMod classZModTwo charZModTwo rfl, ← QuotientAddGroup.mk_neg]
  congr 1
  ext
  simp [orderOf_oneMod, ← ofAdd_nsmul]

end TauCeti.Examples.EvenSubgroupTransgression
