/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Antidiagonal
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.NumberTheory.HigherColeman.SiegelThreefold
public import TauCeti.NumberTheory.HigherColeman.Slope
import TauCeti.NumberTheory.HigherColeman.BundleWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# Compatible strata and slope bounds of the Siegel threefold

This file continues {module}`TauCeti.NumberTheory.HigherColeman.SiegelThreefold` with its
conventions: the rational root datum {name}`TauCeti.SiegelThreefold.rootPairing` of
$`\operatorname{GSp}_4` with the base of Boxer and Pilloni, the Siegel Levi $`\{e_1 - e_2\}` with
$`w_0,M = s_0`, Kostant's representatives $`1, s_1, s_1s_0, s_1s_0s_1`, and lattice weights
$`(m, u)` of the torus $`\operatorname{diag}(z_1, z_2, t/z_1, t/z_2)`, with derived coordinates
$`(u_1, u_2)` and central coordinate $`2m + u_1 + u_2`.

## Torus weights and compatible strata

On the stratum of the representative of length $`r`, the torus weight
$`\nu_w(\kappa) = -w^{-1} w_0,M (\kappa + \rho) - \rho` of a lattice weight $`\kappa` is the lattice
weight {forward_lean}`TauCeti.SiegelThreefold.torusWeight r κ`, the inverse of
{forward_lean}`TauCeti.SiegelThreefold.bundleWeight r`. In derived coordinates

* $`\nu_0(\kappa) = (3 - \kappa_2, 3 - \kappa_1)`, $`\nu_1(\kappa) = (\kappa_2 - 1, 3 - \kappa_1)`,
* $`\nu_2(\kappa) = (2 - \kappa_1, \kappa_2)`, $`\nu_3(\kappa) = (\kappa_1, \kappa_2)`,

and the central coordinate of $`\nu_w(\kappa)` is that of $`\kappa` negated. As $`\nu + \rho` is
dominant exactly when $`\nu_2 \le \nu_1 + 1` and $`\nu_1 \le 1`, this decides which strata are
compatible with $`\kappa`. For $`\nu = (0, -2)` the weight $`\nu + \rho = (-1, -4)` is strictly
dominant, so regular, and each of the four weights $`\kappa_r(\nu)` is compatible with exactly one
stratum for each theory: the one of length $`r` for the $`+` supports, and the one of length
$`3 - r` for the $`-` supports.

## Slope bounds

On a stratum $`w` outside $`C_{\kappa}^+`, Boxer and Pilloni bound the slopes by the weight
$`A_w = w^{-1} w_0,M (\kappa + \rho) + \rho`, which is the lattice weight $`-\nu_w(\kappa)`, and
before the comparison with the ordinary theory by the two weights $`a_w = w^{-1} w_0,M \kappa` and
$`a_w + w^{-1} 2\rho_{nc}`. These bounds are evaluated on two cocharacters $`(e, s)` of the torus,
where $`(e, s)` sends $`p` to the element with $`z_i = p^{e_i}` and $`t = p^s`:

* $`t_1 = ((-1, -2), -2)` ({forward}`TauCeti.SiegelThreefold.klingenSlopeCocharacter`), with value
  $`\operatorname{diag}(p^{-1}, p^{-2}, 1, p^{-1})` in the antidiagonal symplectic basis, which
  commutes with the Klingen Levi;
* $`t_2 = ((-1, -1), -1)` ({forward}`TauCeti.SiegelThreefold.siegelSlopeCocharacter`), with value
  $`\operatorname{diag}(p^{-1}, p^{-1}, 1, 1)`, which commutes with the Siegel Levi.

Boxer and Pilloni write them $`(0, -1; -1)` and $`(-1/2, -1/2; -1/2)`, where $`(a_1, a_2; a)` is the
cocharacter $`p \mapsto \operatorname{diag}(p^{a + a_1}, p^{a + a_2}, p^{a - a_2}, p^{a - a_1})` of
the antidiagonal basis. Both are dominant, so pairing with them is monotone for the order of the
positive root cone. For the weights $`\kappa = (k_1, k_2; -k_1 - k_2)` of Boxer and Pilloni, that is
$`(m, u) = (-k_1 - k_2, (k_1, k_2))`, the four bounds $`A_w` take the values
$`3, k_2 + 1, k_2 + 1, k_1 + k_2` on $`t_2` and $`k_2 + 3, k_2 + 3, k_1 + 2k_2, k_1 + 2k_2` on
$`t_1`. When $`k_1 + 1 \ge k_2 > 2` the strata outside $`C_{\kappa}^+` are the three of positive
length, so a $`t_2`-slope $`s` lies below all their bounds $`A_w` exactly when $`s < k_2 + 1`, and
below one of the two bounds $`a_w`, $`a_w + w^{-1} 2\rho_{nc}` of each exactly when $`s < k_2`. For
slopes shifted by $`3`, as for an operator renormalized by $`p^{-3}`, the first condition reads
$`s < k_2 - 2`. As pairing with $`t_2` is monotone, the two conditions are tests for the small-slope
regions {name}`TauCeti.plusSmallSlopeRegion` and {name}`TauCeti.plusStronglySmallSlopeRegion`,
already when $`k_2 \le k_1 + 1`: a slope $`\lambda` with $`\langle \lambda, t_2 \rangle < k_2 + 1`
lies in the first, and one with $`\langle \lambda, t_2 \rangle < k_2` in the second.

In the antidiagonal basis $`\operatorname{GSp}_4` is the group of similitudes of the antidiagonal
form, and a diagonal matrix lies in it exactly when the products of its first and last entries and
of its two middle entries agree, the common value being its multiplier
({name}`TauCeti.ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff`). The
values of all cocharacters lie in it, $`t_1(p)` with multiplier $`p^{-2}`, while
$`\operatorname{diag}(p^{-1}, p^{-2}, 1, p)` does not unless $`p^2 = 1`.

## Main definitions

* {forward}`TauCeti.SiegelThreefold.torusWeight`: the four torus weights $`\nu_w(\kappa)` on the
  character lattice.
* {forward}`TauCeti.SiegelThreefold.klingenSlopeCocharacter` and
  {forward}`TauCeti.SiegelThreefold.siegelSlopeCocharacter`: the cocharacters $`t_1` and $`t_2`.
* {forward}`TauCeti.SiegelThreefold.klingenSlope` and
  {forward}`TauCeti.SiegelThreefold.siegelSlope`: the linear forms
  $`\lambda \mapsto \langle \lambda, t_1 \rangle` and
  $`\lambda \mapsto \langle \lambda, t_2 \rangle` on the rational weight space.

## Main results

* {forward}`TauCeti.SiegelThreefold.stratumTorusWeight_kostantRep`: $`\nu_w(\kappa)` is the
  displayed weight, and
  {forward}`TauCeti.SiegelThreefold.inv_kostantRep_mul_shortReflection_smul_add_weylVector`: $`A_w`
  is its negative.
* {forward}`TauCeti.SiegelThreefold.kostantRep_mem_plusCompatibleStrata_iff`: when a stratum is
  compatible with $`\kappa` for the $`+` supports.
* {forward}`TauCeti.SiegelThreefold.one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber`,
  {forward}`TauCeti.SiegelThreefold.isRegularWeight_one_tmul_zero_neg_two_add_weylVector`:
  $`(0, -2) + \rho` is strictly dominant and regular, and
  {forward}`TauCeti.SiegelThreefold.plusCompatibleStrata_bundleWeight_zero_neg_two`,
  {forward}`TauCeti.SiegelThreefold.minusCompatibleStrata_bundleWeight_zero_neg_two`: the compatible
  strata of the four weights $`\kappa_r(0, -2)` are those of lengths $`r` and $`3 - r`.
* {forward}`TauCeti.SiegelThreefold.klingenSlope_le_of_rootConeLE`,
  {forward}`TauCeti.SiegelThreefold.siegelSlope_le_of_rootConeLE`: the slopes along $`t_1` and
  $`t_2` are monotone for cone dominance.
* {forward}`TauCeti.SiegelThreefold.siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector`,
  {forward}`TauCeti.SiegelThreefold.klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector`:
  the values of the bounds $`A_w` on $`t_2` and $`t_1`.
* {forward}`TauCeti.SiegelThreefold.forall_lt_siegelSlope_iff`,
  {forward}`TauCeti.SiegelThreefold.forall_add_three_lt_siegelSlope_iff`: the strict slope
  conditions from the bounds $`A_w`, and
  {forward}`TauCeti.SiegelThreefold.forall_lt_or_lt_siegelSlope_iff`: the condition from the bounds
  $`a_w` and $`a_w + w^{-1} 2\rho_{nc}`.
* {forward}`TauCeti.SiegelThreefold.siegelSlope_shortReflection_smul_dotAction_shortReflection`: the
  value $`-m - k_1 - k_2` on $`t_2` of the bound $`a_1(s_0 \cdot \kappa)` at the dot translate
  $`s_0 \cdot \kappa`.
* {forward}`TauCeti.SiegelThreefold.mem_plusSmallSlopeRegion_of_siegelSlope_lt` and
  {forward}`TauCeti.SiegelThreefold.mem_plusStronglySmallSlopeRegion_of_siegelSlope_lt`: the
  $`t_2`-slope tests for the small-slope regions.
* {forward}`TauCeti.SiegelThreefold.mk_diagonal_zpow_mem_pointsSubgroup`: the values of the
  cocharacters lie in $`\operatorname{GSp}_4`, the similitudes of the antidiagonal form, and
  {forward}`TauCeti.SiegelThreefold.mk_diagonal_notMem_pointsSubgroup_of_sq_ne_one`:
  $`\operatorname{diag}(p^{-1}, p^{-2}, 1, p)` does not, unless $`p^2 = 1`.
* For $`\kappa = (5, 3; -8)`: the bounds $`A_w` and their values on $`t_1`, on $`t_2` and on the
  cocharacter $`((-1, -2), -1)`; the bounds $`a_w` and $`a_w + w^{-1} 2\rho_{nc}`; and the slope
  conditions $`s < 4`, $`s < 1` after the shift by $`3`, and $`s < 3` from the bounds $`a_w` and
  $`a_w + w^{-1} 2\rho_{nc}` ({forward}`TauCeti.SiegelThreefold.forall_lt_siegelSlope_five_three`,
  {forward}`TauCeti.SiegelThreefold.forall_add_three_lt_siegelSlope_five_three`,
  {forward}`TauCeti.SiegelThreefold.forall_lt_or_lt_siegelSlope_five_three`).

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §5.9, §5.11 and §5.14.3.
* G. Boxer and V. Pilloni, _Higher Hida theory for Siegel modular forms_, §§5.6 and 6.1–6.2.
-/

public section

open TensorProduct Matrix

namespace TauCeti.SiegelThreefold

open GLSymplecticFin SymplecticSimilitude RootPairing

/-! ### The torus weights -/

/-- *The four torus weights* $`\nu_r(\kappa)` of the Siegel threefold on the character lattice of
$`\operatorname{GSp}_4`: the torus weight $`\nu_w(\kappa)` of the weight $`\kappa = (m, u)` on the
stratum of Kostant's representative $`w` of length {lean}`r`
({forward}`TauCeti.SiegelThreefold.stratumTorusWeight_kostantRep`), inverse to
{lean}`TauCeti.SiegelThreefold.bundleWeight r`. In derived coordinates they are
$`(3 - \kappa_2, 3 - \kappa_1)`, $`(\kappa_2 - 1, 3 - \kappa_1)`, $`(2 - \kappa_1, \kappa_2)` and
$`(\kappa_1, \kappa_2)`, and the central coordinate is negated
({forward}`TauCeti.SiegelThreefold.centralDegree_torusWeight`). -/
def torusWeight (r : Fin 4) (κ : Weight 2) : Weight 2 :=
  ![(-κ.1 - 3, ![3 - κ.2 1, 3 - κ.2 0]),
    (-κ.1 - κ.2 1 - 1, ![κ.2 1 - 1, 3 - κ.2 0]),
    (-κ.1 - κ.2 1 - 1, ![2 - κ.2 0, κ.2 1]),
    (-κ.1 - κ.2 0 - κ.2 1, κ.2)] r

/-- $`\nu_0(m, u) = (-m - 3, (3 - u_2, 3 - u_1))`. -/
@[simp]
theorem torusWeight_zero (κ : Weight 2) :
    torusWeight 0 κ = (-κ.1 - 3, ![3 - κ.2 1, 3 - κ.2 0]) :=
  (rfl)

/-- $`\nu_1(m, u) = (-m - u_2 - 1, (u_2 - 1, 3 - u_1))`. -/
@[simp]
theorem torusWeight_one (κ : Weight 2) :
    torusWeight 1 κ = (-κ.1 - κ.2 1 - 1, ![κ.2 1 - 1, 3 - κ.2 0]) :=
  (rfl)

/-- $`\nu_2(m, u) = (-m - u_2 - 1, (2 - u_1, u_2))`. -/
@[simp]
theorem torusWeight_two (κ : Weight 2) :
    torusWeight 2 κ = (-κ.1 - κ.2 1 - 1, ![2 - κ.2 0, κ.2 1]) :=
  (rfl)

/-- $`\nu_3(m, u) = (-m - u_1 - u_2, u)`. -/
@[simp]
theorem torusWeight_three (κ : Weight 2) :
    torusWeight 3 κ = (-κ.1 - κ.2 0 - κ.2 1, κ.2) :=
  (rfl)

/-- $`\kappa_r(\nu_r(\kappa)) = \kappa`. -/
@[simp↓]
theorem bundleWeight_torusWeight (r : Fin 4) (κ : Weight 2) :
    bundleWeight r (torusWeight r κ) = κ := by
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- $`\nu_r(\kappa_r(\nu)) = \nu`. -/
@[simp↓]
theorem torusWeight_bundleWeight (r : Fin 4) (ν : Weight 2) :
    torusWeight r (bundleWeight r ν) = ν := by
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- *The central coordinate of $`\nu_r(\kappa)` is that of {lean}`κ` negated.* -/
@[simp↓]
theorem centralDegree_torusWeight (r : Fin 4) (κ : Weight 2) :
    centralDegree 2 (torusWeight r κ) = -centralDegree 2 κ := by
  rw [← neg_eq_iff_eq_neg, ← centralDegree_bundleWeight, bundleWeight_torusWeight]

/-- *The torus weights of the Siegel threefold*: on the stratum of Kostant's representative of
length {lean}`r`, the torus weight $`\nu_w(\kappa) = -w^{-1} w_0,M (\kappa + \rho) - \rho` of a
lattice weight {lean}`κ` is the lattice weight {lean}`TauCeti.SiegelThreefold.torusWeight r κ`. -/
theorem stratumTorusWeight_kostantRep (r : Fin 4) (κ : Weight 2) :
    stratumTorusWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (torusWeight r κ) := by
  have h := stratumTorusWeight_bundleWeight r (torusWeight r κ)
  rwa [bundleWeight_torusWeight] at h

/-- *The bound $`A_w = w^{-1} w_0,M (\kappa + \rho) + \rho` is a lattice weight*: on the stratum of
Kostant's representative of length {lean}`r` it is $`-\nu_r(\kappa)`. -/
theorem inv_kostantRep_mul_shortReflection_smul_add_weylVector (r : Fin 4) (κ : Weight 2) :
    ((kostantRep r)⁻¹ * shortReflection) •
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ + weylVector rootPairing base) +
        weylVector rootPairing base =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-torusWeight r κ) := by
  rw [map_neg, tmul_neg, ← stratumTorusWeight_kostantRep, stratumTorusWeight_def]
  abel

/-! ### Compatible strata -/

/-- *Compatibility in coordinates*: the stratum of Kostant's representative of length {lean}`r` is
compatible with {lean}`κ` for the $`+` supports exactly when $`\nu = \nu_r(\kappa)` has
$`\nu_2 \le \nu_1 + 1` and $`\nu_1 \le 1`, that is, when $`\nu + \rho` is dominant. -/
theorem kostantRep_mem_plusCompatibleStrata_iff (r : Fin 4) (κ : Weight 2) :
    kostantRep r ∈ plusCompatibleStrata rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ) ↔
      (torusWeight r κ).2 1 ≤ (torusWeight r κ).2 0 + 1 ∧ (torusWeight r κ).2 0 ≤ 1 := by
  rw [mem_plusCompatibleStrata_iff_stratumTorusWeight, stratumTorusWeight_kostantRep,
    one_tmul_add_weylVector, tmul_mem_dominantChamber_iff (invOf_pos.2 two_pos),
    and_iff_right (isMinimalCosetRep_kostantRep_inv r)]
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp
  omega

/-- *The weight $`\nu = (0, -2)` is strictly dominant after the shift by $`\rho`*: both simple
coroots are positive on $`\nu + \rho = (-1, -4)`, whatever the central coordinate. -/
theorem one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber (m : ℤ) :
    (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2]) + weylVector rootPairing base ∈
      openDominantChamber rootPairing base := by
  rw [one_tmul_add_weylVector, mem_openDominantChamber]
  intro i hi
  rcases (mem_base_support i).1 hi with rfl | rfl
  · rw [baseChange_coroot'_tmul, coroot'_difference_toGspCharacterLattice]
    norm_num
  · rw [baseChange_coroot'_tmul, coroot'_negativeLong_toGspCharacterLattice]
    norm_num

/-- *The weight $`\nu = (0, -2)` is regular*: $`\nu + \rho = (-1, -4)` lies on no wall, whatever the
central coordinate. -/
theorem isRegularWeight_one_tmul_zero_neg_two_add_weylVector (m : ℤ) :
    IsRegularWeight rootPairing
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2]) + weylVector rootPairing base) :=
  isRegularWeight_of_mem_openDominantChamber rootPairing base
    (one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber m)

/-- *The compatible strata of the weights of $`\nu = (0, -2)` for the $`+` supports*: the weight
$`\kappa_r(\nu)` is compatible with the stratum of length {lean}`r` only. -/
theorem plusCompatibleStrata_bundleWeight_zero_neg_two (m : ℤ) (r : Fin 4) :
    plusCompatibleStrata rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r (m, ![0, -2]))) =
      {kostantRep r} := by
  rw [← stratumBundleWeight_kostantRep]
  exact plusCompatibleStrata_stratumBundleWeight shortReflection_mul_self
    (isMinimalCosetRep_kostantRep_inv r)
    (one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber m)

/-- *The compatible strata of the weights of $`\nu = (0, -2)` for the $`-` supports*: the weight
$`\kappa_r(\nu)` is compatible with the stratum of length $`3 - r` only. -/
theorem minusCompatibleStrata_bundleWeight_zero_neg_two (m : ℤ) (r : Fin 4) :
    minusCompatibleStrata rootPairing base leviSet
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r (m, ![0, -2]))) =
      {kostantRep r.rev} := by
  rw [← plusCompatibleStrata_serreDualWeight shortReflection_mem_parabolic
    (fun _ hv ↦ length_le_length_shortReflection hv), ← stratumBundleWeight_kostantRep,
    serreDualWeight_stratumBundleWeight_kostantRep, stratumBundleWeight_kostantRep]
  simpa using plusCompatibleStrata_bundleWeight_zero_neg_two (-m + 2) r.rev

/-! ### The cocharacters $`t_1` and $`t_2` -/

/-- *The cocharacter $`t_1`*, $`z_1 = p^{-1}`, $`z_2 = p^{-2}`, $`t = p^{-2}`: its value at $`p` is
$`\operatorname{diag}(p^{-1}, p^{-2}, 1, p^{-1})` in the antidiagonal symplectic basis. Boxer and
Pilloni write it $`(0, -1; -1)`. -/
def klingenSlopeCocharacter : (ULift.{0} (Fin 2) → ℤ) × ℤ :=
  (fun i ↦ ![-1, -2] i.down, -2)

/-- *The cocharacter $`t_2`*, $`z_1 = z_2 = t = p^{-1}`: its value at $`p` is
$`\operatorname{diag}(p^{-1}, p^{-1}, 1, 1)` in the antidiagonal symplectic basis. Boxer and Pilloni
write it $`(-1/2, -1/2; -1/2)`. -/
def siegelSlopeCocharacter : (ULift.{0} (Fin 2) → ℤ) × ℤ :=
  (fun _ ↦ -1, -1)

/-- The exponents of $`z_1` and $`z_2` in $`t_1` are $`-1` and $`-2`. -/
@[simp]
theorem klingenSlopeCocharacter_fst_apply (i : ULift.{0} (Fin 2)) :
    klingenSlopeCocharacter.1 i = ![-1, -2] i.down :=
  (rfl)

/-- The exponent of $`t` in $`t_1` is $`-2`. -/
@[simp]
theorem klingenSlopeCocharacter_snd : klingenSlopeCocharacter.2 = -2 :=
  (rfl)

/-- The exponents of $`z_1` and $`z_2` in $`t_2` are $`-1`. -/
@[simp]
theorem siegelSlopeCocharacter_fst_apply (i : ULift.{0} (Fin 2)) :
    siegelSlopeCocharacter.1 i = -1 :=
  (rfl)

/-- The exponent of $`t` in $`t_2` is $`-1`. -/
@[simp]
theorem siegelSlopeCocharacter_snd : siegelSlopeCocharacter.2 = -1 :=
  (rfl)

/-- $`t_1` is dominant for the base of Boxer and Pilloni: both simple roots are nonnegative on it.
-/
theorem one_tmul_klingenSlopeCocharacter_mem_dominantChamber :
    (1 : ℚ) ⊗ₜ[ℤ] klingenSlopeCocharacter ∈ dominantChamber rootPairing.flip base.flip := by
  rw [tmul_mem_dominantChamber_flip_iff one_pos]
  simp

/-- $`t_2` is dominant for the base of Boxer and Pilloni: both simple roots are nonnegative on it.
-/
theorem one_tmul_siegelSlopeCocharacter_mem_dominantChamber :
    (1 : ℚ) ⊗ₜ[ℤ] siegelSlopeCocharacter ∈ dominantChamber rootPairing.flip base.flip := by
  rw [tmul_mem_dominantChamber_flip_iff one_pos]
  simp

/-- *The slope along $`t_1`*: the linear form $`\lambda \mapsto \langle \lambda, t_1 \rangle` on the
rational weight space. -/
noncomputable def klingenSlope : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ) →ₗ[ℚ] ℚ :=
  rootPairing.toLinearMap.flip ((1 : ℚ) ⊗ₜ[ℤ] klingenSlopeCocharacter)

/-- *The slope along $`t_2`*: the linear form $`\lambda \mapsto \langle \lambda, t_2 \rangle` on the
rational weight space. -/
noncomputable def siegelSlope : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ) →ₗ[ℚ] ℚ :=
  rootPairing.toLinearMap.flip ((1 : ℚ) ⊗ₜ[ℤ] siegelSlopeCocharacter)

/-- The slope along $`t_1` is the pairing with $`t_1`. -/
theorem klingenSlope_apply (x : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)) :
    klingenSlope x = rootPairing.toLinearMap x ((1 : ℚ) ⊗ₜ[ℤ] klingenSlopeCocharacter) :=
  (rfl)

/-- The slope along $`t_2` is the pairing with $`t_2`. -/
theorem siegelSlope_apply (x : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)) :
    siegelSlope x = rootPairing.toLinearMap x ((1 : ℚ) ⊗ₜ[ℤ] siegelSlopeCocharacter) :=
  (rfl)

/-- The slope of $`a \otimes (m, u)` along $`t_1` is $`a (-2m - u_1 - 2u_2)`. -/
@[simp]
theorem klingenSlope_tmul (a : ℚ) (wt : Weight 2) :
    klingenSlope (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a * (-2 * wt.1 - wt.2 0 - 2 * wt.2 1 : ℤ) := by
  rw [klingenSlope_apply, toLinearMap_tmul_tmul, mul_one]
  congr 2
  simp
  ring

/-- The slope of $`a \otimes (m, u)` along $`t_2` is $`a (-m - u_1 - u_2)`. -/
@[simp]
theorem siegelSlope_tmul (a : ℚ) (wt : Weight 2) :
    siegelSlope (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) = a * (-wt.1 - wt.2 0 - wt.2 1 : ℤ) := by
  rw [siegelSlope_apply, toLinearMap_tmul_tmul, mul_one]
  congr 2
  simp
  ring

/-- *The slope along $`t_1` is monotone for cone dominance*, since $`t_1` is nonnegative on the
simple roots. -/
theorem klingenSlope_le_of_rootConeLE {x y : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)}
    (h : rootPairing.rootConeLE base x y) : klingenSlope x ≤ klingenSlope y :=
  rootPairing.toLinearMap_apply_le_of_rootConeLE base h
    (by simpa using one_tmul_klingenSlopeCocharacter_mem_dominantChamber)

/-- *The slope along $`t_2` is monotone for cone dominance*, since $`t_2` is nonnegative on the
simple roots. -/
theorem siegelSlope_le_of_rootConeLE {x y : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)}
    (h : rootPairing.rootConeLE base x y) : siegelSlope x ≤ siegelSlope y :=
  rootPairing.toLinearMap_apply_le_of_rootConeLE base h
    (by simpa using one_tmul_siegelSlopeCocharacter_mem_dominantChamber)

/-! ### The sharp bounds -/

/-- *The bounds $`A_w` on $`t_2`*: for $`\kappa = (m, (k_1, k_2))` the four weights
$`A_w = w^{-1} w_0,M (\kappa + \rho) + \rho` take the values
$`3 - m - k_1 - k_2, 1 - m - k_1, 1 - m - k_1, -m` on $`t_2`; for $`m = -k_1 - k_2` these are
$`3, k_2 + 1, k_2 + 1, k_1 + k_2`. -/
theorem siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector
    (r : Fin 4) (m k₁ k₂ : ℤ) :
    siegelSlope (((kostantRep r)⁻¹ * shortReflection) •
            ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) + weylVector rootPairing base) +
          weylVector rootPairing base) =
      (![3 - m - k₁ - k₂, 1 - m - k₁, 1 - m - k₁, -m] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector,
    siegelSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp <;> ring

/-- *The bounds $`A_w` on $`t_1`*: for $`\kappa = (m, (k_1, k_2))` the four weights
$`A_w = w^{-1} w_0,M (\kappa + \rho) + \rho` take the values $`3 - 2m - 2k_1 - k_2` (twice) and
$`-2m - k_1` (twice) on $`t_1`; for $`m = -k_1 - k_2` these are
$`k_2 + 3, k_2 + 3, k_1 + 2k_2, k_1 + 2k_2`. -/
theorem klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector
    (r : Fin 4) (m k₁ k₂ : ℤ) :
    klingenSlope (((kostantRep r)⁻¹ * shortReflection) •
            ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) + weylVector rootPairing base) +
          weylVector rootPairing base) =
      (![3 - 2 * m - 2 * k₁ - k₂, 3 - 2 * m - 2 * k₁ - k₂, -2 * m - k₁, -2 * m - k₁] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector,
    klingenSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp <;> ring

/-- *The stratum of length $`1` is not compatible with $`\kappa = (m, (k_1, k_2))` when $`k_2 > 2`*,
for the $`+` supports: the first derived coordinate $`k_2 - 1` of $`\nu_1(\kappa)` is then greater
than $`1`. -/
theorem kostantRep_one_notMem_plusCompatibleStrata {k₁ k₂ : ℤ} (h₂ : 2 < k₂) (m : ℤ) :
    kostantRep 1 ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [kostantRep_mem_plusCompatibleStrata_iff]
  simp
  omega

/-- *The strict slope condition from the bounds $`A_w`*: for $`\kappa = (m, (k_1, k_2))` with
$`k_1 + 1 \ge k_2 > 2`, a $`t_2`-slope {lean}`s` lies strictly below the value on $`t_2` of the
bound $`A_w` of every stratum $`w` that is not compatible with $`\kappa` for the $`+` supports
exactly when $`s < 1 - m - k_1`; for $`m = -k_1 - k_2` this is $`s < k_2 + 1`. -/
theorem forall_lt_siegelSlope_iff {k₁ k₂ : ℤ} (h₁ : k₂ ≤ k₁ + 1)
    (h₂ : 2 < k₂) (m : ℤ) (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < (1 - m - k₁ : ℤ) := by
  refine ⟨fun h ↦ ?_, fun hs w hw hwC ↦ ?_⟩
  · have := h (kostantRep 1) (isMinimalCosetRep_kostantRep_inv 1)
      (kostantRep_one_notMem_plusCompatibleStrata h₂ m)
    rwa [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector] at this
  · obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
    rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
    rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector]
    refine hs.trans_le (Int.cast_le.2 ?_)
    fin_cases r <;> simp at hwC ⊢ <;> omega

/-- *The strict slope condition after a shift by $`3`*: under the hypotheses of
{name}`TauCeti.SiegelThreefold.forall_lt_siegelSlope_iff`, $`s + 3` lies strictly below the value on
$`t_2` of the bound $`A_w` of every stratum not compatible with $`\kappa` for the $`+` supports
exactly when $`s < -2 - m - k_1`; for $`m = -k_1 - k_2` this is $`s < k_2 - 2`. -/
theorem forall_add_three_lt_siegelSlope_iff {k₁ k₂ : ℤ}
    (h₁ : k₂ ≤ k₁ + 1) (h₂ : 2 < k₂) (m : ℤ) (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) →
        s + 3 < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < (-2 - m - k₁ : ℤ) := by
  rw [forall_lt_siegelSlope_iff h₁ h₂]
  push_cast
  constructor <;> intro h <;> linarith

/-! ### The bounds before the comparison -/

/-- *The weights $`a_w = w^{-1} w_0,M \kappa`*: on the strata of lengths $`0, 1, 2, 3`, the lattice
weight $`\kappa = (m, u)` gives $`(u_2, u_1)`, $`(-u_2, u_1)`, $`(u_1, -u_2)` and $`(-u_1, -u_2)` in
derived coordinates, with the central coordinate of {lean}`κ`. -/
theorem inv_kostantRep_mul_shortReflection_smul_tmul (r : Fin 4) (κ : Weight 2) :
    ((kostantRep r)⁻¹ * shortReflection) • (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![(κ.1, ![κ.2 1, κ.2 0]), (κ.1 + κ.2 1, ![-κ.2 1, κ.2 0]),
          (κ.1 + κ.2 1, ![κ.2 0, -κ.2 1]), (κ.1 + κ.2 0 + κ.2 1, ![-κ.2 0, -κ.2 1])] r) := by
  have h₀ := inv_kostantRep_mul_shortReflection_smul_add_weylVector r 0
  rw [map_zero, tmul_zero, zero_add] at h₀
  have h := inv_kostantRep_mul_shortReflection_smul_add_weylVector r κ
  rw [smul_add, add_assoc, h₀, ← eq_sub_iff_add_eq, ← tmul_sub, ← map_sub] at h
  rw [h]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- *The shifts $`w^{-1} 2\rho_{nc}`*: on the strata of lengths $`0, 1, 2, 3` they are $`(-3, -3)`,
$`(3, -3)`, $`(-3, 3)` and $`(3, 3)` in derived coordinates, of central coordinate $`0`. -/
theorem inv_kostantRep_smul_twoParabolicWeylVector (r : Fin 4) :
    (kostantRep r)⁻¹ • twoParabolicWeylVector rootPairing base leviSet =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![3, 0, 0, -3] r, ![![-3, -3], ![3, -3], ![-3, 3], ![3, 3]] r) := by
  rw [← smul_twoParabolicWeylVector rootPairing base leviSet shortReflection_mem_parabolic,
    ← mul_smul, twoParabolicWeylVector_base, inv_kostantRep_mul_shortReflection_smul_tmul]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- *The bounds $`a_w` on $`t_2`*: for $`\kappa = (m, (k_1, k_2))` the four weights
$`a_w = w^{-1} w_0,M \kappa` take the values $`-m - k_1 - k_2, -m - k_1, -m - k_1, -m` on $`t_2`;
for $`m = -k_1 - k_2` these are $`0, k_2, k_2, k_1 + k_2`. -/
theorem siegelSlope_inv_kostantRep_mul_shortReflection_smul (r : Fin 4) (m k₁ k₂ : ℤ) :
    siegelSlope (((kostantRep r)⁻¹ * shortReflection) •
          (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) =
      (![-m - k₁ - k₂, -m - k₁, -m - k₁, -m] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_tmul, siegelSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp <;> ring

/-- *The shifts $`w^{-1} 2\rho_{nc}` on $`t_2`*: on the strata of lengths $`0, 1, 2, 3` the weights
$`w^{-1} 2\rho_{nc}` take the values $`3, 0, 0, -3` on $`t_2`. -/
theorem siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector (r : Fin 4) :
    siegelSlope ((kostantRep r)⁻¹ • twoParabolicWeylVector rootPairing base leviSet) =
      (![3, 0, 0, -3] r : ℤ) := by
  rw [inv_kostantRep_smul_twoParabolicWeylVector, siegelSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp

/-- *The threshold $`a_1(s_0 \cdot \kappa)` on $`t_2`*: for $`\kappa = (m, (k_1, k_2))`, the weight
$`s_0 (s_0 \cdot \kappa)`, the algebraic bound at the dot translate $`s_0 \cdot \kappa` on the
stratum of length $`0`, takes the value $`-m - k_1 - k_2` on $`t_2`, the same as $`\kappa`: it
differs from $`\kappa` by the root $`e_1 - e_2` of the Siegel Levi, which pairs trivially with
$`t_2`. -/
theorem siegelSlope_shortReflection_smul_dotAction_shortReflection (m k₁ k₂ : ℤ) :
    siegelSlope (shortReflection • dotAction rootPairing base shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]))) = (-m - k₁ - k₂ : ℤ) := by
  rw [dotAction_def, smul_sub, smul_smul, shortReflection_mul_self]
  simp [weylVector_base, shortReflection_smul_tmul]

/-- *The slope condition from the bounds $`a_w` and $`a_w + w^{-1} 2\rho_{nc}`*: for
$`\kappa = (m, (k_1, k_2))` with $`k_1 + 1 \ge k_2 > 2`, a $`t_2`-slope {lean}`s` lies strictly
below the value on $`t_2` of one of $`a_w` and $`a_w + w^{-1} 2\rho_{nc}` for every stratum $`w`
that is not compatible with $`\kappa` for the $`+` supports exactly when $`s < -m - k_1`; for
$`m = -k_1 - k_2` this is $`s < k_2`, one less than the condition
{name}`TauCeti.SiegelThreefold.forall_lt_siegelSlope_iff` from the bounds $`A_w`. -/
theorem forall_lt_or_lt_siegelSlope_iff {k₁ k₂ : ℤ} (h₁ : k₂ ≤ k₁ + 1)
    (h₂ : 2 < k₂) (m : ℤ) (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
            (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) ∨
          s < siegelSlope ((w⁻¹ * shortReflection) •
              (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) +
            w⁻¹ • twoParabolicWeylVector rootPairing base leviSet)) ↔
      s < (-m - k₁ : ℤ) := by
  simp only [map_add]
  refine ⟨fun h ↦ ?_, fun hs w hw hwC ↦ ?_⟩
  · have := h (kostantRep 1) (isMinimalCosetRep_kostantRep_inv 1)
      (kostantRep_one_notMem_plusCompatibleStrata h₂ m)
    rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul,
      siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector] at this
    simpa using this
  · obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
    rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
    rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul,
      siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector]
    left
    refine hs.trans_le (Int.cast_le.2 ?_)
    fin_cases r <;> simp at hwC ⊢ <;> omega

/-! ### The slope tests -/

/-- *The $`t_2`-slope test for the small-slope region*: for $`\kappa = (m, (k_1, k_2))` with
$`k_2 \le k_1 + 1`, every slope $`\lambda` whose value on $`t_2` is less than $`1 - m - k_1` lies in
the small-slope region of $`\kappa` for the $`+` supports. For $`m = -k_1 - k_2` the test reads
$`\langle \lambda, t_2 \rangle < k_2 + 1`. -/
theorem mem_plusSmallSlopeRegion_of_siegelSlope_lt {k₁ k₂ : ℤ} (h : k₂ ≤ k₁ + 1) {m : ℤ}
    {s : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)} (hs : siegelSlope s < (1 - m - k₁ : ℤ)) :
    s ∈ plusSmallSlopeRegion rootPairing base leviSet shortReflection
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [mem_plusSmallSlopeRegion]
  intro w hw hwC hle
  obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
  rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
  have hA := (siegelSlope_le_of_rootConeLE hle).trans_lt hs
  rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector, Int.cast_lt] at hA
  fin_cases r <;> simp at hwC hA <;> omega

/-- *The $`t_2`-slope test for the strongly small-slope region*: for $`\kappa = (m, (k_1, k_2))`
with $`k_2 \le k_1 + 1`, every slope $`\lambda` whose value on $`t_2` is less than $`-m - k_1` lies
in the strongly small-slope region of $`\kappa` for the $`+` supports. For $`m = -k_1 - k_2` the
test reads $`\langle \lambda, t_2 \rangle < k_2`. -/
theorem mem_plusStronglySmallSlopeRegion_of_siegelSlope_lt {k₁ k₂ : ℤ} (h : k₂ ≤ k₁ + 1) {m : ℤ}
    {s : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)} (hs : siegelSlope s < (-m - k₁ : ℤ)) :
    s ∈ plusStronglySmallSlopeRegion rootPairing base leviSet shortReflection
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [mem_plusStronglySmallSlopeRegion]
  rintro w hw hwC ⟨ha, hb⟩
  obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
  rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
  have ha' := (siegelSlope_le_of_rootConeLE ha).trans_lt hs
  have hb' := (siegelSlope_le_of_rootConeLE hb).trans_lt hs
  rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul, Int.cast_lt] at ha'
  rw [map_add, siegelSlope_inv_kostantRep_mul_shortReflection_smul,
    siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector, ← Int.cast_add, Int.cast_lt] at hb'
  fin_cases r <;> simp at hwC ha' hb' <;> omega

/-! ### The cocharacters in the antidiagonal basis -/

/-- *The values of the cocharacters lie in $`\operatorname{GSp}_4`*: the value at a unit {lean}`p`
of the cocharacter $`(e, s)`, the matrix
$`\operatorname{diag}(p^{e_1}, p^{e_2}, p^{s - e_2}, p^{s - e_1})` in the antidiagonal symplectic
basis, is a similitude of the antidiagonal form with multiplier $`p^s`. For $`t_1` this is
$`\operatorname{diag}(p^{-1}, p^{-2}, 1, p^{-1})`, with multiplier $`p^{-2}`. -/
theorem mk_diagonal_zpow_mem_pointsSubgroup {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (t : (ULift.{0} (Fin 2) → ℤ) × ℤ) (p : Aˣ) :
    (GeneralLinearGroup.diagonal (![p ^ t.1 ⟨0⟩, p ^ t.1 ⟨1⟩, p ^ (t.2 - t.1 ⟨1⟩),
        p ^ (t.2 - t.1 ⟨0⟩)] : Fin (2 + 2) → Aˣ), p ^ t.2) ∈
      ConstantFormSimilitude.pointsSubgroup R (2 + 2) (JAntidiag 2 R) A := by
  rw [ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff,
    ← _root_.zpow_add, ← _root_.zpow_add, add_sub_cancel, add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- *$`\operatorname{diag}(p^{-1}, p^{-2}, 1, p)` is not in $`\operatorname{GSp}_4`* unless
$`p^2 = 1`: it is a similitude of the antidiagonal form for no multiplier {lean}`c`, since the
products $`p^{-1} \cdot p = 1` and $`p^{-2} \cdot 1` of its paired entries differ. -/
theorem mk_diagonal_notMem_pointsSubgroup_of_sq_ne_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {p : Aˣ} (hp : p ^ 2 ≠ 1) (c : Aˣ) :
    (GeneralLinearGroup.diagonal (![p⁻¹, p⁻¹ ^ 2, 1, p] : Fin (2 + 2) → Aˣ), c) ∉
      ConstantFormSimilitude.pointsSubgroup R (2 + 2) (JAntidiag 2 R) A := by
  rw [ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff, inv_mul_cancel,
    mul_one, inv_pow]
  rintro ⟨rfl, h⟩
  exact hp (inv_eq_one.1 h)

/-! ### The weight $`(5, 3; -8)` -/

/-- *The bounds $`A_w` of $`\kappa = (5, 3; -8)`*: $`\kappa + \rho = (4, 1)` and
$`w_0,M (\kappa + \rho) = (1, 4)` in derived coordinates, and on the strata of lengths $`0, 1, 2, 3`
the bounds are $`(0, 2), (-2, 2), (3, -3), (-5, -3)` in derived coordinates, all of central
coordinate $`-8`. -/
theorem inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three (r : Fin 4) :
    ((kostantRep r)⁻¹ * shortReflection) •
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
        weylVector rootPairing base =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-5, -4, -4, 0] r, ![![0, 2], ![-2, 2], ![3, -3], ![-5, -3]] r) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- *The values on $`t_1` of the bounds $`A_w` of $`\kappa = (5, 3; -8)`* are $`6, 6, 11, 11` on the
strata of lengths $`0, 1, 2, 3`. -/
theorem klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three
    (r : Fin 4) :
    klingenSlope (((kostantRep r)⁻¹ * shortReflection) •
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
        weylVector rootPairing base) = (![6, 6, 11, 11] r : ℤ) := by
  rw [klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector]
  fin_cases r <;> norm_num

/-- *The values on $`t_2` of the bounds $`A_w` of $`\kappa = (5, 3; -8)`* are $`3, 4, 4, 8` on the
strata of lengths $`0, 1, 2, 3`. -/
theorem siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three
    (r : Fin 4) :
    siegelSlope (((kostantRep r)⁻¹ * shortReflection) •
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
        weylVector rootPairing base) = (![3, 4, 4, 8] r : ℤ) := by
  rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector]
  fin_cases r <;> norm_num

/-- *The bounds $`A_w` of $`\kappa = (5, 3; -8)` on the cocharacter $`((-1, -2), -1)`* are
$`1, 2, 7, 11` on the strata of lengths $`0, 1, 2, 3`, not the values $`6, 6, 11, 11` they take on
$`t_1`. This cocharacter is what one gets by reading $`\operatorname{diag}(p^{-1}, p^{-2}, 1, p)` as
$`\operatorname{diag}(z_1, z_2, t/z_1, t/z_2)`, in the order of the basis of {name}`JFin` instead of
the antidiagonal one. -/
theorem toLinearMap_inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three
    (r : Fin 4) :
    rootPairing.toLinearMap
        (((kostantRep r)⁻¹ * shortReflection) •
            ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
          weylVector rootPairing base)
        ((1 : ℚ) ⊗ₜ[ℤ] ((fun i ↦ ![-1, -2] i.down, -1) : (ULift.{0} (Fin 2) → ℤ) × ℤ)) =
      (![1, 2, 7, 11] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three, toLinearMap_tmul_tmul]
  fin_cases r <;> simp

/-- *The bounds $`a_w` of $`\kappa = (5, 3; -8)`*: on the strata of lengths $`0, 1, 2, 3` the
weights $`a_w = w^{-1} w_0,M \kappa` are $`(3, 5), (-3, 5), (5, -3), (-5, -3)` in derived
coordinates, all of central coordinate $`-8`. -/
theorem inv_kostantRep_mul_shortReflection_smul_five_three (r : Fin 4) :
    ((kostantRep r)⁻¹ * shortReflection) • (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-8, -5, -5, 0] r, ![![3, 5], ![-3, 5], ![5, -3], ![-5, -3]] r) := by
  rw [inv_kostantRep_mul_shortReflection_smul_tmul]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- *The bounds $`a_w + w^{-1} 2\rho_{nc}` of $`\kappa = (5, 3; -8)`*: on the strata of lengths
$`0, 1, 2, 3` the weights $`w^{-1} w_0,M \kappa + w^{-1} 2\rho_{nc}` are
$`(0, 2), (0, 2), (2, 0), (-2, 0)` in derived coordinates, all of central coordinate $`-8`. -/
theorem
  inv_kostantRep_mul_shortReflection_smul_add_inv_kostantRep_smul_twoParabolicWeylVector_five_three
    (r : Fin 4) :
    ((kostantRep r)⁻¹ * shortReflection) • (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
        (kostantRep r)⁻¹ • twoParabolicWeylVector rootPairing base leviSet =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-5, -5, -5, -3] r, ![![0, 2], ![0, 2], ![2, 0], ![-2, 0]] r) := by
  rw [inv_kostantRep_mul_shortReflection_smul_five_three,
    inv_kostantRep_smul_twoParabolicWeylVector, ← tmul_add, ← map_add]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- *The shifted slope condition at $`\kappa = (5, 3; -8)`* is $`s < 1`. The stratum of length $`0`,
with shifted bound $`0`, is compatible with $`\kappa` and so excluded; the other strata have the
shifted bounds $`1, 1, 5`. So the slope $`0` is admitted and the slope $`1` is not. -/
theorem forall_add_three_lt_siegelSlope_five_three (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) →
        s + 3 < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < 1 := by
  rw [forall_add_three_lt_siegelSlope_iff (by norm_num) (by norm_num)]
  norm_num

/-- *The slope condition from the bounds $`A_w` at $`\kappa = (5, 3; -8)`* is $`s < 4`: the stratum
of length $`0`, with bound $`3`, is compatible with $`\kappa` and so excluded, and the other strata
have the bounds $`4, 4, 8`. -/
theorem forall_lt_siegelSlope_five_three (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < 4 := by
  rw [forall_lt_siegelSlope_iff (by norm_num) (by norm_num)]
  norm_num

/-- *The slope condition from the bounds $`a_w` and $`a_w + w^{-1} 2\rho_{nc}` at
$`\kappa = (5, 3; -8)`* is $`s < 3`: on $`t_2`, $`a_{s_1} = (-3, 5)` and
$`a_{s_1} + s_1 2\rho_{nc} = (0, 2)` both have the value $`3`, one less than $`A_{s_1} = (-2, 2)`,
so the slope $`3` is admitted by the bounds $`A_w` only. -/
theorem forall_lt_or_lt_siegelSlope_five_three (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
            (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) ∨
          s < siegelSlope ((w⁻¹ * shortReflection) •
              (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
            w⁻¹ • twoParabolicWeylVector rootPairing base leviSet)) ↔
      s < 3 := by
  rw [forall_lt_or_lt_siegelSlope_iff (by norm_num) (by norm_num)]
  norm_num

end TauCeti.SiegelThreefold
