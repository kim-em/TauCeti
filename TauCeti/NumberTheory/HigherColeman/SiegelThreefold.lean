/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.WeylAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.BaseChange
public import TauCeti.NumberTheory.HigherColeman.Weight
public import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Chamber
import TauCeti.LinearAlgebra.RootSystem.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Automorphism
import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.LinearAlgebra.TensorProduct.ZSMul
import TauCeti.NumberTheory.HigherColeman.BundleWeight
import scripts.DocRoles

set_option doc.verso true

/-!
# The four weights of the Siegel threefold

The Siegel threefold is the Shimura variety of $`\operatorname{GSp}_4`. In the higher Hida and
Coleman theory of Boxer and Pilloni its strata are indexed by Kostant's representatives $`{}^M W` of
the cosets $`W_M \backslash W`, where $`M = \operatorname{GL}_2 \times \operatorname{GL}_1` is the
Levi subgroup of the Siegel parabolic. To a stratum $`w` and a weight $`\nu` of the torus they
attach the weight $`\kappa_w(\nu) = -w_0,M w (\nu + \rho) - \rho`
({name}`TauCeti.stratumBundleWeight`); when it is $`M`-dominant, that is $`\kappa_1 \ge \kappa_2` in
the derived coordinates below, it is the weight of an automorphic vector bundle. This file computes
the four weights $`\kappa_w(\nu)` as lattice weights, for every $`\nu` and with no dominance
condition, their Serre duals, and the strata compatible with the weights $`(k + 2, 2)`, on the root
datum {name}`TauCeti.gspRootDatum` of $`\operatorname{GSp}_4` with the conventions of Boxer and
Pilloni.

## Conventions

A weight of the diagonal torus $`\operatorname{diag}(z_1, z_2, t/z_1, t/z_2)` is written $`(m, u)`
for the character $`t^m z_1^{u_1} z_2^{u_2}` ({name}`TauCeti.SymplecticSimilitude.Weight`, where
$`u_1 = u 0` and $`u_2 = u 1`). Boxer and Pilloni write it $`(u_1, u_2; k)`, with central coordinate
$`k = 2m + u_1 + u_2` ({name}`TauCeti.SymplecticSimilitude.coverPullback`); $`(u_1, u_2)` are its
derived coordinates.

Their parabolic is the lower Siegel parabolic and their Borel subgroup lies inside it, so their
positive roots are not those of {name}`TauCeti.gspBase`. Their base is a second base of the same
root datum, {forward}`TauCeti.SiegelThreefold.integralBase`: the image of {name}`TauCeti.gspBase`
under the reflection in $`e_1 + e_2 - e_t`, where $`e_t` is the multiplier weight. Its simple roots
are $`e_1 - e_2` and $`e_t - 2e_1`, and its positive roots are $`e_1 - e_2`, $`e_t - 2e_1`,
$`e_t - 2e_2` and $`e_t - e_1 - e_2`. So $`2\rho = (3, (-2, -4))`, that is $`\rho = (-1, -2)` in
derived coordinates, $`2\rho_{nc} = (3, (-3, -3))`, both of central degree $`0`, and a weight is
dominant exactly when $`0 \ge u_1 \ge u_2`.

The Weyl vector $`\rho` needs $`2` to be invertible, so the weights $`\kappa_w(\nu)` live in the
rational weight space $`\mathbb{Q} \otimes X\cdot(T)` of
{forward}`TauCeti.SiegelThreefold.rootPairing`, with the base
{forward}`TauCeti.SiegelThreefold.base`; a lattice weight $`(m, u)` is $`1 \otimes (m, u)` there.
The Siegel Levi is the set $`\{e_1 - e_2\}` ({forward}`TauCeti.SiegelThreefold.leviSet`) of simple
roots. Its Weyl group is $`\{1, s_0\}`, so $`w_0,M = s_0`, where $`s_0` and $`s_1` are the
reflections in $`e_1 - e_2` and $`e_t - 2e_1` ({forward}`TauCeti.SiegelThreefold.shortReflection`,
{forward}`TauCeti.SiegelThreefold.longReflection`). In the coordinates of Boxer and Pilloni,
$`s_0(u_1, u_2; k) = (u_2, u_1; k)` and $`s_1(u_1, u_2; k) = (-u_1, u_2; k)`.

## The four weights

Kostant's representatives are $`1, s_1, s_1s_0, s_1s_0s_1`
({forward}`TauCeti.SiegelThreefold.kostantRep`), of lengths $`0, 1, 2, 3`; on derived coordinates
they act by $`(a, b) \mapsto (a, b), (-a, b), (-b, a), (-b, -a)`. The weight $`\kappa_r(\nu)` of the
representative of length $`r` is {forward_lean}`TauCeti.SiegelThreefold.bundleWeight r ν`; in
derived coordinates

* $`\kappa_0(\nu) = (3 - \nu_2, 3 - \nu_1)`, $`\kappa_1(\nu) = (3 - \nu_2, \nu_1 + 1)`,
* $`\kappa_2(\nu) = (2 - \nu_1, \nu_2)`, $`\kappa_3(\nu) = (\nu_1, \nu_2)`,

and its central coordinate is the negative of that of $`\nu`. The derived coordinates alone do not
determine a weight of $`\operatorname{GSp}_4`: the multiplier coordinate of the character lattice
restores the central one.

## Main definitions

* {forward}`TauCeti.SiegelThreefold.integralBase`: the base of Boxer and Pilloni of
  {name}`TauCeti.gspRootDatum`.
* {forward}`TauCeti.SiegelThreefold.rootPairing` and {forward}`TauCeti.SiegelThreefold.base`: the
  rational root datum of $`\operatorname{GSp}_4` and its base.
* {forward}`TauCeti.SiegelThreefold.leviSet`: the simple root $`e_1 - e_2` of the Siegel Levi.
* {forward}`TauCeti.SiegelThreefold.shortReflection` and
  {forward}`TauCeti.SiegelThreefold.longReflection`: the simple reflections $`s_0` and $`s_1`.
* {forward}`TauCeti.SiegelThreefold.kostantRep`: Kostant's representatives
  $`1, s_1, s_1s_0, s_1s_0s_1`.
* {forward}`TauCeti.SiegelThreefold.bundleWeight`: the four weights $`\kappa_r(\nu)` on the
  character lattice.

## Main results

* {forward}`TauCeti.SiegelThreefold.twoWeylVector_integralBase`,
  {forward}`TauCeti.SiegelThreefold.weylVector_base` and
  {forward}`TauCeti.SiegelThreefold.twoParabolicWeylVector_base`: $`2\rho`, $`\rho` and
  $`2\rho_{nc}`.
* {forward}`TauCeti.SiegelThreefold.tmul_mem_dominantChamber_iff`: dominance is
  $`0 \ge u_1 \ge u_2`, and {forward}`TauCeti.SiegelThreefold.tmul_mem_dominantChamber_flip_iff`:
  for a coweight $`(e, s)` it is $`s \ge 2e_1 \ge 2e_2`.
* {forward}`TauCeti.SiegelThreefold.isMinimalCosetRep_inv_iff` and
  {forward}`TauCeti.SiegelThreefold.length_kostantRep`: the minimal representatives of
  $`W_M \backslash W` are the four Kostant representatives, of lengths $`0, 1, 2, 3`.
* {forward}`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep`: $`\kappa_w(\nu)` is the
  displayed weight, with central coordinate negated
  ({forward}`TauCeti.SiegelThreefold.centralDegree_bundleWeight`), and
  {forward}`TauCeti.SiegelThreefold.stratumTorusWeight_bundleWeight`: $`\nu_w(\kappa_w(\nu)) = \nu`.
* {forward}`TauCeti.SiegelThreefold.serreDualWeight_one_tmul`: the Serre dual of $`\kappa` is
  $`(3 - \kappa_2, 3 - \kappa_1)`, and
  {forward}`TauCeti.SiegelThreefold.serreDualWeight_stratumBundleWeight_kostantRep`: Serre duality
  exchanges $`\kappa_r` with $`\kappa_{3 - r}`.
* {forward}`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_zero_neg_two`: $`\nu = (0, -2)`
  gives $`(5, 3), (5, 1), (2, -2), (0, -2)`, and
  {forward}`TauCeti.SiegelThreefold.stratumTorusWeight_kostantRep_zero_neg_two`: substituting each
  returns $`\nu`.
* {forward}`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_zero_eq_kostantRep_one_iff`: the
  singular wall $`\nu_1 = 1`, where $`\kappa_0(\nu) = \kappa_1(\nu)`;
  {forward}`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_one_one_sub` computes it at
  $`\nu = (1, 1 - k)`.
* {forward}`TauCeti.SiegelThreefold.serreDualWeight_five_three` and
  {forward}`TauCeti.SiegelThreefold.serreDualWeight_five_one`: $`(5, 3) \leftrightarrow (0, -2)` and
  $`(5, 1) \leftrightarrow (2, -2)`.
* {forward}`TauCeti.SiegelThreefold.plusCompatibleStrata_add_two_two`: for $`k \ge 0` the strata
  compatible with $`\kappa = (k + 2, 2)` for the $`+` supports are the first two representatives.

## References

* G. Boxer and V. Pilloni, _Higher Hida theory for Siegel modular forms_, §3.1.
* G. Boxer and V. Pilloni, _Higher Coleman theory_, §§1.1–1.3 and §5.14.3.
-/

public section

open TensorProduct

namespace TauCeti.SiegelThreefold

open GLSymplecticFin SymplecticSimilitude RootPairing

/-! ### The base of Boxer and Pilloni -/

/-- *The base of Boxer and Pilloni* of the root datum of $`\operatorname{GSp}_4`, with simple roots
$`e_1 - e_2` and $`e_t - 2e_1`: the image of {name}`TauCeti.gspBase` under the reflection in
$`e_1 + e_2 - e_t`. Its positive roots are $`e_1 - e_2`, $`e_t - 2e_1`, $`e_t - 2e_2` and
$`e_t - e_1 - e_2`. -/
noncomputable def integralBase : (gspRootDatum.{0} 2).Base :=
  (gspBase.{0} 2).map (RootPairing.Equiv.reflection _ (.positiveSum 0 1 Fin.zero_lt_one))

/-- {name}`TauCeti.SiegelThreefold.integralBase` is the image of {name}`TauCeti.gspBase` under the
reflection in $`e_1 + e_2 - e_t`. -/
theorem integralBase_def :
    integralBase =
      (gspBase.{0} 2).map (RootPairing.Equiv.reflection _ (.positiveSum 0 1 Fin.zero_lt_one)) :=
  (rfl)

/-- The simple roots of {name}`TauCeti.SiegelThreefold.integralBase` are $`e_1 - e_2` and
$`e_t - 2e_1`. -/
theorem mem_integralBase_support (p : RootSubgroupIndex 2) :
    p ∈ integralBase.support ↔ p = .difference 0 1 Fin.zero_ne_one ∨ p = .negativeLong 0 := by
  have h₀ : (gspRootDatum.{0} 2).reflectionPerm (.positiveSum 0 1 Fin.zero_lt_one)
      (Symplectic.diagonalSimpleRootIndex 2 0) = .difference 0 1 Fin.zero_ne_one := by
    rw [Symplectic.diagonalSimpleRootIndex_of_lt 0 (by decide)]
    exact (gspRootDatum_reflectionPerm_eq_iff 2).2 (by ext ⟨a⟩; fin_cases a <;> simp)
  have h₁ : (gspRootDatum.{0} 2).reflectionPerm (.positiveSum 0 1 Fin.zero_lt_one)
      (Symplectic.diagonalSimpleRootIndex 2 1) = .negativeLong 0 := by
    rw [Symplectic.diagonalSimpleRootIndex_of_not_lt 1 (by decide)]
    exact (gspRootDatum_reflectionPerm_eq_iff 2).2 (by ext ⟨a⟩; fin_cases a <;> simp)
  rw [integralBase, Base.mem_support_map_iff, mem_gspBase_support]
  simp only [Equiv.eq_symm_apply, Fin.exists_fin_two, RootPairing.Equiv.reflection_indexEquiv, h₀,
    h₁]
  exact or_congr eq_comm eq_comm

/-- The root $`e_i - e_j` is positive for {name}`TauCeti.SiegelThreefold.integralBase` exactly when
$`i < j`. -/
@[simp]
theorem integralBase_isPos_difference_iff {i j : Fin 2} (hij : i ≠ j) :
    integralBase.IsPos (.difference i j hij) ↔ i < j := by
  have h : integralBase.IsPos (.difference 0 1 Fin.zero_ne_one) :=
    Base.isPos_of_mem_support ((mem_integralBase_support _).2 (Or.inl rfl))
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact iff_of_true h (by decide)
  · exact iff_of_false (not_isPos_of_root_eq_neg h (by simp)) (by decide)
  · exact absurd rfl hij

/-- The root $`e_t - e_1 - e_2` is positive for {name}`TauCeti.SiegelThreefold.integralBase`. -/
@[simp]
theorem integralBase_isPos_negativeSum {i j : Fin 2} (hij : i < j) :
    integralBase.IsPos (.negativeSum i j hij) := by
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  refine ((integralBase_isPos_difference_iff Fin.zero_ne_one).2 Fin.zero_lt_one).add
    (Base.isPos_of_mem_support ((mem_integralBase_support _).2 (Or.inr rfl))) ?_
  ext ⟨a⟩
  · fin_cases a <;> simp
  · simp

/-- The roots $`e_t - 2e_i` are positive for {name}`TauCeti.SiegelThreefold.integralBase`. -/
@[simp]
theorem integralBase_isPos_negativeLong (i : Fin 2) : integralBase.IsPos (.negativeLong i) := by
  fin_cases i
  · exact Base.isPos_of_mem_support ((mem_integralBase_support _).2 (Or.inr rfl))
  · refine (integralBase_isPos_negativeSum Fin.zero_lt_one).add
      ((integralBase_isPos_difference_iff Fin.zero_ne_one).2 Fin.zero_lt_one) ?_
    ext ⟨a⟩
    · fin_cases a <;> simp
    · simp

/-- The roots $`2e_i - e_t` are negative for {name}`TauCeti.SiegelThreefold.integralBase`. -/
@[simp]
theorem not_integralBase_isPos_positiveLong (i : Fin 2) :
    ¬integralBase.IsPos (.positiveLong i) :=
  not_isPos_of_root_eq_neg (integralBase_isPos_negativeLong i) (by simp)

/-- The root $`e_1 + e_2 - e_t` is negative for {name}`TauCeti.SiegelThreefold.integralBase`. -/
@[simp]
theorem not_integralBase_isPos_positiveSum {i j : Fin 2} (hij : i < j) :
    ¬integralBase.IsPos (.positiveSum i j hij) :=
  not_isPos_of_root_eq_neg (integralBase_isPos_negativeSum hij) (by simp)

/-- *The sum of the positive roots* of {name}`TauCeti.SiegelThreefold.integralBase` is
$`2\rho = (3, (-2, -4))`: the sum of $`e_1 - e_2`, $`e_t - 2e_1`, $`e_t - 2e_2` and
$`e_t - e_1 - e_2`. -/
theorem twoWeylVector_integralBase :
    twoWeylVector (gspRootDatum.{0} 2) integralBase = toGspCharacterLattice 2 (3, ![-2, -4]) := by
  classical
  have hpos : posRootsFinset (gspRootDatum.{0} 2) integralBase =
      {.difference 0 1 Fin.zero_ne_one, .negativeLong 0, .negativeLong 1,
        .negativeSum 0 1 Fin.zero_lt_one} := by
    ext p
    simp only [mem_posRootsFinset, mem_posRoots, Finset.mem_insert, Finset.mem_singleton]
    rcases p with i | i | ⟨i, j, hij⟩ | ⟨i, j, hij⟩ | ⟨i, j, hij⟩
    · simp
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp_all
    · simp
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      simp
  rw [twoWeylVector_def, hpos, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  ext ⟨a⟩
  · fin_cases a <;> simp
  · simp

/-- *Dominance for {name}`TauCeti.SiegelThreefold.integralBase`*: a weight $`(m, u)` is dominant
exactly when $`0 \ge u_1 \ge u_2`. -/
theorem toGspCharacterLattice_mem_dominantChamber_integralBase_iff (wt : Weight 2) :
    toGspCharacterLattice 2 wt ∈ dominantChamber (gspRootDatum.{0} 2) integralBase ↔
      wt.2 1 ≤ wt.2 0 ∧ wt.2 0 ≤ 0 := by
  simp only [mem_dominantChamber, mem_integralBase_support, forall_eq_or_imp, forall_eq,
    coroot'_difference_toGspCharacterLattice, coroot'_negativeLong_toGspCharacterLattice]
  omega

/-! ### The rational root datum -/

/-- *The rational root datum of $`\operatorname{GSp}_4`*: {name}`TauCeti.gspRootDatum` with its
scalars extended to $`\mathbb{Q}`, on $`\mathbb{Q} \otimes X\cdot(T)` and
$`\mathbb{Q} \otimes X_*(T)`. The Weyl vector $`\rho`, and with it the weights $`\kappa_w(\nu)`,
live in $`\mathbb{Q} \otimes X\cdot(T)`, where a lattice weight $`(m, u)` is $`1 \otimes (m, u)`. -/
noncomputable abbrev rootPairing := (gspRootDatum.{0} 2).baseChange ℚ

/-- The base of Boxer and Pilloni of the rational root datum of $`\operatorname{GSp}_4`. -/
noncomputable def base : rootPairing.Base :=
  integralBase.baseChange ℚ

/-- {name}`TauCeti.SiegelThreefold.base` is {name}`TauCeti.SiegelThreefold.integralBase` over
$`\mathbb{Q}`. -/
theorem base_def : base = integralBase.baseChange ℚ :=
  (rfl)

/-- The simple roots of {name}`TauCeti.SiegelThreefold.base` are $`e_1 - e_2` and $`e_t - 2e_1`. -/
theorem mem_base_support (p : RootSubgroupIndex 2) :
    p ∈ base.support ↔ p = .difference 0 1 Fin.zero_ne_one ∨ p = .negativeLong 0 := by
  rw [base, Base.support_baseChange, mem_integralBase_support]

/-- The positive roots of {name}`TauCeti.SiegelThreefold.base` are those of
{name}`TauCeti.SiegelThreefold.integralBase`. -/
@[simp]
theorem base_isPos_iff (p : RootSubgroupIndex 2) : base.IsPos p ↔ integralBase.IsPos p := by
  rw [base, Base.isPos_baseChange_iff]

/-- *The Weyl vector* of {name}`TauCeti.SiegelThreefold.base` is
$`\rho = \tfrac{1}{2} \otimes (3, (-2, -4))`, that is $`(-1, -2)` in derived coordinates, of central
degree $`0`. -/
theorem weylVector_base :
    weylVector rootPairing base = (⅟2 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (3, ![-2, -4]) := by
  rw [base, RootPairing.weylVector_baseChange, twoWeylVector_integralBase]

/-- The $`\rho`-shift of a lattice weight {lean}`ν` is
$`\nu + \rho = \tfrac{1}{2} \otimes (2\nu + (3, (-2, -4)))`. -/
theorem one_tmul_add_weylVector (ν : Weight 2) :
    (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν + weylVector rootPairing base =
      (⅟2 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ((2 : ℤ) • ν + (3, ![-2, -4])) := by
  rw [weylVector_base, ← invOf_two_tmul_two_zsmul, ← map_zsmul, ← tmul_add, ← map_add]

/-- *Dominance for {name}`TauCeti.SiegelThreefold.base`*: for $`a > 0`, the weight
$`a \otimes (m, u)` is dominant exactly when $`0 \ge u_1 \ge u_2`. -/
theorem tmul_mem_dominantChamber_iff {a : ℚ} (ha : 0 < a) (wt : Weight 2) :
    a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt ∈ dominantChamber rootPairing base ↔
      wt.2 1 ≤ wt.2 0 ∧ wt.2 0 ≤ 0 :=
  (tmul_mem_dominantChamber_baseChange_iff _ integralBase ha _).trans
    (toGspCharacterLattice_mem_dominantChamber_integralBase_iff wt)

/-- *The pairing in coordinates*: the pairing of the weight $`a \otimes (u, m)` with the coweight
$`b \otimes (e, s)` is $`ab (u_1e_1 + u_2e_2 + ms)`. -/
theorem toLinearMap_tmul_tmul (a b : ℚ) (x : (ULift.{0} (Fin 2) →₀ ℤ) × ℤ)
    (t : (ULift.{0} (Fin 2) → ℤ) × ℤ) :
    rootPairing.toLinearMap (a ⊗ₜ[ℤ] x) (b ⊗ₜ[ℤ] t) =
      a * b * (x.1 ⟨0⟩ * t.1 ⟨0⟩ + x.1 ⟨1⟩ * t.1 ⟨1⟩ + x.2 * t.2 : ℤ) := by
  rw [baseChange_toLinearMap, LinearMap.baseChangePairing_tmul_tmul, gspRootDatum_toLinearMap_apply,
    SplitTorus.dotPairing_apply, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _,
    ← Equiv.ulift.symm.sum_comp, Fin.sum_univ_two]
  simp

/-- *Dominance of coweights for {name}`TauCeti.SiegelThreefold.base`*: for $`a > 0`, the coweight
$`a \otimes (e, s)` is dominant exactly when $`e_2 \le e_1` and $`2e_1 \le s`. -/
theorem tmul_mem_dominantChamber_flip_iff {a : ℚ} (ha : 0 < a) (t : (ULift.{0} (Fin 2) → ℤ) × ℤ) :
    a ⊗ₜ[ℤ] t ∈ dominantChamber rootPairing.flip base.flip ↔
      t.1 ⟨1⟩ ≤ t.1 ⟨0⟩ ∧ 2 * t.1 ⟨0⟩ ≤ t.2 := by
  simp only [mem_dominantChamber, Base.flip_support, mem_base_support, forall_eq_or_imp, forall_eq,
    coroot', flip_toLinearMap, flip_coroot, LinearMap.flip_apply, baseChange_root,
    toLinearMap_tmul_tmul, gspRootDatum_root_difference, gspRootDatum_root_negativeLong, one_mul,
    mul_nonneg_iff_of_pos_left ha, Int.cast_nonneg_iff]
  simp

/-! ### The simple reflections -/

/-- The simple reflection $`s_0` in the root $`e_1 - e_2`. On the coordinates $`(u_1, u_2; k)` of
Boxer and Pilloni it is $`(u_1, u_2; k) \mapsto (u_2, u_1; k)`, and it is the longest element
$`w_0,M` of the Weyl group of the Siegel Levi. -/
noncomputable def shortReflection : rootPairing.weylGroup :=
  weylGroup.ofIdx rootPairing (.difference 0 1 Fin.zero_ne_one)

/-- $`s_0` is the reflection in the root $`e_1 - e_2`. -/
theorem shortReflection_def :
    shortReflection = weylGroup.ofIdx rootPairing (.difference 0 1 Fin.zero_ne_one) :=
  (rfl)

/-- The simple reflection $`s_1` in the root $`e_t - 2e_1`. On the coordinates $`(u_1, u_2; k)` of
Boxer and Pilloni it is $`(u_1, u_2; k) \mapsto (-u_1, u_2; k)`. -/
noncomputable def longReflection : rootPairing.weylGroup :=
  weylGroup.ofIdx rootPairing (.negativeLong 0)

/-- $`s_1` is the reflection in the root $`e_t - 2e_1`. -/
theorem longReflection_def : longReflection = weylGroup.ofIdx rootPairing (.negativeLong 0) :=
  (rfl)

/-- $`s_0` is an involution. -/
@[simp]
theorem shortReflection_mul_self : shortReflection * shortReflection = 1 :=
  weylGroup.ofIdx_mul_self _ _

/-- $`s_1` is an involution. -/
@[simp]
theorem longReflection_mul_self : longReflection * longReflection = 1 :=
  weylGroup.ofIdx_mul_self _ _

/-- $`s_0` is its own inverse. -/
@[simp]
theorem shortReflection_inv : shortReflection⁻¹ = shortReflection :=
  weylGroup.ofIdx_inv_eq _ _

/-- $`s_1` is its own inverse. -/
@[simp]
theorem longReflection_inv : longReflection⁻¹ = longReflection :=
  weylGroup.ofIdx_inv_eq _ _

/-- $`s_0` is the simple reflection of the Coxeter system of {name}`TauCeti.SiegelThreefold.base` at
$`e_1 - e_2`. -/
theorem weylCoxeterSystem_simple_difference
    (h : RootSubgroupIndex.difference 0 1 Fin.zero_ne_one ∈ base.support) :
    (weylCoxeterSystem rootPairing base).simple ⟨.difference 0 1 Fin.zero_ne_one, h⟩ =
      shortReflection :=
  weylCoxeterSystem_simple _ _ _

/-- $`s_1` is the simple reflection of the Coxeter system of {name}`TauCeti.SiegelThreefold.base` at
$`e_t - 2e_1`. -/
theorem weylCoxeterSystem_simple_negativeLong
    (h : RootSubgroupIndex.negativeLong 0 ∈ base.support) :
    (weylCoxeterSystem rootPairing base).simple ⟨.negativeLong 0, h⟩ = longReflection :=
  weylCoxeterSystem_simple _ _ _

/-- $`s_0` exchanges the two pairs: $`(m, u_1, u_2) \mapsto (m, u_2, u_1)`. -/
theorem shortReflection_smul_tmul (a : ℚ) (wt : Weight 2) :
    shortReflection • (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a ⊗ₜ[ℤ] toGspCharacterLattice 2 (permWeight (Equiv.swap 0 1) wt) := by
  rw [shortReflection, weylGroup.ofIdx_smul, Equiv.reflection_smul, baseChange_reflection_tmul,
    reflection_difference_toGspCharacterLattice]

/-- $`s_1` flips the first pair: $`(m, u_1, u_2) \mapsto (m + u_1, -u_1, u_2)`. -/
theorem longReflection_smul_tmul (a : ℚ) (wt : Weight 2) :
    longReflection • (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a ⊗ₜ[ℤ] toGspCharacterLattice 2 (flipWeight 0 wt) := by
  rw [longReflection, weylGroup.ofIdx_smul, Equiv.reflection_smul, baseChange_reflection_tmul,
    reflection_negativeLong_toGspCharacterLattice]

private theorem permWeight_swap_zero_one (wt : Weight 2) :
    permWeight (Equiv.swap 0 1) wt = (wt.1, ![wt.2 1, wt.2 0]) := by
  ext i
  · simp
  · fin_cases i <;> simp

private theorem flipWeight_zero (wt : Weight 2) :
    flipWeight 0 wt = (wt.1 + wt.2 0, ![-wt.2 0, wt.2 1]) := by
  ext i
  · simp
  · fin_cases i <;> simp

/-! ### The Siegel Levi -/

/-- *The Siegel Levi* $`M = \operatorname{GL}_2 \times \operatorname{GL}_1`, as its set
$`\{e_1 - e_2\}` of simple roots. -/
def leviSet : Set base.support :=
  {⟨.difference 0 1 Fin.zero_ne_one, (mem_base_support _).2 (Or.inl rfl)⟩}

/-- The only simple root of the Siegel Levi is $`e_1 - e_2`. -/
@[simp]
theorem mem_leviSet {p : base.support} :
    p ∈ leviSet ↔ (p : RootSubgroupIndex 2) = .difference 0 1 Fin.zero_ne_one := by
  rw [leviSet, Set.mem_singleton_iff, Subtype.ext_iff]

/-- *The Weyl group of the Siegel Levi* is $`\{1, s_0\}`. -/
theorem eq_one_or_eq_shortReflection_of_mem_parabolic {v : rootPairing.weylGroup}
    (hv : v ∈ (weylCoxeterSystem rootPairing base).parabolic leviSet) :
    v = 1 ∨ v = shortReflection := by
  rwa [leviSet, CoxeterSystem.mem_parabolic_singleton_iff,
    weylCoxeterSystem_simple_difference] at hv

/-- $`s_0` lies in the Weyl group of the Siegel Levi. -/
@[simp]
theorem shortReflection_mem_parabolic :
    shortReflection ∈ (weylCoxeterSystem rootPairing base).parabolic leviSet := by
  rw [← weylCoxeterSystem_simple_difference ((mem_base_support _).2 (Or.inl rfl))]
  exact CoxeterSystem.simple_mem_parabolic _ (mem_leviSet.mpr rfl)

/-- *$`s_0` is the longest element $`w_0,M`* of the Weyl group of the Siegel Levi. -/
theorem length_le_length_shortReflection {v : rootPairing.weylGroup}
    (hv : v ∈ (weylCoxeterSystem rootPairing base).parabolic leviSet) :
    (weylCoxeterSystem rootPairing base).length v ≤
      (weylCoxeterSystem rootPairing base).length shortReflection := by
  rw [leviSet] at hv
  rw [← weylCoxeterSystem_simple_difference ((mem_base_support _).2 (Or.inl rfl))]
  exact (weylCoxeterSystem rootPairing base).length_le_length_simple_of_mem_parabolic_singleton hv

/-- *The sum of the noncompact positive roots* is $`2\rho_{nc} = 1 \otimes (3, (-3, -3))`, that is
$`(-3, -3)` in derived coordinates, of central degree $`0`. -/
theorem twoParabolicWeylVector_base :
    twoParabolicWeylVector rootPairing base leviSet =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (3, ![-3, -3]) := by
  have h := smul_weylVector_eq_twoParabolicWeylVector_sub shortReflection_mem_parabolic
    (fun v hv ↦ length_le_length_shortReflection hv)
  rw [eq_sub_iff_add_eq, weylVector_base, shortReflection_smul_tmul, ← tmul_add,
    ← map_add] at h
  rw [← h, ← invOf_two_tmul_two_zsmul, ← map_zsmul]
  congr 2
  ext i
  · simp [permWeight_apply]
  · fin_cases i <;> simp [permWeight_apply, Matrix.vecHead, Matrix.vecTail]

/-! ### Kostant's representatives -/

/-- *Kostant's representatives* $`1, s_1, s_1s_0, s_1s_0s_1` of the cosets $`W_M \backslash W` of
the Weyl group of the Siegel Levi, listed by length
({forward}`TauCeti.SiegelThreefold.length_kostantRep`). They are the minimal representatives
({forward}`TauCeti.SiegelThreefold.isMinimalCosetRep_inv_iff`).
-/
noncomputable def kostantRep : Fin 4 → rootPairing.weylGroup :=
  ![1, longReflection, longReflection * shortReflection,
    longReflection * shortReflection * longReflection]

/-- The representative of length $`0` is $`1`. -/
@[simp]
theorem kostantRep_zero : kostantRep 0 = 1 :=
  (rfl)

/-- The representative of length $`1` is $`s_1`. -/
@[simp]
theorem kostantRep_one : kostantRep 1 = longReflection :=
  (rfl)

/-- The representative of length $`2` is $`s_1s_0`. -/
@[simp]
theorem kostantRep_two : kostantRep 2 = longReflection * shortReflection :=
  (rfl)

/-- The representative of length $`3` is $`s_1s_0s_1`. -/
@[simp]
theorem kostantRep_three : kostantRep 3 = longReflection * shortReflection * longReflection :=
  (rfl)

/-- *Kostant's representatives in coordinates*: on derived coordinates they act by
$`(a, b) \mapsto (a, b), (-a, b), (-b, a), (-b, -a)`, and the multiplier coordinate moves so that
the central degree $`2m + u_1 + u_2` is kept. -/
theorem kostantRep_smul_tmul (r : Fin 4) (a : ℚ) (wt : Weight 2) :
    kostantRep r • (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![wt, (wt.1 + wt.2 0, ![-wt.2 0, wt.2 1]), (wt.1 + wt.2 1, ![-wt.2 1, wt.2 0]),
          (wt.1 + wt.2 0 + wt.2 1, ![-wt.2 1, -wt.2 0])] r) := by
  fin_cases r <;>
    simp [mul_smul, shortReflection_smul_tmul, longReflection_smul_tmul, permWeight_swap_zero_one,
      flipWeight_zero]

/-- The simple root $`e_1 - e_2` of {name}`TauCeti.SiegelThreefold.base`. -/
private def shortIndex : base.support :=
  ⟨.difference 0 1 Fin.zero_ne_one, (mem_base_support _).2 (Or.inl rfl)⟩

/-- The simple root $`e_t - 2e_1` of {name}`TauCeti.SiegelThreefold.base`. -/
private def longIndex : base.support :=
  ⟨.negativeLong 0, (mem_base_support _).2 (Or.inr rfl)⟩

private theorem pair_shortIndex_longIndex :
    ({shortIndex, longIndex} : Set base.support) = Set.univ := by
  ext ⟨p, hp⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true, shortIndex,
    longIndex, Subtype.mk.injEq]
  exact (mem_base_support p).1 hp

/-- The Cartan integers of the two simple roots are $`-1` and $`-2`, so $`s_0 s_1` has Coxeter order
$`4`: the Weyl group is dihedral of order $`8`. -/
private theorem coxeterMatrixOfBase_shortIndex_longIndex :
    coxeterMatrixOfBase rootPairing base shortIndex longIndex = 4 := by
  simp only [coxeterMatrixOfBase_apply, Base.cartanMatrix, Base.cartanMatrixIn_def,
    baseChange_pairingIn, pairingIn_eq_pairing, shortIndex, longIndex, ← root_coroot_eq_pairing]
  simp [Symplectic.diagonalRootDatum_coroot_negativeLong,
    Symplectic.diagonalRootDatum_coroot_difference, SplitTorus.dotPairing_apply,
    Finsupp.sum_fintype, Pi.single_apply, Finsupp.single_apply]

/-- The inverse of the Kostant representative of length {lean}`r` is the alternating word of length
{lean}`r` in $`s_0` and $`s_1` ending in $`s_1`. -/
private theorem inv_kostantRep (r : Fin 4) :
    (kostantRep r)⁻¹ =
      (weylCoxeterSystem rootPairing base).wordProd
        (CoxeterSystem.alternatingWord shortIndex longIndex r) := by
  fin_cases r <;>
    simp [CoxeterSystem.alternatingWord, shortIndex, longIndex, ← shortReflection_def,
      ← longReflection_def, mul_assoc]

/-- Kostant's representatives are minimal representatives of the cosets $`W_M w`: $`w^{-1}` has no
descent in the Siegel Levi. -/
@[simp↓]
theorem isMinimalCosetRep_kostantRep_inv (r : Fin 4) :
    (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet (kostantRep r)⁻¹ := by
  set cs := weylCoxeterSystem rootPairing base
  rw [CoxeterSystem.isMinimalCosetRep_iff]
  intro p hp
  obtain rfl : p = shortIndex := Subtype.ext (mem_leviSet.1 hp)
  have h₁ := (cs.isReduced_alternatingWord (i := shortIndex) (i' := longIndex) (m := r)
    (Or.inl (by rw [coxeterMatrixOfBase_shortIndex_longIndex]; omega))).eq
  have h₂ := (cs.isReduced_alternatingWord (i := longIndex) (i' := shortIndex) (m := r + 1)
    (Or.inl (by
      rw [(coxeterMatrixOfBase rootPairing base).symmetric,
        coxeterMatrixOfBase_shortIndex_longIndex]
      omega))).eq
  rw [CoxeterSystem.alternatingWord_succ, CoxeterSystem.wordProd_concat] at h₂
  rw [CoxeterSystem.IsRightDescent, inv_kostantRep, h₂, h₁]
  simp

/-- *Kostant's representatives have lengths $`0, 1, 2, 3`.* -/
@[simp↓]
theorem length_kostantRep (r : Fin 4) :
    (weylCoxeterSystem rootPairing base).length (kostantRep r) = r := by
  rw [← CoxeterSystem.length_inv, inv_kostantRep,
    ((weylCoxeterSystem rootPairing base).isReduced_alternatingWord
      (Or.inl (by rw [coxeterMatrixOfBase_shortIndex_longIndex]; omega))).eq,
    CoxeterSystem.length_alternatingWord]

/-- *The minimal representatives of $`W_M \backslash W` are Kostant's representatives*: {lean}`w` is
the minimal representative of its coset $`W_M w` exactly when it is one of
$`1, s_1, s_1s_0, s_1s_0s_1`.
-/
theorem isMinimalCosetRep_inv_iff {w : rootPairing.weylGroup} :
    (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ ↔
      w ∈ Set.range kostantRep := by
  refine ⟨fun hw ↦ ?_, by rintro ⟨r, rfl⟩; exact isMinimalCosetRep_kostantRep_inv r⟩
  set cs := weylCoxeterSystem rootPairing base
  have hdesc : ¬cs.IsRightDescent w⁻¹ shortIndex :=
    cs.isMinimalCosetRep_iff.1 hw shortIndex (mem_leviSet.2 rfl)
  have hpar : w⁻¹ ∈ cs.parabolic {shortIndex, longIndex} := by
    rw [pair_shortIndex_longIndex, cs.parabolic_univ]
    exact Subgroup.mem_top _
  have hlt := cs.length_lt_of_mem_parabolic_pair_of_not_isRightDescent
    (by rw [coxeterMatrixOfBase_shortIndex_longIndex]; norm_num) hpar hdesc
  rw [coxeterMatrixOfBase_shortIndex_longIndex] at hlt
  refine ⟨⟨cs.length w⁻¹, hlt⟩, inv_injective ?_⟩
  rw [inv_kostantRep]
  exact cs.wordProd_alternatingWord_eq_of_mem_parabolic_pair_of_not_isRightDescent hpar hdesc

/-! ### The four weights -/

/-- *The four weights* $`\kappa_r(\nu)` of the Siegel threefold on the character lattice of
$`\operatorname{GSp}_4`: the bundle weight $`\kappa_w(\nu)` of the torus weight $`\nu = (m, u)` on
the stratum of Kostant's representative $`w` of length {lean}`r`
({forward}`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep`). In derived coordinates they are
$`(3 - \nu_2, 3 - \nu_1)`, $`(3 - \nu_2, \nu_1 + 1)`, $`(2 - \nu_1, \nu_2)` and $`(\nu_1, \nu_2)`,
and the central coordinate of $`\kappa_r(\nu)` is that of {lean}`ν` negated
({forward}`TauCeti.SiegelThreefold.centralDegree_bundleWeight`). -/
def bundleWeight (r : Fin 4) (ν : Weight 2) : Weight 2 :=
  ![(-ν.1 - 3, ![3 - ν.2 1, 3 - ν.2 0]),
    (-ν.1 - ν.2 0 - 2, ![3 - ν.2 1, ν.2 0 + 1]),
    (-ν.1 - ν.2 1 - 1, ![2 - ν.2 0, ν.2 1]),
    (-ν.1 - ν.2 0 - ν.2 1, ν.2)] r

/-- $`\kappa_0(m, u) = (-m - 3, (3 - u_2, 3 - u_1))`. -/
@[simp]
theorem bundleWeight_zero (ν : Weight 2) :
    bundleWeight 0 ν = (-ν.1 - 3, ![3 - ν.2 1, 3 - ν.2 0]) :=
  (rfl)

/-- $`\kappa_1(m, u) = (-m - u_1 - 2, (3 - u_2, u_1 + 1))`. -/
@[simp]
theorem bundleWeight_one (ν : Weight 2) :
    bundleWeight 1 ν = (-ν.1 - ν.2 0 - 2, ![3 - ν.2 1, ν.2 0 + 1]) :=
  (rfl)

/-- $`\kappa_2(m, u) = (-m - u_2 - 1, (2 - u_1, u_2))`. -/
@[simp]
theorem bundleWeight_two (ν : Weight 2) :
    bundleWeight 2 ν = (-ν.1 - ν.2 1 - 1, ![2 - ν.2 0, ν.2 1]) :=
  (rfl)

/-- $`\kappa_3(m, u) = (-m - u_1 - u_2, u)`. -/
@[simp]
theorem bundleWeight_three (ν : Weight 2) :
    bundleWeight 3 ν = (-ν.1 - ν.2 0 - ν.2 1, ν.2) :=
  (rfl)

/-- *The central coordinate of $`\kappa_r(\nu)` is that of {lean}`ν` negated.* -/
@[simp↓]
theorem centralDegree_bundleWeight (r : Fin 4) (ν : Weight 2) :
    centralDegree 2 (bundleWeight r ν) = -centralDegree 2 ν := by
  fin_cases r <;> simp [centralDegree_apply, Fin.sum_univ_two] <;> ring

/-- *The four weights of the Siegel threefold*: on the stratum of Kostant's representative of length
{lean}`r`, the bundle weight $`\kappa_w(\nu) = -w_0,M w (\nu + \rho) - \rho` of a lattice weight
{lean}`ν` is the lattice weight {lean}`TauCeti.SiegelThreefold.bundleWeight r ν`. -/
theorem stratumBundleWeight_kostantRep (r : Fin 4) (ν : Weight 2) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r ν) := by
  rw [← add_left_inj (weylVector rootPairing base), stratumBundleWeight_add_weylVector,
    one_tmul_add_weylVector, one_tmul_add_weylVector, mul_smul, kostantRep_smul_tmul,
    shortReflection_smul_tmul, ← tmul_neg, ← map_neg]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp [permWeight_apply, Matrix.vecHead, Matrix.vecTail]
  all_goals ring

/-- *Substituting $`\kappa_r(\nu)` returns {lean}`ν`*: the torus weight $`\nu_w` of the weight
$`\kappa_r(\nu)` on the stratum of the matching representative $`w` is {lean}`ν`. -/
@[simp↓]
theorem stratumTorusWeight_bundleWeight (r : Fin 4) (ν : Weight 2) :
    stratumTorusWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r ν)) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν := by
  rw [← stratumBundleWeight_kostantRep,
    stratumTorusWeight_stratumBundleWeight shortReflection_mul_self]

/-- *The Serre dual weight* of $`\kappa = (m, u)` is $`\kappa^\vee = (-m - 3, (3 - u_2, 3 - u_1))`:
in derived coordinates $`(3 - \kappa_2, 3 - \kappa_1)`, with the central coordinate negated. -/
theorem serreDualWeight_one_tmul (κ : Weight 2) :
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-κ.1 - 3, ![3 - κ.2 1, 3 - κ.2 0]) := by
  rw [serreDualWeight_def, twoParabolicWeylVector_base, shortReflection_smul_tmul, ← tmul_neg,
    ← tmul_sub, ← map_neg, ← map_sub]
  congr 2
  ext i
  · simp [permWeight_apply]
  · fin_cases i <;> simp [permWeight_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- *Serre duality exchanges $`\kappa_r` with $`\kappa_{3 - r}`*:
$`\kappa_r(\nu)^\vee = \kappa_{3 - r}(\nu^*)`, where $`\nu^* = (-m - u_1 - u_2, u)` has the derived
coordinates of $`\nu = (m, u)` and the negated central coordinate. -/
theorem serreDualWeight_stratumBundleWeight_kostantRep (r : Fin 4) (ν : Weight 2) :
    serreDualWeight rootPairing base leviSet shortReflection
        (stratumBundleWeight rootPairing base shortReflection (kostantRep r)
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν)) =
      stratumBundleWeight rootPairing base shortReflection (kostantRep r.rev)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-ν.1 - ν.2 0 - ν.2 1, ν.2)) := by
  rw [stratumBundleWeight_kostantRep, stratumBundleWeight_kostantRep, serreDualWeight_one_tmul]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-! ### Particular weights -/

/-- *The weights of $`\nu = (0, -2)`*: on the strata of lengths $`0, 1, 2, 3`, the torus weight
$`\nu = (m, (0, -2))` gives the weights $`(5, 3), (5, 1), (2, -2), (0, -2)` in derived coordinates.
-/
theorem stratumBundleWeight_kostantRep_zero_neg_two (m : ℤ) (r : Fin 4) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-m - 3, -m - 2, -m + 1, -m + 2] r, ![![5, 3], ![5, 1], ![2, -2], ![0, -2]] r) := by
  rw [stratumBundleWeight_kostantRep]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  ring

/-- *The weights of $`\nu = (0, -2)` return $`\nu`*: on the strata of lengths $`0, 1, 2, 3`, the
torus weight of $`(5, 3), (5, 1), (2, -2), (0, -2)` in derived coordinates, with the central
coordinates of {name}`TauCeti.SiegelThreefold.stratumBundleWeight_kostantRep_zero_neg_two`, is
$`\nu = (m, (0, -2))`. -/
theorem stratumTorusWeight_kostantRep_zero_neg_two (m : ℤ) (r : Fin 4) :
    stratumTorusWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
          (![-m - 3, -m - 2, -m + 1, -m + 2] r, ![![5, 3], ![5, 1], ![2, -2], ![0, -2]] r)) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2]) := by
  rw [← stratumBundleWeight_kostantRep_zero_neg_two,
    stratumTorusWeight_stratumBundleWeight shortReflection_mul_self]

/-- *The singular wall* $`\nu_1 = 1`: the first two strata give the same weight
$`\kappa_0(\nu) = \kappa_1(\nu)` exactly when $`\nu_1 = 1`. -/
theorem stratumBundleWeight_kostantRep_zero_eq_kostantRep_one_iff (ν : Weight 2) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep 0)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν) =
      stratumBundleWeight rootPairing base shortReflection (kostantRep 1)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 ν) ↔ ν.2 0 = 1 := by
  -- `κ₀(ν) = κ₁(ν)` says that `s₁` fixes `ν` for the dot action.
  have h : (kostantRep 0)⁻¹ * kostantRep 1 = weylGroup.ofIdx rootPairing (.negativeLong 0) := by
    simp [longReflection_def]
  rw [stratumBundleWeight_eq_stratumBundleWeight_iff, h,
    dotAction_ofIdx_eq_self_iff rootPairing base ((mem_base_support _).2 (Or.inr rfl)),
    baseChange_coroot'_tmul, coroot'_negativeLong_toGspCharacterLattice]
  simp

/-- *The weights on the wall*: the torus weight $`\nu = (m, (1, 1 - k))` gives the same weight
$`\kappa_0(\nu) = \kappa_1(\nu) = (-m - 3, (k + 2, 2))` on the first two strata. -/
theorem stratumBundleWeight_kostantRep_one_one_sub (m k : ℤ) :
    stratumBundleWeight rootPairing base shortReflection (kostantRep 0)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![1, 1 - k])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![k + 2, 2]) ∧
    stratumBundleWeight rootPairing base shortReflection (kostantRep 1)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![1, 1 - k])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![k + 2, 2]) := by
  simp only [stratumBundleWeight_kostantRep]
  constructor <;> congr 2 <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- *The Serre duals of $`(5, 3)` and $`(0, -2)`* are $`(0, -2)` and $`(5, 3)`, with the central
coordinate negated. -/
theorem serreDualWeight_five_three (m : ℤ) :
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![5, 3])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![0, -2]) ∧
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![5, 3]) := by
  simp only [serreDualWeight_one_tmul]
  norm_num

/-- *The Serre duals of $`(5, 1)` and $`(2, -2)`* are $`(2, -2)` and $`(5, 1)`, with the central
coordinate negated. -/
theorem serreDualWeight_five_one (m : ℤ) :
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![5, 1])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![2, -2]) ∧
    serreDualWeight rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![2, -2])) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-m - 3, ![5, 1]) := by
  simp only [serreDualWeight_one_tmul]
  norm_num

/-- *The compatible strata of $`\kappa = (k + 2, 2)`*: for $`k \ge 0`, where
$`\kappa + \rho = (k + 1, 0)` is singular, the strata compatible with $`\kappa` for the $`+`
supports are exactly the first two Kostant representatives. On the stratum of length $`r`, $`\kappa`
is $`\kappa_r(\nu)` for $`\nu = (1, 1 - k)`, $`(1, 1 - k)`, $`(-k, 2)` and $`(k + 2, 2)` in derived
coordinates, and $`\nu + \rho` is dominant only for $`r \le 1`. -/
theorem plusCompatibleStrata_add_two_two (m k : ℤ) (hk : 0 ≤ k) :
    plusCompatibleStrata rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k + 2, 2])) =
      {kostantRep 0, kostantRep 1} := by
  have hκ (r : Fin 4) : (m, ![k + 2, 2]) = bundleWeight r
      (![(-m - 3, ![1, 1 - k]), (-m - 3, ![1, 1 - k]), (-m - 3, ![-k, 2]),
        (-m - k - 4, ![k + 2, 2])] r) := by
    fin_cases r <;> ext i <;> try fin_cases i
    all_goals simp
    all_goals ring
  have hr (r : Fin 4) : kostantRep r ∈ plusCompatibleStrata rootPairing base leviSet
      shortReflection ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k + 2, 2])) ↔
        r = 0 ∨ r = 1 := by
    rw [mem_plusCompatibleStrata_iff_stratumTorusWeight, hκ r, stratumTorusWeight_bundleWeight,
      one_tmul_add_weylVector, tmul_mem_dominantChamber_iff (invOf_pos.2 two_pos),
      and_iff_right (isMinimalCosetRep_kostantRep_inv r)]
    fin_cases r <;> simp <;> omega
  ext w
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 (mem_plusCompatibleStrata.1 hw).1
    rcases (hr r).1 hw with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [(hr 0).2 (Or.inl rfl), (hr 1).2 (Or.inr rfl)]

end TauCeti.SiegelThreefold
