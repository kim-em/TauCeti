/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.Combinatorics.PermutationTriple.GeometryType
public import TauCeti.GroupTheory.Subgroup.IsSubnormal
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective
public import TauCeti.NumberTheory.Modular.CosetTriple
public import TauCeti.NumberTheory.Modular.Invariants
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.GeometricLevel
import TauCeti.GroupTheory.GroupAction.Orbit.CycleType
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.NumberTheory.LcmUpto
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Obstructions
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Principal
import scripts.DocRoles

set_option doc.verso true

/-!
# The general level of a subgroup of the modular group

For a subgroup $`\Gamma' \le \operatorname{PSL}(2, \mathbb{Z})` with a numbering
$`e : \operatorname{PSL}(2, \mathbb{Z}) / \Gamma' \simeq \operatorname{Fin}(n)` of its cosets, the
*general level* {forward_lean}`TauCeti.ModularGroup.generalLevel Γ' e` is the order of the
permutation $`\sigma_{\infty}` = {name}`TauCeti.ModularGroup.permT` of $`\Gamma'` and $`e` by which
$`T` acts on the cosets. It is the least common multiple of the cycle lengths of $`\sigma_{\infty}`,
fixed points included, that is of the cusp widths of $`\Gamma'`.

The kernel of the coset action is the normal core of $`\Gamma'`, so a power $`\sigma_{\infty}^m` is
trivial exactly when every conjugate $`\sigma T^m \sigma^{-1}`,
$`\sigma \in \operatorname{SL}(2, \mathbb{Z})`, lies in the full preimage $`\pm\Gamma'` of
$`\Gamma'` ({name}`Subgroup.liftSL`). Hence the general level is the strict level of $`\pm\Gamma'`:
the least $`N > 0` such that the normal closure of $`T^N` in $`\operatorname{SL}(2, \mathbb{Z})` is
contained in $`\pm\Gamma'`. It does not depend on the numbering and is a conjugacy invariant. For
$`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` the strict level of $`\Gamma` is the general level of
its image in $`\operatorname{PSL}(2, \mathbb{Z})` or twice it, with equality when $`-1 \in \Gamma`.
The image of $`\Gamma(N)` has general level $`N`, although for $`N \ge 3` it does not contain $`-1`.

For a normal subgroup $`\Gamma'`, $`\sigma_{\infty}` is the left-regular image of $`T` in the
quotient group $`\operatorname{PSL}(2, \mathbb{Z}) / \Gamma'`, so all its cycles have the same
length, the general level: every cusp of $`\Gamma'` has width the general level $`N`, and the cusps
number $`n / N`. In particular the $`n` cosets of the image of $`\Gamma(N)` fall into $`n / N`
cusps, each of width $`N`.

The general level is the modulus of Wohlfahrt's theorem for the full preimage: $`\pm\Gamma'` is a
congruence subgroup exactly when it contains $`\Gamma(N)` for $`N` the general level. This yields
the *order obstruction* to congruence: if $`\pm\Gamma'` is a congruence subgroup and $`N` is the
general level of $`\Gamma'`, then $`\operatorname{GammaProjective}(N)` lies in the normal core of
$`\Gamma'`, so both the index $`n` of $`\Gamma'` and the order of its monodromy group divide the
index of $`\operatorname{GammaProjective}(N)`. A subgroup whose index does not divide that number is
therefore not a congruence subgroup. It also yields the *composition-factor obstruction*: when
$`\pm\Gamma'` ({name}`Subgroup.liftSL`) is a congruence subgroup, every nonabelian simple
composition factor of the monodromy group of $`\Gamma'` is isomorphic to
$`\operatorname{PSL}(2, \mathbb{Z}/\ell\mathbb{Z})` for some prime $`\mathcal{l} \ge 5` dividing
$`N`, ruling out $`\operatorname{alternatingGroup}(\alpha)` and {forward_lean}`Equiv.Perm α`
monodromy for {forward_lean}`Nat.card α ≥ 6`.

## Main declarations

* {forward}`TauCeti.ModularGroup.generalLevel`: the general level
  $`\operatorname{orderOf}(\sigma_{\infty})`.
* {forward}`TauCeti.ModularGroup.generalLevel_dvd_iff`,
  {forward}`TauCeti.ModularGroup.generalLevel_dvd_iff_normalClosure_le`: the multiples of the
  general level are the $`m` with every conjugate of $`T^m` in $`\pm\Gamma'`.
* {forward}`TauCeti.ModularGroup.generalLevel_eq_strictLevel_liftSL`: the general level is the
  strict level of $`\pm\Gamma'`.
* {forward}`TauCeti.ModularGroup.generalLevel_eq_lcm_fullCycleType`: the general level is the least
  common multiple of the cycle lengths of $`\sigma_{\infty}`.
* {forward}`TauCeti.ModularGroup.generalLevel_congr`,
  {forward}`TauCeti.ModularGroup.generalLevel_conjAct_smul`: independence of the numbering and
  conjugation invariance.
* {forward}`TauCeti.ModularGroup.strictLevel_eq_generalLevel_or_eq_two_mul`: the strict level of
  $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` is the general level of its image or twice it.
* {forward}`TauCeti.ModularGroup.minimalPeriod_permT_eq_generalLevel_of_normal`,
  {forward}`TauCeti.ModularGroup.cuspWidths_eq_replicate_of_normal`,
  {forward}`TauCeti.ModularGroup.generalLevel_mul_cuspCount_of_normal`: every cusp of a normal
  subgroup has width the general level $`N`, and there are $`n / N` cusps.
* {forward}`TauCeti.ModularGroup.generalLevel_GammaProjective`: $`\operatorname{GammaProjective}(N)`
  has general level $`N`.
* {forward}`TauCeti.ModularGroup.cuspWidths_GammaProjective`,
  {forward}`TauCeti.ModularGroup.mul_cuspCount_GammaProjective`:
  {name}`TauCeti.CongruenceSubgroup.GammaProjective` $`N` has $`n / N` cusps, each of width $`N`.
* {forward}`TauCeti.ModularGroup.isCongruenceSubgroup_liftSL_iff`,
  {forward}`TauCeti.ModularGroup.isCongruenceSubgroup_liftSL_iff_Gamma_le_of_dvd`: Wohlfahrt's
  theorem for $`\pm\Gamma'`, at the general level and at any nonzero multiple of it.
* {forward}`TauCeti.ModularGroup.GammaProjective_generalLevel_le_normalCore`: for congruence
  $`\pm\Gamma'`, {name}`TauCeti.CongruenceSubgroup.GammaProjective` $`N` lies in the normal core
  of $`\Gamma'`.
* {forward}`TauCeti.ModularGroup.dvd_GammaProjective_generalLevel_index`,
  {forward}`TauCeti.ModularGroup.natCard_monodromyGroup_dvd_GammaProjective_generalLevel_index`,
  {forward}`TauCeti.ModularGroup.not_isCongruenceSubgroup_liftSL_of_not_dvd`: the order obstruction.
* {forward}`TauCeti.ModularGroup.compositionFactor_of_isCongruenceSubgroup`, and the
  {name}`alternatingGroup` / {name}`Equiv.Perm` monodromy noncongruence corollaries
  {forward (full := TauCeti.ModularGroup.not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_monodromyGroup_alternatingGroup)}`not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_monodromyGroup_alternatingGroup`,
  {forward (full := TauCeti.ModularGroup.not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_alternatingGroup)}`not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_alternatingGroup`,
  {forward (full := TauCeti.ModularGroup.not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_perm)}`not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_perm`.

## References

* K. Wohlfahrt, _An extension of F. Klein's level concept_, Illinois J. Math. 8 (1964), 529–535.
* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2 (the index of $`\Gamma(N)` and of $`\pm\Gamma(N)`).
-/

open scoped MatrixGroups Pointwise

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup _root_.CongruenceSubgroup _root_.Matrix.SpecialLinearGroup Equiv

variable {n : ℕ} (Γ' : Subgroup PSL(2, ℤ)) (e : PSL(2, ℤ) ⧸ Γ' ≃ Fin n)

/-- The *general level* of $`\Gamma' \le \operatorname{PSL}(2, \mathbb{Z})`: the order of the
permutation $`\sigma_{\infty}` = {name}`TauCeti.ModularGroup.permT` of $`\Gamma'` and $`e` by which
{name}`T` acts on the cosets of {lean}`Γ'` numbered by {lean}`e`. It does not depend on {lean}`e`
({forward}`generalLevel_congr`); it is the strict level of the full preimage {lean}`Γ'.liftSL`
({forward}`generalLevel_eq_strictLevel_liftSL`) and the least common multiple of the cusp widths
({forward}`generalLevel_eq_lcm_fullCycleType`). -/
noncomputable def generalLevel : ℕ :=
  orderOf (permT Γ' e)

/-- The general level is the order of $`\sigma_{\infty}`. -/
theorem generalLevel_def : generalLevel Γ' e = orderOf (permT Γ' e) := (rfl)

/-- $`\sigma_{\infty}^m` is the identity exactly when every conjugate
$`\sigma \cdot T^m \cdot \sigma^{-1}`, $`\sigma \in \operatorname{SL}(2, \mathbb{Z})`, lies in the
full preimage {lean}`Γ'.liftSL`: the kernel of the coset action is the normal core of {lean}`Γ'`. -/
theorem permT_pow_eq_one_iff {m : ℕ} :
    permT Γ' e ^ m = 1 ↔ ∀ σ : SL(2, ℤ), σ * T ^ m * σ⁻¹ ∈ Γ'.liftSL := by
  rw [permT, modularTriple_σinf, ← map_pow, ← MonoidHom.mem_ker,
    Equiv.ker_permutationRepresentation, ← Subgroup.normalCore_eq_ker]
  -- membership in the normal core is, by definition, membership of every conjugate
  refine QuotientGroup.mk_surjective.forall.trans (forall_congr' fun σ ↦ ?_)
  simp only [Subgroup.mem_liftSL, QuotientGroup.mk_mul, QuotientGroup.mk_pow, QuotientGroup.mk_inv]

/-- The natural numbers {lean}`m` with $`\sigma \cdot T^m \cdot \sigma^{-1}` in {lean}`Γ'.liftSL`
for every $`\sigma \in \operatorname{SL}(2, \mathbb{Z})` are the multiples of the general level. -/
theorem generalLevel_dvd_iff {m : ℕ} :
    generalLevel Γ' e ∣ m ↔ ∀ σ : SL(2, ℤ), σ * T ^ m * σ⁻¹ ∈ Γ'.liftSL := by
  rw [generalLevel, orderOf_dvd_iff_pow_eq_one, permT_pow_eq_one_iff]

/-- *The general level is the strict level of the full preimage* $`\pm\Gamma'` = {lean}`Γ'.liftSL`.
-/
theorem generalLevel_eq_strictLevel_liftSL : generalLevel Γ' e = Γ'.liftSL.strictLevel :=
  Nat.dvd_right_iff_eq.mp fun _ ↦ by
    rw [generalLevel_dvd_iff, Subgroup.strictLevel_dvd_iff]

/-- The general level does not depend on the numbering of the cosets. -/
theorem generalLevel_congr {n' : ℕ} (e' : PSL(2, ℤ) ⧸ Γ' ≃ Fin n') :
    generalLevel Γ' e = generalLevel Γ' e' := by
  rw [generalLevel_eq_strictLevel_liftSL, generalLevel_eq_strictLevel_liftSL]

/-- The general level is positive. -/
theorem generalLevel_pos : 0 < generalLevel Γ' e :=
  orderOf_pos _

/-- The general level is nonzero. -/
instance instNeZeroGeneralLevel : NeZero (generalLevel Γ' e) :=
  ⟨(generalLevel_pos Γ' e).ne'⟩

/-- Every conjugate of {lean}`T ^ generalLevel Γ' e` lies in the full preimage of {lean}`Γ'`. -/
theorem conj_T_pow_generalLevel_mem_liftSL (σ : SL(2, ℤ)) :
    σ * T ^ generalLevel Γ' e * σ⁻¹ ∈ Γ'.liftSL :=
  (generalLevel_dvd_iff Γ' e).mp dvd_rfl σ

/-- {lean}`T ^ generalLevel Γ' e` lies in the full preimage of {lean}`Γ'`. -/
theorem T_pow_generalLevel_mem_liftSL : T ^ generalLevel Γ' e ∈ Γ'.liftSL := by
  simpa using conj_T_pow_generalLevel_mem_liftSL Γ' e 1

/-- The general level is at most any positive {lean}`N` all of whose conjugates
$`\sigma \cdot T^N \cdot \sigma^{-1}` lie in the full preimage of {lean}`Γ'`. -/
theorem generalLevel_le {N : ℕ} (hN : 0 < N)
    (h : ∀ σ : SL(2, ℤ), σ * T ^ N * σ⁻¹ ∈ Γ'.liftSL) : generalLevel Γ' e ≤ N :=
  Nat.le_of_dvd hN ((generalLevel_dvd_iff Γ' e).mpr h)

/-- The normal closure of $`T^m` in $`\operatorname{SL}(2, \mathbb{Z})` lies in the full preimage of
{lean}`Γ'` exactly when {lean}`m` is a multiple of the general level. -/
theorem generalLevel_dvd_iff_normalClosure_le {m : ℕ} :
    generalLevel Γ' e ∣ m ↔ Subgroup.normalClosure {T ^ m} ≤ Γ'.liftSL := by
  rw [← Subgroup.normal_le_normalCore, generalLevel_eq_strictLevel_liftSL,
    Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore]
  exact Set.singleton_subset_iff.symm.trans Subgroup.normalClosure_subset_iff

/-- *The general level is the least positive $`N` such that the normal closure of $`T^N` in
$`\operatorname{SL}(2, \mathbb{Z})` lies in the full preimage of {lean}`Γ'`.* -/
theorem generalLevel_eq_sInf :
    generalLevel Γ' e = sInf {N : ℕ | 0 < N ∧ Subgroup.normalClosure {T ^ N} ≤ Γ'.liftSL} := by
  simp only [← generalLevel_dvd_iff_normalClosure_le Γ' e]
  refine le_antisymm (le_csInf ⟨_, generalLevel_pos Γ' e, dvd_rfl⟩ fun N hN ↦ ?_)
    (Nat.sInf_le ⟨generalLevel_pos Γ' e, dvd_rfl⟩)
  exact Nat.le_of_dvd hN.1 hN.2

/-- *The general level is the least common multiple of the cusp widths*, the cycle lengths of
$`\sigma_{\infty}` with its fixed points included. -/
theorem generalLevel_eq_lcm_fullCycleType :
    generalLevel Γ' e = (permT Γ' e).fullCycleType.lcm := by
  rw [Perm.fullCycleType_def, Perm.lcm_parts_partition, generalLevel]

/-- The general level divides $`\operatorname{lcm}(1, \ldots, n)`, every cusp width being at most
the index {lean}`n`. It need not be at most {lean}`n`. -/
theorem generalLevel_dvd_lcmUpto : generalLevel Γ' e ∣ Nat.lcmUpto n := by
  rw [generalLevel_eq_lcm_fullCycleType, Multiset.lcm_dvd]
  exact fun w hw ↦ Nat.dvd_lcmUpto (Perm.pos_of_mem_fullCycleType hw)
    (by simpa [Perm.sum_fullCycleType] using Multiset.le_sum_of_mem hw)

/-- The general level is the order of $`\sigma_1 \cdot \sigma_0 = \sigma_{\infty}^{-1}`. -/
theorem orderOf_σ1_mul_σ0 :
    orderOf ((modularTriple Γ' e).σ1 * (modularTriple Γ' e).σ0) = generalLevel Γ' e := by
  rw [PermutationTriple.σ1_mul_σ0_eq_σinf_inv, orderOf_inv, generalLevel, permT]

/-! ### Invariance -/

section Invariance

variable {Γ₁ Γ₂ : Subgroup PSL(2, ℤ)} {e₁ : PSL(2, ℤ) ⧸ Γ₁ ≃ Fin n} {e₂ : PSL(2, ℤ) ⧸ Γ₂ ≃ Fin n}

/-- Isomorphic modular triples have the same general level. -/
theorem generalLevel_eq_of_equivalent
    (h : (modularTriple Γ₁ e₁).Equivalent (modularTriple Γ₂ e₂)) :
    generalLevel Γ₁ e₁ = generalLevel Γ₂ e₂ := by
  rw [generalLevel, generalLevel, permT, permT, ← PermutationTriple.orderTriple_σinf,
    ← PermutationTriple.orderTriple_σinf, PermutationTriple.orderTriple_eq_of_equivalent h]

variable (g : ConjAct PSL(2, ℤ)) (e' : PSL(2, ℤ) ⧸ g • Γ' ≃ Fin n)

/-- Conjugate subgroups have the same general level, for any coset numberings. -/
theorem generalLevel_conjAct_smul : generalLevel (g • Γ') e' = generalLevel Γ' e :=
  generalLevel_eq_of_equivalent ((millington e' e).mpr ⟨g⁻¹, inv_smul_smul g Γ'⟩)

end Invariance

/-! ### Normal subgroups -/

section Normal

variable [Γ'.Normal]

/-- For normal {lean}`Γ'`, $`\sigma_{\infty}` is the left-regular image of {name}`T` in the quotient
group $`\operatorname{PSL}(2, \mathbb{Z}) / \Gamma'`. -/
private theorem permT_eq_permutationRepresentation_of_normal :
    permT Γ' e = permutationRepresentation e ((T : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ') := by
  ext i
  obtain ⟨q, rfl⟩ := e.surjective i
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  simp [permT, permutationRepresentation_apply, MulAction.Quotient.smul_mk]

/-- *The cusp widths of a normal subgroup*: $`n / N` cusps, each of width the general level $`N`. -/
theorem cuspWidths_eq_replicate_of_normal :
    cuspWidths Γ' e = Multiset.replicate (n / generalLevel Γ' e) (generalLevel Γ' e) := by
  rw [cuspWidths_def, generalLevel_def, permT_eq_permutationRepresentation_of_normal,
    fullCycleType_permutationRepresentation, Fintype.card_fin,
    orderOf_injective _ (permutationRepresentation_injective e)]

/-- *Every cusp of a normal subgroup has width the general level*: for normal {lean}`Γ'`, every
cycle of $`\sigma_{\infty}` has length {lean}`generalLevel Γ' e`. -/
theorem minimalPeriod_permT_eq_generalLevel_of_normal (i : Fin n) :
    Function.minimalPeriod (permT Γ' e) i = generalLevel Γ' e := by
  have h : Function.minimalPeriod (permT Γ' e) i ∈ cuspWidths Γ' e := by
    rw [cuspWidths_def]
    exact Perm.mem_fullCycleType_iff.mpr ⟨i, rfl⟩
  rw [cuspWidths_eq_replicate_of_normal] at h
  exact Multiset.eq_of_mem_replicate h

/-- A normal subgroup of index {lean}`n` and general level $`N` has $`n / N` cusps:
$`N \varepsilon_{\infty} = n`. -/
theorem generalLevel_mul_cuspCount_of_normal : generalLevel Γ' e * cuspCount Γ' e = n := by
  have hs := sum_cuspWidths Γ' e
  rw [cuspWidths_eq_replicate_of_normal, Multiset.sum_replicate, smul_eq_mul] at hs
  rw [← card_cuspWidths, cuspWidths_eq_replicate_of_normal, Multiset.card_replicate, mul_comm, hs]

end Normal

/-! ### Comparison with the strict level and examples -/

section Comparison

variable (Γ : Subgroup SL(2, ℤ))
  (e : PSL(2, ℤ) ⧸ Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))) ≃ Fin n)

/-- The general level of the image of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{Z})` is the geometric level of {lean}`Γ`, the strict level of
$`\Gamma \cdot \{\pm 1\}`. -/
theorem generalLevel_map_eq_geometricLevel :
    generalLevel _ e = Γ.geometricLevel := by
  rw [generalLevel_eq_strictLevel_liftSL, Subgroup.liftSL_map,
    Subgroup.geometricLevel_eq_strictLevel_withCenter]

/-- The general level of the image of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` in
$`\operatorname{PSL}(2, \mathbb{Z})` divides the strict level of {lean}`Γ`. -/
theorem generalLevel_map_dvd_strictLevel : generalLevel _ e ∣ Γ.strictLevel := by
  rw [generalLevel_map_eq_geometricLevel]
  exact Γ.geometricLevel_dvd_strictLevel

/-- *The strict level of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` is the general level of its
image in $`\operatorname{PSL}(2, \mathbb{Z})`, or twice it.* -/
theorem strictLevel_eq_generalLevel_or_eq_two_mul :
    Γ.strictLevel = generalLevel _ e ∨ Γ.strictLevel = 2 * generalLevel _ e := by
  rw [generalLevel_map_eq_geometricLevel]
  exact Γ.strictLevel_eq_or_eq_two_mul_geometricLevel

/-- For $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` containing $`-1`, the strict level of
{lean}`Γ` is the general level of its image in $`\operatorname{PSL}(2, \mathbb{Z})`. -/
theorem strictLevel_eq_generalLevel_of_neg_one_mem (h : (-1 : SL(2, ℤ)) ∈ Γ) :
    Γ.strictLevel = generalLevel _ e := by
  rw [generalLevel_eq_strictLevel_liftSL, liftSL_map_of_neg_one_mem h]

end Comparison

/-- The full modular group has general level $`1`. -/
@[simp]
theorem generalLevel_top (e : PSL(2, ℤ) ⧸ (⊤ : Subgroup PSL(2, ℤ)) ≃ Fin n) :
    generalLevel ⊤ e = 1 := by
  rw [generalLevel_eq_strictLevel_liftSL, Subgroup.liftSL_top, Subgroup.strictLevel_top]

/-- The image of $`\Gamma_0(N)` in $`\operatorname{PSL}(2, \mathbb{Z})` has general level {lean}`N`.
-/
@[simp]
theorem generalLevel_Gamma0Projective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0Projective N ≃ Fin n) :
    generalLevel _ e = N := by
  rw [generalLevel_eq_strictLevel_liftSL, CongruenceSubgroup.liftSL_Gamma0Projective,
    strictLevel_Gamma0]

/-- {name}`CongruenceSubgroup.GammaProjective` $`N`, the image of $`\Gamma(N)` in
$`\operatorname{PSL}(2, \mathbb{Z})`, has general level {lean}`N`. For $`N \ge 3` the group
$`\Gamma(N)` does not contain $`-1`, but neither $`T^m` nor $`-T^m` lies in $`\Gamma(N)` unless
$`N \mid m`. -/
@[simp]
theorem generalLevel_GammaProjective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.GammaProjective N ≃ Fin n) :
    generalLevel _ e = N := by
  rw [generalLevel_eq_strictLevel_liftSL, CongruenceSubgroup.liftSL_GammaProjective,
    ← Subgroup.geometricLevel_eq_strictLevel_withCenter, geometricLevel_Gamma]

/-- *The cusp widths of {name}`CongruenceSubgroup.GammaProjective` $`N`*: its {lean}`n` cosets fall
into $`n / N` cusps, each of width {lean}`N`. -/
@[simp]
theorem cuspWidths_GammaProjective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.GammaProjective N ≃ Fin n) :
    cuspWidths _ e = Multiset.replicate (n / N) N := by
  rw [cuspWidths_eq_replicate_of_normal, generalLevel_GammaProjective]

/-- {name}`CongruenceSubgroup.GammaProjective` $`N`, of index {lean}`n`, has $`n / N` cusps:
$`N \varepsilon_{\infty} = n`. -/
theorem mul_cuspCount_GammaProjective (N : ℕ)
    (e : PSL(2, ℤ) ⧸ CongruenceSubgroup.GammaProjective N ≃ Fin n) :
    N * cuspCount _ e = n := by
  simpa only [generalLevel_GammaProjective] using generalLevel_mul_cuspCount_of_normal _ e

/-! ### Wohlfahrt's theorem and the order obstruction -/

/-- *Wohlfahrt's theorem for the full preimage*: $`\pm\Gamma'` is a congruence subgroup exactly when
it contains $`\Gamma(N)` for $`N` the general level of {lean}`Γ'`. -/
theorem isCongruenceSubgroup_liftSL_iff :
    IsCongruenceSubgroup Γ'.liftSL ↔ Gamma (generalLevel Γ' e) ≤ Γ'.liftSL := by
  have : NeZero Γ'.liftSL.strictLevel := by
    rw [← generalLevel_eq_strictLevel_liftSL Γ' e]
    infer_instance
  rw [generalLevel_eq_strictLevel_liftSL]
  exact isCongruenceSubgroup_iff_Gamma_strictLevel_le _

variable {Γ' e} in
/-- *Wohlfahrt's theorem for the full preimage, at a multiple of the level*: for $`M \ne 0` a
multiple of the general level of {lean}`Γ'`, $`\pm\Gamma'` is a congruence subgroup exactly when it
contains $`\Gamma(M)`. -/
theorem isCongruenceSubgroup_liftSL_iff_Gamma_le_of_dvd {M : ℕ} [NeZero M]
    (hM : generalLevel Γ' e ∣ M) : IsCongruenceSubgroup Γ'.liftSL ↔ Gamma M ≤ Γ'.liftSL :=
  isCongruenceSubgroup_iff_Gamma_le_of_dvd (generalLevel_eq_strictLevel_liftSL Γ' e ▸ hM)

/-- If $`\pm\Gamma'` is a congruence subgroup,
{lean}`CongruenceSubgroup.GammaProjective (generalLevel Γ' e)` lies in the normal core of
{lean}`Γ'`. -/
theorem GammaProjective_generalLevel_le_normalCore
    (h : IsCongruenceSubgroup Γ'.liftSL) :
    CongruenceSubgroup.GammaProjective (generalLevel Γ' e) ≤ Γ'.normalCore :=
  Subgroup.normal_le_normalCore.mpr
    (CongruenceSubgroup.GammaProjective_le_iff.mpr ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h))

/-- *The order obstruction*: if $`\pm\Gamma'` is a congruence subgroup, the index {lean}`n` of
{lean}`Γ'` divides the index in $`\operatorname{PSL}(2, \mathbb{Z})` of
{name}`CongruenceSubgroup.GammaProjective` $`N`, for $`N` the general level of {lean}`Γ'`. -/
theorem dvd_GammaProjective_generalLevel_index (h : IsCongruenceSubgroup Γ'.liftSL) :
    n ∣ (CongruenceSubgroup.GammaProjective (generalLevel Γ' e)).index := by
  have hdvd := Subgroup.index_dvd_of_le
    (CongruenceSubgroup.GammaProjective_le_iff.mpr ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h))
  rwa [Subgroup.index_eq_card, Nat.card_eq_of_equiv_fin e] at hdvd

/-- *The order obstruction, group-theoretic form*: if $`\pm\Gamma'` is a congruence subgroup, the
order of the monodromy group of {lean}`Γ'` divides the index in $`\operatorname{PSL}(2, \mathbb{Z})`
of {name}`CongruenceSubgroup.GammaProjective` $`N`, for $`N` the general level of {lean}`Γ'`. -/
theorem natCard_monodromyGroup_dvd_GammaProjective_generalLevel_index
    (h : IsCongruenceSubgroup Γ'.liftSL) :
    Nat.card (modularTriple Γ' e).monodromyGroup ∣
      (CongruenceSubgroup.GammaProjective (generalLevel Γ' e)).index := by
  rw [natCard_monodromyGroup_modularTriple, Subgroup.index_eq_card,
    CongruenceSubgroup.GammaProjective_index_eq_card]
  exact CongruenceSubgroup.card_quotient_normalCore_dvd_of_Gamma_le_liftSL
    ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h)

/-- *Noncongruence from the order obstruction*: if the index {lean}`n` of {lean}`Γ'` does not divide
the index in $`\operatorname{PSL}(2, \mathbb{Z})` of {name}`CongruenceSubgroup.GammaProjective`
$`N`, for $`N` the general level of {lean}`Γ'`, then $`\pm\Gamma'` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_not_dvd
    (h : ¬ n ∣ (CongruenceSubgroup.GammaProjective (generalLevel Γ' e)).index) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  mt (dvd_GammaProjective_generalLevel_index Γ' e) h

/-! ### Composition-factor obstructions for the monodromy group -/

/-- *The composition-factor obstruction*: if $`\pm\Gamma'` is a congruence subgroup, every
nonabelian simple composition factor {lean}`H ⧸ K.subgroupOf H` of
{lean}`(modularTriple Γ' e).monodromyGroup` ({lean}`H` subnormal, $`K \le H` normal in {lean}`H`) is
isomorphic to {forward_lean}`PSL(2, ZMod ℓ)` for some prime $`\mathcal{l} \ge 5` dividing
{lean}`generalLevel Γ' e`. -/
theorem compositionFactor_of_isCongruenceSubgroup
    (h : IsCongruenceSubgroup Γ'.liftSL)
    {H K : Subgroup (modularTriple Γ' e).monodromyGroup}
    (hH : H.IsSubnormal) (hKH : K ≤ H) [(K.subgroupOf H).Normal]
    [IsSimpleGroup (H ⧸ K.subgroupOf H)]
    (hnc : ¬ IsMulCommutative (H ⧸ K.subgroupOf H)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ ∣ generalLevel Γ' e ∧
      Nonempty ((H ⧸ K.subgroupOf H) ≃* PSL(2, ZMod ℓ)) :=
  TauCeti.CongruenceSubgroup.exists_prime_dvd_and_mulEquiv_of_Gamma_le_liftSL
    (NeZero.ne (generalLevel Γ' e)) ((isCongruenceSubgroup_liftSL_iff Γ' e).mp h) hnc
    ((TauCeti.HasSubnormalSection.mk_quotient hH hKH).congr_left
      (monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e))

/-- *Alternating-section noncongruence theorem for the monodromy group:* if
{lean}`(modularTriple Γ' e).monodromyGroup` admits {lean}`alternatingGroup α`
({lean}`6 ≤ Nat.card α`) as a subnormal section, then $`\pm\Gamma'` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_monodromyGroup_alternatingGroup
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (hsec : TauCeti.HasSubnormalSection (modularTriple Γ' e).monodromyGroup (alternatingGroup α)) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  TauCeti.CongruenceSubgroup.not_isCongruenceSubgroup_liftSL_of_hasSubnormalSection_alternatingGroup
    hα (hsec.congr_left (monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e))

/-- *Alternating monodromy noncongruence theorem ($`A_n`, $`n \ge 6`):* if
{lean}`(modularTriple Γ' e).monodromyGroup ≃* alternatingGroup α` with {lean}`6 ≤ Nat.card α`, then
$`\pm\Gamma'` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_alternatingGroup
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 6 ≤ Nat.card α)
    (hiso : (modularTriple Γ' e).monodromyGroup ≃* alternatingGroup α) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  open TauCeti.CongruenceSubgroup in
  not_isCongruenceSubgroup_liftSL_of_quotient_normalCore_mulEquiv_alternatingGroup hα
    ((monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e).symm.trans hiso)

/-- *Symmetric monodromy noncongruence theorem ($`S_n`, $`n \ge 6`):* if
{lean}`(modularTriple Γ' e).monodromyGroup ≃* Equiv.Perm α` with {lean}`6 ≤ Nat.card α`, then
$`\pm\Gamma'` is not a congruence subgroup. -/
theorem not_isCongruenceSubgroup_liftSL_of_monodromyGroup_mulEquiv_perm
    {α : Type*} [Finite α] (hα : 6 ≤ Nat.card α)
    (hiso : (modularTriple Γ' e).monodromyGroup ≃* Equiv.Perm α) :
    ¬ IsCongruenceSubgroup Γ'.liftSL :=
  open TauCeti.CongruenceSubgroup in
  not_isCongruenceSubgroup_liftSL_of_quotient_normalCore_mulEquiv_perm hα
    ((monodromyGroupModularTripleMulEquivQuotientNormalCore Γ' e).symm.trans hiso)

end TauCeti.ModularGroup
