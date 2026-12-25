/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width
import scripts.DocRoles

set_option doc.verso true

/-!
# The strict level of a subgroup of $`\operatorname{SL}_2(\mathbb{Z})`

The *strict level* of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})` is the least $`N > 0` such that
every conjugate $`\sigma T^N \sigma^{-1}` of the translation $`T^N` lies in $`\Gamma`, or $`0` if
there is no such $`N`. Equivalently it is the least common multiple of the strict widths of
$`\Gamma` at all of its cusps, the strict width at the cusp $`\sigma \infty` being the least
$`h > 0` with $`\sigma T^h \sigma^{-1} \in \Gamma`. No sign is allowed: when $`-1 \notin \Gamma`, a
cusp at which only $`-\sigma T^h \sigma^{-1}` lies in $`\Gamma` has strict width $`2h`, so the
strict level can be twice the level of $`\pm\Gamma`, as for
$`\{\gamma \in \Gamma(2) \mid a \equiv 1 \bmod 4\}`, of strict level $`4`. It is the modulus in the
strict form of Wohlfahrt's theorem: a finite-index $`\Gamma` is a congruence subgroup exactly when
it contains $`\Gamma(N)` for $`N` its strict level.

The definition is the order of the image of $`T` modulo the normal core of $`\Gamma`, the largest
normal subgroup of $`\operatorname{SL}(2, \mathbb{Z})` contained in $`\Gamma`, whose elements are
exactly those all of whose conjugates lie in $`\Gamma`.

## Main declarations

* {forward}`Subgroup.strictLevel`: the strict level.
* {forward}`Subgroup.strictLevel_dvd_iff`, {forward}`Subgroup.strictLevel_dvd_iff_zpow`: the
  exponents $`m` with $`\sigma T^m \sigma^{-1} \in \Gamma` for every $`\sigma` are exactly the
  multiples of the strict level.
* {forward}`Subgroup.strictLevel_eq_sInf`: the strict level is the least such positive exponent.
* {forward}`Subgroup.strictLevel_dvd_iff_T_pow_mem_normalCore`: the same multiples, read in the
  normal core.
* {forward}`Subgroup.strictLevel_pos`, {forward}`Subgroup.instNeZeroStrictLevel`: a finite-index
  subgroup has positive strict level.
* {forward}`Subgroup.strictLevel_dvd_iff_forall_cuspTranslationOrbitWidth_dvd`,
  {forward}`Subgroup.strictLevel_eq_lcm_cuspTranslationOrbitWidth`: the strict level is the least
  common multiple of the widths of the cusp translation orbits.
* {forward}`Subgroup.strictLevel_inf`, {forward}`Subgroup.strictLevel_normalCore`: the strict level
  of an intersection is the least common multiple of the strict levels, and passing to the normal
  core does not change it.
* {forward}`Subgroup.strictLevel_normalClosure_T_pow`: the normal closure of $`T^N` has strict level
  $`N`.
* {forward}`CongruenceSubgroup.strictLevel_Gamma`, {forward}`CongruenceSubgroup.strictLevel_Gamma0`,
  {forward}`CongruenceSubgroup.strictLevel_Gamma1`: $`\Gamma(N)`, $`\Gamma_0(N)` and $`\Gamma_1(N)`
  have strict level $`N`.
* {forward}`CongruenceSubgroup.strictLevel_dvd_of_Gamma_le`: a subgroup containing $`\Gamma(N)` has
  strict level dividing $`N`.
* {forward}`CongruenceSubgroup.IsCongruenceSubgroup.strictLevel_pos`,
  {forward}`CongruenceSubgroup.IsCongruenceSubgroup.strictLevel_ne_zero`: every congruence subgroup
  has positive (hence nonzero) strict level.

## References

* K. Wohlfahrt, _An extension of F. Klein's level concept_, Illinois J. Math. 8 (1964), 529–535.
* I. Kiming, M. Schütt and H. A. Verrill, _Lifts of projective congruence groups_,
  J. London Math. Soc. 83 (2011), 96–120, §3.
-/

public section

open Matrix Matrix.SpecialLinearGroup TauCeti.ModularForm
open scoped MatrixGroups

namespace Subgroup

variable {Γ Γ₁ Γ₂ : Subgroup SL(2, ℤ)}

/-- The *strict level* of $`\Gamma \le \operatorname{SL}(2, \mathbb{Z})`: the least $`N > 0` such
that $`\sigma \cdot T^N \cdot \sigma^{-1} \in \Gamma` for every
$`\sigma \in \operatorname{SL}(2, \mathbb{Z})`, or $`0` if there is no such $`N`
({forward}`strictLevel_eq_sInf`). It is defined as the order of the image of $`T` modulo the normal
core of {lean}`Γ`. -/
noncomputable def strictLevel (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  orderOf (QuotientGroup.mk ModularGroup.T : SL(2, ℤ) ⧸ Γ.normalCore)

/-- The integers {lean}`m` with $`\sigma \cdot T^m \cdot \sigma^{-1} \in \Gamma` for every $`\sigma`
are the multiples of the strict level. -/
theorem strictLevel_dvd_iff_zpow {m : ℤ} :
    (Γ.strictLevel : ℤ) ∣ m ↔ ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ m * σ⁻¹ ∈ Γ := by
  rw [strictLevel, orderOf_dvd_iff_zpow_eq_one, ← QuotientGroup.mk_zpow,
    QuotientGroup.eq_one_iff]
  -- membership in `normalCore` is, by definition, membership of every conjugate
  exact Iff.rfl

/-- The natural numbers {lean}`m` with $`\sigma \cdot T^m \cdot \sigma^{-1} \in \Gamma` for every
$`\sigma` are the multiples of the strict level. -/
theorem strictLevel_dvd_iff {m : ℕ} :
    Γ.strictLevel ∣ m ↔ ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ m * σ⁻¹ ∈ Γ := by
  simpa only [Int.natCast_dvd_natCast, zpow_natCast] using strictLevel_dvd_iff_zpow (m := m)

/-- The strict level divides {lean}`m` exactly when $`T^m` lies in the normal core of {lean}`Γ`. -/
theorem strictLevel_dvd_iff_T_pow_mem_normalCore {m : ℕ} :
    Γ.strictLevel ∣ m ↔ ModularGroup.T ^ m ∈ Γ.normalCore := by
  rw [strictLevel, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

/-- Every conjugate of {lean}`ModularGroup.T ^ strictLevel Γ` lies in {lean}`Γ`. -/
theorem conj_T_pow_strictLevel_mem (σ : SL(2, ℤ)) :
    σ * ModularGroup.T ^ Γ.strictLevel * σ⁻¹ ∈ Γ :=
  strictLevel_dvd_iff.mp dvd_rfl σ

/-- The strict level is at most any positive {lean}`N` all of whose conjugates
$`\sigma \cdot T^N \cdot \sigma^{-1}` lie in {lean}`Γ`. -/
theorem strictLevel_le {N : ℕ} (hN : 0 < N)
    (h : ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ N * σ⁻¹ ∈ Γ) : Γ.strictLevel ≤ N :=
  Nat.le_of_dvd hN (strictLevel_dvd_iff.mpr h)

/-- The strict level is the least positive $`N` with
$`\sigma \cdot T^N \cdot \sigma^{-1} \in \Gamma` for every $`\sigma`, and $`0` when there is none.
-/
theorem strictLevel_eq_sInf :
    Γ.strictLevel =
      sInf {N : ℕ | 0 < N ∧ ∀ σ : SL(2, ℤ), σ * ModularGroup.T ^ N * σ⁻¹ ∈ Γ} := by
  rw [strictLevel, orderOf, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
  simp only [isPeriodicPt_mul_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
    ← strictLevel_dvd_iff_T_pow_mem_normalCore, strictLevel_dvd_iff, gt_iff_lt]

/-- A subgroup of finite index has positive strict level. -/
theorem strictLevel_pos [Γ.FiniteIndex] : 0 < Γ.strictLevel :=
  orderOf_pos _

/-- A finite-index subgroup of $`\operatorname{SL}(2, \mathbb{Z})` has nonzero strict level. -/
instance instNeZeroStrictLevel (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    NeZero Γ.strictLevel :=
  ⟨Γ.strictLevel_pos.ne'⟩

/-- For a normal subgroup, the strict level divides {lean}`m` exactly when $`T^m \in \Gamma`. -/
theorem strictLevel_dvd_iff_of_normal [Γ.Normal] {m : ℕ} :
    Γ.strictLevel ∣ m ↔ ModularGroup.T ^ m ∈ Γ := by
  rw [strictLevel_dvd_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun h σ ↦ ‹Γ.Normal›.conj_mem _ h σ⟩

/-- A larger subgroup has strict level dividing that of a smaller one. -/
theorem strictLevel_dvd_of_le (h : Γ₁ ≤ Γ₂) : Γ₂.strictLevel ∣ Γ₁.strictLevel :=
  strictLevel_dvd_iff.mpr fun σ ↦ h (conj_T_pow_strictLevel_mem σ)

/-- *The intersection law*: the strict level of $`\Gamma_1 \sqcap \Gamma_2` is the least common
multiple of the strict levels of {lean}`Γ₁` and {lean}`Γ₂`. -/
theorem strictLevel_inf : (Γ₁ ⊓ Γ₂).strictLevel = Γ₁.strictLevel.lcm Γ₂.strictLevel :=
  Nat.dvd_right_iff_eq.mp fun m ↦ by
    simp only [strictLevel_dvd_iff, Nat.lcm_dvd_iff, mem_inf, forall_and]

/-- Passing to the normal core does not change the strict level. -/
@[simp]
theorem strictLevel_normalCore : Γ.normalCore.strictLevel = Γ.strictLevel :=
  Nat.dvd_right_iff_eq.mp fun m ↦ by
    rw [strictLevel_dvd_iff_of_normal, strictLevel_dvd_iff_T_pow_mem_normalCore]

/-- $`\operatorname{SL}(2, \mathbb{Z})` has strict level $`1`. -/
@[simp]
theorem strictLevel_top : (⊤ : Subgroup SL(2, ℤ)).strictLevel = 1 :=
  Nat.dvd_one.mp (strictLevel_dvd_iff.mpr fun _ ↦ mem_top _)

/-- *The strict level is the least common multiple of the cusp widths*: it divides {lean}`m` exactly
when the width of every cusp translation orbit of {lean}`Γ` does. -/
theorem strictLevel_dvd_iff_forall_cuspTranslationOrbitWidth_dvd {m : ℕ} :
    Γ.strictLevel ∣ m ↔
      ∀ c : CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)),
        cuspTranslationOrbitWidth c ∣ m := by
  rw [strictLevel_dvd_iff]
  refine ⟨fun h c ↦ ?_, fun h σ ↦ ?_⟩
  · induction c using CuspTranslationOrbit.induction_on with
    | h γ => simpa only [cuspTranslationOrbitWidth_mk_dvd_iff, inv_inv] using h γ⁻¹
  · simpa only [cuspTranslationOrbitWidth_mk_dvd_iff, inv_inv] using
      h ⟦QuotientGroup.mk ((mapGL ℝ).rangeRestrict σ⁻¹)⟧

/-- For {lean}`Γ` of finite index, the strict level is the least common multiple of the widths of
its finitely many cusp translation orbits. -/
theorem strictLevel_eq_lcm_cuspTranslationOrbitWidth [Γ.FiniteIndex] :
    Γ.strictLevel =
      (Finset.univ : Finset (CuspTranslationOrbit (Γ : Subgroup (GL (Fin 2) ℝ)))).lcm
        cuspTranslationOrbitWidth :=
  Nat.dvd_right_iff_eq.mp fun m ↦ by
    simp [strictLevel_dvd_iff_forall_cuspTranslationOrbitWidth_dvd, Finset.lcm_dvd_iff]

end Subgroup

namespace CongruenceSubgroup

/-- $`\Gamma(N)` has strict level {lean}`N`. -/
@[simp]
theorem strictLevel_Gamma (N : ℕ) : (Gamma N).strictLevel = N := by
  have := Gamma_normal N
  refine Nat.dvd_right_iff_eq.mp fun m ↦ ?_
  rw [Subgroup.strictLevel_dvd_iff_of_normal, ← zpow_natCast]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using ModularGroup_T_pow_mem_Gamma N m (by exact_mod_cast h)⟩
  have h01 := (Gamma_mem.mp h).2.1
  rw [ModularGroup.coe_T_zpow] at h01
  simpa [ZMod.natCast_eq_zero_iff] using h01

/-- The trivial subgroup of $`\operatorname{SL}(2, \mathbb{Z})` has strict level $`0`. -/
@[simp]
theorem _root_.Subgroup.strictLevel_bot : (⊥ : Subgroup SL(2, ℤ)).strictLevel = 0 := by
  rw [← Gamma_zero_bot, strictLevel_Gamma]

/-- A subgroup containing $`\Gamma(N)` has strict level dividing {lean}`N`. -/
theorem strictLevel_dvd_of_Gamma_le {Γ : Subgroup SL(2, ℤ)} {N : ℕ} (h : Gamma N ≤ Γ) :
    Γ.strictLevel ∣ N :=
  strictLevel_Gamma N ▸ Subgroup.strictLevel_dvd_of_le h

/-- The normal closure of $`T^N` in $`\operatorname{SL}(2, \mathbb{Z})` has strict level {lean}`N`,
at every {lean}`N` ($`0` included). -/
@[simp]
theorem _root_.Subgroup.strictLevel_normalClosure_T_pow (N : ℕ) :
    (Subgroup.normalClosure ({ModularGroup.T ^ N} : Set SL(2, ℤ))).strictLevel = N :=
  Nat.dvd_antisymm
    (Subgroup.strictLevel_dvd_iff_of_normal.mpr (Subgroup.subset_normalClosure rfl))
    (by simpa using Subgroup.strictLevel_dvd_of_le (normalClosure_T_pow_le_Gamma N))

/-- $`\Gamma_0(N)` has strict level {lean}`N`. -/
@[simp]
theorem strictLevel_Gamma0 (N : ℕ) : (Gamma0 N).strictLevel = N := by
  refine Nat.dvd_antisymm (strictLevel_dvd_of_Gamma_le (Gamma_le_Gamma0 N)) ?_
  -- conjugating by `S` turns `T ^ m` into the lower-triangular `[1, 0; -m, 1]`
  have h := (TauCeti.conj_T_zpow_mem_Gamma0_iff N ModularGroup.S (Gamma0 N).strictLevel).mp
    (by simpa using Subgroup.conj_T_pow_strictLevel_mem (Γ := Gamma0 N) ModularGroup.S)
  simpa [ModularGroup.coe_S, Int.natCast_dvd_natCast] using h

/-- $`\Gamma_1(N)` has strict level {lean}`N`. -/
@[simp]
theorem strictLevel_Gamma1 (N : ℕ) : (Gamma1 N).strictLevel = N :=
  Nat.dvd_antisymm (strictLevel_dvd_of_Gamma_le (Gamma_le_Gamma1 N))
    (by simpa using Subgroup.strictLevel_dvd_of_le (Gamma1_le_Gamma0 N))

/-- Every congruence subgroup of $`\operatorname{SL}(2, \mathbb{Z})` has positive strict level. -/
theorem IsCongruenceSubgroup.strictLevel_pos {Γ : Subgroup SL(2, ℤ)}
    (h : IsCongruenceSubgroup Γ) : 0 < Γ.strictLevel := by
  have := h.finiteIndex
  exact Γ.strictLevel_pos

/-- Every congruence subgroup of $`\operatorname{SL}(2, \mathbb{Z})` has nonzero strict level. -/
theorem IsCongruenceSubgroup.strictLevel_ne_zero {Γ : Subgroup SL(2, ℤ)}
    (h : IsCongruenceSubgroup Γ) : Γ.strictLevel ≠ 0 :=
  h.strictLevel_pos.ne'

end CongruenceSubgroup
