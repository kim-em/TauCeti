/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.NumberTheory.HigherColeman.Weight
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The bundle weights of the strata

Let $`J` be a set of simple roots, with Levi subgroup $`M`, Levi Weyl group $`W_M` and longest
element $`w_0,M` of $`W_M`, and let $`w \in {}^M W` be a Kostant representative, the minimal element
of its coset $`W_M w`. To a weight $`\nu` of the torus, higher Coleman theory attaches on the
stratum $`w` the bundle weight $`\kappa_w(\nu) = -w_0,M w (\nu + \rho) - \rho`
({name}`TauCeti.stratumBundleWeight`). This file says when two of these weights are equal, and
proves the three properties of them that the cohomological weight dictionary relies on.

* *$`\kappa_w(\nu)` is dominant for $`M`* when $`\nu` is dominant: $`w_0,M` sends a simple root
  $`\alpha_j` of $`M` to the negative of a positive root of $`M`, which $`w^{-1}` keeps positive, so
  $`\langle \kappa_w(\nu) + \rho, \alpha_j^\vee \rangle` is the pairing of $`\nu + \rho` with a
  positive coroot, at least $`1`.
* *$`w` is the only stratum compatible with $`\kappa_w(\nu)`* for the $`+` supports,
  $`C_{\kappa_w(\nu)}^+ = \{w\}`, when $`\nu + \rho` is strictly dominant.
* *Serre duality* is $`\kappa_w(\nu)^\vee = w(\nu + \rho) - \rho = \kappa_{w_0,M w w_0}(-w_0 \nu)`,
  the dot action of $`w` on $`\nu`, where $`w_0` is the longest element of $`W`.

For all $`w, w' \in W`, $`\kappa_w(\nu) = \kappa_{w'}(\nu')` exactly when $`w^{-1} w'` sends $`\nu'`
to $`\nu` for the dot action. So two strata $`w, w'` give $`\nu` the same bundle weight exactly when
$`w^{-1} w'` fixes $`\nu`.

## Main results

* {forward}`TauCeti.stratumBundleWeight_eq_stratumBundleWeight_iff`: when
  $`\kappa_w(\nu) = \kappa_{w'}(\nu')`.
* {forward}`TauCeti.coroot'_stratumBundleWeight_nonneg`: $`\kappa_w(\nu)` is dominant for the Levi
  subgroup.
* {forward}`TauCeti.plusCompatibleStrata_eq_singleton`: $`C_\kappa^+ = \{w\}` when
  $`\nu_w(\kappa) + \rho` is strictly dominant.
* {forward}`TauCeti.plusCompatibleStrata_stratumBundleWeight`: $`C_{\kappa_w(\nu)}^+ = \{w\}`.
* {forward}`TauCeti.serreDualWeight_stratumBundleWeight`:
  $`\kappa_w(\nu)^\vee = w(\nu + \rho) - \rho`.
* {forward}`TauCeti.stratumBundleWeight_mul_mul_longestElement`:
  $`\kappa_{w_0,M w w_0}(-w_0 \nu) = w (\nu + \rho) - \rho`.

## References

* G. Boxer and V. Pilloni, _Higher Coleman theory_, §1.1 and §5.11.
-/

public section

namespace TauCeti

open RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [Invertible (2 : R)]
  {b : P.Base} {J : Set b.support} {w₀ : P.weylGroup}

/-! ### Equality of bundle weights -/

/-- *Equality of bundle weights*: $`\kappa_w(\nu) = \kappa_{w'}(\nu')` exactly when $`w^{-1} w'`
sends {lean}`ν'` to {lean}`ν` for the dot action. In particular {lean}`w` and {lean}`w'` give
{lean}`ν` the same bundle weight exactly when $`w^{-1} w'` fixes {lean}`ν`. -/
theorem stratumBundleWeight_eq_stratumBundleWeight_iff {w w' : P.weylGroup} {ν ν' : M} :
    stratumBundleWeight P b w₀ w ν = stratumBundleWeight P b w₀ w' ν' ↔
      dotAction P b (w⁻¹ * w') ν' = ν := by
  -- Both sides say that `w (ν + ρ) = w' (ν' + ρ)`.
  simp only [stratumBundleWeight_def, sub_left_inj, neg_inj, mul_smul, smul_left_cancel_iff,
    dotAction_eq_iff, inv_smul_eq_iff]
  exact eq_comm

/-! ### Serre duality -/

section SerreDual

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- *Twisting a stratum by the longest elements* gives the dot action:
$`\kappa_{w_0,M w w_0}(-w_0 \nu) = w (\nu + \rho) - \rho`, for an involution $`w_0,M` and the
longest element {lean}`w₀` of the Weyl group. -/
theorem stratumBundleWeight_mul_mul_longestElement (h₀ : w₀ * w₀ = 1) (w : P.weylGroup)
    (ν : M) :
    stratumBundleWeight P b w₀ (w₀ * w * longestElement P b) (-(longestElement P b • ν)) =
      dotAction P b w ν := by
  have h : (w₀ * (w₀ * w * longestElement P b)) •
      (-(longestElement P b • ν) + weylVector P b) = -(w • (ν + weylVector P b)) := by
    rw [← mul_assoc, ← mul_assoc, h₀, one_mul, mul_smul, smul_add (longestElement P b),
      smul_neg (longestElement P b), smul_smul_longestElement, longestElement_smul_weylVector,
      ← neg_add, smul_neg]
  rw [stratumBundleWeight_def, dotAction_def, h, neg_neg]

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- *The Serre dual of a bundle weight is the dot action*:
$`\kappa_w(\nu)^\vee = w(\nu + \rho) - \rho`, for $`w_0,M` the longest element of the Levi Weyl
group. -/
theorem serreDualWeight_stratumBundleWeight (w : P.weylGroup) (ν : M) :
    serreDualWeight P b J w₀ (stratumBundleWeight P b w₀ w ν) = dotAction P b w ν := by
  have h := serreDualWeight_add_weylVector hw₀ hmax (stratumBundleWeight P b w₀ w ν)
  rw [stratumBundleWeight_add_weylVector, smul_neg, neg_neg, smul_smul,
    (weylCoxeterSystem P b).mul_mul_cancel_left_of_forall_length_le hw₀ hmax,
    ← dotAction_add_weylVector] at h
  exact add_right_cancel h

end SerreDual

/-! ### Dominance for the Levi subgroup -/

section Levi

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]
  (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)
  {w : P.weylGroup} (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) {ν : M}
  (hν : ν ∈ dominantChamber P b)

include hw₀ hmax hw hν in
/-- *$`\kappa_w(\nu) + \rho` is strictly dominant for the Levi subgroup, with integral margin*: for
a Kostant representative {lean}`w` and a dominant {lean}`ν`,
$`\langle \kappa_w(\nu) + \rho, \alpha_j^\vee \rangle \ge 1` for every simple root $`\alpha_j` of
{lean}`J`. It is the pairing of $`\nu + \rho` with the coroot of the positive root
$`-w^{-1} w_0,M \alpha_j`. -/
theorem one_le_coroot'_stratumBundleWeight_add_weylVector {j : b.support} (hj : j ∈ J) :
    1 ≤ P.coroot' j (stratumBundleWeight P b w₀ w ν + weylVector P b) := by
  let := P.indexNeg
  have := P.flip_isReduced
  -- `w₀,M` inverts the positive root `αⱼ` of `M`, so `-w₀,M αⱼ` is an inversion of
  -- `w₀,M⁻¹ = w₀,M`: a positive root of `M`, ...
  have hinv : (j : ι) ∈ inversions P b w₀ := by
    rw [inversions_eq_posRoots_inter_leviRoots hw₀ hmax]
    exact ⟨(mem_posRoots P b _).mpr (b.isPos_of_mem_support j.property), coe_mem_leviRoots hj⟩
  have h := (neg_weylGroupToPerm_mem_inversions_inv_iff P b w₀ j).mpr hinv
  rw [(weylCoxeterSystem P b).inv_eq_of_forall_length_le hw₀ hmax,
    inversions_eq_posRoots_inter_leviRoots hw₀ hmax] at h
  obtain ⟨hneg, hlevi⟩ := h
  -- ... which the Kostant representative `w⁻¹` keeps positive.
  have hpos := (mem_posRoots P b _).mpr
    (isMinimalCosetRep_iff_forall_isPos.mp hw _ ((mem_posRoots P b _).mp hneg) hlevi)
  have key : P.coroot' j (stratumBundleWeight P b w₀ w ν + weylVector P b) =
      P.coroot' (P.weylGroupToPerm w⁻¹ (-P.weylGroupToPerm w₀ j)) (ν + weylVector P b) := by
    rw [stratumBundleWeight_add_weylVector, map_neg, weylGroupToPerm_neg, indexNeg_neg,
      coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_inj,
      ← coroot'_weylGroupToPerm_smul P (w₀ * w)⁻¹ (j : ι), inv_smul_smul, mul_inv_rev,
      (weylCoxeterSystem P b).inv_eq_of_forall_length_le hw₀ hmax, map_mul,
      Equiv.Perm.mul_apply]
  rw [key, map_add]
  have h₁ := coroot'_nonneg_of_mem_posRoots P b hν hpos
  have h₂ := one_le_coroot'_weylVector_of_mem_posRoots P b hpos
  linarith

include hw₀ hmax hw hν in
/-- *$`\kappa_w(\nu)` is dominant for the Levi subgroup*: for a Kostant representative {lean}`w` and
a dominant {lean}`ν`, $`\langle \kappa_w(\nu), \alpha_j^\vee \rangle \ge 0` for every simple root
$`\alpha_j` of {lean}`J`. -/
theorem coroot'_stratumBundleWeight_nonneg {j : b.support} (hj : j ∈ J) :
    0 ≤ P.coroot' j (stratumBundleWeight P b w₀ w ν) := by
  have h := one_le_coroot'_stratumBundleWeight_add_weylVector hw₀ hmax hw hν hj
  rw [coroot'_add_weylVector P b j.property] at h
  linarith

end Levi

/-! ### The compatible stratum -/

section Compatible

variable [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic] [P.IsReduced]
  {w : P.weylGroup}

/-- *The compatible stratum, read off the torus weight*: for a Kostant representative {lean}`w` with
$`\nu_w(\kappa) + \rho` strictly dominant, $`C_\kappa^+ = \{w\}`. -/
theorem plusCompatibleStrata_eq_singleton
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) {κ : M}
    (hκ : stratumTorusWeight P b w₀ w κ + weylVector P b ∈ openDominantChamber P b) :
    plusCompatibleStrata P b J w₀ κ = {w} := by
  have := P.flip_isReduced
  have hmem : w ∈ plusCompatibleStrata P b J w₀ κ :=
    mem_plusCompatibleStrata_iff_stratumTorusWeight.mpr
      ⟨hw, openDominantChamber_subset_dominantChamber P b hκ⟩
  have hreg : IsRegularWeight P (κ + weylVector P b) := by
    have h := isRegularWeight_of_mem_openDominantChamber P b hκ
    rwa [stratumTorusWeight_add_weylVector, isRegularWeight_neg, isRegularWeight_smul] at h
  exact Set.eq_singleton_iff_unique_mem.mpr
    ⟨hmem, fun _ hw' ↦ plusCompatibleStrata_subsingleton hreg hw' hmem⟩

/-- *The stratum {lean}`w` is the only one compatible with $`\kappa_w(\nu)`*: for an involution
$`w_0,M`, a Kostant representative {lean}`w` and a strictly dominant $`\nu + \rho`,
$`C_{\kappa_w(\nu)}^+ = \{w\}`. -/
theorem plusCompatibleStrata_stratumBundleWeight (h₀ : w₀ * w₀ = 1)
    (hw : (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹) {ν : M}
    (hν : ν + weylVector P b ∈ openDominantChamber P b) :
    plusCompatibleStrata P b J w₀ (stratumBundleWeight P b w₀ w ν) = {w} :=
  plusCompatibleStrata_eq_singleton hw (by rwa [stratumTorusWeight_stratumBundleWeight h₀])

end Compatible

end TauCeti
