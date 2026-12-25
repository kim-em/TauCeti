/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.RightCoset
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Levi
import TauCeti.LinearAlgebra.RootSystem.Base.SimplePairing
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.MinimalCosetRep
import scripts.DocRoles

set_option doc.verso true

/-!
# Kostant's cone criterion and the cone of weights dominant for a Levi subgroup

Let $`b` be a base of a finite reduced crystallographic root pairing over a linearly ordered ring,
and $`J` a set of simple roots, with Levi subgroup $`M` and Weyl group $`W_M`, the parabolic
subgroup ({name}`CoxeterSystem.parabolic`) of $`J` in {name}`TauCeti.weylCoxeterSystem` for $`P` and
$`b`. Kostant's representatives $`{}^M W` are the minimal elements of the cosets $`W_M w`, the $`w`
with $`w^{-1}` a minimal coset representative for $`J` in {name}`TauCeti.weylCoxeterSystem` for $`P`
and $`b` ({name}`CoxeterSystem.IsMinimalCosetRep`), that is with $`w^{-1} \alpha_j > 0` for every
simple root $`\alpha_j` of $`M` ({name}`TauCeti.isMinimalCosetRep_iff_forall_mem_isPos`). The Weyl
group acts on weights on the left, and the chamber of $`w` is
$`w C = \operatorname{weylChamber}(P, b, w)` ({name}`TauCeti.weylChamber`), for $`C` the dominant
chamber.

* *Kostant's cone criterion*: the chamber $`w C` lies in the cone $`X^{+,M}` of weights dominant
  for $`M` ({name}`RootPairing.leviDominantChamber`) exactly when $`w \in {}^M W`
  ({forward}`TauCeti.weylChamber_subset_leviDominantChamber_iff`).
* *The cone $`X^{+,M}` is the union of the chambers of $`{}^M W`*, boundary weights included
  ({forward}`TauCeti.biUnion_weylChamber_eq_leviDominantChamber`). These chambers overlap on their
  walls.
* For the Levi subgroup of a single simple root $`\alpha_i`, the reflection $`s_j` in a simple root
  $`\alpha_j` with $`\langle \alpha_i, \alpha_j^\vee \rangle = -1` passes the criterion, since
  $`s_j^{-1} \alpha_i = \alpha_i + \alpha_j > 0`
  ({forward}`TauCeti.kostantCriterion_ofIdx_of_pairing_eq_neg_one`), and $`s_i` fails it, since
  $`s_i^{-1} \alpha_i = -\alpha_i`; a dominant weight $`\varpi` with
  $`\langle \varpi, \alpha_i^\vee \rangle = 1` witnesses the failure
  ({forward}`TauCeti.kostantCriterion_ofIdx_self`). These two checks hold for a base of any root
  pairing over a linearly ordered ring, finite or not.

For $`J = \emptyset`, the torus $`M = T`, every element is a representative
({name}`CoxeterSystem.isMinimalCosetRep_empty`) and $`X^{+,T}` is the whole space
({name}`RootPairing.leviDominantChamber_empty`), so both sides of the criterion hold for every $`w`,
and the decomposition says that every weight is conjugate to a dominant one. For $`J` the set of all
simple roots, $`P = G`, only $`1` is a representative
({name}`CoxeterSystem.isMinimalCosetRep_univ_iff`) and $`X^{+,G}` is the dominant chamber
({name}`RootPairing.leviDominantChamber_univ`).

## Main results

* {forward}`TauCeti.weylChamber_subset_leviDominantChamber_iff`: Kostant's cone criterion.
* {forward}`TauCeti.biUnion_weylChamber_eq_leviDominantChamber`:
  $`X^{+,M} = \bigcup_{w \in {}^M W} w C`.
* {forward}`TauCeti.kostantCriterion_ofIdx_of_pairing_eq_neg_one` and
  {forward}`TauCeti.kostantCriterion_ofIdx_self`: a simple reflection passing, and one failing, the
  criterion for the Levi subgroup of a single simple root.

## References

* G. Boxer and V. Pilloni, _Higher Hida theory for Siegel modular forms_, Definition 1.3.1,
  §1.3.3 and §3.1.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, CUP (1990), Section 1.10.
-/

public section

namespace TauCeti

open RootPairing Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {b : P.Base} [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Kostant's cone criterion and the decomposition of the Levi dominant cone -/

section Criterion

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] {J : Set b.support}

/-- *Kostant's cone criterion.* The Weyl chamber $`w C` lies in the cone of weights dominant for the
Levi subgroup exactly when {lean}`w` is the minimal element of its coset $`W_J w`, that is when
$`w^{-1} \Phi_J^+ \subseteq \Phi^+` ({name}`TauCeti.isMinimalCosetRep_iff_forall_isPos`). If
$`w^{-1} \alpha_j < 0` for a simple root $`\alpha_j` of {lean}`J`, the strictly dominant weight
$`2\rho` witnesses the failure: $`\langle w(2\rho), \alpha_j^\vee \rangle < 0`. -/
theorem weylChamber_subset_leviDominantChamber_iff {w : P.weylGroup} :
    weylChamber P b w ⊆ P.leviDominantChamber b J ↔
      (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ := by
  rw [CoxeterSystem.isMinimalCosetRep_inv_iff_forall_not_isLeftDescent]
  refine ⟨fun h j hj hdesc ↦ ?_, fun h x hx ↦ mem_leviDominantChamber.mpr fun j hj ↦ ?_⟩
  · -- `⟨w (2ρ), αⱼ^∨⟩` is `≤ 0` by the descent, `≥ 0` by hypothesis, and nonzero by regularity.
    have hρ := openDominantChamber_subset_dominantChamber P b
      (twoWeylVector_mem_openDominantChamber P b)
    have hmem : w • twoWeylVector P b ∈ weylChamber P b w := by
      rwa [mem_weylChamber, inv_smul_smul]
    exact (isRegularWeight_iff P _).mp
      ((isRegularWeight_smul P w _).mpr (isRegularWeight_twoWeylVector P b)) j
      (le_antisymm (coroot'_smul_nonpos_of_isLeftDescent hρ hdesc)
        (mem_leviDominantChamber.mp (h hmem) j hj))
  · rw [mem_weylChamber] at hx
    simpa only [smul_inv_smul] using coroot'_smul_nonneg_of_not_isLeftDescent hx (h j hj)

/-- *The cone of weights dominant for the Levi subgroup is the union of the Weyl chambers of
Kostant's representatives*, $`X^{+,M} = \bigcup_{w \in {}^M W} w C`, boundary weights included. A
weight $`x` dominant for the Levi subgroup is $`w \lambda` for a dominant weight $`\lambda` and the
minimal representative $`w` of a coset of the stabilizer of $`\lambda`. The inversions of $`w^{-1}`
are then the positive roots pairing negatively with $`x`, so $`w^{-1}` keeps the simple roots of
{lean}`J` positive: $`w` is a Kostant representative. -/
theorem biUnion_weylChamber_eq_leviDominantChamber :
    ⋃ w ∈ {w : P.weylGroup | (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹},
      weylChamber P b w = P.leviDominantChamber b J := by
  refine subset_antisymm
    (iUnion₂_subset fun w hw ↦ weylChamber_subset_leviDominantChamber_iff.mpr hw) fun x hx ↦ ?_
  have := P.finite_weylGroup_of_base b
  have := P.flip_isReduced
  obtain ⟨v, hv⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b x
  -- `x = w λ` for the dominant weight `λ = v x`, with `w` the minimal element of `v⁻¹ W_λ`.
  obtain ⟨w, ⟨hw, hwx⟩, -⟩ := existsUnique_isMinimalCosetRep_smul_eq hv v⁻¹
  rw [inv_smul_smul] at hwx
  have hinv := setOf_isPos_and_coroot'_smul_neg_eq_inversions_inv hv hw
  rw [hwx] at hinv
  refine mem_iUnion₂.mpr ⟨w, isMinimalCosetRep_iff_forall_mem_isPos.mpr fun j hj ↦ ?_, ?_⟩
  · -- A simple root of `J` pairs nonnegatively with `x`, so it is not an inversion of `w⁻¹`.
    by_contra hneg
    have hmem : (j : ι) ∈ inversions P b w⁻¹ :=
      (mem_inversions P b _ _).mpr ⟨b.isPos_of_mem_support j.property, hneg⟩
    rw [← hinv, mem_ofPred_eq] at hmem
    exact (mem_leviDominantChamber.mp hx j hj).not_gt hmem.2
  · rw [mem_weylChamber, ← hwx, inv_smul_smul]
    exact hv

end Criterion

/-- *A simple reflection passing Kostant's cone criterion.* For simple roots $`\alpha_i` and
$`\alpha_j` with $`\langle \alpha_i, \alpha_j^\vee \rangle = -1`,
$`s_j^{-1} \alpha_i = \alpha_i + \alpha_j` is a positive root, and $`s_j` maps the dominant chamber
into the half-space $`\langle \lambda, \alpha_i^\vee \rangle \ge 0` of weights dominant for the Levi
subgroup of $`\alpha_i`, since $`\langle \alpha_j, \alpha_i^\vee \rangle \le 0`
({name}`RootPairing.Base.pairing_le_zero_of_ne`). -/
theorem kostantCriterion_ofIdx_of_pairing_eq_neg_one {i j : b.support}
    (hij : P.pairing i j = -1) :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ i) = P.root i + P.root j ∧
      b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ i) ∧
      weylChamber P b (weylGroup.ofIdx P (j : ι)) ⊆ P.leviDominantChamber b {i} := by
  -- `⟨αᵢ, αᵢ^∨⟩ = 2`, so `i ≠ j`.
  have hne : (i : ι) ≠ j := fun h ↦ by
    rw [h, pairing_same] at hij
    norm_num at hij
  have hroot : P.root (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ i) =
      P.root i + P.root j := by
    rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply, root_reflectionPerm,
      reflection_apply_root, hij, neg_smul, one_smul, sub_neg_eq_add]
  refine ⟨hroot, (b.isPos_of_mem_support i.property).add (b.isPos_of_mem_support j.property)
    hroot, fun x hx ↦ mem_leviDominantChamber.mpr fun k hk ↦ ?_⟩
  -- `x = sⱼ y` for a dominant `y`, and `⟨sⱼ y, αᵢ^∨⟩ = ⟨y, αᵢ^∨⟩ - ⟨y, αⱼ^∨⟩ ⟨αⱼ, αᵢ^∨⟩ ≥ 0`.
  rw [mem_weylChamber, weylGroup.ofIdx_inv_eq, weylGroup.ofIdx_smul, Equiv.reflection_smul,
    mem_dominantChamber] at hx
  rw [mem_singleton_iff.mp hk, ← P.reflection_same j x, P.reflection_apply j (P.reflection j x),
    map_sub, map_smul, root_coroot'_eq_pairing, smul_eq_mul, sub_nonneg]
  exact (mul_nonpos_of_nonneg_of_nonpos (hx j j.property)
    (b.pairing_le_zero_of_ne hne.symm j.property i.property)).trans (hx i i.property)

/-- *A simple reflection failing Kostant's cone criterion.* For the Levi subgroup of a simple root
$`\alpha_j`, $`s_j^{-1} \alpha_j = -\alpha_j` is a negative root; and for a dominant weight
$`\varpi` with $`\langle \varpi, \alpha_j^\vee \rangle = 1`, such as the fundamental weight of
$`\alpha_j`, the weight $`s_j \varpi = \varpi - \alpha_j` of the chamber $`s_j C` has
$`\langle s_j \varpi, \alpha_j^\vee \rangle = -1`, so $`s_j C` leaves the half-space
$`\langle \lambda, \alpha_j^\vee \rangle \ge 0`. -/
theorem kostantCriterion_ofIdx_self {j : b.support} {x : M} (hx : x ∈ dominantChamber P b)
    (hxj : P.coroot' j x = 1) :
    P.root (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ j) = -P.root j ∧
      ¬ b.IsPos (P.weylGroupToPerm (weylGroup.ofIdx P (j : ι))⁻¹ j) ∧
      weylGroup.ofIdx P (j : ι) • x = x - P.root j ∧
      P.coroot' j (weylGroup.ofIdx P (j : ι) • x) = -1 ∧
      weylGroup.ofIdx P (j : ι) • x ∈ weylChamber P b (weylGroup.ofIdx P (j : ι)) ∧
      ¬ weylChamber P b (weylGroup.ofIdx P (j : ι)) ⊆ P.leviDominantChamber b {j} := by
  have hc : P.coroot' j (weylGroup.ofIdx P (j : ι) • x) = -1 := by
    rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, coroot'_reflection_self, hxj]
  have hmem : weylGroup.ofIdx P (j : ι) • x ∈ weylChamber P b (weylGroup.ofIdx P (j : ι)) := by
    rwa [mem_weylChamber, inv_smul_smul]
  refine ⟨?_, ?_, ?_, hc, hmem, fun h ↦ ?_⟩
  · rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply, root_reflectionPerm,
      reflection_apply_self]
  · rw [weylGroup.ofIdx_inv_eq, weylGroupToPerm_ofIdx_apply,
      isPos_reflectionPerm_self_iff_mem_negRoots, mem_negRoots, not_not]
    exact b.isPos_of_mem_support j.property
  · rw [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply, hxj, one_smul]
  · have h0 := mem_leviDominantChamber.mp (h hmem) j (mem_singleton j)
    rw [hc] at h0
    exact not_le.mpr neg_one_lt_zero h0

end TauCeti
