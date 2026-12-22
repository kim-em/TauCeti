/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.DotOrbit
import TauCeti.Algebra.Lie.HighestWeight.ExtremalWeight
import TauCeti.Algebra.Lie.HighestWeight.Reflection
import TauCeti.Algebra.Lie.HighestWeight.Separation
import TauCeti.Algebra.Lie.HighestWeight.Weyl.Character
import TauCeti.Algebra.Lie.Submodule.Finrank
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.RootSystem.DominantCone
import TauCeti.LinearAlgebra.RootSystem.Weyl.HalfSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplicity one for the central character of a highest weight

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field of
characteristic zero, with a splitting Cartan subalgebra $`H`, a base $`b` of its root system and the
corresponding Borel subalgebra $`\mathfrak{b}`. Let $`M` be an irreducible $`L`-module with a
highest weight vector of dominant integral weight $`\mathit{lam}`. The weights of
$`\Lambda^n(L/\mathfrak{b}) \otimes M` are the weights $`\chi - \sum_{\alpha \in S} \alpha`, for
$`\chi` a weight of $`M` and $`S` a set of $`n` positive roots.

This file finds the ones with the central character of $`\mathit{lam}`. They are the dot translates
$`w \cdot \mathit{lam}`, for $`w` an element of length $`n` of the Weyl group, and each $`w` occurs
exactly once: $`\chi` is $`w \mathit{lam}`, which has multiplicity one in $`M`, and $`S` is the set
of positive roots that $`w^{-1}` makes negative.

The field only has to split $`H`. Over an algebraically closed field, weights with the same central
character lie in one dot orbit by Harish-Chandra's theorem
({name (scope := "TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism")}`TauCeti.vermaCentralCharacter_eq_iff`).
Here the value of the central character on the Casimir element is enough.

## The argument

Let $`c(\mu)` be the scalar of the Casimir element for the weight $`\mu`. It is constant on dot
orbits. The dot action permutes the weights $`w \chi - \sum_{\alpha \in A} \alpha`, for $`w` in the
Weyl group and $`A` a set of positive roots ({name}`RootPairing.exists_dotAction_sub_sum_root`), and
all of them lie below $`\mathit{lam}` in the root cone order. So
$`\chi - \sum_{\alpha \in S} \alpha` has a dot translate $`y` below $`\mathit{lam}` for which
$`y + \rho` is dominant. The scalar $`c` separates such a $`y` from the other weights above it, so
$`c(y) = c(\mathit{lam})` gives $`y = \mathit{lam}`. Then
$`\chi - \sum_{\alpha \in S} \alpha = w \cdot \mathit{lam}` for some $`w`, and
{name}`RootPairing.dotAction_eq_sub_sum_root_iff` determines $`\chi` and $`S`.

## Main results

* {forward}`TauCeti.casimirScalar_sub_sum_root_eq_iff`: for a weight $`\chi` whose Weyl translates
  all lie below $`\mathit{lam}`, and a set $`S` of positive roots,
  $`c(\chi - \sum_{\alpha \in S} \alpha) = c(\mathit{lam})` exactly when, for some $`w`,
  $`\chi = w \mathit{lam}` and $`S` is the set of positive roots that $`w^{-1}` makes negative.
* {forward}`TauCeti.IsHighestWeightVector.casimirScalar_sub_sum_root_eq_iff` and
  {forward}`TauCeti.IsHighestWeightVector.vermaCentralCharacter_sub_sum_root_eq_iff`: the same for a
  weight $`\chi` of $`M`, for the Casimir scalar and for the central character.
* {forward}`TauCeti.IsHighestWeightVector.filter_vermaCentralCharacter_map_sub_sum_root_eq_map_dotAction`:
  the weights with the central character of $`\mathit{lam}`, counted with multiplicity.

## References

* J. E. Humphreys, _Representations of Semisimple Lie Algebras in the BGG Category $`O`_, GSM 94,
  §§6.1–6.3, where these are the highest weights of the terms of the weak BGG resolution.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module

universe u v w

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {lam chi : Dual K H} {S : Finset H.root}

/-- If the Weyl orbit of $`\chi` lies below {lean}`lam` and {lean}`S` is a set of positive roots,
then some dot translate $`y` of $`\chi - \sum_{\alpha \in S} \alpha` lies below {lean}`lam`, and
$`y + \rho` is dominant integral. -/
private theorem exists_dotAction_sub_sum_root_add_weylVector
    (hchi : ∀ w : (IsKilling.rootSystem H).weylGroup,
      lam - w • chi ∈ posRootCone (IsKilling.rootSystem H) b)
    (hS : S ⊆ posRootsFinset (IsKilling.rootSystem H) b) :
    ∃ (w : (IsKilling.rootSystem H).weylGroup) (y : Dual K H),
      dotAction (IsKilling.rootSystem H) b w (chi - ∑ i ∈ S, (IsKilling.rootSystem H).root i) = y ∧
        IsDominantIntegral b (y + weylVector (IsKilling.rootSystem H) b) ∧
          lam - y ∈ posRootCone (IsKilling.rootSystem H) b := by
  let P := IsKilling.rootSystem H
  -- The weights `w χ - ∑_{α ∈ A} α + ρ` lie below `lam + ρ`, and the reflections permute them.
  let T : Set (Dual K H) := {y | ∃ w : P.weylGroup, ∃ A ⊆ posRootsFinset P b,
    y = w • chi - ∑ i ∈ A, P.root i + weylVector P b}
  have hcone : ∀ y ∈ T, lam + weylVector P b - y ∈ posRootCone P b := by
    rintro _ ⟨w, A, hA, rfl⟩
    rw [add_sub_add_right_eq_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    exact add_mem (hchi w) (sum_root_mem_posRootCone_of_subset P b hA)
  have hrefl : ∀ y ∈ T, ∀ i ∈ b.support, P.reflection i y ∈ T := by
    rintro _ ⟨w, A, hA, rfl⟩ i -
    obtain ⟨B, hB, hAB, -⟩ :=
      P.exists_dotAction_sub_sum_root b (RootPairing.weylGroup.ofIdx P i) hA
    refine ⟨RootPairing.weylGroup.ofIdx P i * w, B, hB, ?_⟩
    rw [mul_smul, ← hAB, dotAction_add_weylVector, RootPairing.weylGroup.ofIdx_smul,
      RootPairing.Equiv.reflection_smul]
  -- Reflecting `y` in a simple root changes the height of `lam + ρ - y` by the value of the coroot.
  have hint : ∀ y ∈ T, ∀ i ∈ b.support, ∃ z : ℤ, P.coroot' i y = (z : K) := fun y hy i hi ↦ by
    obtain ⟨m, hm⟩ := exists_natCast_eq_heightLinearMap_of_mem_posRootCone P b (hcone y hy)
    obtain ⟨n, hn⟩ :=
      exists_natCast_eq_heightLinearMap_of_mem_posRootCone P b (hcone _ (hrefl y hy i hi))
    have h : lam + weylVector P b - P.reflection i y - (lam + weylVector P b - y) =
        P.coroot' i y • P.root i := by
      rw [P.reflection_apply]
      abel
    have hnm := congrArg (heightLinearMap P b) h
    rw [map_sub, hn, hm] at hnm
    exact ⟨n - m, by simpa [heightLinearMap_simpleRoot P b ⟨i, hi⟩] using hnm.symm⟩
  obtain ⟨w, hwT, hw⟩ :=
    exists_weylGroup_smul_dominant_of_forall_reflection_mem_of_sub_mem_posRootCone b hcone hint
      hrefl (mu := chi - ∑ i ∈ S, P.root i + weylVector P b) ⟨1, S, hS, by rw [one_smul]⟩
  have hle := hcone _ hwT
  rw [← dotAction_add_weylVector] at hw hle
  rw [add_sub_add_right_eq_sub] at hle
  exact ⟨w, _, rfl, isDominantIntegral_iff_forall_coroot'.mpr hw, hle⟩

/-- *The weights $`\chi - \sum_{\alpha \in S} \alpha` with the Casimir scalar of {lean}`lam`.* Let
$`\chi` be a weight whose Weyl translates all lie below {lean}`lam` in the root cone order, and let
{lean}`S` be a set of positive roots. Then $`c(\chi - \sum_{\alpha \in S} \alpha) = c(\mathit{lam})`
if and only if there is an element $`w` of the Weyl group for which $`\chi = w \mathit{lam}` and
{lean}`S` is the set of positive roots that $`w^{-1}` makes negative. In that case
$`\chi - \sum_{\alpha \in S} \alpha` is the dot translate $`w \cdot \mathit{lam}`
({name}`TauCeti.dotAction_eq_smul_sub_sum`). -/
theorem casimirScalar_sub_sum_root_eq_iff
    (hchi : ∀ w : (IsKilling.rootSystem H).weylGroup,
      lam - w • chi ∈ posRootCone (IsKilling.rootSystem H) b)
    (hS : S ⊆ posRootsFinset (IsKilling.rootSystem H) b) :
    casimirScalar b (chi - ∑ i ∈ S, (IsKilling.rootSystem H).root i) = casimirScalar b lam ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        chi = w • lam ∧ S = inversionsFinset (IsKilling.rootSystem H) b w⁻¹ := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨w, y, hwy, hy, hle⟩ := exists_dotAction_sub_sum_root_add_weylVector hchi hS
    -- `y` lies below `lam` and has the Casimir scalar of `lam`, so it is `lam`.
    obtain rfl : y = lam := by
      by_contra hne
      exact hy.casimirScalar_ne_casimirScalar_of_add_weylVector_of_sub_mem_posRootCone_of_ne
        hle hne (by rw [← hwy, casimirScalar_dotAction, hc])
    refine ⟨w⁻¹, ((IsKilling.rootSystem H).dotAction_eq_sub_sum_root_iff b hS
      (by simpa using hchi w)).mp ?_⟩
    rw [← hwy, ← dotAction_mul, inv_mul_cancel, dotAction_one]
  · rintro ⟨w, rfl, rfl⟩
    rw [← dotAction_eq_smul_sub_sum, casimirScalar_dotAction]

namespace IsHighestWeightVector

variable {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [LieModule.IsIrreducible K L M] {v : M}

/-- *The weights $`\chi - \sum_{\alpha \in S} \alpha` with the Casimir scalar of the highest
weight.* Let {lean}`M` be irreducible with a highest weight vector of dominant integral weight
{lean}`lam`, let $`\chi` be a weight of {lean}`M`, and let {lean}`S` be a set of positive roots.
Then $`c(\chi - \sum_{\alpha \in S} \alpha) = c(\mathit{lam})` if and only if there is an element
$`w` of the Weyl group for which $`\chi = w \mathit{lam}` and {lean}`S` is the set of positive roots
that $`w^{-1}` makes negative. -/
theorem casimirScalar_sub_sum_root_eq_iff (hv : IsHighestWeightVector b lam v)
    (hlam : IsDominantIntegral b lam) (hchi : genWeightSpace M ⇑chi ≠ ⊥)
    (hS : S ⊆ posRootsFinset (IsKilling.rootSystem H) b) :
    casimirScalar b (chi - ∑ i ∈ S, (IsKilling.rootSystem H).root i) = casimirScalar b lam ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        chi = w • lam ∧ S = inversionsFinset (IsKilling.rootSystem H) b w⁻¹ :=
  TauCeti.casimirScalar_sub_sum_root_eq_iff (fun w ↦
    sub_weylGroup_smul_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector hv hlam w
      hchi) hS

/-- *The weights $`\chi - \sum_{\alpha \in S} \alpha` with the central character of the highest
weight.* Let {lean}`M` be irreducible with a highest weight vector of dominant integral weight
{lean}`lam`, let $`\chi` be a weight of {lean}`M`, and let {lean}`S` be a set of positive roots.
Then $`\chi - \sum_{\alpha \in S} \alpha` and {lean}`lam` have the same central character if and
only if there is an element $`w` of the Weyl group for which $`\chi = w \mathit{lam}` and {lean}`S`
is the set of positive roots that $`w^{-1}` makes negative. -/
theorem vermaCentralCharacter_sub_sum_root_eq_iff (hv : IsHighestWeightVector b lam v)
    (hlam : IsDominantIntegral b lam) (hchi : genWeightSpace M ⇑chi ≠ ⊥)
    (hS : S ⊆ posRootsFinset (IsKilling.rootSystem H) b) :
    vermaCentralCharacter b (chi - ∑ i ∈ S, (IsKilling.rootSystem H).root i) =
        vermaCentralCharacter b lam ↔
      ∃ w : (IsKilling.rootSystem H).weylGroup,
        chi = w • lam ∧ S = inversionsFinset (IsKilling.rootSystem H) b w⁻¹ := by
  refine ⟨fun h ↦ (hv.casimirScalar_sub_sum_root_eq_iff hlam hchi hS).mp ?_, ?_⟩
  · rw [← vermaCentralCharacter_casimirElement, h, vermaCentralCharacter_casimirElement]
  · rintro ⟨w, rfl, rfl⟩
    rw [← dotAction_eq_smul_sub_sum, vermaCentralCharacter_dotAction]

variable {J : Type*} [Fintype J] [Fintype (IsKilling.rootSystem H).weylGroup]

open Classical in
/-- *Multiplicity one for the central character of the highest weight.* Let {lean}`M` be
finite-dimensional and irreducible with a highest weight vector of weight {lean}`lam`, and let
{lean}`e` be a basis of weight vectors of {lean}`M`, of weights $`\mu j`. Among the weights
$`\mu j - \sum_{\alpha \in S} \alpha`, for $`j` an index and $`S` a set of {lean}`n` positive roots,
the ones with the central character of {lean}`lam` are the dot translates $`w \cdot \mathit{lam}`,
and each element $`w` of length {lean}`n` gives exactly one of them. -/
theorem filter_vermaCentralCharacter_map_sub_sum_root_eq_map_dotAction
    (hv : IsHighestWeightVector b lam v) (e : Basis J K M)
    {μ : J → Dual K H} (he : ∀ j (h : H), ⁅(h : L), e j⁆ = μ j h • e j) (n : ℕ) :
    (((posRootsFinset (IsKilling.rootSystem H) b).powersetCard n ×ˢ Finset.univ).val.map
      fun p ↦ μ p.2 - ∑ i ∈ p.1, (IsKilling.rootSystem H).root i).filter
        (fun χ ↦ vermaCentralCharacter b χ = vermaCentralCharacter b lam) =
    (Finset.univ.filter fun w ↦ (inversions (IsKilling.rootSystem H) b w).ncard = n).val.map
      fun w ↦ dotAction (IsKilling.rootSystem H) b w lam := by
  let P := IsKilling.rootSystem H
  have := Module.Finite.of_basis e
  have hlam := hv.isDominantIntegral
  have hμ (j : J) : genWeightSpace M ⇑(μ j) ≠ ⊥ := fun h ↦ e.ne_zero j <|
    (LieSubmodule.mem_bot (R := K) (L := H) _).mp <|
      h ▸ weightSpace_le_genWeightSpace M _ ((mem_weightSpace _ _).mpr (he j))
  -- Exactly one basis vector has weight `w lam`.
  have hone (w : P.weylGroup) : ∃! j, μ j = w • lam := by
    have h := hv.finrank_weightSpace_weylGroup_smul_eq_one hlam w
    rw [← LieSubmodule.finrank_toSubmodule, toSubmodule_weightSpace,
      e.finrank_iInf_eigenspace_eq_natCard (a := fun j ↦ ⇑(μ j)) he,
      Nat.card_eq_one_iff_exists] at h
    obtain ⟨⟨j, hj⟩, hj'⟩ := h
    exact ⟨j, DFunLike.coe_injective hj, fun k hk ↦
      congrArg Subtype.val (hj' ⟨k, congrArg DFunLike.coe hk⟩)⟩
  choose j₀ hj₀ hj₀' using hone
  have key {S : Finset H.root} (hS : S ⊆ posRootsFinset P b) (j : J) :=
    hv.vermaCentralCharacter_sub_sum_root_eq_iff hlam (hμ j) hS
  rw [Multiset.filter_map, ← Finset.filter_val]
  refine (Multiset.map_eq_map_of_bij_of_nodup _ _ (Finset.nodup _) (Finset.nodup _)
    (fun w _ ↦ (inversionsFinset P b w⁻¹, j₀ w)) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_)
    (fun p hp ↦ ?_) fun w _ ↦ ?_).symm
  · simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_powersetCard, and_true, Function.comp_apply] at hw ⊢
    have hS := inversionsFinset_subset_posRootsFinset P b w⁻¹
    exact ⟨⟨hS, by rw [card_inversionsFinset, ncard_inversions_inv, hw]⟩,
      (key hS (j₀ w)).mpr ⟨w, hj₀ w, rfl⟩⟩
  · exact inv_injective (inversionsFinset_injective P b (congrArg Prod.fst h))
  · obtain ⟨S, j⟩ := p
    simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_powersetCard, and_true, Function.comp_apply] at hp ⊢
    obtain ⟨⟨hS, hn⟩, hc⟩ := hp
    obtain ⟨w, hw, rfl⟩ := (key hS j).mp hc
    rw [card_inversionsFinset, ncard_inversions_inv] at hn
    exact ⟨w, hn, by rw [hj₀' w j hw]⟩
  · rw [dotAction_eq_smul_sub_sum, hj₀]

end IsHighestWeightVector

end TauCeti
