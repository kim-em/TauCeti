/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Index.DomRestrict
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant signs of the covers of a torus of degree a power of two

Let $`C = \mathbb{C} / \Lambda` be a torus and $`D = \bar{\partial} + \nu + \mu \operatorname{conj}`
the normal Cauchy–Riemann operator of an embedded pseudoholomorphic torus in a $`\Lambda`-periodic
unitary frame of its normal line. In Taubes's count of pseudoholomorphic curves a square-zero torus
$`C` carries the determinant signs $`s \chi = ` {name}`TauCeti.torusTwistSign` of $`D` twisted by
its sign characters $`\chi : \Lambda \to \mathbb{Z}/2`, and a torus covering $`C` with multiplicity
carries those of the pulled-back operator on the cover. A subgroup $`\Lambda' \le \Lambda` of finite
index defines the cover $`C' = \mathbb{C} / \Lambda'`, with signs $`s' \varphi` for the sign
characters $`\varphi : \Lambda' \to \mathbb{Z}/2`. The splitting of the flat bundle of $`\varphi`
along the cover prescribes the signs

$`s' \varphi = \prod s \chi`, over the sign characters $`\chi` of $`\Lambda` restricting to
$`\varphi`

({name}`TauCeti.coverTwistSign`), the twists by these $`\chi` contributing $`s \chi` and the
remaining summands, which commute with a complex structure, contributing $`+`.

This file proves this for covers whose degree $`[\Lambda : \Lambda']` is a power of two, at every
sign character $`\varphi` at which the twisted operator of the cover is nondegenerate
({forward}`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`). Nondegeneracy is
needed: a summand commuting with a complex structure contributes $`+` only when it is bijective, and
$`0` otherwise.

*The argument.* A cover of even degree factors through a double cover
$`\mathbb{C} / \ker \iota \to \mathbb{C} / \Lambda`, for a nonzero sign character $`\iota` of
$`\Lambda` vanishing on $`\Lambda'` ({name}`AddMonoidHom.exists_ne_zero_le_ker_zmod_of_dvd_index`),
and $`\mathbb{C} / \Lambda' \to \mathbb{C} / \ker \iota` has half the degree. By induction on the
degree, $`s' \varphi` is the product of the signs $`s_1 \psi` of the double cover over the sign
characters $`\psi` of $`\ker \iota` restricting to $`\varphi`; since $`s' \varphi \ne 0`, each of
these is nonzero. For the double cover, a restriction $`\psi = \chi|\ker \iota` has
$`s_1(\psi) = s(\chi) \cdot s(\chi + \iota)`
({name}`TauCeti.torusTwistSign_comp_inclusion_of_eq_map_ker`), the product over the two sign
characters restricting to $`\psi`; any other $`\psi` has $`s_1 \psi \ne -1`
({name}`TauCeti.torusTwistSign_ne_neg_one_of_eq_map_ker`), so $`s_1 \psi = 1`, the empty product.
Regrouping the sign characters of $`\Lambda` restricting to $`\varphi` by their restrictions to
$`\ker \iota` ({name}`TauCeti.finprod_mem_fiberwise`) gives the product over them.

The covers of odd degree, on which restriction of sign characters is a bijection, are treated in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.OddDegree`, and the
two cases combine to covers of every finite degree in
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.TwistSign")}`TauCeti.torusTwistSign_eq_coverTwistSign`.

## Main results

* {forward}`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`: on a cover of degree
  $`2^n`, the twisted determinant signs are the cover signs at every nondegenerate twist.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ'] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  (A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ))
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

include hν hμ in
/-- *The cover signs of a double cover.* Let {lean}`ι` be a nonzero sign character of a full lattice
{lean}`Λ` and $`\Lambda' = \ker \iota`, with the coefficients on $`\mathbb{C} / \Lambda'` pulled
back from $`\mathbb{C} / \Lambda`. At a sign character {lean}`ψ` of {lean}`Λ'` at which the twisted
operator of the double cover is nondegenerate, its twisted determinant sign is the product of the
twisted signs of $`\mathbb{C} / \Lambda` over the sign characters restricting to {lean}`ψ`. -/
private theorem torusTwistSign_eq_finprod_of_eq_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] {ι : Λ →+ ZMod 2} (hΛ' : Λ' = ι.ker.map Λ.subtype)
    (hΛ : Λ' ≤ Λ) (hι : ι ≠ 0) (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {ψ : Λ' →+ ZMod 2}
    (hψ : torusTwistSign A' hν' hμ' hp hp_top ψ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top ψ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = ψ},
        torusTwistSign A hν hμ hp hp_top χ := by
  by_cases h : ∃ χ : Λ →+ ZMod 2, χ.comp (AddSubgroup.inclusion hΛ) = ψ
  · -- `ψ` is the restriction of `χ` and of `χ + ι`, and of no other sign character.
    obtain ⟨χ, rfl⟩ := h
    have hset : {χ' : Λ →+ ZMod 2 | χ'.comp (AddSubgroup.inclusion hΛ) =
        χ.comp (AddSubgroup.inclusion hΛ)} = {χ, χ + ι} := by
      ext χ'
      rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← AddMonoidHom.sub_comp,
        AddMonoidHom.comp_inclusion_eq_zero_iff_of_eq_map hΛ' hΛ,
        AddMonoidHom.domRestrict_ker_eq_zero_iff_zmod_two hι, sub_eq_zero, sub_eq_iff_eq_add',
        Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [torusTwistSign_comp_inclusion_of_eq_map_ker A A' hν hμ hν' hμ' hΛ' hΛ hι hν'_eq hμ'_eq χ
      hp hp_top, hset, finprod_mem_pair (by simpa using hι)]
  · -- `ψ` is not a restriction: its sign is neither `-1` nor `0`, so it is the empty product `1`.
    simp only [not_exists] at h
    have hne := torusTwistSign_ne_neg_one_of_eq_map_ker A' hν hν' hμ' hΛ' hΛ hν'_eq hμ'_eq h hp
      hp_top
    rw [Set.eq_empty_of_forall_notMem
      (s := {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = ψ}) h, finprod_mem_empty]
    revert hψ hne
    cases torusTwistSign A' hν' hμ' hp hp_top ψ <;> decide

include hν hμ in
/-- *The inductive step.* Let $`\Lambda' \le K \le \Lambda`, with $`K = \ker \iota` the double cover
of $`\mathbb{C} / \Lambda` cut out by a nonzero sign character {lean}`ι`, and the coefficients on
$`\mathbb{C} / K` pulled back from $`\mathbb{C} / \Lambda`. If at a nondegenerate twist {lean}`φ` of
$`\mathbb{C} / \Lambda'` the twisted sign is the product of the twisted signs of $`\mathbb{C} / K`
over the sign characters of {lean}`K` restricting to {lean}`φ`, it is the product of the twisted
signs of $`\mathbb{C} / \Lambda` over the sign characters of {lean}`Λ` restricting to {lean}`φ`. -/
private theorem torusTwistSign_eq_finprod_of_le_map_ker [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] {K : AddSubgroup ℂ} [DiscreteTopology K]
    [IsZLattice ℝ K.toIntSubmodule] {ι : Λ →+ ZMod 2} (hK : K = ι.ker.map Λ.subtype)
    (hKΛ : K ≤ Λ) (hΛ'K : Λ' ≤ K) (hΛ : Λ' ≤ Λ) (hΛfin : Λ'.relIndex Λ ≠ 0) (hι : ι ≠ 0)
    {νK μK : ℂ ⧸ K → ℂ} (AK : FiniteBundleAtlas ℂ (ℂ ⧸ K) ℂ (Trivial (ℂ ⧸ K) ℂ))
    (hνK : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ νK) (hμK : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μK)
    (hνK_eq : ∀ z : ℂ, νK z = ν z) (hμK_eq : ∀ z : ℂ, μK z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {φ : Λ' →+ ZMod 2} (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0)
    (hφK : torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ ψ ∈ {ψ : K →+ ZMod 2 | ψ.comp (AddSubgroup.inclusion hΛ'K) = φ},
        torusTwistSign AK hνK hμK hp hp_top ψ) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  -- Finitely many sign characters of `K` restrict to `φ`, and since their product of signs is
  -- nonzero, so is each factor.
  set T := {ψ : K →+ ZMod 2 | ψ.comp (AddSubgroup.inclusion hΛ'K) = φ}
  have hT : T.Finite := by
    have : (AddSubgroup.inclusion hΛ'K).range.FiniteIndex := by
      rw [AddSubgroup.inclusion_range]
      have := AddSubgroup.relIndex_mul_relIndex Λ' K Λ hΛ'K hKΛ
      exact ⟨left_ne_zero_of_mul (this ▸ hΛfin)⟩
    exact AddMonoidHom.finite_setOf_comp_eq _ φ
  have hne : ∀ ψ ∈ T, torusTwistSign AK hνK hμK hp hp_top ψ ≠ 0 := by
    intro ψ hψ h0
    refine hφ (hφK.trans ?_)
    rw [finprod_mem_def]
    exact finprod_eq_zero _ ψ (by rw [Set.mulIndicator_of_mem hψ, h0])
      (hT.subset Set.mulSupport_mulIndicator_subset)
  -- Each factor is the product of the signs of `ℂ ⧸ Λ` over the sign characters restricting to it,
  -- and regrouping these by their restrictions to `K` gives the product over those restricting to
  -- `φ`.
  have hres (χ : Λ →+ ZMod 2) : (χ.comp (AddSubgroup.inclusion hKΛ)).comp
      (AddSubgroup.inclusion hΛ'K) = χ.comp (AddSubgroup.inclusion hΛ) :=
    AddMonoidHom.ext fun x ↦ congrArg χ (Subtype.ext (by simp only [AddSubgroup.coe_inclusion]))
  have : (AddSubgroup.inclusion hΛ).range.FiniteIndex := by
    rw [AddSubgroup.inclusion_range]
    exact ⟨hΛfin⟩
  rw [hφK, finprod_mem_congr rfl fun ψ hψ ↦ torusTwistSign_eq_finprod_of_eq_map_ker A AK hν hμ
    hνK hμK hK hKΛ hι hνK_eq hμK_eq hp hp_top (hne ψ hψ)]
  refine (finprod_mem_fiberwise (fun χ : Λ →+ ZMod 2 ↦ χ.comp (AddSubgroup.inclusion hKΛ)) T _
    ?_).trans (finprod_mem_congr (Set.ext fun χ ↦ ?_) fun _ _ ↦ rfl)
  · refine ((AddMonoidHom.finite_setOf_comp_eq (AddSubgroup.inclusion hΛ) φ).subset
      fun χ hχ ↦ ?_).inter_of_left _
    rwa [Set.mem_preimage, Set.mem_ofPred_eq, hres] at hχ
  · rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hres]

include hν hμ in
/-- The product form of {forward}`TauCeti.torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow`,
proved by induction on the exponent. -/
private theorem torusTwistSign_eq_finprod_of_relIndex_eq_two_pow [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) {n : ℕ} (hn : Λ'.relIndex Λ = 2 ^ n)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {φ : Λ' →+ ZMod 2} (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      ∏ᶠ χ ∈ {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ},
        torusTwistSign A hν hμ hp hp_top χ := by
  induction n generalizing Λ with
  | zero =>
    -- The cover of degree one is the torus itself.
    obtain rfl : Λ = Λ' := le_antisymm (AddSubgroup.relIndex_eq_one.1 (by simpa using hn)) hΛ
    obtain rfl : ν = ν' := funext fun x ↦ QuotientAddGroup.induction_on x fun z ↦ (hν'_eq z).symm
    obtain rfl : μ = μ' := funext fun x ↦ QuotientAddGroup.induction_on x fun z ↦ (hμ'_eq z).symm
    have hset : {χ : Λ →+ ZMod 2 | χ.comp (AddSubgroup.inclusion hΛ) = φ} = {φ} := by
      ext χ
      have hχ : χ.comp (AddSubgroup.inclusion hΛ) = χ :=
        AddMonoidHom.ext fun x ↦ congrArg χ (Subtype.ext (AddSubgroup.coe_inclusion hΛ x))
      rw [Set.mem_ofPred_eq, hχ, Set.mem_singleton_iff]
    rw [hset, finprod_mem_singleton]
    exact congrFun (torusTwistSign_eq_of_atlas A hν hμ A' hp hp_top) φ
  | succ n ih =>
    -- `ℂ ⧸ Λ'` covers a double cover `ℂ ⧸ K`, `K = ker ι`, of `ℂ ⧸ Λ` with degree `2 ^ n`.
    obtain ⟨ι, hι, hΛ'K, hK2⟩ := AddMonoidHom.exists_ne_zero_le_map_ker_zmod_of_dvd_relIndex
      (p := 2) hΛ (by rw [hn]; positivity) (by rw [hn, pow_succ]; exact dvd_mul_left 2 _)
    set K : AddSubgroup ℂ := ι.ker.map Λ.subtype
    have hKΛ : K ≤ Λ := AddSubgroup.map_subtype_le _
    have hn' : Λ'.relIndex K = 2 ^ n := by
      have := AddSubgroup.relIndex_mul_relIndex Λ' K Λ hΛ'K hKΛ
      rw [hK2, hn, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_right two_pos this
    have hK0 : K.relIndex Λ ≠ 0 := by rw [hK2]; norm_num
    have : DiscreteTopology K := .of_subset ‹DiscreteTopology Λ› hKΛ
    have : IsZLattice ℝ K.toIntSubmodule :=
      IsZLattice.of_relIndex_ne_zero (L₂ := Λ.toIntSubmodule) hK0
    -- The coefficients pulled back to `ℂ ⧸ K`, for any atlas of `ℂ ⧸ K`.
    let AK : FiniteBundleAtlas ℂ (ℂ ⧸ K) ℂ (Trivial (ℂ ⧸ K) ℂ) :=
      Classical.choice FiniteBundleAtlas.nonempty
    have hq := (AddSubgroup.isLocalDiffeomorph_quotientMapOfLE K hKΛ (I := 𝓘(ℝ, ℂ))
      (n := ∞)).contMDiff
    have hνK_eq (z : ℂ) : (ν ∘ AddSubgroup.quotientMapOfLE hKΛ) z = ν z := by
      rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
    have hμK_eq (z : ℂ) : (μ ∘ AddSubgroup.quotientMapOfLE hKΛ) z = μ z := by
      rw [Function.comp_apply, AddSubgroup.quotientMapOfLE_apply_mk]
    -- By induction, the sign at `φ` is the product of the signs of `ℂ ⧸ K` restricting to `φ`.
    exact torusTwistSign_eq_finprod_of_le_map_ker A A' hν hμ hν' hμ' rfl hKΛ hΛ'K hΛ
      (by rw [hn]; positivity) hι AK (hν.comp hq) (hμ.comp hq) hνK_eq hμK_eq hp hp_top hφ
      (ih (A := AK) (hν := hν.comp hq) (hμ := hμ.comp hq) (hΛ := hΛ'K) (hn := hn')
        (hν'_eq := fun z ↦ (hν'_eq z).trans (hνK_eq z).symm)
        (hμ'_eq := fun z ↦ (hμ'_eq z).trans (hμK_eq z).symm))

include hν hμ in
/-- *The determinant signs of a cover of a torus of degree a power of two.* Let {lean}`Λ` be a full
lattice and $`\Lambda' \le \Lambda` a sublattice of index $`2^n`, so that $`\mathbb{C} / \Lambda'`
is a cover of the torus $`\mathbb{C} / \Lambda` of degree $`2^n`, and let the coefficients
{lean}`ν'`, {lean}`μ'` on $`\mathbb{C} / \Lambda'` be pulled back from {lean}`ν`, {lean}`μ` on
$`\mathbb{C} / \Lambda`, as for the normal operator of a torus covered by $`\mathbb{C} / \Lambda'`.
For $`1 < p < \infty` and a sign character {lean}`φ` of {lean}`Λ'` at which the twisted operator of
the cover is nondegenerate, its twisted determinant sign ({name}`TauCeti.torusTwistSign`) is the
sign {name}`TauCeti.coverTwistSign` prescribes from the twisted signs of $`\mathbb{C} / \Lambda`,

$`s' \varphi = \prod s \chi`, over the sign characters $`\chi` of {lean}`Λ` restricting to
{lean}`φ`,

with the sign characters of {lean}`Λ'` read as those of the subgroup {lean}`Λ'.addSubgroupOf Λ` of
{lean}`Λ`. The hypothesis $`s' \varphi \ne 0` is used: an intermediate twist that is not a
restriction contributes $`0` rather than $`+` when it is degenerate, so the statement may fail at a
degenerate {lean}`φ`. -/
theorem torusTwistSign_eq_coverTwistSign_of_relIndex_eq_two_pow [IsZLattice ℝ Λ.toIntSubmodule]
    [IsZLattice ℝ Λ'.toIntSubmodule] (hΛ : Λ' ≤ Λ) {n : ℕ} (hn : Λ'.relIndex Λ = 2 ^ n)
    (hν'_eq : ∀ z : ℂ, ν' z = ν z) (hμ'_eq : ∀ z : ℂ, μ' z = μ z) (hp : 1 < p) (hp_top : p ≠ ⊤)
    {φ : Λ' →+ ZMod 2} (hφ : torusTwistSign A' hν' hμ' hp hp_top φ ≠ 0) :
    torusTwistSign A' hν' hμ' hp hp_top φ =
      coverTwistSign (Λ'.addSubgroupOf Λ) (torusTwistSign A hν hμ hp hp_top)
        (φ.comp (AddSubgroup.addSubgroupOfEquivOfLe hΛ).toAddMonoidHom) := by
  rw [coverTwistSign_addSubgroupOf]
  exact torusTwistSign_eq_finprod_of_relIndex_eq_two_pow A A' hν hμ hν' hμ' hΛ hn hν'_eq hμ'_eq hp
    hp_top hφ

end TauCeti
