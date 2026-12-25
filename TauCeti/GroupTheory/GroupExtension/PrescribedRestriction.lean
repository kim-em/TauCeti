/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.LiftObstruction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression.Character
import Mathlib.GroupTheory.NoncommCoprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Lifts through a central extension with a prescribed restriction

Let $`1 \to M \to E \to Q \to 1` be a central extension, $`q` a homomorphism from $`G` to $`Q`, $`N`
a normal subgroup of $`G` and $`\rho_N`, a homomorphism from $`N` to $`E`, a lift of $`q` on $`N`
that is equivariant: $`A \rho_N(n) A^{-1} = \rho_N(\gamma n \gamma^{-1})` for every $`\gamma \in G`,
every $`A \in E` over $`q \gamma` and every $`n \in N`
({forward}`GroupExtension.IsEquivariantLiftOn`). Given a lift $`\ell` from $`G` to $`E` of $`q`, its
restriction to $`N` is $`\chi \cdot \rho_N` for a unique homomorphism $`\chi` from $`N` to $`M`
({forward}`GroupExtension.restrictionCharacter`), which is invariant under conjugation by $`G`
({forward}`GroupExtension.restrictionCharacter_conjNormal`). Since lifts of $`q` differ by
homomorphisms from $`G` to $`M`, some lift of $`q` restricts to $`\rho_N` exactly when $`\chi`
extends to a homomorphism from $`G` to $`M` ({forward}`GroupExtension.exists_lift_restrict_eq_iff`).

For a discrete group $`G`, the extension criterion is the vanishing of the transgression of the
class of $`\chi` in $`H^1(N, M)^G` ({forward}`GroupExtension.restrictionCharacterClass`), by the
five-term sequence:
{forward}`GroupExtension.exists_lift_restrict_eq_iff_discreteTransgression_eq_zero`.

## Main definitions

* {forward}`GroupExtension.IsEquivariantLiftOn` of $`S`, $`q` and ρN: $`\rho_N` lifts $`q` on $`N`
  and conjugation by lifts of $`q \gamma` acts on it as conjugation by $`\gamma`.
* {forward}`GroupExtension.restrictionCharacter`: the character $`\chi` from $`N` to $`M` with
  $`\mathcal{l}|_N = \chi \cdot \rho_N`.
* {forward}`GroupExtension.restrictionCharacterClass`: its class in $`H^1(N, M)^G`, for a discrete
  group $`G`.

## Main results

* {forward}`GroupExtension.restrictionCharacter_spec` and
  {forward}`GroupExtension.restrictionCharacter_unique`.
* {forward}`GroupExtension.restrictionCharacter_conjNormal`: $`\chi` is invariant under conjugation
  by $`G`.
* {forward}`GroupExtension.exists_lift_restrict_eq_iff`: *some lift restricts to $`\rho_N` exactly
  when $`\chi` extends to $`G`.*
* {forward}`GroupExtension.exists_lift_restrict_eq_iff_discreteTransgression_eq_zero`: *for a
  discrete group, exactly when the transgression of $`\chi` vanishes.*

## References

* A. Landesman and D. Litt, _Canonical representations of surface groups_, Annals of Mathematics
  199 (2024), proof of Proposition 2.3.4.
-/

public section

namespace GroupExtension

open TauCeti TauCeti.ContCohomology

variable {M E Q G : Type*} [CommGroup M] [Group E] [Group Q] [Group G]
  (S : GroupExtension M E Q) (q : G →* Q) {N : Subgroup G} (ρN : N →* E)

/-- {lean}`ρN : N →* E` *lifts {lean}`q` on {lean}`N` equivariantly*: the right map of $`S` composed
with $`\rho_N` is $`q|_N`, and for every $`\gamma \in G`, every $`A \in E` over $`q \gamma` and
every $`n \in N`, $`A \rho_N(n) A^{-1} = \rho_N(\gamma n \gamma^{-1})`. -/
structure IsEquivariantLiftOn [N.Normal] : Prop where
  /-- {lean}`ρN` lifts the restriction of {lean}`q` to {lean}`N`. -/
  rightHom_comp : S.rightHom.comp ρN = q.comp N.subtype
  /-- Conjugation by a lift of {lean}`q γ` acts on {lean}`ρN` as conjugation by {lean}`γ`. -/
  conj_apply (γ : G) (A : E) (hA : S.rightHom A = q γ) (n : N) :
    A * ρN n * A⁻¹ = ρN (MulAut.conjNormal γ n)

variable {S q ρN} (hS : S.inl.range ≤ Subgroup.center E)
  (hρ : S.rightHom.comp ρN = q.comp N.subtype) {ℓ : G →* E} (hℓ : S.rightHom.comp ℓ = q)

include hS hρ hℓ

/-- There is a unique character $`\chi` from $`N` to $`M` with $`\ell(n)` equal to the image of
$`\chi(n)` under the inclusion of $`S` times $`\rho_N(n)` for every $`n \in N`. (The restriction of
{lean}`ℓ` to {lean}`N` and {lean}`ρN` are both lifts of $`q|_N`.) -/
theorem existsUnique_restrictionCharacter :
    ∃! χ : N →* M, ∀ n : N, ℓ n = S.inl (χ n) * ρN n :=
  S.existsUnique_monoidHom_of_lifts hS (q.comp N.subtype) hρ (ℓ₂ := ℓ.comp N.subtype)
    (by rw [← MonoidHom.comp_assoc, hℓ])

/-- *The character comparing a lift with {lean}`ρN`*: the unique $`\chi` from $`N` to $`M` with
$`\ell(n)` equal to the image of $`\chi(n)` under the inclusion of $`S` times $`\rho_N(n)` for every
$`n \in N`. -/
noncomputable def restrictionCharacter : N →* M :=
  (existsUnique_restrictionCharacter hS hρ hℓ).exists.choose

/-- On {lean}`N`, the lift {lean}`ℓ` is {name}`restrictionCharacter` times {lean}`ρN`. -/
theorem restrictionCharacter_spec (n : N) :
    ℓ n = S.inl (restrictionCharacter hS hρ hℓ n) * ρN n :=
  (existsUnique_restrictionCharacter hS hρ hℓ).exists.choose_spec n

/-- {name}`restrictionCharacter` is the only character {lean}`χ` with
{lean}`∀ n : N, ℓ n = S.inl (χ n) * ρN n` on {lean}`N`. -/
theorem restrictionCharacter_unique {χ : N →* M} (hχ : ∀ n : N, ℓ n = S.inl (χ n) * ρN n) :
    χ = restrictionCharacter hS hρ hℓ :=
  (existsUnique_restrictionCharacter hS hρ hℓ).unique hχ (restrictionCharacter_spec hS hρ hℓ)

/-- *Some lift of {lean}`q` restricts to {lean}`ρN` exactly when the comparison character extends to
{lean}`G`.* -/
theorem exists_lift_restrict_eq_iff :
    (∃ ℓ' : G →* E, S.rightHom.comp ℓ' = q ∧ ℓ'.comp N.subtype = ρN) ↔
      ∃ ψ : G →* M, ∀ n : N, ψ n = restrictionCharacter hS hρ hℓ n := by
  set χ := restrictionCharacter hS hρ hℓ
  constructor
  · rintro ⟨ℓ', hℓ', hres⟩
    obtain ⟨ψ, hψ, -⟩ := S.existsUnique_monoidHom_of_lifts hS q hℓ' hℓ
    refine ⟨ψ, fun n => S.inl_injective ?_⟩
    have h₁ := hψ n
    have h₂ : ℓ' n = ρN n := DFunLike.congr_fun hres n
    rw [restrictionCharacter_spec hS hρ hℓ n, h₂] at h₁
    exact (mul_right_cancel h₁).symm
  · rintro ⟨ψ, hψ⟩
    -- The lift `g ↦ S.inl (ψ g)⁻¹ * ℓ g`: the two factors commute since `S.inl` is central.
    refine ⟨((S.inl.comp ψ⁻¹).noncommCoprod ℓ fun _ _ => by
      rw [MonoidHom.comp_apply]
      exact (Subgroup.mem_center_iff.1 (hS ⟨_, rfl⟩) _).symm).comp
      ((MonoidHom.id G).prod (MonoidHom.id G)), ?_, ?_⟩
    · ext g
      simp [← hℓ]
    · ext n
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.prod_apply,
        MonoidHom.id_apply, MonoidHom.noncommCoprod_apply, MonoidHom.inv_apply,
        Subgroup.coe_subtype, hψ, restrictionCharacter_spec hS hρ hℓ n]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

variable [N.Normal]

omit hρ in
/-- *The comparison character is invariant under conjugation by {lean}`G`.* -/
theorem restrictionCharacter_conjNormal (hρN : IsEquivariantLiftOn S q ρN) (γ : G) (n : N) :
    restrictionCharacter hS hρN.rightHom_comp hℓ (MulAut.conjNormal γ n) =
      restrictionCharacter hS hρN.rightHom_comp hℓ n := by
  set χ := restrictionCharacter hS hρN.rightHom_comp hℓ
  set c := MulAut.conjNormal γ n
  have hγ : S.rightHom (ℓ γ) = q γ := by rw [← MonoidHom.comp_apply, hℓ]
  -- Both `ℓ c` and `ℓ γ * ℓ n * (ℓ γ)⁻¹` are `χ (·) * ρN c`; `S.inl (χ n)` is central.
  have h₁ := restrictionCharacter_spec hS hρN.rightHom_comp hℓ c
  have h₂ := restrictionCharacter_spec hS hρN.rightHom_comp hℓ n
  have h₃ := hρN.conj_apply γ (ℓ γ) hγ n
  have h₄ : ℓ c = ℓ γ * ℓ n * (ℓ γ)⁻¹ := by
    rw [MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
  have hz := Subgroup.mem_center_iff.1 (hS ⟨χ n, rfl⟩) (ℓ γ)
  apply S.inl_injective
  apply mul_right_cancel (b := ρN c)
  rw [← h₁, h₄, h₂, ← h₃, ← mul_assoc (ℓ γ), hz]
  simp only [mul_assoc]

section Transgression

variable [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace (Additive M)]
  [IsTopologicalAddGroup (Additive M)] [DistribMulAction G (Additive M)]
  [ContinuousSMul G (Additive M)] (htriv : ∀ (g : G) (m : Additive M), g • m = m)

omit hρ in
/-- *The class of the comparison character* in the conjugation-invariant part $`H^1(N, M)^G` of
$`H^1(N, M)`, for a discrete group {lean}`G` acting trivially on {lean}`M`. -/
noncomputable def restrictionCharacterClass (hρN : IsEquivariantLiftOn S q ρN) :
    H1ConjInvariants G (Additive M) N :=
  ⟨(H1EquivOfSmulEqSelf (fun (n : N) (m : Additive M) => htriv n m)).symm
      (Additive.ofMul ⟨(MulEquiv.multiplicativeAdditive M).symm.toMonoidHom.comp
        (restrictionCharacter hS hρN.rightHom_comp hℓ), continuous_of_discreteTopology⟩),
    (mem_H1ConjInvariants_iff_of_smul_eq_self htriv).2 fun γ n => by
      simp [restrictionCharacter_conjNormal hS hℓ hρN γ n]⟩

omit hρ in
/-- The character attached to {name}`restrictionCharacterClass` is {name}`restrictionCharacter`,
read in {lean}`Multiplicative (Additive M)`. -/
@[simp]
theorem toMul_H1EquivOfSmulEqSelf_restrictionCharacterClass_apply
    (hρN : IsEquivariantLiftOn S q ρN) (n : N) :
    Additive.toMul (H1EquivOfSmulEqSelf (fun (n : N) (m : Additive M) => htriv n m)
        (restrictionCharacterClass hS hℓ htriv hρN : H1 N (Additive M))) n =
      (MulEquiv.multiplicativeAdditive M).symm
        (restrictionCharacter hS hρN.rightHom_comp hℓ n) := by
  simp [restrictionCharacterClass]

omit hρ in
/-- *For a discrete group, some lift of {lean}`q` restricts to {lean}`ρN` exactly when the
transgression of the comparison character vanishes* in $`H^2(G / N, M^N)`, where $`M^N = M` for the
trivial action. -/
theorem exists_lift_restrict_eq_iff_discreteTransgression_eq_zero
    (hρN : IsEquivariantLiftOn S q ρN) :
    (∃ ℓ' : G →* E, S.rightHom.comp ℓ' = q ∧ ℓ'.comp N.subtype = ρN) ↔
      discreteTransgression G (Additive M) N (restrictionCharacterClass hS hℓ htriv hρN) = 0 := by
  rw [exists_lift_restrict_eq_iff hS hρN.rightHom_comp hℓ,
    discreteTransgression_eq_zero_iff_exists_extension htriv]
  simp only [toMul_H1EquivOfSmulEqSelf_restrictionCharacterClass_apply]
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨(MulEquiv.multiplicativeAdditive M).symm.toMonoidHom.comp ψ, fun n => by simp [hψ]⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨(MulEquiv.multiplicativeAdditive M).toMonoidHom.comp ψ, fun n => by simp [hψ]⟩

end Transgression

end GroupExtension
