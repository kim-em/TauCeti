/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.LocalField.Monogenic
public import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.RingTheory.DiscreteValuationRing.LowerIndex
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower indices in a coset of a Galois group

Let $`M/K` be a finite Galois extension of nonarchimedean local fields with group $`G`, and let $`L`
be an intermediate field, normal over $`K`, so that restriction $`G \to \operatorname{Gal}(L/K)`
identifies $`\operatorname{Gal}(L/K)` with the quotient $`G / H` by $`H = \operatorname{Gal}(M/L)`.
Serre's lower index $`i_G(\sigma) = \min_{x \in \mathcal{O}[M]} v_M(\sigma x - x)`
({name}`TauCeti.IsLocalRing.lowerIndex`) encodes the lower ramification filtration, since
$`\sigma \in G_i \leftrightarrow i + 1 \le i_G(\sigma)`. This file proves how it behaves under
passage to the quotient:

$`e(M/L) \cdot i_{G/H}(\sigma') = \sum_{\sigma \mapsto \sigma'} i_G(\sigma)`,

where $`e(M/L)` is the ramification index of $`M/L`. The identity is stated in {lean}`ℕ∞`, where it
holds for every $`\sigma'`: at $`\sigma' = 1` both sides are {lean}`(⊤ : ℕ∞)`. It is the input from
which Herbrand's theorem, the compatibility of the upper numbering with quotients, is derived.

For an arbitrary intermediate field $`L`, the coset sum measures the displacement in
$`\mathcal{O}[M]` of a generator of $`\mathcal{O}[L]` as an $`\mathcal{O}[K]`-algebra.

## Main results

* {forward}`TauCeti.LocalFieldsRamification.addVal_smul_sub_eq_sum_lowerIndex`: the coset sum for an
  generator of $`\mathcal{O}[L]` as an $`\mathcal{O}[K]`-algebra in an arbitrary intermediate field.
* {forward}`AlgEquiv.lowerIndex_mul_restrictScalars_of_forall_le` and
  {forward}`AlgEquiv.sum_lowerIndex_mul_restrictScalars_eq_sum_card`: the
  lower indices in a coset and their sum in terms of a maximizing representative.
* {forward}`AlgEquiv.exists_forall_lowerIndex_mul_restrictScalars_le`: there is a
  representative of largest lower index in each coset.
* {forward}`TauCeti.LocalFieldsRamification.ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum`:
  for $`\sigma : \operatorname{Gal}(M/K)`,
  $`e(M/L) \cdot i(\sigma|_L) = \sum_{\tau \in \operatorname{Gal}(M/L)} i(\sigma \tau)`, the sum
  over the coset $`\sigma H`.
* {forward}`TauCeti.LocalFieldsRamification.ramificationIndex_mul_lowerIndex_eq_sum`: for
  $`\sigma' : \operatorname{Gal}(L/K)`,
  $`e(M/L) \cdot i(\sigma') = \sum_{\sigma|_L = \sigma'} i(\sigma)`, the sum over the fibre of
  restriction.

## References

* {cite "serre1968"}[J.-P. Serre, _Corps Locaux_], Chapter IV, §1, Proposition 3.
-/

public section
noncomputable section

open ValuativeRel
open TauCeti.IsLocalRing (lowerIndex lowerIndex_eq_addVal_of_adjoin_singleton_eq_top)

namespace TauCeti.LocalFieldsRamification

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M]
  [Algebra K L] [ValuativeExtension K L] [Normal K L]
  [Algebra L M] [ValuativeExtension L M]
  [Algebra K M] [ValuativeExtension K M] [IsGalois K M]
  [IsScalarTower K L M]

section
attribute [local instance] finite_of_valuativeExtension

omit [Normal K L] [IsGalois K M] in
/-- For $`\sigma : \operatorname{Gal}(M/K)` and a generator {lean}`y` of $`\mathcal{O}[L]` as an
$`\mathcal{O}[K]`-algebra, the normalized additive valuation on {lean}`M` of $`\sigma y - y` is the
sum of the lower indices in $`\sigma \operatorname{Gal}(M/L)`. -/
theorem addVal_smul_sub_eq_sum_lowerIndex [IsGalois L M] {y : 𝒪[L]}
    (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (σ : M ≃ₐ[K] M) :
    IsDiscreteValuationRing.addVal 𝒪[M]
        (σ • algebraMap 𝒪[L] 𝒪[M] y - algebraMap 𝒪[L] 𝒪[M] y) =
      ∑ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) := by
  let _ := TauCeti.isScalarTower_integerRing K L M
  obtain ⟨x, hx⟩ := TauCeti.exists_integerRing_adjoin_eq_top K M
  rw [← finsum_eq_sum_of_fintype]
  exact TauCeti.IsLocalRing.addVal_smul_sub_eq_finsum_lowerIndex_of_adjoin_eq_top hx hy σ
    (AlgEquiv.restrictScalars_smul_integerRing (K := K))

omit [ValuativeExtension K L] [Normal K L] [IsGalois K M] in
/-- If {lean}`σ` has the largest lower index in its coset $`\sigma H`,
$`H = \operatorname{Gal}(M/L)`, then $`i_G(\sigma \tau) = \min (i_H(\tau), i_G(\sigma))` for every
$`\tau \in H`. -/
theorem _root_.AlgEquiv.lowerIndex_mul_restrictScalars_of_forall_le (σ : M ≃ₐ[K] M)
    (hσ : ∀ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) ≤ lowerIndex 𝒪[M] σ)
    (τ : M ≃ₐ[L] M) :
    lowerIndex 𝒪[M] (σ * τ.restrictScalars K) =
      min (lowerIndex 𝒪[M] τ) (lowerIndex 𝒪[M] σ) := by
  rw [← lowerIndex_restrictScalars (K := K) τ]
  exact TauCeti.IsLocalRing.lowerIndex_mul_eq_min_of_le (hσ τ)

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  [Normal K L] [ValuativeExtension L M] [IsGalois K M] in
/-- Every coset $`\sigma H` contains an element of largest lower index. -/
theorem _root_.AlgEquiv.exists_forall_lowerIndex_mul_restrictScalars_le (σ : M ≃ₐ[K] M) :
    ∃ τ₀ : M ≃ₐ[L] M, ∀ τ : M ≃ₐ[L] M,
      lowerIndex 𝒪[M] (σ * τ₀.restrictScalars K * τ.restrictScalars K) ≤
        lowerIndex 𝒪[M] (σ * τ₀.restrictScalars K) := by
  obtain ⟨_, ⟨τ₀, rfl⟩, hτ₀⟩ := Subgroup.exists_mem_forall_lowerIndex_mul_le
    (S := 𝒪[M]) (AlgEquiv.restrictScalarsHom K : (M ≃ₐ[L] M) →* (M ≃ₐ[K] M)).range σ
  refine ⟨τ₀, fun τ ↦ ?_⟩
  simpa only [AlgEquiv.restrictScalarsHom_apply] using hτ₀ _ ⟨τ, rfl⟩

omit [ValuativeExtension K L] [Normal K L] [IsGalois K M] in
/-- If {lean}`σ` maximizes the lower index in its coset and its index is the natural number
{lean}`j`, the coset sum is the sum of the orders of the lower ramification groups of $`M/L` at
indices $`0` to $`j - 1`. -/
theorem _root_.AlgEquiv.sum_lowerIndex_mul_restrictScalars_eq_sum_card (σ : M ≃ₐ[K] M) {j : ℕ}
    (hj : lowerIndex 𝒪[M] σ = j)
    (hσ : ∀ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) ≤ lowerIndex 𝒪[M] σ) :
    (∑ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K)) =
      ∑ k ∈ Finset.range j, (Nat.card (lowerRamificationGroup L M k) : ℕ∞) := by
  simp_rw [lowerRamificationGroup_def]
  exact TauCeti.IsLocalRing.sum_lowerIndex_mul_eq_sum_card
    (fun τ : M ≃ₐ[L] M ↦ τ.restrictScalars K) (lowerIndex_restrictScalars (K := K)) hj hσ

omit [IsGalois K M] in
/-- *Serre's quotient formula for the lower index*, over a coset. For an intermediate field
{lean}`L` of $`M/K` normal over {lean}`K` and $`\sigma : \operatorname{Gal}(M/K)`,
$`e(M/L) \cdot i_{L/K}(\sigma|_L) = \sum_{\tau \in \operatorname{Gal}(M/L)} i_{M/K}(\sigma \tau)`.
-/
theorem ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum [IsGalois L M]
    (σ : M ≃ₐ[K] M) :
    (ramificationIndex L M : ℕ∞) * lowerIndex 𝒪[L] (σ.restrictNormal L) =
      ∑ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) := by
  obtain ⟨y, hy⟩ := TauCeti.exists_integerRing_adjoin_eq_top K L
  rw [lowerIndex_eq_addVal_of_adjoin_singleton_eq_top hy, ← nsmul_eq_mul, ← addVal_algebraMap,
    map_sub, ← AlgEquiv.smul_algebraMap_integerRing]
  exact addVal_smul_sub_eq_sum_lowerIndex hy σ

end

variable [Module.Finite K L] [Module.Finite K M]

open scoped Classical in
/-- *Serre's quotient formula for the lower index*. For an intermediate field {lean}`L` of $`M/K`
normal over {lean}`K` and $`\sigma' : \operatorname{Gal}(L/K)`,
$`e(M/L) \cdot i_{L/K}(\sigma') = \sum_{\sigma|_L = \sigma'} i_{M/K}(\sigma)`, the sum running over
the automorphisms of $`M/K` restricting to {lean}`σ'`. -/
theorem ramificationIndex_mul_lowerIndex_eq_sum (σ' : L ≃ₐ[K] L) :
    (ramificationIndex L M : ℕ∞) * lowerIndex 𝒪[L] σ' =
      ∑ σ : M ≃ₐ[K] M with σ.restrictNormal L = σ', lowerIndex 𝒪[M] σ := by
  have : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  have : Module.Finite L M := finite_of_valuativeExtension L M
  obtain ⟨σ₀, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) (E := M) σ'
  have hmul (ρ₁ ρ₂ : M ≃ₐ[K] M) :
      (ρ₁ * ρ₂).restrictNormal L = ρ₁.restrictNormal L * ρ₂.restrictNormal L :=
    map_mul (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L) ρ₁ ρ₂
  -- Rewrite only the left side to leave the fibre sum unchanged.
  conv_lhs => rw [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M,
    ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum]
  refine Finset.sum_nbij (fun τ ↦ σ₀ * τ.restrictScalars K) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ h ↦ ?_)
    (fun σ hσ ↦ ?_) fun _ _ ↦ rfl
  · rw [Finset.mem_filter, hmul,
      (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one K L M
        (τ.restrictScalars K)).1 ⟨τ, rfl⟩, mul_one]
    exact ⟨Finset.mem_univ _, rfl⟩
  · exact AlgEquiv.restrictScalars_injective K (mul_left_cancel h)
  · have hσ' : (σ₀⁻¹ * σ).restrictNormal L = 1 := by
      rw [hmul, (Finset.mem_filter.1 hσ).2,
        AlgEquiv.restrictNormalHom_apply_eq_restrictNormal K L M, ← hmul, inv_mul_cancel]
      exact map_one (AlgEquiv.restrictNormalHom (F := K) (K₁ := M) L)
    obtain ⟨τ, hτ⟩ :=
      (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one K L M (σ₀⁻¹ * σ)).2 hσ'
    have hτ' : τ.restrictScalars K = σ₀⁻¹ * σ := by
      simpa only [AlgEquiv.restrictScalarsHom_apply] using hτ
    exact ⟨τ, Finset.mem_univ _, by
      -- Expose the function supplied to `sum_nbij` before rewriting its value.
      change σ₀ * τ.restrictScalars K = σ
      rw [hτ', mul_inv_cancel_left]⟩

end TauCeti.LocalFieldsRamification
