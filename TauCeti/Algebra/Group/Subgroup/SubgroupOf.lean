/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Logic.Equiv.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting a subgroup along a complement

Let the monoid homomorphism $`i` from $`M` to $`G` meet the subgroup $`N` only in $`i(1)`, and let
$`\delta : D \to M` be injective. If a subgroup $`\Gamma` contains every $`i(\delta d)` and every
element of $`\Gamma` lies in some $`N i(\delta d)^{-1}`, then
$`(d, \gamma) \mapsto i(\delta d) \gamma` is a bijection $`D \times (\Gamma \cap N) \simeq \Gamma`,
where $`\Gamma \cap N` is the subgroup {name}`Subgroup.subgroupOf` of $`\Gamma` and $`N`
({forward}`Subgroup.exists_equiv_prod_subgroupOf`).

## References

The statement and proof are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), the file src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean
(the source's corresponding lemma).
-/

public section

/-- *Splitting a subgroup along a complement.* Let {lean}`i : M →* G` meet the subgroup {lean}`N`
only in $`i(1)`, and let $`\delta : D \to M` be injective. If the subgroup {lean}`Γ` contains every
$`i(\delta d)` and every $`g \in \Gamma` has some $`g i(\delta d) \in N`, then
$`(d, \gamma) \mapsto i(\delta d) \gamma` is a bijection $`D \times (\Gamma \cap N) \simeq \Gamma`.
-/
theorem Subgroup.exists_equiv_prod_subgroupOf {G M D : Type*} [Group G] [Group M]
    {N Γ : Subgroup G} {i : M →* G}
    (h_triv : ∀ a : M, i a ∈ N → a = 1) {δ : D → M} (hδ : δ.Injective)
    (hδ_mem : ∀ d, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d, g * i (δ d) ∈ N) :
    ∃ e : D × Γ.subgroupOf N ≃ Γ, ∀ d (γ : Γ.subgroupOf N), (e (d, γ) : G) = i (δ d) * (γ : N) := by
  let φ (p : D × Γ.subgroupOf N) : Γ :=
    ⟨i (δ p.1) * (p.2 : N), mul_mem (hδ_mem p.1) (Subgroup.mem_subgroupOf.1 p.2.property)⟩
  refine ⟨.ofBijective φ ⟨?_, fun g ↦ ?_⟩, fun d γ ↦ rfl⟩
  · rintro ⟨d, γ⟩ ⟨d', γ'⟩ h
    have h_eq : i (δ d) * (γ : N) = i (δ d') * (γ' : N) := congrArg Subtype.val h
    have h_mem : i ((δ d)⁻¹ * δ d') ∈ N := by
      simpa [QuotientGroup.eq] using congrArg (QuotientGroup.mk : G → G ⧸ N) h_eq
    obtain rfl : d = d' := hδ (inv_mul_eq_one.1 (h_triv _ h_mem))
    simpa using h_eq
  · obtain ⟨d, h_mem⟩ : ∃ d, (g : G)⁻¹ * i (δ d) ∈ N := hΓ _ (inv_mem g.property)
    let γ : Γ.subgroupOf N :=
      ⟨⟨(g : G)⁻¹ * i (δ d), h_mem⟩, mul_mem (inv_mem g.property) (hδ_mem d)⟩
    exact ⟨(d, γ⁻¹), by simp [φ, γ]⟩
