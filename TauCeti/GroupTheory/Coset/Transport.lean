/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Coset.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transport of coset representatives under translations

This file provides basic lemmas on left cosets $`G / K` of a subgroup $`K \le G`:

* {forward}`QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute`: given $`(y : G / K) = x` and a
  splitting of every $`\kappa \in K` as $`\beta(c) \cdot \kappa'` with $`\beta c \in K` and
  $`\kappa'` centralizing $`\beta(A)`, there exists a fixed shift $`c : A` such that
  $`((y \cdot \beta(c \cdot a) : G) : G / K) = (x \cdot \beta(a) : G)` for all $`a : A`
  (transporting the coset equality along right translations by $`\beta` up to the shift $`c`).
* {forward}`QuotientGroup.exists_mk_mul_eq_mul_left_iff`: left multiplication by $`i \gamma`
  preserves membership in the union of cosets $`i(\Gamma) \cdot j(\iota) \cdot K`.

## Provenance

{forward}`QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute` is adapted and generalized from the
source's lemma New.GaloisRep.exists\_forall\_mk\_eq\_mk\_mul\_conjAtSplit in
[src/Lib/GaloisRep/Main/SeedRepresentation.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/Main/SeedRepresentation.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- Given $`(y : G / K) = x` and a splitting of every $`\kappa \in K` as $`\beta(c) \cdot \kappa'`
with $`\beta c \in K` and $`\kappa'` commuting with the image of {lean}`β : A →* G`, there exists a
fixed shift $`c : A` such that $`((y \cdot \beta(c \cdot a) : G) : G / K) = (x \cdot \beta(a) : G)`
for all $`a : A`, transporting the coset equality along right translations by {lean}`β` up to the
shift $`c`. -/
theorem QuotientGroup.exists_mk_mul_eq_mk_mul_of_commute
    {G A : Type*} [Group G] [Monoid A] {K : Subgroup G} {β : A →* G}
    (hK : ∀ κ ∈ K, ∃ c : A, β c ∈ K ∧ ∀ a : A, Commute (β a) ((β c)⁻¹ * κ))
    {y x : G} (hx : (y : G ⧸ K) = x) :
    ∃ c : A, ∀ a : A, ((y * β (c * a) : G) : G ⧸ K) = (x * β a : G) := by
  set κ : G := y⁻¹ * x
  have hκ : κ ∈ K := QuotientGroup.eq.mp hx
  obtain ⟨c, hcK, hcomm⟩ := hK κ hκ
  refine ⟨c, fun a ↦ QuotientGroup.eq.mpr ?_⟩
  have h_elt : (y * β (c * a))⁻¹ * (x * β a) = (β c)⁻¹ * κ := by
    simpa [κ, mul_assoc] using (hcomm a).inv_mul_cancel
  exact h_elt.symm ▸ K.mul_mem (K.inv_mem hcK) hκ

/-- Left multiplication by {lean}`i γ` preserves membership in the union of cosets
$`i(\Gamma) \cdot j(\iota) \cdot K`. -/
theorem QuotientGroup.exists_mk_mul_eq_mul_left_iff
    {Γ ι G : Type*} [Group Γ] [Group G] {i : Γ →* G} {j : ι → G} {K : Subgroup G}
    (γ : Γ) (x : G) :
    (∃ (γ₁ : Γ) (h₁ : ι), ((i γ₁ * j h₁ : G) : G ⧸ K) = (i γ * x : G)) ↔
      ∃ (γ₀ : Γ) (h₀ : ι), ((i γ₀ * j h₀ : G) : G ⧸ K) = x := by
  constructor
  · rintro ⟨γ₁, h₁, hx⟩
    refine ⟨γ⁻¹ * γ₁, h₁, ?_⟩
    simpa [mul_assoc] using (QuotientGroup.mk_mul_left_cancel_iff (a := (i γ)⁻¹)).mpr hx
  · rintro ⟨γ₀, h₀, hx⟩
    refine ⟨γ * γ₀, h₀, ?_⟩
    simpa [mul_assoc] using (QuotientGroup.mk_mul_left_cancel_iff (a := i γ)).mpr hx
