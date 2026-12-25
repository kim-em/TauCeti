/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import scripts.DocRoles

set_option doc.verso true

/-!
# Character twists of Hodge–Tate jumps

Building on {module}`TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist`, we extract a nonzero
period from any nonzero Hodge–Tate map of an eventually scalar character representation
$`\rho_{\mu}`
($`\forall x, \forall^{f} g \in \operatorname{comap}(j, \mathcal{N}(1)),\ \rho_{\mu}(g)(x) = a(g) \cdot x`),
and use it to determine the Hodge–Tate jumps of $`\rho_{\mu}` and of any character twist $`\rho'`
($`\forall x, \forall^{f} g \in \operatorname{comap}(j, \mathcal{N}(1)),\ \rho'(g)(x) = a(g) \cdot \rho(g)(x)`):

* {forward}`PadicComplex.exists_period_of_hodgeTateMaps_ne_bot`: extracts a nonzero period
  $`y : \mathbb{C}_p` with
  $`\gamma(a(g)) \cdot y = \operatorname{twist}(-v)(j(g)) \cdot (j(g) \cdot y)` near $`1`.
* {forward}`PadicComplex.hodgeTateMaps_eq_bot_of_scalar_of_ne` and
  {forward}`PadicComplex.hasHodgeTateJumps_of_scalar_of_ne_bot`: when
  $`\operatorname{range}(j) \in \mathcal{N}(1)`, $`\rho_{\mu}` has no nonzero Hodge–Tate maps in any
  weight $`w \ne v`, and (for finite free $`M` with eventually fixed $`\gamma r`) has jump multiset
  {name}`Multiset.replicate` applied to {name}`Module.finrank` of $`R` and $`M`, and to $`v`.
* {forward}`PadicComplex.hodgeTateJump_twist_of_hodgeTateMaps_ne_bot`: twisting $`\rho` by
  $`\rho_{\mu}` shifts Hodge–Tate jumps by $`v`:
  $`\operatorname{hodgeTateJump}(j, \rho', \gamma, u + v) = \operatorname{hodgeTateJump}(j, \rho, \gamma, u)`.
* {forward}`PadicComplex.forall_count_map_add_hodgeTateJump_twist_iff_of_hodgeTateMaps_ne_bot` and
  {forward}`PadicComplex.hasHodgeTateJumps_twist_iff_of_hodgeTateMaps_ne_bot`: pointwise jump-count
  relations and {name (full := PadicComplex.HasHodgeTateJumps)}`HasHodgeTateJumps` transfer
  equivalently under $`J \mapsto \operatorname{map}(\cdot + v, J)`.

## References

* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994), Exp. III.
* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), §2.

## Provenance

Adapted and generalized from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), [src/Lib/PadicHodge/Characters.lean][Characters] (the source's jump-twist lemma,
the source's twist lemma for jump relations).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Characters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Characters.lean
-/

public section

open Topology Filter Module

namespace PadicComplex

section ScalarPeriod

variable {p : ℕ} [Fact p.Prime] {Γ R M : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid M]
  [Module R M] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ_μ : Representation R Γ M} {γ : R →+* ℂ_[p]}

/-- Evaluating a nonzero Hodge–Tate map of weight {lean}`v` for an eventually scalar representation
{lean}`ρ_μ` produces a nonzero period $`y : \mathbb{C}_p` satisfying
$`\gamma(a(g)) \cdot y = \operatorname{twist}(-v)(j(g)) \cdot (j(g) \cdot y)` near $`1`. -/
theorem exists_period_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥) :
    ∃ y : ℂ_[p], y ≠ 0 ∧
      ∀ᶠ g in comap j (𝓝 1), γ (a g) * y = twist (-v) (j g).toRingEquiv * j g • y := by
  obtain ⟨f, hf, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x, hx⟩ : ∃ x : M, f x ≠ 0 := not_forall.mp fun h ↦ hf_ne (LinearMap.ext h)
  refine ⟨f x, hx, ?_⟩
  filter_upwards [(mem_hodgeTateMaps.mp hf) x, hμ x] with g hfw hact
  simpa only [hact, map_smulₛₗ, smul_eq_mul] using hfw

/-- When {lean}`Set.range j ∈ 𝓝 1`, an eventually scalar representation {lean}`ρ_μ` with a nonzero
Hodge–Tate map of weight {lean}`v` has no nonzero Hodge–Tate maps of any other weight $`w \ne v`. -/
theorem hodgeTateMaps_eq_bot_of_scalar_of_ne (hj : Set.range j ∈ 𝓝 1) (a : Γ → R) {v w : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥) (hw : w ≠ v) :
    hodgeTateMaps j ρ_μ γ w = ⊥ := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  have e := hodgeTateMaps.twistEquiv (ρ := Representation.trivial R Γ M) (ρ' := ρ_μ) a hy
    h_period (fun x ↦ (hμ x).mono fun g hg ↦ by simpa using hg) (w - v)
  have hbot : hodgeTateMaps j (Representation.trivial R Γ M) γ (w - v) = ⊥ :=
    hodgeTateMaps_trivial_eq_bot hj (sub_ne_zero.mpr hw)
  rw [← sub_add_cancel w v, ← Submodule.subsingleton_iff_eq_bot]
  have : Subsingleton (hodgeTateMaps j (Representation.trivial R Γ M) γ (w - v)) :=
    Submodule.subsingleton_iff_eq_bot.mpr hbot
  exact e.symm.injective.subsingleton

/-- When {lean}`Set.range j ∈ 𝓝 1`, {lean}`M` is finite free over {lean}`R` (with
{lean}`StrongRankCondition R`), and every scalar $`\gamma r` is eventually fixed near $`1`, an
eventually scalar representation {lean}`ρ_μ` with {lean}`hodgeTateMaps j ρ_μ γ v ≠ ⊥` has Hodge–Tate
jump multiset {lean}`Multiset.replicate (Module.finrank R M) v`. -/
theorem hasHodgeTateJumps_of_scalar_of_ne_bot [Module.Free R M] [Module.Finite R M]
    [StrongRankCondition R] (hj : Set.range j ∈ 𝓝 1)
    (hγ : ∀ r : R, ∀ᶠ g in comap j (𝓝 1), j g • γ r = γ r) (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥) :
    HasHodgeTateJumps j ρ_μ γ (Multiset.replicate (Module.finrank R M) v) := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  exact hasHodgeTateJumps_of_period hj hγ a hy h_period hμ

end ScalarPeriod

section CharacterTwist

variable {p : ℕ} [Fact p.Prime] {Γ R M T : Type*} [Monoid Γ] [CommSemiring R] [AddCommMonoid M]
  [Module R M] [AddCommMonoid T] [Module R T]
  {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)}
  {ρ_μ : Representation R Γ M} {ρ ρ' : Representation R Γ T} {γ : R →+* ℂ_[p]}

/-- Twisting {lean}`ρ` by an eventually scalar character {lean}`ρ_μ` with
{lean}`hodgeTateMaps j ρ_μ γ v ≠ ⊥` shifts Hodge–Tate jumps by {lean}`v`:
{lean}`hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u`. -/
theorem hodgeTateJump_twist_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (u : ℤ) :
    hodgeTateJump j ρ' γ (u + v) = hodgeTateJump j ρ γ u := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  exact hodgeTateJump_twist_of_period a hy h_period h_twist u

/-- Under a character twist by {lean}`ρ_μ` with {lean}`hodgeTateMaps j ρ_μ γ v ≠ ⊥`, any pointwise
relation {lean}`P` between multiset counts and Hodge–Tate jumps transfers equivalently via
$`J \mapsto \operatorname{map}(\cdot + v, J)`. -/
theorem forall_count_map_add_hodgeTateJump_twist_iff_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x)
    (P : ℕ → ℕ → Prop) (J : Multiset ℤ) :
    (∀ w : ℤ, P ((J.map (· + v)).count w) (hodgeTateJump j ρ' γ w)) ↔
      ∀ w : ℤ, P (J.count w) (hodgeTateJump j ρ γ w) := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  exact forall_count_map_add_hodgeTateJump_twist_iff_of_period a hy h_period h_twist P J

/-- Under a character twist by {lean}`ρ_μ` with {lean}`hodgeTateMaps j ρ_μ γ v ≠ ⊥`,
{lean}`J.map (· + v)` is the Hodge–Tate jump multiset of {lean}`ρ'` iff {lean}`J` is the Hodge–Tate
jump multiset of {lean}`ρ`. -/
theorem hasHodgeTateJumps_twist_iff_of_hodgeTateMaps_ne_bot (a : Γ → R) {v : ℤ}
    (hμ : ∀ x : M, ∀ᶠ g in comap j (𝓝 1), ρ_μ g x = a g • x)
    (hne : hodgeTateMaps j ρ_μ γ v ≠ ⊥)
    (h_twist : ∀ x : T, ∀ᶠ g in comap j (𝓝 1), ρ' g x = a g • ρ g x) (J : Multiset ℤ) :
    HasHodgeTateJumps j ρ' γ (J.map (· + v)) ↔ HasHodgeTateJumps j ρ γ J := by
  obtain ⟨y, hy, h_period⟩ := exists_period_of_hodgeTateMaps_ne_bot a hμ hne
  exact hasHodgeTateJumps_twist_iff_of_period a hy h_period h_twist J

end CharacterTwist

end PadicComplex
