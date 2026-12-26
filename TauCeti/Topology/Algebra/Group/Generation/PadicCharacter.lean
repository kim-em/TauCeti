/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.PrincipalUnits
public import TauCeti.Topology.Algebra.Group.Generation.ModKer

import TauCeti.NumberTheory.Padics.ProcyclicSubgroups
import scripts.DocRoles

set_option doc.verso true

/-!
# Generators modulo the kernel of $`\mathcal{l}`-adic characters of compact groups

For a continuous $`\mathcal{l}`-adic character $`\kappa`, a monoid homomorphism from $`\Gamma` to
$`\mathbb{Z}_{\mathcal{l}}^\times`, of a compact group $`\Gamma`, an element $`\gamma : \Gamma`
generating $`\Gamma` modulo $`\ker \kappa` ($`\operatorname{IsGeneratorModKer}(\kappa, \gamma)`,
defined in {module}`TauCeti.Topology.Algebra.Group.Generation.ModKer`) always exists when
$`\mathcal{l}` is odd, and for $`\mathcal{l} = 2` whenever
$`(-1 : \mathbb{Z}_2^\times) \notin \operatorname{range}(\kappa)` or
$`\operatorname{range}(\kappa) \sqcap U^{(2)} = \bot`
({forward}`MonoidHom.exists_isGeneratorModKer`).

This is used in Selmer-module and Galois-representation arguments to control the image of an
$`\mathcal{l}`-adic character by a single topological generator modulo its kernel.

## Main results

* {forward}`MonoidHom.exists_isGeneratorModKer`: existence of a generator modulo $`\ker \kappa` for
  a continuous character $`\kappa`, a monoid homomorphism from $`\Gamma` to
  $`\mathbb{Z}_{\mathcal{l}}^\times`, of a compact group $`\Gamma` (under the sharp procyclicity
  condition when $`\mathcal{l} = 2`).

## Provenance

Adapted from the source's analogous theorem in src/Lib/General/Topology.lean of
[grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to the sharp 2-adic condition via TauCeti's
{name}`TauCeti.exists_topologicalClosure_zpowers_eq_iff_of_isClosed`,
{name}`PadicInt.unitsToZModPow`, and Mathlib's {name}`ZMod.isCyclic_units_of_prime_pow`.
-/

public section

namespace MonoidHom

/-- *Existence of a generator modulo the kernel of an {lean}`ℓ`-adic character of a compact group.*
A continuous character {lean}`κ : Γ →* ℤ_[ℓ]ˣ` from a compact group {lean}`Γ` admits
$`\gamma : \Gamma` such that every closed subgroup containing $`\gamma` and {lean}`κ.ker` is
{lean}`(⊤ : Subgroup Γ)`, unconditionally for odd {lean}`ℓ` and whenever {lean}`-1 ∉ κ.range` or
$`\operatorname{range}(\kappa) \sqcap U^{(2)} = \bot` for $`\mathcal{l} = 2`. -/
theorem exists_isGeneratorModKer {ℓ : ℕ} {Γ : Type*} [Fact ℓ.Prime] [Group Γ]
    [TopologicalSpace Γ] [CompactSpace Γ] (κ : Γ →* ℤ_[ℓ]ˣ) (hκ : Continuous κ)
    (hκ_two : ℓ = 2 → (-1 : ℤ_[ℓ]ˣ) ∉ κ.range ∨ κ.range ⊓ TauCeti.unitsPrincipal ℓ 2 = ⊥) :
    ∃ γ : Γ, κ.IsGeneratorModKer γ := by
  have hrange_compact : IsCompact (κ.range : Set ℤ_[ℓ]ˣ) := by
    simpa [MonoidHom.coe_range] using isCompact_univ.image hκ
  have hex : ∃ u : ℤ_[ℓ]ˣ, (Subgroup.zpowers u).topologicalClosure = κ.range := by
    obtain hℓ | rfl := ne_or_eq ℓ 2
    · exact TauCeti.exists_topologicalClosure_zpowers_eq_of_isClosed_of_ne_two hℓ
        hrange_compact.isClosed
    · exact (TauCeti.exists_topologicalClosure_zpowers_eq_iff_of_isClosed
        hrange_compact.isClosed).mpr (hκ_two rfl)
  obtain ⟨u, hu⟩ := hex
  obtain ⟨γ, hγ⟩ : u ∈ κ.range := hu ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers u)
  exact ⟨γ, κ.isGeneratorModKer_of_topologicalClosure_zpowers_eq_range hκ (hγ.symm ▸ hu)⟩

end MonoidHom
