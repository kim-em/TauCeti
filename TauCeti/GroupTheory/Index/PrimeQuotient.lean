/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.MonoidHomEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Prime-order quotients of finite nilpotent groups and finite-index subgroups

Let $`A` be a finite nilpotent group and $`p` a prime dividing {forward_lean}`Nat.card A`. Then
{name}`Group.IsNilpotent.exists_normal_index_eq_of_dvd_card` provides a normal subgroup $`H \le A`
of index $`p`; the quotient $`A / H` has prime cardinality $`p`, hence is cyclic and isomorphic to
{forward_lean}`Multiplicative (ZMod p)`, yielding a surjective homomorphism
from $`A` to {forward_lean}`Multiplicative (ZMod p)`.

Applying this to the quotient $`G / D` of a normal finite-index subgroup $`D \le G` with nilpotent
quotient yields a surjective homomorphism from $`G` to {forward_lean}`Multiplicative (ZMod p)`
trivial on $`D`, and composing with {name}`TauCeti.zmodLift` produces a homomorphism from $`G` to
$`M` trivial on $`D` hitting any $`p`-torsion element $`\zeta` of a monoid $`M`.

## Main results

* {forward}`TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card`: if a prime $`p` divides the
  cardinality of a finite nilpotent group $`A`, there is a surjective homomorphism
  from $`A` to {forward_lean}`Multiplicative (ZMod p)`.
* {forward}`Subgroup.exists_surjective_hom_zmod_of_prime_dvd_index`: if a prime $`p` divides the
  finite index of a normal subgroup $`D \le G` with nilpotent quotient, there is a surjective
  homomorphism from $`G` to {forward_lean}`Multiplicative (ZMod p)` whose kernel contains $`D`.
* {forward}`Subgroup.exists_hom_of_prime_dvd_index`: under the same hypotheses, for any $`\zeta : M`
  in a monoid with $`\zeta^p = 1`, there exist $`\chi` from $`G` to $`M` and $`x_0 : G` with
  $`\chi x_0 = \zeta`, $`\chi y^p = 1` for all $`y : G`, and $`D` is contained in the kernel
  {name}`MonoidHom.ker` of $`\chi`.

## Provenance

Adapted and generalized from the source's lemma on characters trivial on a subgroup whose index is
divisible by a prime in
[src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean)
of grh-lean (https://github.com/lsernau/grh-lean at commit
647eeedb4f0aad9f7b0068b7d46818b5e505f4fe, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- If a prime {lean}`p` divides the cardinality of a finite nilpotent group {lean}`A`, then there
exists a surjective homomorphism $`\chi` in {lean}`A →* Multiplicative (ZMod p)`. -/
theorem TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card {A : Type*} [Group A]
    [Group.IsNilpotent A] [Finite A] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ Nat.card A) :
    ∃ χ : A →* Multiplicative (ZMod p), Function.Surjective χ := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hH_idx, hH_norm⟩ :=
    Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := A) hp_dvd
  have hcard : Nat.card (A ⧸ H) = p := by rwa [← H.index_eq_card]
  let e : (A ⧸ H) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcard (by simp)
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' H),
    e.surjective.comp (QuotientGroup.mk'_surjective H)⟩

/-- If a prime {lean}`p` divides the finite index of a normal subgroup $`D \le G` with nilpotent
quotient $`G / D`, then there exists a surjective homomorphism $`\chi` in
{lean}`G →* Multiplicative (ZMod p)` whose kernel contains {lean}`D`. -/
theorem Subgroup.exists_surjective_hom_zmod_of_prime_dvd_index {G : Type*} [Group G]
    (D : Subgroup G) [D.Normal] [Group.IsNilpotent (G ⧸ D)] [D.FiniteIndex] {p : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ D.index) :
    ∃ χ : G →* Multiplicative (ZMod p), Function.Surjective χ ∧ D ≤ χ.ker := by
  have : Finite (G ⧸ D) := D.finite_quotient_of_finiteIndex
  obtain ⟨ψ, hψ⟩ := TauCeti.exists_surjective_hom_zmod_of_prime_dvd_card (A := G ⧸ D) hp
    (by rwa [← D.index_eq_card])
  refine ⟨ψ.comp (QuotientGroup.mk' D), hψ.comp (QuotientGroup.mk'_surjective D), fun y hy ↦ ?_⟩
  simp [MonoidHom.mem_ker, (QuotientGroup.eq_one_iff y).mpr hy]

/-- If a prime {lean}`p` divides the finite index of a normal subgroup $`D \le G` with nilpotent
quotient $`G / D`, and {lean}`ζ` is an element of a monoid {lean}`M` with $`\zeta^p = 1`, then there
exist a homomorphism $`\chi` from $`G` to $`M` and $`x_0 : G` such that $`\chi x_0 = \zeta`,
$`\chi y^p = 1` for all $`y : G`, and $`D` is contained in the kernel {name}`MonoidHom.ker` of
$`\chi`. -/
theorem Subgroup.exists_hom_of_prime_dvd_index {G M : Type*} [Group G] [Monoid M] (D : Subgroup G)
    [D.Normal] [Group.IsNilpotent (G ⧸ D)] [D.FiniteIndex] {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ D.index) {ζ : M} (hζ : ζ ^ p = 1) :
    ∃ (χ : G →* M) (x₀ : G), χ x₀ = ζ ∧ (∀ y : G, χ y ^ p = 1) ∧ D ≤ χ.ker := by
  obtain ⟨φ, hφ_surj, hφ_ker⟩ := D.exists_surjective_hom_zmod_of_prime_dvd_index hp hp_dvd
  let ι : Multiplicative (ZMod p) →* M := TauCeti.zmodLift ζ hζ (absurd · hp.ne_zero)
  obtain ⟨x₀, hx₀⟩ := hφ_surj (.ofAdd (1 : ZMod p))
  refine ⟨ι.comp φ, x₀, ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
  · simp [ι, hx₀]
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hpow : φ y ^ p = 1 := by simpa using pow_card_eq_one' (x := φ y)
    rw [MonoidHom.comp_apply, ← map_pow, hpow, map_one]
  · simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp (hφ_ker hy)]
