/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Order
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KrullTopology
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cyclotomic

set_option doc.verso true

/-!
# Checks: the primes $`\mathcal{l}` with $`\mathcal{l}^{\infty} \mid [\mathbb{Q}_S : \mathbb{Q}]`

* For $`S` the set of finite places of $`\mathbb{Q}` above $`2`,
  $`\mathbb{Q}(\mu_{2^{\infty}}) \le \mathbb{Q}_S` and $`2^{\infty}` divides the supernatural order
  of $`G_{\mathbb{Q},S}`: $`2 \in P`.
* For $`S = \emptyset`, $`\mathbb{Q}_S = \mathbb{Q}`, so $`G_{\mathbb{Q},S}` is trivial and no prime
  divides its supernatural order: $`P = \emptyset`.
-/

public section

open IsDedekindDomain

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

/-- `ℚ(μ_{2^∞}) ≤ ℚ_S` for `S` the places above `2`. -/
example (Ω : Type*) [Field Ω] [Algebra ℚ Ω] :
    IntermediateField.adjoin ℚ {x : Ω | ∃ n : ℕ, x ^ (2 ^ n) = 1} ≤
      maxUnramifiedOutside ℚ Ω {v | (2 : 𝓞 ℚ) ∈ v.asIdeal} :=
  adjoin_setOf_pow_pow_eq_one_le_maxUnramifiedOutside two_ne_zero fun _ hv h ↦
    hv (by exact_mod_cast h)

/-- `2 ∈ P` for `S` the places above `2`: `2^∞` divides the supernatural order of `G_{ℚ,S}`. -/
example :
    profiniteOrder (galoisGroupS ℚ (AlgebraicClosure ℚ) {v | (2 : 𝓞 ℚ) ∈ v.asIdeal})
      ⟨2, Nat.prime_two⟩ = ⊤ :=
  profiniteOrder_galoisGroupS_apply_eq_top ⟨2, Nat.prime_two⟩ fun _ hv h ↦ hv (by exact_mod_cast h)

-- Over `ℚ`, instance search finds an `Algebra ℚ ↥K_S` (and `SMul ℚ ℚ`) other than those in the
-- type `galoisGroupS ℚ Ω S`, so the Krull topology is supplied with the intermediate-field algebra.
/-- The Krull topology on $`G_{\mathbb{Q},S}`. -/
noncomputable local instance (Ω : Type*) [Field Ω] [Algebra ℚ Ω]
    (S : Set (HeightOneSpectrum (𝓞 ℚ))) :
    TopologicalSpace (galoisGroupS ℚ Ω S) :=
  @krullTopology ℚ (maxUnramifiedOutside ℚ Ω S) _ _ (maxUnramifiedOutside ℚ Ω S).algebra'

/-- `P = ∅` for `S = ∅`: no prime divides the supernatural order of `G_{ℚ,∅} = 1`. -/
example (Ω : Type*) [Field Ω] [Algebra ℚ Ω] (p : Nat.Primes) :
    profiniteOrder (galoisGroupS ℚ Ω ∅) p = 0 := by
  have : Subsingleton (galoisGroupS ℚ Ω ∅) :=
    IntermediateField.subsingleton_algEquiv_of_eq_bot (maxUnramifiedOutside_rat_empty Ω)
  refine (profiniteOrder_apply_eq_zero_iff _ p).2 fun U ↦ ?_
  rw [Nat.card_eq_one_iff_unique.2 ⟨QuotientGroup.mk_surjective.subsingleton, inferInstance⟩]
  exact p.prop.not_dvd_one

end TauCeti.Examples.RestrictedRamification
