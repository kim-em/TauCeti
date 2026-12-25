/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Padic.Basic

import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Commutativity
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutativity of the local Hecke rings of $`\operatorname{GL}_n`

Let $`K = \operatorname{GL}_n(\mathbb{Z}_p)` and let $`S` be a commutative coefficient semiring. The
rational local Hecke ring $`H(K, \operatorname{GL}_n(\mathbb{Q}_p))` over $`S` is commutative: by
the Cartan decomposition every double coset of $`K` in $`\operatorname{GL}_n(\mathbb{Q}_p)` is fixed
by transposition, and this is the case $`\mathbb{Z}_p \subset \mathbb{Q}_p` of
{name}`HeckeRing.GLn.mul_comm_integralGLHeckeRing`. The integral local Hecke ring
$`H(K, M_n(\mathbb{Z}_p) \cap \operatorname{GL}_n(\mathbb{Q}_p))` embeds into it
({name}`HeckeRing.GLn.padicIntegralToRationalRingHom`), so it is commutative too. The commutative
structures are definitions, to be activated as local instances.

## Main definitions

* {forward}`HeckeRing.GLn.commSemiringPadicRationalHeckeRing`,
  {forward}`HeckeRing.GLn.commSemiringPadicIntegralHeckeRing`: the two local Hecke rings over a
  commutative semiring as commutative semirings.
* {forward}`HeckeRing.GLn.commRingPadicRationalHeckeRing`,
  {forward}`HeckeRing.GLn.commRingPadicIntegralHeckeRing`: the two local Hecke rings over a
  commutative ring as commutative rings.

## Main results

* {forward}`HeckeRing.GLn.mul_comm_padicRationalHeckeRing`,
  {forward}`HeckeRing.GLn.mul_comm_padicIntegralHeckeRing`: both local Hecke rings are commutative.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Proposition 3.8.
-/

public section

open Matrix Subgroup TauCeti
open scoped HeckeCosetModule

namespace HeckeRing.GLn

variable (n p : ℕ) [Fact p.Prime]

/-- *The rational local Hecke ring of $`\operatorname{GL}_n` is commutative* over every commutative
coefficient semiring: the case $`\mathbb{Z}_p \subset \mathbb{Q}_p` of
{name}`HeckeRing.GLn.mul_comm_integralGLHeckeRing`. -/
theorem mul_comm_padicRationalHeckeRing (S : Type*) [CommSemiring S]
    (f g : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) : f * g = g * f := by
  -- `GLPadicInt (Fin n) p` is only propositionally equal to `integralGL ℤ_[p] ℚ_[p] (Fin n)`;
  -- generalizing the subgroup lets `subst` transport the statement with its Hecke-triple instance.
  have key (H : Subgroup (GL (Fin n) ℚ_[p])) [IsHeckeTriple (⊤ : Submonoid _) H H]
      (hH : H = integralGL ℤ_[p] ℚ_[p] (Fin n))
      (f g : 𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) H S) : f * g = g * f := by
    subst hH
    exact mul_comm_integralGLHeckeRing ℤ_[p] ℚ_[p] n S f g
  exact key _ glPadicInt_eq_integralGL f g

/-- *The integral local Hecke ring of $`\operatorname{GL}_n` is commutative* over every commutative
coefficient semiring, since it embeds into the rational one. -/
theorem mul_comm_padicIntegralHeckeRing (S : Type*) [CommSemiring S]
    (f g : 𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) : f * g = g * f :=
  padicIntegralToRationalRingHom_injective n p S (by
    rw [map_mul, map_mul, mul_comm_padicRationalHeckeRing])

/-- The rational local Hecke ring over a commutative semiring {lean}`S` as a commutative semiring,
extending the ambient {name}`Semiring` instance. -/
-- `@[expose]` keeps `toSemiring` definitionally equal to the ambient `Semiring` instance when
-- activated as a local instance in downstream modules.
@[expose, instance_reducible]
noncomputable def commSemiringPadicRationalHeckeRing (S : Type*) [CommSemiring S] :
    CommSemiring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Semiring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S))
    with mul_comm := mul_comm_padicRationalHeckeRing n p S }

/-- The integral local Hecke ring over a commutative semiring {lean}`S` as a commutative semiring,
extending the ambient {name}`Semiring` instance. -/
-- See `commSemiringPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commSemiringPadicIntegralHeckeRing (S : Type*) [CommSemiring S] :
    CommSemiring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Semiring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicIntegralHeckeRing n p S }

/-- The rational local Hecke ring over a commutative ring {lean}`S` as a commutative ring, extending
the ambient {name}`Ring` instance. -/
-- See `commSemiringPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commRingPadicRationalHeckeRing (S : Type*) [CommRing S] :
    CommRing (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Ring (𝕋 (⊤ : Submonoid (GL (Fin n) ℚ_[p])) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicRationalHeckeRing n p S }

/-- The integral local Hecke ring over a commutative ring {lean}`S` as a commutative ring, extending
the ambient {name}`Ring` instance. -/
-- See `commSemiringPadicRationalHeckeRing` for `@[expose]`.
@[expose, instance_reducible]
noncomputable def commRingPadicIntegralHeckeRing (S : Type*) [CommRing S] :
    CommRing (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S) :=
  { (inferInstance : Ring (𝕋 (padicIntEntries (Fin n) p) (GLPadicInt (Fin n) p) S)) with
    mul_comm := mul_comm_padicIntegralHeckeRing n p S }

end HeckeRing.GLn
