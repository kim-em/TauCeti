/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Twisted.Star
public import TauCeti.Analysis.StarAlgebra.GNS.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity coefficient of a complex twisted group algebra as a positive functional

Over $`\mathbb{C}`, for a group $`G` and a star factor set $`\alpha`
({name}`TauCeti.IsStarFactorSet`) with $`\alpha g^{-1} g = 1` for every $`g`, the coefficient at the
identity of the star algebra $`\mathbb{C}_{\alpha}[G]` satisfies
$`(\operatorname{star}(x) \cdot x)_1 = \sum_g |x_g|^2`
({name}`TauCeti.TwistedMonoidAlgebra.repr_star_mul_self_apply_one`). It is therefore a positive
functional, with trivial GNS null space since it is faithful.

## Main definitions

* {forward}`TauCeti.TwistedMonoidAlgebra.identityCoefficient`: the coefficient at the identity as a
  positive functional.

## Main results

* {forward}`TauCeti.TwistedMonoidAlgebra.nullSubmodule_identityCoefficient`: the coefficient at the
  identity has trivial GNS null space.

## References

* G. Karpilovsky, _Projective Representations of Finite Groups_, Marcel Dekker (1985), Ch. 3.
-/

public section

namespace TauCeti.TwistedMonoidAlgebra

open scoped ComplexOrder

variable {G : Type*} [Group G] {α : G → G → ℂˣ} [IsFactorSet α] [IsStarFactorSet α]
  (hα : ∀ g, (α g⁻¹ g : ℂ) = 1)

/-- Over $`\mathbb{C}`, *the coefficient at the identity* as a positive functional on
$`\mathbb{C}_{\alpha}[G]`, when $`\alpha g^{-1} g = 1` for every $`g`. -/
noncomputable def identityCoefficient : StarPositiveFunctional (twistedMonoidAlgebra ℂ G α) where
  toLinearMap := (basis ℂ G α).coord 1
  square_nonneg := repr_star_mul_self_apply_one_nonneg hα

/-- {name}`identityCoefficient` evaluates as the coefficient at the identity. -/
@[simp]
theorem identityCoefficient_apply (x : twistedMonoidAlgebra ℂ G α) :
    identityCoefficient hα x = (basis ℂ G α).repr x 1 :=
  (rfl)

/-- The coefficient at the identity is faithful: its GNS null space is trivial. -/
theorem nullSubmodule_identityCoefficient : (identityCoefficient hα).nullSubmodule = ⊥ := by
  ext x
  simp [repr_star_mul_self_apply_one_eq_zero_iff hα]

end TauCeti.TwistedMonoidAlgebra
