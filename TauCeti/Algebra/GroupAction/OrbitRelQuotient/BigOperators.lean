/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.Fintype.BigOperators
import scripts.DocRoles

set_option doc.verso true

/-!
# Products over orbits

A group action decomposes its type into orbits: {name}`MulAction.selfEquivSigmaOrbits` sends a point
$`x` to its orbit $`\omega`, together with $`x` as a point of the orbit of the chosen representative
$`\operatorname{out}(\omega)`. Hence a product over the points satisfying a predicate preserved by
the group is a product, over orbits, of products over the orbits of their representatives.

## Main results

* {forward}`MulAction.prod_subtype_eq_prod_orbit_out`: if $`p` is preserved by $`G`, the product of
  $`f` over the points satisfying $`p` is the product, over the orbits $`\omega` whose chosen
  representative satisfies $`p`, of the products of $`f` over the orbits of the representatives
  $`\operatorname{out}(\omega)`.
-/

public section

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X]

/-- {name}`MulAction.selfEquivSigmaOrbits` sends {lean}`x` to {lean}`x`, as a point of the orbit of
the chosen representative of its orbit. -/
@[to_additive (attr := simp) /-- {name}`AddAction.selfEquivSigmaOrbits` sends {lean}`x` to
{lean}`x`, as a point of the orbit of the chosen representative of its orbit. -/]
theorem selfEquivSigmaOrbits_apply_snd_coe (x : X) : ((selfEquivSigmaOrbits G X x).2 : X) = x :=
  rfl

/-- *Products over orbits.* If {lean}`p` is preserved by {lean}`G`, the product of {lean}`f` over
the points satisfying {lean}`p` is the product, over the orbits $`\omega` whose chosen
representative satisfies {lean}`p`, of the products of {lean}`f` over the orbits of the
representatives $`\operatorname{out}(\omega)`. -/
@[to_additive /-- *Sums over orbits.* If {lean}`p` is preserved by {lean}`G`, the sum of {lean}`f`
over the points satisfying {lean}`p` is the sum, over the orbits $`\omega` whose chosen
representative satisfies {lean}`p`, of the sums of {lean}`f` over the orbits of the representatives
$`\operatorname{out}(\omega)`. -/]
theorem prod_subtype_eq_prod_orbit_out {M : Type*} [CommMonoid M] {p : X → Prop}
    (hp : ∀ (g : G) (x : X), p x → p (g • x)) [Fintype {x // p x}]
    [Fintype {ω : orbitRel.Quotient G X // p ω.out}]
    [∀ ω : orbitRel.Quotient G X, Fintype (orbit G ω.out)] (f : X → M) :
    ∏ x : {x // p x}, f x =
      ∏ ω : {ω : orbitRel.Quotient G X // p ω.out}, ∏ y : orbit G ω.val.out, f y := by
  -- `p` takes the same value at all points of an orbit
  have hinv {x y : X} (hxy : y ∈ orbit G x) : p x ↔ p y := by
    obtain ⟨g, rfl⟩ := hxy
    exact ⟨hp g x, fun hgx ↦ by simpa using hp g⁻¹ _ hgx⟩
  have h (x : X) : p x ↔ p (selfEquivSigmaOrbits G X x).1.out :=
    (hinv (by simpa using (selfEquivSigmaOrbits G X x).2.prop)).symm
  refine (Fintype.prod_equiv (((selfEquivSigmaOrbits G X).subtypeEquiv h).trans
    (Equiv.subtypeSigmaEquiv _ _)) _ (fun s ↦ f s.2) fun x ↦ ?_).trans
    (Fintype.prod_sigma' fun (ω : {ω : orbitRel.Quotient G X // p ω.out}) (y : orbit G ω.val.out) ↦
      f y)
  -- the equivalence sends `x` to `x`, as a point of the orbit of the representative of its orbit
  exact congrArg f (selfEquivSigmaOrbits_apply_snd_coe x.val).symm

end MulAction
