/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Set.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Order.Group.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Equality of monoid homomorphisms from subsets closed under taking either $`w` or $`w^{-1}`

If a subset $`S` of a group $`W` contains either $`w` or $`w^{-1}` for every $`w : W`, then two
monoid homomorphisms $`f, g` from $`W` to $`M` that agree on $`S` are equal on all of $`W`. In
particular, for any homomorphism $`\deg` out of $`W` into a linearly ordered commutative group
$`\Gamma`, two monoid homomorphisms out of $`W` that agree on all elements with $`\deg s \le 1` are
equal on all of $`W`.

## Main results

* {forward}`MonoidHom.eq_of_eqOn_of_forall_mem_or_inv_mem`: two monoid homomorphisms from a group
  $`W` that agree on a subset $`S \subseteq W` containing $`w` or $`w^{-1}` for every $`w : W` are
  equal.
* {forward}`MonoidHom.eq_of_eqOn_le_one`: two monoid homomorphisms from a group $`W` with
  $`\deg` out of $`W` into a linearly ordered commutative group $`\Gamma` that agree whenever
  $`\deg s \le 1` are equal.
-/

public section

namespace MonoidHom

/-- Two monoid homomorphisms from a group {lean}`W` that agree on a subset $`S \subseteq W`
containing $`w` or $`w^{-1}` for every $`w : W` are equal. -/
@[to_additive /-- Two additive monoid homomorphisms from an additive group {lean}`W` that agree on a
subset $`S \subseteq W` containing $`w` or $`-w` for every $`w : W` are equal. -/]
theorem eq_of_eqOn_of_forall_mem_or_inv_mem {W M : Type*} [Group W] [Monoid M]
    {S : Set W} (hS : ∀ w : W, w ∈ S ∨ w⁻¹ ∈ S) {f g : W →* M}
    (h : ∀ s ∈ S, f s = g s) : f = g := by
  ext w
  rcases hS w with hw | hw
  · exact h w hw
  · simpa using eq_on_inv f g (h w⁻¹ hw)

/-- Two monoid homomorphisms from a group {lean}`W` with a homomorphism {lean}`deg : W →* Γ` into a
linearly ordered commutative group {lean}`Γ` that agree on all $`s : W` with $`\deg s \le 1` are
equal on all of {lean}`W`. -/
@[to_additive /-- Two additive monoid homomorphisms from an additive group {lean}`W` with a
homomorphism {lean}`deg : W →+ Γ` into a linearly ordered additive commutative group {lean}`Γ` that
agree on all $`s : W` with $`\deg s \le 0` are equal on all of {lean}`W`. -/]
theorem eq_of_eqOn_le_one {W M Γ : Type*} [Group W] [Monoid M] [CommGroup Γ] [LinearOrder Γ]
    [IsOrderedMonoid Γ] (deg : W →* Γ) {f g : W →* M}
    (h : ∀ s : W, deg s ≤ 1 → f s = g s) : f = g :=
  eq_of_eqOn_of_forall_mem_or_inv_mem (S := {s | deg s ≤ 1}) (fun w ↦ by
    simp only [Set.mem_ofPred_eq, map_inv, inv_le_one]
    exact le_total _ 1) h

end MonoidHom
