/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Module

set_option doc.verso true

/-!
# Evaluating an automorphized function

{name}`MulAction.automorphize` applied to $`f` sums $`f` over the orbits of a group action: at
the class of a point $`a` it is the orbit sum $`\sum_{g} f(g \cdot a)`. Similarly
{name}`QuotientGroup.automorphize` applied to $`f` sums $`f` over the orbits of a subgroup
$`\Gamma`. At the class of a point $`g` it is the orbit sum $`\sum_{\gamma} f(\gamma \cdot g)`,
where $`\gamma` ranges over the opposite subgroup $`\Gamma^{\mathrm{op}}` acting on $`G` by right
multiplication.
-/

public section

variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M]

/-- The automorphization of {lean}`f`, evaluated at the orbit of {lean}`a`, is the sum of {lean}`f`
over that orbit. -/
@[to_additive /-- The automorphization of {lean}`f`, evaluated at the orbit of {lean}`a`, is the sum
of {lean}`f` over that orbit. -/]
theorem MulAction.automorphize_mk {G α : Type*} [Group G] [MulAction G α] (f : α → M) (a : α) :
    automorphize f (Quotient.mk (orbitRel G α) a) = ∑' g : G, f (g • a) :=
  rfl

variable {G : Type*} [Group G] {Γ : Subgroup G}

/-- The automorphization of {lean}`f`, evaluated at the class of {lean}`g`, is the sum of {lean}`f`
over the orbit of {lean}`g` under right multiplication by {lean}`Γ`. -/
@[to_additive /-- The automorphization of {lean}`f`, evaluated at the class of {lean}`g`, is the sum
of {lean}`f` over the orbit of {lean}`g` under right addition by {lean}`Γ`. -/]
theorem QuotientGroup.automorphize_mk (f : G → M) (g : G) :
    QuotientGroup.automorphize f (g : G ⧸ Γ) = ∑' γ : Γ.op, f (γ • g) :=
  rfl
