/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.RingTheory.OrzechProperty
import TauCeti.RingTheory.OrzechProperty
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted graded actions are bijective

Let a group $`G` act on a type $`X`. Let $`V(x)` be a submodule of a $`k`-module $`M` for each
$`x : X`, and suppose that these submodules span $`M`. Let $`k` have the Orzech property, as every
commutative ring and every Noetherian ring has. Let $`T(g)` be $`k`-linear maps with
$`T(1) = \operatorname{id}`, with $`T(g)` mapping $`V(x)` into $`V (g \cdot x)`, and with
$`T(g, T(h, v)) = b(g, h, (g \cdot h) \cdot x) \cdot T(g \cdot h, v)` for $`v \in V x`, where each
$`b(g, h, y)` is a unit of $`k`. Then each $`T(g)` is bijective. Its inverse maps $`V(x)` into
$`V (g^{-1} \cdot x)`, and on $`V(x)` it equals the scalar $`(b g g^{-1} x)^{-1}` times $`T g^{-1}`.
The module $`M` need not be finitely generated.

This is the invertibility step for graded vector spaces with a cocycle-twisted conjugation action,
as for the twisted quantum double of a finite group. There, each operator $`T(g)` must be invertible
on the graded pieces.

## Main declarations

* {forward}`TauCeti.TwistedGradedAction.apply_apply_inv`: $`T g \circ T g^{-1}` is the scalar
  $`b g g^{-1} x` on $`V(x)`.
* {forward}`TauCeti.TwistedGradedAction.apply_units_inv_smul`: $`T(g)` maps
  $`(b g g^{-1} x)^{-1} \cdot T g^{-1} v` to $`v` for $`v \in V x`. This needs no spanning and no
  finiteness hypothesis.
* {forward}`TauCeti.TwistedGradedAction.bijective`: each $`T(g)` is bijective.
* {forward}`TauCeti.TwistedGradedAction.eq_units_inv_smul_of_apply_eq`: the preimage of $`v \in V x`
  under $`T(g)` is $`(b g g^{-1} x)^{-1} \cdot T g^{-1} v`.
* {forward}`TauCeti.TwistedGradedAction.mem_of_apply_eq`: the preimage of $`v \in V x` lies in
  $`V (g^{-1} \cdot x)`.

## References

* S. Majid, _Quantum double for quasi-Hopf algebras_, arXiv:q-alg/9701002v2 (1997), §2 and
  Propositions 3.2–3.3.
-/

public section

namespace TauCeti.TwistedGradedAction

section Semiring

variable {k : Type*} [Semiring k] {G : Type*} [Group G] {X : Type*} [MulAction G X]
  {M : Type*} [AddCommMonoid M] [Module k M] {V : X → Submodule k M} {T : G → M →ₗ[k] M}
  {b : G → G → X → kˣ}

/-- If $`T(1) = \operatorname{id}` and the maps {lean}`T g` compose up to the units {lean}`b`, then
{lean}`T g ∘ T g⁻¹` is the unit scalar {lean}`b g g⁻¹ x` on {lean}`V x`. -/
theorem apply_apply_inv (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) {x : X} {v : M} (hv : v ∈ V x) : T g (T g⁻¹ v) = ((b g g⁻¹ x : kˣ) : k) • v := by
  simpa only [mul_inv_cancel, one_smul, hone, LinearMap.id_apply] using hmul g g⁻¹ x v hv

/-- If $`T(1) = \operatorname{id}` and the maps {lean}`T g` compose up to the units {lean}`b`, then
{lean}`T g` maps {lean}`(b g g⁻¹ x)⁻¹ • T g⁻¹ v` to {lean}`v` for {lean}`v ∈ V x`. -/
theorem apply_units_inv_smul (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) {x : X} {v : M} (hv : v ∈ V x) :
    T g ((((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v) = v := by
  rw [map_smul, apply_apply_inv hone hmul g hv, smul_smul, Units.inv_mul, one_smul]

end Semiring

section Orzech

variable {k : Type*} [Semiring k] [OrzechProperty k] {G : Type*} [Group G] {X : Type*}
  [MulAction G X] {M : Type*} [AddCommMonoid M] [Module k M] {V : X → Submodule k M}
  {T : G → M →ₗ[k] M} {b : G → G → X → kˣ}

/-- If $`T(1) = \operatorname{id}`, the maps {lean}`T g` compose up to the units {lean}`b`, and the
submodules $`V(x)` span {lean}`M`, then each {lean}`T g` is bijective. -/
protected theorem bijective (hspan : ⨆ x, V x = ⊤)
    (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    (g : G) : Function.Bijective (T g) := by
  -- The composites of `T g` and `T g⁻¹` in both orders are unit scalars on each `V x`.
  have hcomp (g : G) : Function.Bijective (T g ∘ₗ T g⁻¹) :=
    LinearMap.bijective_of_forall_mem_eq_units_smul hspan fun x v hv ↦
      (LinearMap.comp_apply ..).trans (apply_apply_inv hone hmul g hv)
  have hleft := hcomp g⁻¹
  have hright := hcomp g
  rw [inv_inv, LinearMap.coe_comp] at hleft
  rw [LinearMap.coe_comp] at hright
  exact ⟨hleft.1.of_comp, hright.2.of_comp⟩

/-- The preimage of {lean}`v ∈ V x` under the bijective map {lean}`T g` is
{lean}`(b g g⁻¹ x)⁻¹ • T g⁻¹ v`. -/
theorem eq_units_inv_smul_of_apply_eq (hspan : ⨆ x, V x = ⊤)
    (hone : T 1 = LinearMap.id)
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    {g : G} {x : X} {v w : M} (hv : v ∈ V x) (hw : T g w = v) :
    w = (((b g g⁻¹ x)⁻¹ : kˣ) : k) • T g⁻¹ v :=
  (TwistedGradedAction.bijective hspan hone hmul g).1
    (hw.trans (apply_units_inv_smul hone hmul g hv).symm)

/-- If moreover {lean}`T g` maps {lean}`V x` into {lean}`V (g • x)`, then the preimage of
{lean}`v ∈ V x` under {lean}`T g` lies in {lean}`V (g⁻¹ • x)`. -/
theorem mem_of_apply_eq (hspan : ⨆ x, V x = ⊤)
    (hone : T 1 = LinearMap.id) (hmem : ∀ g x, ∀ v ∈ V x, T g v ∈ V (g • x))
    (hmul : ∀ g h x, ∀ v ∈ V x,
      T g (T h v) = ((b g h ((g * h) • x) : kˣ) : k) • T (g * h) v)
    {g : G} {x : X} {v w : M} (hv : v ∈ V x) (hw : T g w = v) : w ∈ V (g⁻¹ • x) := by
  rw [eq_units_inv_smul_of_apply_eq hspan hone hmul hv hw]
  exact Submodule.smul_mem _ _ (hmem g⁻¹ x v hv)

end Orzech

end TauCeti.TwistedGradedAction
