/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import TauCeti.Topology.Algebra.Group.Units
import scripts.DocRoles

set_option doc.verso true

/-!
# The Borel structure on the units of a Polish monoid

Mathlib gives the units $`M^x` of a measurable monoid the σ-algebra
{name}`Units.instMeasurableSpace` pulled back along the coercion {name}`Units.val` from the
units to $`M`. The units also carry their own topology, induced by $`u \mapsto (u, u^{-1})`,
which is in general strictly finer than the subspace topology: over the ideles,
inversion is not continuous for the subspace topology of the adeles. This file
shows that for a Polish monoid $`M` with continuous multiplication
and its Borel σ-algebra, the two measurable structures on $`M^x` nevertheless agree, so $`M^x` is a
Borel space.

The proof is the Lusin–Souslin theorem. By {name}`Units.instPolishSpace` the units form a Polish
space, and {name}`Units.val` is continuous and injective, so it maps each open set of $`M^x` onto a
Borel subset of $`M`. Every open set of $`M^x` is therefore the preimage of a Borel set of $`M`.

## Main results

* {forward}`Units.measurableSet_range_val`: the units of a Polish monoid form a Borel subset.
* {forward}`Units.measurableEmbedding_val`: the coercion $`M^x \to M` is a measurable embedding.
* {forward}`Units.borelSpace`: the units of a Polish monoid form a Borel space.
* {forward}`Ring.measurable_inverse`: inversion, extended by $`0` off the units, is measurable on a
  Polish topological ring.

## References

* A. S. Kechris, _Classical Descriptive Set Theory_, Graduate Texts in Mathematics 156, Springer,
  1995, Theorem 15.1 (Lusin–Souslin).
-/

public section

open MeasureTheory Set

namespace Units

variable {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M] [PolishSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- *The units of a Polish monoid form a Borel subset.* This is the Lusin–Souslin theorem for
the continuous injection {name}`Units.val` out of the Polish space $`M^x`. -/
@[to_additive /-- The additive units of a Polish additive monoid form a Borel subset. -/]
theorem measurableSet_range_val : MeasurableSet (range (val : Mˣ → M)) :=
  measurableSet_range_of_continuous_injective continuous_val val_injective

/-- *The units of a Polish monoid form a Borel space.* The σ-algebra that Mathlib pulls back
along {name}`Units.val` is the Borel σ-algebra of the topology of $`M^x`. -/
@[to_additive /-- The additive units of a Polish additive monoid form a Borel space. -/]
instance borelSpace : BorelSpace Mˣ where
  measurable_eq := by
    -- Against the Borel σ-algebra of `Mˣ`, the continuous injection `Units.val` out of the Polish
    -- space `Mˣ` is a measurable embedding (Lusin–Souslin), so pulling back along it recovers the
    -- Borel σ-algebra.
    let _ : MeasurableSpace Mˣ := borel Mˣ
    have : BorelSpace Mˣ := ⟨rfl⟩
    exact (continuous_val.measurableEmbedding val_injective).comap_eq

/-- The coercion from the units of a Polish monoid is a measurable embedding. -/
@[to_additive /-- The coercion from the additive units of a Polish additive monoid is a measurable
embedding. -/]
theorem measurableEmbedding_val : MeasurableEmbedding (val : Mˣ → M) :=
  continuous_val.measurableEmbedding val_injective

end Units

/-- *Inversion on a Polish ring is measurable.* {name}`Ring.inverse`, which inverts units and sends
every other element to $`0`, is Borel measurable on a Polish topological ring: it extends the
continuous map $`u \mapsto u^{-1}` on the units by $`0`, along the measurable embedding of the
units. -/
theorem Ring.measurable_inverse {R : Type*} [MonoidWithZero R] [TopologicalSpace R]
    [ContinuousMul R] [PolishSpace R] [MeasurableSpace R] [BorelSpace R] :
    Measurable (Ring.inverse : R → R) := by
  have h : (Ring.inverse : R → R) = Function.extend ((↑) : Rˣ → R) (fun u ↦ (↑u⁻¹ : R)) 0 := by
    ext x
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [Ring.inverse_unit, Units.val_injective.extend_apply]
    · rw [Ring.inverse_non_unit _ hx, Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ hx ⟨u, hu⟩]
      rfl
  rw [h]
  exact Units.measurableEmbedding_val.measurable_extend
    (Units.continuous_val.comp continuous_inv).measurable measurable_const
