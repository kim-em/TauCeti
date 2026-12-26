/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Analysis.AbsoluteValue.Inertia
import scripts.DocRoles

set_option doc.verso true

/-!
# Closedness of the decomposition and inertia groups of an absolute value

Let a topological group $`G` act continuously on a ring $`L` that carries the discrete topology
({name}`DiscreteTopology` on $`L` and {name}`ContinuousSMul` for $`G` acting on $`L`), as
$`\operatorname{Gal}(L/K)` does with its Krull topology. Then for every absolute value $`w` of $`L`
the decomposition group {name}`MulAction.stabilizer` of $`w` in $`G` and the inertia group
{name}`AbsoluteValue.inertia` of $`w` in $`G` are closed in $`G`. Each defining condition,
$`w (\sigma \cdot x) = w x` or $`w (\sigma \cdot x - x) < 1` for one $`x`, depends on $`\sigma` only
through $`\sigma \cdot x`, and $`\sigma \mapsto \sigma \cdot x` is a continuous map to a discrete
space, so each condition cuts out a closed subset of $`G`.

No compactness, normalisation or hypothesis relating $`G` to a fixed field is needed, so this
applies to every absolute value of $`L`, archimedean or not, and in particular to every place.

## Main results

* {forward}`AbsoluteValue.isClosed_stabilizer`: the decomposition group of $`w` is closed.
* {forward}`AbsoluteValue.isClosed_inertia`: the inertia group of $`w` is closed.

## References

* J. Neukirch, _Algebraic Number Theory_, Springer, 1999, Ch. IV, §1.
-/

public section

namespace AbsoluteValue

variable {G L S : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace L] [DiscreteTopology L]

/-- *The decomposition group of an absolute value is closed.* If {lean}`G` acts continuously on a
ring {lean}`L` with the discrete topology, the stabilizer of every absolute value of {lean}`L` is
closed. -/
theorem isClosed_stabilizer [Semiring L] [MulSemiringAction G L] [ContinuousSMul G L] [Semiring S]
    [PartialOrder S] (w : AbsoluteValue L S) :
    IsClosed (MulAction.stabilizer G w : Set G) := by
  have : (MulAction.stabilizer G w : Set G) = ⋂ x : L, {σ : G | w (σ • x) = w x} := by
    ext σ
    simpa using mem_stabilizer_iff_forall_apply_smul_eq (w := w) (σ := σ)
  rw [this]
  exact isClosed_iInter fun x ↦
    (isClosed_discrete {y | w y = w x}).preimage (continuous_id.smul continuous_const)

/-- *The inertia group of an absolute value is closed.* If {lean}`G` acts continuously on a ring
{lean}`L` with the discrete topology, the inertia group of every absolute value of {lean}`L` is
closed. -/
theorem isClosed_inertia [Ring L] [MulSemiringAction G L] [ContinuousSMul G L] [CommRing S]
    [LinearOrder S] [IsStrictOrderedRing S] (w : AbsoluteValue L S) :
    IsClosed (w.inertia G : Set G) := by
  by_cases hw : IsNonarchimedean w
  · have : (w.inertia G : Set G) = (MulAction.stabilizer G w : Set G) ∩
        ⋂ x : L, ⋂ (_ : w x ≤ 1), {σ : G | w (σ • x - x) < 1} := by
      ext σ
      simp [mem_inertia_iff_of_isNonarchimedean hw]
    rw [this]
    exact (isClosed_stabilizer w).inter <| isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      (isClosed_discrete {y | w (y - x) < 1}).preimage (continuous_id.smul continuous_const)
  · rw [inertia_eq_stabilizer hw]
    exact isClosed_stabilizer w

end AbsoluteValue
