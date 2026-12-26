/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Metrizability of topological groups with countably generated identity neighbourhoods

By the Birkhoff–Kakutani theorem, a topological group whose neighbourhood filter at the identity is
countably generated is pseudometrizable, and metrizable when it is $`T_0` (hence Hausdorff). Indeed,
the right uniformity {name}`IsTopologicalGroup.rightUniformSpace` induces the topology of $`G` and
its uniformity filter $`\operatorname{comap}(p \mapsto p_2 p_1^{-1}, \mathcal{N} 1)` is countably
generated whenever $`\mathcal{N} 1` is, which directly witnesses
{name}`TopologicalSpace.PseudoMetrizableSpace`. Because
{name (full := TopologicalSpace.PseudoMetrizableSpace)}`PseudoMetrizableSpace` is defined in terms
of a countably generated uniformity without mentioning real numbers, this requires no metric or
order imports.

In combination with Mathlib's Lindelöf-to-second-countable instance on pseudometrizable spaces,
every Lindelöf (in particular, σ-compact) topological group with countably generated identity
neighbourhoods is second countable.

As with {name (scope := "Mathlib.Topology.Metrizable.Uniformity")}`UniformSpace.metrizableSpace`,
these declarations are theorems rather than global instances in order to avoid a typeclass cycle
with
{name (full := TopologicalSpace.PseudoMetrizableSpace.firstCountableTopology)}`PseudoMetrizableSpace.firstCountableTopology`.

## Main results

* {forward}`IsTopologicalGroup.pseudoMetrizableSpace` /
  {forward}`IsTopologicalAddGroup.pseudoMetrizableSpace`: a topological group with countably
  generated $`\mathcal{N} 1` is pseudometrizable.
* {forward}`IsTopologicalGroup.metrizableSpace` / {forward}`IsTopologicalAddGroup.metrizableSpace`:
  a $`T_0` topological group with countably generated $`\mathcal{N} 1` is metrizable.
* {forward}`IsTopologicalGroup.secondCountableTopology` /
  {forward}`IsTopologicalAddGroup.secondCountableTopology`: a Lindelöf topological group with
  countably generated $`\mathcal{N} 1` has second-countable topology.

## References

* G. Birkhoff, _A note on topological groups_, Compositio Math. *3* (1936), 427–430.
* S. Kakutani, _Über die Metrisation der topologischen Gruppen_, Proc. Imp. Acad. Tokyo *12*
  (1936), 82–84.
* E. Hewitt and K. A. Ross, _Abstract Harmonic Analysis_, Vol. I, 2nd ed., Springer (1979),
  Theorem 8.3.
-/

public section

open Filter TopologicalSpace
open scoped Topology Uniformity

/-- *Birkhoff–Kakutani theorem* (pseudometrizable form): a topological group whose identity has
a countably generated neighbourhood filter is pseudometrizable. -/
@[to_additive /-- *Birkhoff–Kakutani theorem* (pseudometrizable form): a topological additive
group whose zero has a countably generated neighbourhood filter is pseudometrizable. -/]
theorem IsTopologicalGroup.pseudoMetrizableSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [(𝓝 (1 : G)).IsCountablyGenerated] :
    PseudoMetrizableSpace G := by
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have : (𝓤 G).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one']
    infer_instance
  infer_instance

/-- *Birkhoff–Kakutani theorem*: a $`T_0` topological group whose identity has a countably
generated neighbourhood filter is metrizable. -/
@[to_additive /-- *Birkhoff–Kakutani theorem*: a $`T_0` topological additive group whose zero has
a countably generated neighbourhood filter is metrizable. -/]
theorem IsTopologicalGroup.metrizableSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T0Space G] [(𝓝 (1 : G)).IsCountablyGenerated] :
    MetrizableSpace G := by
  have : PseudoMetrizableSpace G := IsTopologicalGroup.pseudoMetrizableSpace G
  infer_instance

/-- A Lindelöf (in particular, σ-compact) topological group whose identity has a countably
generated neighbourhood filter is second countable. -/
@[to_additive /-- A Lindelöf (in particular, σ-compact) topological additive group whose zero has
a countably generated neighbourhood filter is second countable. -/]
theorem IsTopologicalGroup.secondCountableTopology (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LindelofSpace G] [(𝓝 (1 : G)).IsCountablyGenerated] :
    SecondCountableTopology G := by
  have : PseudoMetrizableSpace G := IsTopologicalGroup.pseudoMetrizableSpace G
  infer_instance

end
