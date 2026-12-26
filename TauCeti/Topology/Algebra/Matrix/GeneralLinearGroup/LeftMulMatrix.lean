/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LeftMulMatrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the left multiplication embedding of units

Let $`S` be an algebra over a complete nontrivially normed field $`R`, with a finite basis $`b`, a
{name}`Module.Basis` of $`S` over $`R` indexed by $`\iota`, and give $`S` a Hausdorff vector space
topology. The left multiplication embedding the monoid homomorphism
{name}`TauCeti.unitsLeftMulMatrix` of $`b`, from $`S^\times` to $`\operatorname{GL}_\iota(R)` is
continuous for the topologies of the unit groups: the matrix of left multiplication by $`x` and the
one by $`x^{-1}` are linear in $`x`, respectively $`x^{-1}`, on a finite-dimensional space.

## Main results

* {forward}`TauCeti.continuous_unitsLeftMulMatrix`: the left multiplication embedding is continuous.
-/

public section

namespace TauCeti

/-- *The left multiplication embedding of units is continuous*:
{lean}`fun x ↦ Algebra.leftMulMatrix b x` from $`S^x` to {lean}`GL ι R`, for {lean}`S` with a finite
basis over a complete nontrivially normed field. -/
@[fun_prop]
theorem continuous_unitsLeftMulMatrix {R S ι : Type*} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField R] [CompleteSpace R] [Ring S] [Algebra R S] [TopologicalSpace S]
    [IsTopologicalAddGroup S] [ContinuousSMul R S] [T2Space S] (b : Module.Basis ι R S) :
    Continuous (unitsLeftMulMatrix b) := by
  have : FiniteDimensional R S := Module.Finite.of_basis b
  refine (Units.continuous_map (f := (Algebra.leftMulMatrix b).toRingHom.toMonoidHom)
    (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional).congr fun x => ?_
  ext : 1
  simp

end TauCeti
