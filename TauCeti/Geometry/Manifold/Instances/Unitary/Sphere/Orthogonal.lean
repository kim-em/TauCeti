/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere.IsometricSMul
public import TauCeti.Geometry.Manifold.Instances.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonal group of an inner product space acts smoothly on its unit sphere

For a Hilbert space $`V` over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, the unitary operators act
on $`V` by isometries ({name}`Unitary.instIsIsometricSMul`), hence on the unit sphere of $`V` by
evaluation ({name}`TauCeti.Sphere.instMulActionOfIsIsometricSMul`). For a real space this is the
action of the orthogonal group $`O(V)`, the {name}`unitary` elements of the continuous linear
maps $`V \to_{L}[\mathbb{R}] V`.

When $`V` is finite-dimensional, $`O(V)` is a Lie group acting smoothly on $`V`
({module}`TauCeti.Geometry.Manifold.Instances.Unitary`), so its action on the unit sphere is jointly
smooth by the general instance for smooth isometric actions
({name}`TauCeti.Sphere.instContMDiffSMulOfIsIsometricSMul`). This is the coordinate-free counterpart
of the smooth action of the unitary matrices on the unit sphere of
{forward_lean}`EuclideanSpace 𝕜 ι`
({name (scope := "TauCeti.Geometry.Manifold.Instances.Unitary.Sphere.Action")}`Matrix.UnitaryGroup.instContMDiffSMulUnitSphere`).
It makes the cotangent bundle of the sphere a Hamiltonian $`O(V)`-space, for instance $`T\cdot S^1`
with its rotations and reflections.

## Main results

* {forward}`Unitary.instContMDiffConstSMulUnitSphere`: each orthogonal transformation acts on the
  unit sphere by a smooth map.
-/

public section

open Metric Module
open scoped ContDiff Manifold

namespace Unitary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Each orthogonal transformation of a finite-dimensional real inner product space acts smoothly
on its unit sphere. -/
instance instContMDiffConstSMulUnitSphere {m : ℕ} [Fact (finrank ℝ V = m + 1)] {k : ℕ∞ω}
    [ENat.LEInfty k] :
    ContMDiffConstSMul (𝓡 m) k (unitary (V →L[ℝ] V)) (sphere (0 : V) 1) :=
  ContMDiffSMul.contMDiffConstSMul (model (V →L[ℝ] V))

end Unitary
