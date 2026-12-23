/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Critical points of holomorphic maps between Riemann surfaces

A holomorphic map $`f : X \to Y` between Riemann surfaces is also a smooth map of real surfaces, and
pseudoholomorphic curve theory reads its critical points off the real derivative {name}`mfderiv`
𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) of $`f` at $`x`, taken with respect to the real model
$`\mathcal{I}(\mathbb{R}, \mathbb{C})` on both sides. This real derivative is the complex derivative
with its scalars restricted to $`\mathbb{R}`, so it vanishes exactly when the complex derivative
does, that is, exactly at the ramification points, where the local multiplicity of $`f` differs from
$`1`.

## Main statements

* {forward}`TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one`: the real
  derivative vanishes exactly where the local multiplicity is not $`1`.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the local behaviour of holomorphic maps).
-/

public section

open Filter Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {f : X → Y} {x : X}

/-- *Critical points are the ramification points.* A map between Riemann surfaces that is
holomorphic near {lean}`x` has vanishing real derivative at {lean}`x` exactly when its local
multiplicity at {lean}`x` is not $`1`. This includes maps constant near {lean}`x`, of local
multiplicity $`0`. -/
theorem mfderiv_real_eq_zero_iff_localMultiplicity_ne_one [IsManifold 𝓘(ℂ) 1 X]
    [IsManifold 𝓘(ℂ) 1 Y] (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x = 0 ↔ localMultiplicity f x ≠ 1 := by
  -- The real derivative is the complex derivative with its scalars restricted to `ℝ`, so the two
  -- vanish together.
  have hreal := hf.self_of_nhds.mfderiv_restrictScalars_eq_zero_iff ℝ
  rw [modelWithCornersSelf_restrictScalars] at hreal
  rw [hreal, Ne, localMultiplicity_eq_one_iff_isRegularPoint hf, isRegularPoint_iff,
    not_iff_not.symm, not_not]
  -- The tangent spaces of `X` and `Y` are by definition `ℂ`, so `@id` reads the complex derivative
  -- as a map `ℂ →L[ℂ] ℂ`, which is surjective exactly when it is nonzero.
  exact (ContinuousLinearMap.surjective_iff_ne_zero
    (f := @id (ℂ →L[ℂ] ℂ) (mfderiv 𝓘(ℂ) 𝓘(ℂ) f x))).symm

end TauCeti.RiemannSurface
