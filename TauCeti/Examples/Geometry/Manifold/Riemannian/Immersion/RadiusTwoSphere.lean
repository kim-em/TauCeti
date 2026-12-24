/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Homothety
import scripts.DocRoles

set_option doc.verso true

/-!
# Example: the mean curvature vector of the sphere of radius two

The sphere of radius two in a Euclidean space $`E`, $`\dim E = n + 1`, is the copy
{name}`TauCeti.WithMetric` of the unit sphere $`S^n` carrying the round metric of radius two
{name}`TauCeti.sphereRoundMetricOfRadius` with radius $`2`, that is $`2^2 g` for the round metric
$`g`, immersed by $`x \mapsto 2x`. By the radius-$`r` formula
{name}`TauCeti.immersionMeanCurvatureVector_const_smul_sphere`, its mean curvature vector at $`2x`
is $`-x / 2`. The outward unit normal at $`2x` is $`\nu = x`, so the sphere of radius two has
$`H = -\nu / 2` ({forward}`TauCeti.immersionMeanCurvatureVector_two_smul_sphere`).
-/

public section

noncomputable section

open Bundle Manifold Metric Module
open scoped Manifold ContDiff

namespace TauCeti

open TauCeti.Manifold CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

/-- *The mean curvature vector of the sphere of radius two* is $`H = -\nu / 2` at $`2x`, where
$`\nu = x` is the outward unit normal: the sphere of radius two is the unit sphere $`S^n`, $`n > 0`,
carrying the round metric of radius two, induced by $`x \mapsto 2x`. -/
theorem immersionMeanCurvatureVector_two_smul_sphere (hn : n ≠ 0)
    (p : WithMetric (sphereRoundMetricOfRadius (E := E) (n := n) 2 two_pos)) :
    (immersionMeanCurvatureVector (I := 𝓡 n) (leviCivitaConnection 𝓘(ℝ, E) E)
        (fun q : WithMetric (sphereRoundMetricOfRadius (E := E) (n := n) 2 two_pos) ↦
          (2 : ℝ) • (q.ofWithMetric : E)) p : E) =
      -(2 : ℝ)⁻¹ • (p.ofWithMetric : E) :=
  immersionMeanCurvatureVector_const_smul_sphere hn two_pos p

end TauCeti
