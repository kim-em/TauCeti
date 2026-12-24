/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Euclidean charts on the two-dimensional torus

{forward}`TauCeti.torusChartedSpace` charts {lean}`Circle × Circle` on
{lean}`EuclideanSpace ℝ (Fin 2)`. It is the specialisation of
{name}`TauCeti.prodEuclideanChartedSpace` to two circles, which identifies Mathlib's product model
of the two circle charts with $`\mathbb{R}^2`, and {forward}`TauCeti.torusChartedSpace_chartAt`
describes its charts. It is a definition rather than an instance, so that the Euclidean model can be
chosen explicitly alongside Mathlib's product model.
-/

public section

namespace TauCeti

/-- The torus $`S^1 \times S^1`, charted on $`\mathbb{R}^2` through the product of the circle
charts. -/
@[instance_reducible]
noncomputable def torusChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
  prodEuclideanChartedSpace (n := 1) (m := 1)

/-- The chart of {name}`TauCeti.torusChartedSpace` at {lean}`x` is the Euclidean product
({name}`OpenPartialHomeomorph.prodEuclidean`) of the circle charts at {lean}`x.1` and {lean}`x.2`.
-/
@[simp, mfld_simps]
theorem torusChartedSpace_chartAt (x : Circle × Circle) :
    @chartAt _ _ _ _ torusChartedSpace x =
      (chartAt (EuclideanSpace ℝ (Fin 1)) x.1).prodEuclidean
        (chartAt (EuclideanSpace ℝ (Fin 1)) x.2) :=
  prodEuclideanChartedSpace_chartAt x

end TauCeti
