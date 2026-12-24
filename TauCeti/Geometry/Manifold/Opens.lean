/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Topology.Category.TopCat.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Open subsets of a charted space as objects of {name}`TopCat`

An open subset $`W` of a charted space $`X` is a charted space
({name}`TopologicalSpace.Opens.instChartedSpace`). Viewed as an object
{forward_lean (ns := TopologicalSpace.Opens)}`(Opens.toTopCat X).obj W` of {name}`TopCat`, as in the
Mayer–Vietoris sequences indexed by {name}`TopologicalSpace.Opens` of $`X`, it is a charted space by
the same atlas ({forward}`TopologicalSpace.Opens.instChartedSpaceToTopCatObj`).
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens

/-- An open subset of a charted space, viewed as an object of {name}`TopCat`, is a charted space. -/
instance instChartedSpaceToTopCatObj {H : Type*} [TopologicalSpace H] {X : TopCat.{u}}
    [ChartedSpace H X] (W : Opens X) : ChartedSpace H ((toTopCat X).obj W) :=
  TopologicalSpace.Opens.instChartedSpace (H := H) (M := X) W

end TopologicalSpace.Opens
