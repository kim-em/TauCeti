/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import scripts.DocRoles

set_option doc.verso true

/-!
# Genus and Euler characteristic of geometrically connected schemes

{forward (full := AlgebraicGeometry.Scheme.genus_eq_iff_eulerCharBelow_trivial_eq)}`Scheme.genus_eq_iff_eulerCharBelow_trivial_eq`
recovers the genus of a geometrically connected, geometrically reduced scheme over a field from the
degree-$`2` Euler characteristic of its structure sheaf, provided $`H^1(X, \mathcal{O}_X)` is
finite-dimensional. It requires universal closedness rather than properness and applies in
particular to proper geometric fibres with finite-dimensional $`H^1`.

This extends the comparison in
{name (scope := "TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral")}`TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_geometricallyIntegral`.
{name (full := AlgebraicGeometry.Scheme.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected)}`Scheme.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected`
identifies the global functions with the constants. Thus $`\dim H^0 = 1`, and
{name (full := TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_surjective)}`eulerCharBelow_trivial_eq_one_sub_genus_of_surjective`
gives the truncated Euler characteristic $`1 - g` when the genus is $`g`.
-/

public section

open AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- For a universally closed, geometrically connected and geometrically reduced scheme over a field
{lean}`k` with finite-dimensional $`H^1(X, \mathcal{O}_X)`, the genus is {lean}`g` exactly when the
truncated Euler characteristic $`\dim H^0 - \dim H^1` is $`1 - g`. -/
theorem _root_.AlgebraicGeometry.Scheme.genus_eq_iff_eulerCharBelow_trivial_eq (X : Scheme.{u})
    (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [UniversallyClosed (X ↘ Spec (.of k))]
    [GeometricallyReduced (X ↘ Spec (.of k))] [GeometricallyConnected (X ↘ Spec (.of k))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)] (g : ℕ) :
    X.genus k = g ↔ Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      1 - (g : ℤ) := by
  have : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (X ↘ Spec (.of k))
  have hconst : Function.Surjective (Scheme.Modules.baseRingToGlobalSections k X) :=
    (X.baseRingToGlobalSections_bijective_of_geometricallyReduced_of_geometricallyConnected
      k).surjective
  have hχ : Scheme.Modules.eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 =
      1 - (X.genus k : ℤ) :=
    eulerCharBelow_trivial_eq_one_sub_genus_of_surjective k hconst
  rw [hχ]
  lia

end TauCeti.AlgebraicGeometry
