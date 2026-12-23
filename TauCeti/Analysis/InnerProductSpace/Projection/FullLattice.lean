/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Module.Lattice.ValuationRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal projections of full lattices over a valuation ring

Let $`R` be a valuation ring with fraction field $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, for
instance the integral scalars $`\operatorname{integralScalarSubring}(\operatorname{place})` of a
place of $`\mathbb{k}` with values in an ultrametric normed field. For a full lattice $`L` of an
inner product space $`E` over $`R` and subspaces $`Z \le A` of $`E`, the orthogonal projection to
$`Z` of the part $`L \cap A` of $`L` lying in $`A` is a full lattice of $`Z`. It contains
$`L \cap Z`
({name (scope := "TauCeti.LinearAlgebra.Projection.LeftInverse")}`Submodule.comap_subtype_le_map_inf_of_le`
with
{name (full := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self)}`orthogonalProjectionOnto_mem_subspace_eq_self`).

## Main results

* {forward}`Submodule.isFullLattice_map_orthogonalProjectionOnto_inf`: for subspaces $`Z \le A` of
  an inner product space and a full lattice $`L` over a valuation ring with fraction field
  $`\mathbb{k}`, the orthogonal projection of $`L \cap A` to $`Z` is a full lattice of $`Z`.
-/

public section

namespace Submodule

/-- Let {lean}`R` be a valuation ring with fraction field $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`, {lean}`L` a full lattice of an inner product space {lean}`E` over {lean}`R`, and
$`Z \le A` subspaces of {lean}`E` with {lean}`Z` admitting an orthogonal projection. Then the
orthogonal projection of $`L \cap A` to {lean}`Z` is a full lattice of {lean}`Z`. -/
theorem isFullLattice_map_orthogonalProjectionOnto_inf {R 𝕜 E : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] [RCLike 𝕜] [Algebra R 𝕜] [IsFractionRing R 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [Module R E] [IsScalarTower R 𝕜 E] (L : Submodule R E)
    [L.IsFullLattice 𝕜] {Z A : Submodule 𝕜 E} [Z.HasOrthogonalProjection] (hZA : Z ≤ A) :
    ((L ⊓ A.restrictScalars R).map
      ((Z.orthogonalProjectionOnto : E →ₗ[𝕜] Z).restrictScalars R)).IsFullLattice 𝕜 :=
  isFullLattice_map_inf_of_valuationRing L _ <| eq_top_iff.2 fun z _ ↦
    ⟨z, hZA z.property, orthogonalProjectionOnto_mem_subspace_eq_self z⟩

end Submodule
