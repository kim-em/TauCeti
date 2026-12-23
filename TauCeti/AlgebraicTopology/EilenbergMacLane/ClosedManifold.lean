/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergMacLane.QuotientProd
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Connectivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Aspherical quotients of a product with a closed manifold

For a contractible topological group $`A`, a compact simply connected manifold $`K` with a
topological group structure, and a discrete subgroup $`\Gamma` of $`A \times K`, the quotient
$`(A \times K) / \Gamma` has the higher homotopy groups of $`K`
({name}`Subgroup.isAspherical_quotient_iff`). A compact manifold that is simply connected and
aspherical is a point ({name}`TauCeti.IsAspherical.subsingleton_of_simplyConnectedSpace`), so the
quotient is aspherical exactly when it is path connected and $`K` is a single point
({forward}`Subgroup.isAspherical_quotient_iff_subsingleton`). A compact connected Lie group $`G` is
such a quotient $`(\mathbb{R}^r \times K) / \Gamma`, with $`K` compact, simply connected and
semisimple, so $`G` is a $`K(\pi, 1)` exactly when $`K` is trivial. This uses only that $`K` is a
compact simply connected manifold, not its Lie structure.

## Main results

* {forward}`Subgroup.isAspherical_quotient_iff_subsingleton`: for $`A` contractible and $`K` a
  compact simply connected manifold, $`(A \times K) / \Gamma` is aspherical exactly when it is path
  connected and $`K` is a point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Example 6.30 and
  Proposition 6.31).
-/

public section

open TauCeti

namespace Subgroup

variable {A : Type*} {K : Type} [Group A] [Group K] [TopologicalSpace A] [TopologicalSpace K]
  [IsTopologicalGroup A] [IsTopologicalGroup K] (Γ : Subgroup (A × K))

/-- *A quotient of $`A \times K` with {lean}`A` contractible and {lean}`K` a closed simply connected
manifold is aspherical exactly when {lean}`K` is a point.* For a discrete subgroup {lean}`Γ` of
$`A \times K`, where {lean}`K` is a compact simply connected topological manifold with a topological
group structure, the quotient $`(A \times K) / \Gamma` is aspherical exactly when it is path
connected and {lean}`K` is trivial. Applied to a compact connected Lie group
$`(\mathbb{R}^r \times K) / \Gamma`, this says it is a $`K(\pi, 1)` exactly when {lean}`K` is
trivial. -/
theorem isAspherical_quotient_iff_subsingleton {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E K] [ContractibleSpace A] [DiscreteTopology Γ]
    [T2Space K] [CompactSpace K] [SimplyConnectedSpace K] (x : (A × K) ⧸ Γ) :
    IsAspherical ((A × K) ⧸ Γ) x ↔ PathConnectedSpace ((A × K) ⧸ Γ) ∧ Subsingleton K := by
  rw [Γ.isAspherical_quotient_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ IsAspherical.subsingleton_of_simplyConnectedSpace (E := E)
    (IsAspherical.mk (x := (1 : K)) inferInstance h), fun _ _ ↦ inferInstance⟩

end Subgroup
