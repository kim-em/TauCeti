/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Maps on de Rham cohomology and on real singular homology

Let $`g, h : M \to N` be smooth maps between Hausdorff $`\sigma`-compact manifolds modelled on
finite-dimensional real models with corners. By the de Rham theorem
({name}`TauCeti.bijective_deRhamHom`) the de Rham homomorphism identifies $`H^k_{\mathrm{dR}}` with
the real singular cohomology $`H^k(\cdot; \mathbb{R})` naturally in smooth maps
({name}`TauCeti.deRhamHom_map`), and over the field $`\mathbb{R}` the universal coefficient theorem
identifies the pull-back on $`H^k(\cdot; \mathbb{R})` with the transpose of the push-forward on
$`H_k(\cdot; \mathbb{R})` ({name}`TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff`). So
$`g` and $`h` pull back de Rham classes of degree $`k` in the same way exactly when they push
forward real singular homology classes of degree $`k` in the same way
({forward}`TauCeti.deRhamCohomology.map_eq_map_iff`). For a smooth self-map $`g` of $`M` this says
that $`g` acts on $`H^k_{\mathrm{dR}}(M)` as the identity exactly when it acts on
$`H_k(M; \mathbb{R})` as the identity ({forward}`TauCeti.deRhamCohomology.map_eq_id_iff`).

## Main results

* {forward}`TauCeti.deRhamCohomology.map_eq_map_iff`: two smooth maps induce the same map on de Rham
  cohomology in degree $`k` exactly when they induce the same map on $`H_k(\cdot; \mathbb{R})`.
* {forward}`TauCeti.deRhamCohomology.map_eq_id_iff`: a smooth self-map acts trivially on de Rham
  cohomology in degree $`k` exactly when it acts trivially on $`H_k(\cdot; \mathbb{R})`.

## References

* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, Graduate Texts in Mathematics
  82, Springer, 1982, §15 (the de Rham theorem and the naturality of the de Rham map).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M E' H' N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [T2Space N] [SigmaCompactSpace N] [IsManifold I' ∞ N]

namespace deRhamCohomology

/-- *De Rham pull-backs and real homology push-forwards determine each other.* Two smooth maps
$`g, h : M \to N` between Hausdorff $`\sigma`-compact manifolds induce the same map
$`H^k_{\mathrm{dR}}(N) \to H^k_{\mathrm{dR}}(M)` exactly when they induce the same map
$`H_k(M; \mathbb{R}) \to H_k(N; \mathbb{R})` on real singular homology. -/
theorem map_eq_map_iff {g h : M → N} (hg : ContMDiff I I' ∞ g) (hh : ContMDiff I I' ∞ h)
    (k : ℕ) :
    map g hg k = map h hh k ↔
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
          (TopCat.ofHom ⟨g, hg.continuous⟩) =
        ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
          (TopCat.ofHom ⟨h, hh.continuous⟩) := by
  rw [← TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff]
  -- Through the de Rham isomorphisms of `M` and `N`, the de Rham pull-back of a smooth map is its
  -- singular pull-back (`deRhamHom_map`).
  have hM := (bijective_deRhamHom I M k).injective
  obtain ⟨-, hN⟩ := bijective_deRhamHom I' N k
  constructor
  · intro hgh
    ext x : 2
    obtain ⟨c, rfl⟩ := hN x
    rw [← deRhamHom_map hg, ← deRhamHom_map hh, hgh]
  · intro hgh
    refine LinearMap.ext fun c ↦ hM ?_
    rw [deRhamHom_map, deRhamHom_map, hgh]

/-- *A smooth self-map acts trivially on de Rham cohomology exactly when it acts trivially on real
homology.* A smooth self-map {lean}`g` of a Hausdorff $`\sigma`-compact manifold {lean}`M` induces
the identity of $`H^k_{\mathrm{dR}}(M)` exactly when it induces the identity of
$`H_k(M; \mathbb{R})`. -/
theorem map_eq_id_iff {g : M → M} (hg : ContMDiff I I ∞ g) (k : ℕ) :
    map g hg k = LinearMap.id ↔
      ((singularHomologyFunctor (ModuleCat.{0} ℝ) k).obj (ModuleCat.of ℝ ℝ)).map
        (TopCat.ofHom ⟨g, hg.continuous⟩) = 𝟙 _ := by
  rw [← map_id, map_eq_map_iff]
  -- The identity of `M` is the identity morphism of `TopCat.of M`.
  exact Iff.of_eq (congrArg (_ = ·) (CategoryTheory.Functor.map_id _ (TopCat.of M)))

end deRhamCohomology

end TauCeti
