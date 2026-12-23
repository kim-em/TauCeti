/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Dense
import scripts.DocRoles

set_option doc.verso true

/-!
# Top-dimensional cubical classes are determined along a dense union

Let $`Y` be a compact topological manifold of dimension $`m` and let $`(U_i)` be a family of subsets
of $`Y` whose union is dense, such as the interiors of the faces of the boundary of a manifold with
corners. A class of the normalized cubical homology $`H_m(Y)` is determined by its images in the
relative cubical homology groups $`H_m(Y, Y \setminus U_i)`
({forward}`TauCeti.cubicalHomology_ext_of_dense_iUnion`). This is the cubical form of
{name}`TauCeti.singularHomology_ext_of_dense_iUnion`, transported through the absolute and relative
comparisons of cubical and simplicial singular homology ({name}`TauCeti.singularCubicalHomologyIso`,
{name}`TopPair.singularCubicalHomologyIso`).

## Main results

* {forward}`TauCeti.cubicalHomology_ext_of_dense_iUnion`: on a compact $`m`-manifold, a class of the
  cubical homology $`H_m(Y)` is determined by its images in $`H_m(Y, Y \setminus U_i)` for a family
  of sets $`U_i` with dense union.

## References

* A. Hatcher, _Algebraic Topology_, Section 3.3, Lemma 3.27.
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe u

namespace TauCeti

variable {k : Type u} [Ring k] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Top-dimensional cubical classes of a compact manifold are determined along a dense union.* On a
compact manifold {lean}`Y` of dimension {lean}`m`, let $`(U_i)` be a family of sets whose union is
dense. Two classes of the normalized cubical homology $`H_m(Y)` with the same images in the relative
cubical homology $`H_m(Y, Y \setminus U_i)` for every $`i` are equal. -/
theorem cubicalHomology_ext_of_dense_iUnion {Y : TopCat.{u}} [T2Space Y] [CompactSpace Y]
    [ChartedSpace E Y] [FiniteDimensional ℝ E] {m : ℕ} (hm : finrank ℝ E = m)
    {ι : Type*} {U : ι → Set Y} (hU : Dense (⋃ i, U i))
    {μ ν : ((normalizedCubicalChainComplex k).obj Y).homology m}
    (h : ∀ i, (HomologicalComplex.homologyMap (cokernel.π
          ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (U i)ᶜ).map)) m).hom μ =
      (HomologicalComplex.homologyMap (cokernel.π
          ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (U i)ᶜ).map)) m).hom ν) :
    μ = ν := by
  apply (ModuleCat.mono_iff_injective (singularCubicalHomologyIso k Y m).inv).1 inferInstance
  refine singularHomology_ext_of_dense_iUnion (M := Y) (E := E) (ModuleCat.of k k) hm hU
    fun i ↦ ?_
  -- Through the comparison isomorphisms, the map to relative singular homology is the map to
  -- relative cubical homology.
  have e : ∀ x, ((TopPair.ofSubset (U i)ᶜ).singularHomologyπ (ModuleCat.of k k) m).hom
      ((singularCubicalHomologyIso k Y m).inv.hom x) =
        (TopPair.singularCubicalHomologyIso k (TopPair.ofSubset (U i)ᶜ) m).inv.hom
          ((HomologicalComplex.homologyMap (cokernel.π
            ((normalizedCubicalChainComplex k).map (TopPair.ofSubset (U i)ᶜ).map)) m).hom x) :=
    fun x ↦ (congrArg (fun φ ↦ φ.hom x)
      (TopPair.homologyMap_π_comp_singularCubicalHomologyIso_inv k
        (TopPair.ofSubset (U i)ᶜ) m)).symm
  rw [e, e, h i]

end TauCeti
