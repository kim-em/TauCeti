/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Geometry.Convex.Polytope.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Full regular triangulations of lattice polytopes

Let $`L` (a {name}`Submodule` of $`E` over $`\mathbb{Z}`) be a lattice in a vector space $`E` over
an Archimedean linearly ordered field $`\mathbb{k}`, such as $`\mathbb{Q}` or $`\mathbb{R}`. A
lattice triangulation of a set $`P` is a finite geometric simplicial complex with vertices in $`L`
and underlying space $`P`.

A lattice polytope has a regular lattice triangulation that is full: its vertices are all the
lattice points of the polytope. Full triangulations are the starting point for triangulations into
simplices of small index, since a face of a full triangulation contains no lattice points but its
vertices
({name (scope := "TauCeti.Analysis.Convex.SimplicialComplex.Basic")}`Geometry.SimplicialComplex.convexHull_inter_eq_of_inter_subset_vertices`
with $`A = L`).

## Main definitions

* {forward}`Submodule.IsLatticeTriangulation` applied to $`L`, $`K` and $`P`: the complex $`K` is a
  lattice triangulation of $`P`.

## Main statements

* {forward}`Submodule.IsLatticeTriangulation.map`: the image of a lattice triangulation under an
  injective, simplexwise affine map that sends $`L` into a lattice $`M` is a lattice triangulation
  for $`M`.
* {forward}`Submodule.IsLatticePolytope.exists_isRegular_vertices_eq`: for $`L` a lattice over
  $`\mathbb{k}`, every lattice polytope has a regular lattice triangulation whose vertices are
  exactly its lattice points.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 2.1.
-/

public section

open Geometry

namespace Submodule

variable {𝕜 E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {P : Set E}

/-- A lattice triangulation of {lean}`P` is a geometric simplicial complex with finitely many faces,
vertices in {lean}`L` and underlying space {lean}`P`. -/
structure IsLatticeTriangulation [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E] (L : Submodule ℤ E)
    (K : SimplicialComplex 𝕜 E) (P : Set E) : Prop where
  /-- The complex has finitely many faces. -/
  finite_faces : K.faces.Finite
  /-- Every vertex is a lattice point. -/
  vertices_subset : K.vertices ⊆ L
  /-- The underlying space is {lean}`P`. -/
  space_eq : K.space = P

/-- Let {lean}`f` send {lean}`L` into {lean}`M`, and be injective on the underlying space of
{lean}`K` and affine on each face, such as an injective affine map. If {lean}`K` is a lattice
triangulation of {lean}`P` for {lean}`L`, then its image under {lean}`f` is a lattice triangulation
of $`f '' P` for {lean}`M`. -/
theorem IsLatticeTriangulation.map {F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] {M : Submodule ℤ F} {K : SimplicialComplex 𝕜 E}
    (hK : L.IsLatticeTriangulation K P) {f : E → F} (hfL : Set.MapsTo f L M)
    {hf : Set.InjOn f K.space}
    {haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, Set.EqOn f g (convexHull 𝕜 (s : Set E))} :
    M.IsLatticeTriangulation (K.map f hf haff) (f '' P) where
  finite_faces := SimplicialComplex.finite_faces_map_iff.2 hK.finite_faces
  vertices_subset := by
    rw [SimplicialComplex.vertices_map]
    exact (hfL.mono_left hK.vertices_subset).image_subset
  space_eq := by rw [SimplicialComplex.space_map, hK.space_eq]

/-- *Full regular triangulations.* For a lattice {lean}`L` over an Archimedean field, every lattice
polytope has a regular lattice triangulation whose vertices are exactly its lattice points. -/
theorem IsLatticePolytope.exists_isRegular_vertices_eq [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Archimedean 𝕜] [Module 𝕜 E] [L.IsLattice 𝕜]
    (hP : L.IsLatticePolytope 𝕜 P) : ∃ K : SimplicialComplex 𝕜 E,
      L.IsLatticeTriangulation K P ∧ K.IsRegular ∧ K.vertices = P ∩ L := by
  obtain ⟨K, hfin, hvert, hspace, hreg⟩ := hP.finite_inter.exists_isRegular_vertices_eq 𝕜
  exact ⟨K, ⟨hfin, hvert.trans_subset Set.inter_subset_right,
    hspace.trans hP.convexHull_inter_eq⟩, hreg, hvert⟩

end Submodule
