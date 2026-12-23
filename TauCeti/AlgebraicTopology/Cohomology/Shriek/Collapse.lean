/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Sphere
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.PontryaginThom.Point
import scripts.DocRoles

set_option doc.verso true

/-!
# Shriek maps of collapses onto a sphere

For a map $`f : M \to N` of closed oriented manifolds of the same dimension, the projection formula
gives $`f_* \circ f_! = \deg f \cdot id`
({name}`TauCeti.HomologicalOrientation.map_shriek_eq_degree_smul`). The other composite
$`f_! \circ f_*` is not $`\deg f \cdot id` in general. It factors through the homology of $`N`, so
it vanishes in every degree in which $`N` has no homology
({name}`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_of_isZero`).

The extreme case is a map $`c : M \to S^k` from a closed oriented $`k`-manifold $`M`. Since $`S^k`
has no homology in degrees strictly between $`0` and $`k`, the composite $`c_! \circ c_*` vanishes
there for every such $`c`
({forward}`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_sphere`). When $`M` is
nonempty and $`k \ge 1`, some such $`c` has degree $`\pm1`, for instance the Pontryagin–Thom
collapse of the complement of a coordinate ball
({name}`TauCeti.IsFramedTube.degree_pontryaginThomSphereMap_point_eq_one_or_eq_neg_one`,
{name}`TauCeti.exists_degree_eq_one_or_eq_neg_one_sphere`), and then $`\deg c \cdot id = \pm id`.

For the torus $`T^2 = S^1 \times S^1` and any map $`c : T^2 \to S^2` of degree $`\pm1`, such as the
collapse of the complement of a disc, this kills $`H_1(T^2; L)`, which contains $`H_0(S^1; L)` and
so is nonzero for nonzero coefficients ({name}`TauCeti.not_isZero_singularHomology_sphere_prod`,
{name}`TauCeti.not_isZero_singularHomology_zero`). So $`c_! \circ c_*` differs from
$`\deg c \cdot id` on $`H_1(T^2; L)`
({forward}`TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_ne_degree_smul_torus`),
although $`c_* \circ c_! = \deg c \cdot id`.

## Main results

* {forward}`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_sphere`: for every map
  $`c` from a closed oriented $`k`-manifold onto $`S^k`, $`c_! \circ c_* = 0` in the degrees
  strictly between $`0` and $`k`.
* {forward}`TauCeti.HomologicalOrientation.exists_shriek_singularHomologyMap_ne_degree_smul_torus`:
  for every map $`c : T^2 \to S^2` of degree $`\pm1`, some class $`y` of $`H_1(T^2; L)` has
  $`c_!(c_*(y)) \ne \deg c \cdot y`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Proposition 10.6.1.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 3.3 (Poincaré
  duality) and Section 2.2 (the collapse of the complement of an open ball).
-/

public section

open CategoryTheory Limits AlgebraicTopology Metric Module Set

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance low] chartedSpaceProd

namespace HomologicalOrientation

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {p q : ℕ}

/-- *$`c_! \circ c_*` vanishes below the top degree for a map onto the sphere.* For every map
$`c : M \to S^k` from a closed oriented {lean}`k`-manifold {lean}`M`, the composite $`c_! \circ c_*`
vanishes on $`H_q(M; L)` for $`0 < q < k`, since $`S^k` has no homology in these degrees. -/
theorem shriek_singularHomologyMap_eq_zero_sphere {k : ℕ}
    (oM : HomologicalOrientation M E k) (hm : finrank ℝ E = k)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)
      (EuclideanSpace ℝ (Fin k)) k)
    (L : ModuleCat.{0} ℤ) (c : C(M, sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
    (hq : p + q = k) (hq₀ : q ≠ 0) (hqk : q ≠ k)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of M)) :
    oM.shriek hm oS finrank_euclideanSpace_fin L c hq hq
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map (TopCat.ofHom c)).hom y) = 0 :=
  oM.shriek_singularHomologyMap_eq_zero_of_isZero hm oS finrank_euclideanSpace_fin L c hq hq
    ((ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne L
      finrank_euclideanSpace_fin hq₀ hqk) y

/-- *For a degree-$`\pm1` map of the torus onto the sphere, $`c_! \circ c_*` is not
$`\deg c \cdot id`.* For any orientations of the torus $`T^2 = S^1 \times S^1` and of $`S^2`,
nonzero coefficients {lean}`L` and every map $`c : T^2 \to S^2` of degree $`\pm1`, such as the
collapse of the complement of a disc, some class $`y` of $`H_1(T^2; L)` has
$`c_!(c_*(y)) \ne \deg c \cdot y`: the composite $`c_! \circ c_*` vanishes on $`H_1(T^2; L)`
({name}`TauCeti.HomologicalOrientation.shriek_singularHomologyMap_eq_zero_sphere`), which is
nonzero, although $`c_* \circ c_! = \deg c \cdot id`
({name}`TauCeti.HomologicalOrientation.map_shriek_eq_degree_smul`). -/
theorem exists_shriek_singularHomologyMap_ne_degree_smul_torus (L : ModuleCat.{0} ℤ)
    [Nontrivial L]
    (oT : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) 2)
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
      (EuclideanSpace ℝ (Fin 2)) 2)
    (c : C(sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1, sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))
    (hc : oT.degree oS (by simp) c = 1 ∨ oT.degree oS (by simp) c = -1) :
    ∃ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)),
      oT.shriek (by simp) oS finrank_euclideanSpace_fin L c (rfl : 1 + 1 = 2) (rfl : 1 + 1 = 2)
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).map (TopCat.ofHom c)).hom y) ≠
        oT.degree oS (by simp) c • y := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nontrivial (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))) := by
    rw [← not_subsingleton_iff_nontrivial, ← ModuleCat.isZero_iff_subsingleton]
    exact not_isZero_singularHomology_sphere_prod L finrank_euclideanSpace_fin (zero_add 1)
      (not_isZero_singularHomology_zero L
        fun h ↦ not_subsingleton L (ModuleCat.isZero_iff_subsingleton.1 h))
  obtain ⟨y, hy⟩ := exists_ne (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj L).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)))
  refine ⟨y, ?_⟩
  rw [shriek_singularHomologyMap_eq_zero_sphere oT (by simp) oS L c (rfl : 1 + 1 = 2) one_ne_zero
    (by norm_num) y]
  rcases hc with hc | hc <;> simp [hc, hy.symm, hy]

end HomologicalOrientation

end TauCeti
