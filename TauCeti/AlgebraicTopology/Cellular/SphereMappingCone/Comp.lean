/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cellular.Permutation
public import TauCeti.AlgebraicTopology.Cellular.SphereMappingCone.Cohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# Precomposing the attaching map of a cell attached to a sphere

For $`f : S^k \to S^{n+1}` and a self-map $`g` of $`S^k`, the map
{forward}`TauCeti.sphereMappingConeCompMap` of $`f` and $`g`,
$`S^{n+1} \cup_{f \circ g} D^{k+1} \to S^{n+1} \cup_f D^{k+1}`,
$`(p, e) \mapsto (p, C g e)`, is the identity on $`S^{n+1}` and the cone $`C g` over $`g` on the
attached disk. It is cellular ({forward}`TauCeti.isCellular_sphereMappingConeCompMap`), so its
action on homology is read off cellular chains: it fixes the cells of $`S^{n+1}`, and on the top
cell it acts by the degree of the cone over $`g` on $`(D^{k+1}, S^k)`, which is the degree $`a` of
$`g` ({name}`TauCeti.singularHomologyMap_diskBoundaryPairSphereCone`). Dually, for $`n + 1 < k`, it
pulls the generator $`u` of $`H^{n+1}` back to the generator $`u'`, and the generator $`v` of
$`H^{k+1}` back to $`a \cdot v'`.

## Main declarations

* {forward}`TauCeti.isCellular_sphereMappingConeCompMap`: the map
  {forward}`TauCeti.sphereMappingConeCompMap` of $`f` and $`g` is cellular.
* {forward}`TauCeti.singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass`,
  {forward}`TauCeti.singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass`:
  the action on the cohomology generators.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.B (the two-cell complexes used for the Hopf invariant).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Metric Set Topology Topology.RelCWComplex

namespace TauCeti

section Cellular

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 ≤ k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))

/-- {lean}`TauCeti.sphereMappingConeCompMap f g` fixes the characteristic map of a cell of
$`S^{n+1}`. -/
theorem sphereMappingConeCompMap_map_sphereMappingConeSphereCell {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m)
    (y : Fin m → ℝ)
    (hy : letI := sphereMappingConeCWComplex h hk (f.comp g)
      map m (sphereMappingConeSphereCell h hk (f.comp g) i) y ∈ sphereMappingCone (f.comp g)) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    (sphereMappingConeCompMap f g ⟨_, hy⟩ : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) =
      map m (sphereMappingConeSphereCell h hk f i) y := by
  rw [coe_sphereMappingConeCompMap_apply]
  simp only [map_sphereMappingConeSphereCell_apply, ContinuousMap.sphereCone_apply_zero]

/-- On the $`(k + 1)`-cell, {lean}`TauCeti.sphereMappingConeCompMap f g` is the cone over {lean}`g`,
read through the radial homeomorphism of the characteristic maps. -/
theorem sphereMappingConeCompMap_map_sphereMappingConeTopCell
    (x : EuclideanSpace ℝ (Fin (k + 1))) (hx : ‖x‖ ≤ 1)
    (hxC : letI := sphereMappingConeCWComplex h hk (f.comp g)
      map (k + 1) (sphereMappingConeTopCell h hk (f.comp g))
        ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph x) ∈
          sphereMappingCone (f.comp g)) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    (sphereMappingConeCompMap f g ⟨_, hxC⟩ :
        EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) =
      map (k + 1) (sphereMappingConeTopCell h hk f)
        ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph (g.sphereCone x)) := by
  simp only [map_sphereMappingConeTopCell, sphereMappingConeTopCellMap_unitBallHomeomorph]
  exact (coe_sphereMappingConeCompMap_apply f g _).trans (sphereMappingConeDiskMap_comp f g hx)

/-- *{lean}`TauCeti.sphereMappingConeCompMap f g` is cellular*: it fixes the cells of $`S^{n+1}` and
maps the open $`(k + 1)`-cell into itself. -/
theorem isCellular_sphereMappingConeCompMap :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    IsCellular (sphereMappingCone (f.comp g)) (sphereMappingCone f)
      (TopCat.ofHom (sphereMappingConeCompMap f g)) := by
  let _ := sphereCWComplex h
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  rintro m ⟨p, hpC⟩ hp
  obtain ⟨l, hl, j, y, hy, rfl⟩ := CWComplex.mem_skeletonLT_iff.1 hp
  -- the point of the subtype is the ambient point
  change ((sphereMappingConeCompMap f g ⟨_, hpC⟩ : sphereMappingCone f) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin (k + 1))) ∈ skeletonLT _ (m : ℕ∞)
  refine CWComplex.mem_skeletonLT_iff.2 ⟨l, hl, ?_⟩
  by_cases hlk : l = k + 1
  · subst hlk
    obtain rfl := eq_sphereMappingConeTopCell h hk (f.comp g) j
    obtain ⟨x, rfl⟩ := (EuclideanSpace.equiv (Fin (k + 1)) ℝ).unitBallHomeomorph.surjective y
    have hx : ‖x‖ < 1 := (EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_lt_one_iff.1
      (mem_ball_zero_iff.1 hy)
    refine ⟨sphereMappingConeTopCell h hk f, _, mem_ball_zero_iff.2
      ((EuclideanSpace.equiv _ ℝ).norm_unitBallHomeomorph_lt_one_iff.2 (by simpa using hx)),
      (sphereMappingConeCompMap_map_sphereMappingConeTopCell h hk f g x hx.le hpC).symm⟩
  · obtain ⟨i, rfl⟩ := exists_sphereMappingConeSphereCell_eq h hk (f.comp g) hlk j
    exact ⟨sphereMappingConeSphereCell h hk f i, y, hy,
      (sphereMappingConeCompMap_map_sphereMappingConeSphereCell h hk f g i y hpC).symm⟩

/-- On the $`(k + 1)`-cell, {lean}`TauCeti.sphereMappingConeCompMap f g` carries the characteristic
pair map of the cell in $`S^{n+1} \cup_{f \circ g} D^{k+1}` to the cone over {lean}`g` followed by
the characteristic pair map of the cell in $`S^{n+1} \cup_f D^{k+1}`. -/
theorem characteristicCellPairMap_comp_skeletonPairMap_sphereMappingConeCompMap_top :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    characteristicCellPairMap (sphereMappingCone (f.comp g))
        (sphereMappingConeTopCell h hk (f.comp g)) ≫
      skeletonPairMap _ _ (isCellular_sphereMappingConeCompMap h hk f g) (k + 1) =
    diskBoundaryPairSphereCone g ≫
      characteristicCellPairMap (sphereMappingCone f) (sphereMappingConeTopCell h hk f) := by
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ Subtype.ext ?_)
  rw [coe_characteristicCellPairMap_comp_skeletonPairMap_fst_apply]
  -- the pair component of the characteristic map is stated on `TopCat.disk`, so use it as a term
  refine .trans ?_ (coe_characteristicCellPairMap_fst_apply _ (sphereMappingConeTopCell h hk f)
    (TopPair.Hom.fst (diskBoundaryPairSphereCone g) x)).symm
  rw [coe_diskBoundaryPairSphereCone_fst_apply_down, TopCat.ofHom_apply,
    coe_sphereMappingConeCompMap_apply, coe_characteristicCellMapIn_apply,
    characteristicCellMap_apply]
  simp only [map_sphereMappingConeTopCell, sphereMappingConeTopCellMap_unitBallHomeomorph]
  exact sphereMappingConeDiskMap_comp f g (mem_closedBall_zero_iff.1 x.down.property)

variable (R : Type) [Ring R]

/-- On cellular chains, {lean}`TauCeti.sphereMappingConeCompMap f g` fixes the basis vector of a
cell of $`S^{n+1}`. -/
theorem cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeSphereCell {m : ℕ}
    (i : letI := sphereCWComplex h; cell (sphere (0 : EuclideanSpace ℝ ι) 1) m) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    cellularChainGroupMap _ _ (isCellular_sphereMappingConeCompMap h hk f g) (ModuleCat.of R R) m
        (cellularChainBasis _ R m (sphereMappingConeSphereCell h hk (f.comp g) i)) =
      cellularChainBasis _ R m (sphereMappingConeSphereCell h hk f i) := by
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  exact cellularChainGroupMap_cellularChainBasis _ _
    (isCellular_sphereMappingConeCompMap h hk f g) R
    fun y _ hy ↦ sphereMappingConeCompMap_map_sphereMappingConeSphereCell h hk f g i y hy

/-- On cellular chains, {lean}`TauCeti.sphereMappingConeCompMap f g` multiplies the basis vector of
the $`(k + 1)`-cell by the degree of {lean}`g`. -/
theorem cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeTopCell {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = a • 𝟙 _) :
    letI := sphereMappingConeCWComplex h hk (f.comp g)
    letI := sphereMappingConeCWComplex h hk f
    cellularChainGroupMap _ _ (isCellular_sphereMappingConeCompMap h hk f g) (ModuleCat.of R R)
        (k + 1) (cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk (f.comp g))) =
      a • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk f) := by
  let _ := sphereMappingConeCWComplex h hk (f.comp g)
  let _ := sphereMappingConeCWComplex h hk f
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact cellularChainGroupMap_cellularChainBasis_of_comp_eq _ _ _ R _
    (singularHomologyMap_diskBoundaryPairSphereCone _ g hg)
    (characteristicCellPairMap_comp_skeletonPairMap_sphereMappingConeCompMap_top h hk f g)

end Cellular

section Homology

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
  (R : Type) [Ring R]

/-- *{lean}`TauCeti.sphereMappingConeCompMap f g` preserves the homology class of the
$`(n + 1)`-cell*: it sends the class corresponding to {lean}`r` in
$`H_{n+1}(S^{n+1} \cup_{f \circ g} D^{k+1}; R) \cong R` to the class corresponding to {lean}`r` in
$`H_{n+1}(S^{n+1} \cup_f D^{k+1}; R) \cong R`. -/
theorem map_sphereMappingConeCompMap_sphereMappingConeSingularHomologySphereLinearEquiv_symm
    (r : R) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeCompMap f g))
        ((sphereMappingConeSingularHomologySphereLinearEquiv h R hk (f.comp g)).symm r) =
      (sphereMappingConeSingularHomologySphereLinearEquiv h R hk f).symm r := by
  let _ := sphereMappingConeCWComplex h hk.le (f.comp g)
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le (f.comp g)
  have := finite_sphereMappingConeCWComplex h hk.le f
  let c := sphereMappingConeSphereCell h hk.le (f.comp g)
    (letI := sphereCWComplex h; letI := uniqueCellSphereCWComplex h n.succ_ne_zero
      (default : cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)))
  let c' := sphereMappingConeSphereCell h hk.le f
    (letI := sphereCWComplex h; letI := uniqueCellSphereCWComplex h n.succ_ne_zero
      (default : cell (sphere (0 : EuclideanSpace ℝ ι) 1) (n + 1)))
  let K := cellularChainComplex (sphereMappingCone (f.comp g)) (ModuleCat.of R R)
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1) c)) n (by simp)
    (by rw [cellularChainComplex_sphereMappingCone_d_succ_eq_zero]; rfl)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (n + 1)).symm
    (r • cellularChainBasis _ R (n + 1) c')) n (by simp)
    (by rw [cellularChainComplex_sphereMappingCone_d_succ_eq_zero]; rfl)
  rw [sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply h R hk (f.comp g) r c z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _),
    sphereMappingConeSingularHomologySphereLinearEquiv_symm_apply h R hk f r c' z'
      (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  refine singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _
    (isCellular_sphereMappingConeCompMap h hk.le f g) R (n + 1) z
    (K.iCycles_moduleCatCyclesMk _ _ _ _ _) z' ?_
  rw [K'.iCycles_moduleCatCyclesMk,
    ← cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeSphereCell h hk.le f g R,
    ← map_smul]

/-- *{lean}`TauCeti.sphereMappingConeCompMap f g` multiplies the homology class of the
$`(k + 1)`-cell by the degree of {lean}`g`*: it sends the class corresponding to {lean}`r` in
$`H_{k+1}(S^{n+1} \cup_{f \circ g} D^{k+1}; R) \cong R` to the class corresponding to $`a \cdot r`
in $`H_{k+1}(S^{n+1} \cup_f D^{k+1}; R) \cong R`, when {lean}`g` has degree {lean}`a`. -/
theorem map_sphereMappingConeCompMap_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm
    {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = a • 𝟙 _) (r : R) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj
        (ModuleCat.of R R)).map (TopCat.ofHom (sphereMappingConeCompMap f g))
        ((sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk (f.comp g)).symm r) =
      (sphereMappingConeSingularHomologyTopCellLinearEquiv h R hk f).symm (a • r) := by
  let _ := sphereMappingConeCWComplex h hk.le (f.comp g)
  let _ := sphereMappingConeCWComplex h hk.le f
  have := finite_sphereMappingConeCWComplex h hk.le (f.comp g)
  have := finite_sphereMappingConeCWComplex h hk.le f
  let K := cellularChainComplex (sphereMappingCone (f.comp g)) (ModuleCat.of R R)
  let K' := cellularChainComplex (sphereMappingCone f) (ModuleCat.of R R)
  let z := K.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    (r • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le (f.comp g)))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  let z' := K'.moduleCatCyclesMk (eqToHom (cellularChainComplex_X _ (ModuleCat.of R R) (k + 1)).symm
    ((a • r) • cellularChainBasis _ R (k + 1) (sphereMappingConeTopCell h hk.le f))) k
    (by simp) (by rw [cellularChainComplex_sphereMappingCone_d_top_eq_zero h R hk]; rfl)
  rw [sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk (f.comp g) r z
      (K.iCycles_moduleCatCyclesMk _ _ _ _ _),
    sphereMappingConeSingularHomologyTopCellLinearEquiv_symm_apply h R hk f (a • r) z'
      (K'.iCycles_moduleCatCyclesMk _ _ _ _ _)]
  refine singularHomologyMap_cellularSingularHomologyIsoOfCWComplex_hom_homologyπ _ _
    (isCellular_sphereMappingConeCompMap h hk.le f g) R (k + 1) z
    (K.iCycles_moduleCatCyclesMk _ _ _ _ _) z' ?_
  rw [K'.iCycles_moduleCatCyclesMk]
  congr 1
  rw [map_smul,
    cellularChainGroupMap_sphereMappingConeCompMap_sphereMappingConeTopCell h hk.le f g R hg,
    smul_assoc, smul_comm]

end Homology

section Cohomology

variable {ι : Type} [Fintype ι] {n k : ℕ} (h : Fintype.card ι = n + 1 + 1) (hk : n + 1 < k)
  (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, sphere (0 : EuclideanSpace ℝ ι) 1))
  (g : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
    sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1))
  (R : Type) [CommRing R]

/-- {lean}`TauCeti.sphereMappingConeCompMap f g` pulls the generator of
$`H^{n+1}(S^{n+1} \cup_f D^{k+1}; R)` back to the generator of
$`H^{n+1}(S^{n+1} \cup_{f \circ g} D^{k+1}; R)`. -/
theorem singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeSphereClass :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompMap f g)) (n + 1)
        (sphereMappingConeSphereClass h hk f R) =
      sphereMappingConeSphereClass h hk (f.comp g) R := by
  apply (sphereMappingConeSingularCohomologySphereLinearEquiv h hk (f.comp g) R
    (𝟙_ (ModuleCat.{0} R))).injective
  rw [sphereMappingConeSingularCohomologySphereLinearEquiv_sphereMappingConeSphereClass,
    sphereMappingConeSingularCohomologySphereLinearEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    map_sphereMappingConeCompMap_sphereMappingConeSingularHomologySphereLinearEquiv_symm,
    singularKronecker_sphereMappingConeSphereClass]

/-- {lean}`TauCeti.sphereMappingConeCompMap f g` pulls the generator of
$`H^{k+1}(S^{n+1} \cup_f D^{k+1}; R)` back to {lean}`a` times the generator of
$`H^{k+1}(S^{n+1} \cup_{f \circ g} D^{k+1}; R)`, when {lean}`g` has degree {lean}`a`. -/
theorem singularCohomologyMap_sphereMappingConeCompMap_sphereMappingConeTopCellClass {a : ℤ}
    (hg : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R) k).obj
      (ModuleCat.of R R)).map (TopCat.ofHom g) = a • 𝟙 _) :
    TopCat.singularCohomologyMap (TopCat.ofHom (sphereMappingConeCompMap f g)) (k + 1)
        (sphereMappingConeTopCellClass h hk f R) =
      a • sphereMappingConeTopCellClass h hk (f.comp g) R := by
  apply (sphereMappingConeSingularCohomologyTopCellLinearEquiv h hk (f.comp g) R
    (𝟙_ (ModuleCat.{0} R))).injective
  rw [map_zsmul,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_sphereMappingConeTopCellClass,
    sphereMappingConeSingularCohomologyTopCellLinearEquiv_apply,
    TopCat.singularKronecker_naturality, ConcreteCategory.comp_apply,
    map_sphereMappingConeCompMap_sphereMappingConeSingularHomologyTopCellLinearEquiv_symm h hk f g
      R hg,
    map_zsmul, map_zsmul, singularKronecker_sphereMappingConeTopCellClass]

end Cohomology

end TauCeti
