/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AB
public import TauCeti.AlgebraicTopology.Singular.Additivity
public import TauCeti.AlgebraicTopology.Singular.Fibration.Cells
public import TauCeti.AlgebraicTopology.Singular.Fibration.Disk
public import TauCeti.Topology.MetricSpace.Pseudo.ULift
import scripts.DocRoles

set_option doc.verso true

/-!
# The skeletal filtration of a Serre fibration and the fibres over the cells

Let $`p : E \longrightarrow B` be a Serre fibration and $`C \subseteq B` a relative CW complex with
skeleta $`X^n = \operatorname{skeletonLT}(C, n + 1)`. The relative homology of consecutive stages of
the filtration $`E_n = p^{-1}(X^n)` is the direct sum, over the $`n`-cells $`j`, of the homology of
the fibre $`F_j = p^{-1}(\chi_j(0))` over the centre of the cell, shifted by $`n`:

$`H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \cong \bigoplus_j H_q(F_j; R)`

({forward}`TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma`). These are the terms of the
first page of the spectral sequence of the filtration; for the identity fibration they are the
cellular chain groups.

The computation has three steps.

* {name}`TauCeti.TopCat.preimageSkeletonPairSingularHomologyIso` identifies the left side with the
  relative homology of the pullback $`(P, \partial P)` of $`p` to the disjoint union of the disks of
  the $`n`-cells, relative to its part over their boundary spheres.
* That pair is the coproduct in {name}`TopPair` of the pullbacks $`(P_j, \partial P_j)` of $`p`
  along the characteristic maps of the single cells
  ({forward}`TauCeti.TopCat.isColimitCofanCellDiskPullbackPairι`), and relative singular homology is
  additive ({name}`TopPair.isColimitCofanSingularHomologyOfIsColimit`).
* Each $`P_j \longrightarrow D^n` is a Serre fibration over a disk, so
  $`H_{q+n}(P_j, \partial P_j) \cong H_q(F_j)`
  ({name}`TauCeti.TopCat.singularHomologyPreimageSphereIso`), and the fibre of $`P_j` over the
  centre of the disk is the fibre $`F_j` of $`p`
  ({forward}`TauCeti.TopCat.cellDiskPullbackFiberHomeomorph`).

The disks of the single cells are lifted to the universe of $`E` and $`B`, so that the pullbacks
are Serre fibrations in {forward_lean}`TopCat.{u}`.

A map $`f : E \longrightarrow E'` over $`B` between Serre fibrations induces maps between all these
objects, and the identification is natural for them: on the first page it acts on the summand of
$`j` by the map of fibres over $`\chi_j(0)`. Barraud–Damian–Humilière–Oancea identify the shriek map
of the inclusion of a point into an oriented closed $`n`-manifold, with a CW structure having a
single top cell oriented compatibly (or with coefficients in $`\mathbb{F}_2`, their Lemma 2.9), with
the composite $`H_{q+n}(E) \longrightarrow H_{q+n}(E, p^{-1}(X^{n-1})) \cong H_q(F)`. The naturality
of the skeletal identification,
{forward}`TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality`, supplies the
cell-to-fibre square used to commute that composite with maps of fibrations (their Proposition
2.12); neither the shriek map nor Proposition 2.12 itself is formalized here.

## Main definitions and results

* {forward}`TauCeti.TopCat.cellDiskPullbackPair`: the pair $`(P_j, \partial P_j)` of the pullback of
  $`p` along the characteristic map of the cell $`j`, relative to its part over the boundary sphere.
* {forward}`TauCeti.TopCat.cellDiskPullbackPairMap`: the projection
  $`(P_j, \partial P_j) \longrightarrow (p^{-1}(X^n), p^{-1}(X^{n-1}))`.
* {forward}`TauCeti.TopCat.cellULiftPairMap`: the characteristic map of the cell $`j` on the lifted
  closed ball, as a map of pairs $`(D^n, S^{n-1}) \longrightarrow (X^n, X^{n-1})`.
* {forward}`TauCeti.TopCat.isColimitCofanSingularHomologyPreimageSkeletonPair`: the maps it induces
  on relative homology exhibit $`H_k(p^{-1}(X^n), p^{-1}(X^{n-1}))` as the coproduct of the
  $`H_k(P_j, \partial P_j)`.
* {forward}`TauCeti.TopCat.cellDiskPullbackPairSingularHomologyIso`:
  $`H_{q+n}(P_j, \partial P_j) \cong H_q(F_j)`, also written as
  $`H_k(P_j, \partial P_j) \cong H_{k-n}(F_j)` for $`k \ge n`
  ({forward}`TauCeti.TopCat.cellDiskPullbackPairSingularHomologyIsoSub`).
* {forward}`TauCeti.TopCat.isZero_singularHomology_cellDiskPullbackPair`:
  $`H_k(P_j, \partial P_j) = 0` for $`k < n`.
* {forward}`TauCeti.TopCat.cellDiskPullbackPairHom`: the map
  $`(P_j, \partial P_j) \longrightarrow (P'_j, \partial P'_j)` induced by a map over $`B`, which
  commutes with the projections
  ({forward}`TauCeti.TopCat.cellDiskPullbackPairMap_comp_preimagePairMap`) and with the
  identifications $`H_{q+n}(P_j, \partial P_j) \cong H_q(F_j)`
  ({forward}`TauCeti.TopCat.cellDiskPullbackPairSingularHomologyIso_hom_naturality`).
* {forward}`TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma`:
  $`H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1})) \cong \bigoplus_j H_q(F_j)`, characterized on the summands
  by {forward}`TauCeti.TopCat.ι_preimageSkeletonPairSingularHomologyIsoSigma_inv`, and natural in
  maps over $`B`
  ({forward}`TauCeti.TopCat.preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality`).

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  Chapter II.
* A. Hatcher,
  [_Spectral Sequences in Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf),
  Chapter 1, Section 1.1 (the homology spectral sequence).
* J. McCleary, _A User's Guide to Spectral Sequences_, 2nd ed., Section 5.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.4, Lemma 2.9 and Proposition 2.12.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex
open Homeomorph (uliftClosedBall coe_uliftClosedBall_apply)

namespace TauCeti

namespace TopCat

section CellDisk

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {C D : Set B} [RelCWComplex C D]

variable (C) in
/-- The characteristic map of the {lean}`n`-cell {lean}`j` on the closed unit ball of
$`\mathbb{R}^n`, with the ball lifted to the universe of {lean}`B`. -/
def cellULiftMap (n : ℕ) (j : cell C n) :
    _root_.TopCat.of (closedBall (0 : ULift.{u} (Fin n → ℝ)) 1) ⟶ B :=
  _root_.TopCat.ofHom ⟨fun x ↦ map n j (uliftClosedBall 0 1 x : Fin n → ℝ),
    (continuousOn n j).comp_continuous
      (continuous_subtypeVal.comp (uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).continuous)
      fun x ↦ (uliftClosedBall 0 1 x).property⟩

@[simp]
lemma cellULiftMap_apply (n : ℕ) (j : cell C n) (x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1) :
    cellULiftMap C n j x = map n j (x : ULift.{u} (Fin n → ℝ)).down :=
  congrArg (map n j) (coe_uliftClosedBall_apply 0 1 x)

/-- The characteristic map of a $`0`-cell is constant at the centre of the cell. -/
lemma cellULiftMap_zero_apply (k : cell C 0) (x : closedBall (0 : ULift.{u} (Fin 0 → ℝ)) 1) :
    cellULiftMap C 0 k x = map 0 k 0 := by
  rw [cellULiftMap_apply]
  exact congrArg (map 0 k) (Subsingleton.elim _ _)

/-- The characteristic map of a $`1`-cell {lean}`j` sends {lean}`closedBallOnePoint c hc` to
$`\chi_j(c)`. -/
lemma cellULiftMap_closedBallOnePoint (j : cell C 1) (c : ℝ) (hc : |c| ≤ 1) :
    cellULiftMap C 1 j (closedBallOnePoint c hc) = map 1 j (fun _ ↦ c) := by
  rw [cellULiftMap_apply, closedBallOnePoint_down]

variable (p C) in
/-- The pair $`(P_j, \partial P_j)`: the pullback $`P_j` of {lean}`p` along the characteristic map
of the {lean}`n`-cell {lean}`j`, relative to its part $`\partial P_j` over the boundary sphere of
the disk. -/
abbrev cellDiskPullbackPair (n : ℕ) (j : cell C n) : TopPair.{u} :=
  TopPair.ofSubset (_root_.TopCat.pullbackFst (cellULiftMap C n j) p ⁻¹'
    {x | (x : ULift.{u} (Fin n → ℝ)) ∈ sphere 0 1})

/-- A point of the pullback $`P_j` along an {lean}`n`-cell {lean}`j` lies in the part
$`\partial P_j` over the boundary exactly when its point of the ball lies in the unit sphere. -/
lemma mem_cellDiskPullbackPair_snd_iff (n : ℕ) (j : cell C n)
    (y : {x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1 × E // cellULiftMap C n j x.1 = p x.2}) :
    y ∈ _root_.TopCat.pullbackFst (cellULiftMap C n j) p ⁻¹'
        {x | (x : ULift.{u} (Fin n → ℝ)) ∈ sphere 0 1} ↔
      (y.val.1 : ULift.{u} (Fin n → ℝ)) ∈ sphere 0 1 := by
  rw [mem_preimage, mem_ofPred_eq, _root_.TopCat.pullbackFst_apply]

/-- Over a $`0`-cell, the part $`\partial P_k` of the pullback over the boundary sphere is empty. -/
instance isEmpty_cellDiskPullbackPair_zero_snd (k : cell C 0) :
    IsEmpty (cellDiskPullbackPair p C 0 k).snd := by
  refine ⟨fun x ↦ ?_⟩
  have h := ((mem_cellDiskPullbackPair_snd_iff 0 k x.val).1 x.property)
  rw [mem_sphere_zero_iff_norm] at h
  have h0 : ‖(x.val.val.1 : ULift.{u} (Fin 0 → ℝ))‖ = 0 := by
    rw [← ULift.norm_down]
    exact norm_eq_zero.2 (Subsingleton.elim _ _)
  exact zero_ne_one (h0.symm.trans h)

variable (p C) in
/-- The inclusion $`P_j \longrightarrow P` of the pullback of {lean}`p` along the characteristic map
of {lean}`j` into the pullback of {lean}`p` to the disks of all {lean}`n`-cells. -/
private def cellDiskPullbackι (n : ℕ) (j : cell C n) :
    (cellDiskPullbackPair p C n j).fst ⟶ cellPullback p C n :=
  _root_.TopCat.ofHom ⟨fun x ↦ ⟨(⟨j, uliftClosedBall 0 1 x.val.1⟩, x.val.2),
      (sigmaCellMap_apply C n _).trans x.property⟩,
    (((continuous_sigmaMk (σ := fun _ : cell C n ↦ closedBall (0 : Fin n → ℝ) 1)).comp
      ((uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).continuous.comp
        (continuous_fst.comp continuous_subtypeVal))).prodMk
        (continuous_snd.comp continuous_subtypeVal)).subtype_mk _⟩

@[simp]
private lemma coe_cellDiskPullbackι_apply (n : ℕ) (j : cell C n)
    (x : (cellDiskPullbackPair p C n j).fst) :
    (cellDiskPullbackι p C n j x).val = (⟨j, uliftClosedBall 0 1 x.val.1⟩, x.val.2) :=
  (rfl)

variable (p C) in
/-- The inclusion $`(P_j, \partial P_j) \longrightarrow (P, \partial P)` of the pullback of
{lean}`p` along the characteristic map of {lean}`j` into the pullback of {lean}`p` to the disks of
all {lean}`n`-cells, as a map of pairs. -/
def cellDiskPullbackPairι (n : ℕ) (j : cell C n) :
    cellDiskPullbackPair p C n j ⟶ cellPullbackPair p C n :=
  TopPair.ofSubsetMap (cellDiskPullbackι p C n j) fun x hx ↦ by
    rw [mem_ofPred_eq, coe_cellDiskPullbackι_apply, coe_uliftClosedBall_apply, ULift.norm_down]
    exact mem_sphere_zero_iff_norm.1 ((mem_cellDiskPullbackPair_snd_iff n j x).1 hx)

private lemma cellDiskPullbackPairι_fst_apply (n : ℕ) (j : cell C n)
    (x : (cellDiskPullbackPair p C n j).fst) :
    TopPair.Hom.fst (cellDiskPullbackPairι p C n j) x = cellDiskPullbackι p C n j x :=
  TopPair.ofSubsetMap_fst_apply _ _ x

/-- The inclusion of $`P_j` lands over the disk of {lean}`j`. -/
@[simp]
lemma cellDiskPullbackPairι_fst_apply_fst_fst (n : ℕ) (j : cell C n)
    (x : (cellDiskPullbackPair p C n j).fst) :
    (TopPair.Hom.fst (cellDiskPullbackPairι p C n j) x).val.1.1 = j := by
  rw [cellDiskPullbackPairι_fst_apply, coe_cellDiskPullbackι_apply]

/-- The inclusion of $`P_j` keeps the point of the disk. -/
@[simp]
lemma coe_cellDiskPullbackPairι_fst_apply_fst_snd (n : ℕ) (j : cell C n)
    (x : (cellDiskPullbackPair p C n j).fst) :
    ((TopPair.Hom.fst (cellDiskPullbackPairι p C n j) x).val.1.2 : Fin n → ℝ) =
      (x.val.1 : ULift.{u} (Fin n → ℝ)).down := by
  rw [cellDiskPullbackPairι_fst_apply, coe_cellDiskPullbackι_apply, coe_uliftClosedBall_apply]

/-- The inclusion of $`P_j` keeps the point of the total space. -/
@[simp]
lemma cellDiskPullbackPairι_fst_apply_snd (n : ℕ) (j : cell C n)
    (x : (cellDiskPullbackPair p C n j).fst) :
    (TopPair.Hom.fst (cellDiskPullbackPairι p C n j) x).val.2 = x.val.2 := by
  rw [cellDiskPullbackPairι_fst_apply, coe_cellDiskPullbackι_apply]

/-- The point of $`P_j` over the point of the disk of {lean}`j` that a point of $`P` over that disk
lies over. -/
private lemma cellULiftMap_uliftClosedBall_symm (n : ℕ) (j : cell C n)
    (b : closedBall (0 : Fin n → ℝ) 1) (e : E) (h : sigmaCellMap C n ⟨j, b⟩ = p e) :
    cellULiftMap C n j ((uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).symm b) = p e := by
  rw [← h, sigmaCellMap_apply, cellULiftMap_apply, ← coe_uliftClosedBall_apply,
    Homeomorph.apply_symm_apply]

/-- $`P_j \longrightarrow P` is an open embedding onto the part of $`P` over the disk of {lean}`j`.
-/
private lemma isOpenEmbedding_cellDiskPullbackι (n : ℕ) (j : cell C n) :
    IsOpenEmbedding (cellDiskPullbackι p C n j) := by
  have hφ : IsEmbedding (Prod.map (fun b ↦ (⟨j, uliftClosedBall 0 1 b⟩ :
      Σ _ : cell C n, closedBall (0 : Fin n → ℝ) 1)) (id : E → E)) :=
    (((IsOpenEmbedding.sigmaMk (σ := fun _ : cell C n ↦ closedBall (0 : Fin n → ℝ) 1)
      (i := j)).comp (uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).isOpenEmbedding).prodMap
        IsOpenEmbedding.id).isEmbedding
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 (hφ.comp IsEmbedding.subtypeVal), ?_⟩
  -- The range is the part of `P` over the disk of `j`.
  have : range (cellDiskPullbackι p C n j) =
      (fun y : cellPullback p C n ↦ y.val.1) ⁻¹' range (Sigma.mk j) := by
    ext ⟨⟨⟨k, b⟩, e⟩, h⟩
    constructor
    · rintro ⟨x, hx⟩
      rw [Subtype.ext_iff, coe_cellDiskPullbackι_apply] at hx
      exact ⟨_, congrArg Prod.fst hx⟩
    · rintro ⟨b', hb'⟩
      obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 hb'
      obtain rfl := eq_of_heq hb
      exact ⟨⟨((uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).symm b', e),
        cellULiftMap_uliftClosedBall_symm n j b' e h⟩, Subtype.ext <|
          (coe_cellDiskPullbackι_apply n j _).trans (by rw [Homeomorph.apply_symm_apply])⟩
  rw [this]
  exact isOpen_range_sigmaMk.preimage (continuous_fst.comp continuous_subtypeVal)

/-- The disjoint union of the $`P_j` maps homeomorphically onto $`P`. -/
private lemma isHomeomorph_sigmaCellDiskPullbackι (n : ℕ) :
    IsHomeomorph fun x : Σ j : cell C n, (cellDiskPullbackPair p C n j).fst ↦
      cellDiskPullbackι p C n x.1 x.2 := by
  refine ⟨continuous_sigma fun j ↦ (cellDiskPullbackι p C n j).hom.continuous,
    isOpenMap_sigma.2 fun j ↦ (isOpenEmbedding_cellDiskPullbackι n j).isOpenMap, ?_⟩
  -- The inverse reads off the cell from the first coordinate.
  refine Function.bijective_iff_has_inverse.2
    ⟨fun y ↦ ⟨y.val.1.1, ⟨((uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).symm y.val.1.2, y.val.2),
      cellULiftMap_uliftClosedBall_symm n _ _ _ y.property⟩⟩, fun x ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨j, ⟨⟨b, e⟩, h⟩⟩ := x
    exact Sigma.ext rfl <| heq_of_eq <| Subtype.ext <|
      Prod.ext ((uliftClosedBall (0 : ULift.{u} (Fin n → ℝ)) 1).symm_apply_apply b) rfl
  · obtain ⟨⟨⟨j, b⟩, e⟩, h⟩ := y
    exact Subtype.ext <|
      (coe_cellDiskPullbackι_apply n j _).trans (by rw [Homeomorph.apply_symm_apply])

variable (p C) in
/-- *The pullback to the disks of the {lean}`n`-cells is the disjoint union of the pullbacks to the
single cells.* The inclusions $`(P_j, \partial P_j) \longrightarrow (P, \partial P)` exhibit
$`(P, \partial P)` as the coproduct of the pairs $`(P_j, \partial P_j)` in {name}`TopPair`. -/
def isColimitCofanCellDiskPullbackPairι (n : ℕ) :
    IsColimit (Cofan.mk (cellPullbackPair p C n) (cellDiskPullbackPairι p C n)) :=
  TopPair.isColimitCofanOfIsHomeomorph _ (by
    simp only [cellDiskPullbackPairι_fst_apply]
    exact isHomeomorph_sigmaCellDiskPullbackι n) fun y ↦ by
    -- A point over a boundary sphere comes from the pullback to its cell, over the sphere.
    obtain ⟨x, hx⟩ := (isHomeomorph_sigmaCellDiskPullbackι (p := p) n).bijective.2 y.val
    have hy : ‖(y.val.val.1.2 : Fin n → ℝ)‖ = 1 := y.property
    rw [← hx, coe_cellDiskPullbackι_apply, coe_uliftClosedBall_apply] at hy
    -- Membership in `∂Pⱼ` is membership of the point of the disk in the sphere.
    exact ⟨x.1, ⟨x.2, (by simpa using hy : (x.2.val.1 : ULift.{u} (Fin n → ℝ)) ∈ sphere 0 1)⟩,
      (cellDiskPullbackPairι_fst_apply n x.1 x.2).trans hx⟩

variable (p C) in
/-- The fibre of $`P_j \longrightarrow D^n` over the centre of the disk is the fibre of {lean}`p`
over the centre $`\chi_j(0)` of the cell. -/
def cellDiskPullbackFiberHomeomorph (n : ℕ) (j : cell C n) :
    (_root_.TopCat.pullbackFst (cellULiftMap C n j) p ⁻¹'
        {x | (x : ULift.{u} (Fin n → ℝ)) = 0} : Set (cellDiskPullbackPair p C n j).fst) ≃ₜ
      (p ⁻¹' {map n j 0} : Set E) where
  toFun x := ⟨x.val.val.2, by
    have hx : (x.val.val.1 : ULift.{u} (Fin n → ℝ)) = 0 := x.property
    rw [mem_preimage, mem_singleton_iff, ← x.val.property, cellULiftMap_apply, hx, ULift.zero_down]⟩
  invFun e := ⟨⟨(⟨0, mem_closedBall_self zero_le_one⟩, e.val), by
    rw [cellULiftMap_apply, ULift.zero_down]
    exact e.property.symm⟩, rfl⟩
  left_inv x := by
    obtain ⟨⟨⟨⟨b, hb⟩, e⟩, h⟩, hx⟩ := x
    have hb0 : b = 0 := hx
    subst hb0
    rfl
  right_inv e := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The identification of the fibres keeps the point of the total space. -/
lemma coe_cellDiskPullbackFiberHomeomorph_apply (n : ℕ) (j : cell C n)
    (x : (_root_.TopCat.pullbackFst (cellULiftMap C n j) p ⁻¹'
        {x | (x : ULift.{u} (Fin n → ℝ)) = 0} : Set (cellDiskPullbackPair p C n j).fst)) :
    (cellDiskPullbackFiberHomeomorph p C n j x : E) = x.val.val.2 :=
  (rfl)

/-- The inverse identification of the fibres puts a point of the fibre of {lean}`p` over the centre
of the disk. -/
lemma coe_cellDiskPullbackFiberHomeomorph_symm_apply (n : ℕ) (j : cell C n)
    (e : (p ⁻¹' {map n j 0} : Set E)) :
    ((cellDiskPullbackFiberHomeomorph p C n j).symm e).val.val =
      (⟨0, mem_closedBall_self zero_le_one⟩, e.val) :=
  (rfl)

section Naturality

variable {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'} (hf : f ≫ p' = p)

/-- The map of pairs $`(P_j, \partial P_j) \longrightarrow (P'_j, \partial P'_j)` of the pullbacks
along the characteristic map of the {lean}`n`-cell {lean}`j` induced by a map {lean}`f` over
{lean}`B`, that is with $`f \gg p' = p`. -/
def cellDiskPullbackPairHom (n : ℕ) (j : cell C n) :
    cellDiskPullbackPair p C n j ⟶ cellDiskPullbackPair p' C n j :=
  TopPair.ofSubsetMap (_root_.TopCat.pullbackMapOfCompEq (cellULiftMap C n j) hf)
    (TopCat.Hom.mapsTo_preimage_of_comp_eq _
      (_root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (cellULiftMap C n j) hf) _)

@[simp]
lemma cellDiskPullbackPairHom_fst (n : ℕ) (j : cell C n) :
    TopPair.Hom.fst (cellDiskPullbackPairHom hf n j) =
      _root_.TopCat.pullbackMapOfCompEq (cellULiftMap C n j) hf :=
  TopPair.ofSubsetMap_fst _ _

@[simp]
lemma cellDiskPullbackPairHom_id (hid : 𝟙 E ≫ p = p) (n : ℕ) (j : cell C n) :
    cellDiskPullbackPairHom hid n j = 𝟙 _ :=
  TopPair.hom_ext_of_fst _ (by
    rw [cellDiskPullbackPairHom_fst, _root_.TopCat.pullbackMapOfCompEq_id]
    rfl)

/-- The maps of pairs induced by maps over {lean}`B` compose. It is stated in this direction so that
{tactic}`simp` can use it: the middle map {lean}`p'` cannot be recovered from the composite. -/
@[reassoc (attr := simp)]
lemma cellDiskPullbackPairHom_comp_cellDiskPullbackPairHom {E'' : _root_.TopCat.{u}}
    {p'' : E'' ⟶ B} {f' : E' ⟶ E''} (hf' : f' ≫ p'' = p') (n : ℕ) (j : cell C n) :
    cellDiskPullbackPairHom hf n j ≫ cellDiskPullbackPairHom hf' n j =
      cellDiskPullbackPairHom (f := f ≫ f') (by rw [Category.assoc, hf', hf]) n j :=
  TopPair.hom_ext_of_fst _ (by
    rw [TopPair.Hom.fst_comp, cellDiskPullbackPairHom_fst, cellDiskPullbackPairHom_fst,
      cellDiskPullbackPairHom_fst]
    exact _root_.TopCat.pullbackMapOfCompEq_comp_pullbackMapOfCompEq _ hf hf')

end Naturality

variable (hp : serreFibrations p) (R : Type u) [Ring R]
include hp

/-- *The homology of the pullback of a Serre fibration along the characteristic map of a cell,
relative to its part over the boundary sphere, is the homology of the fibre over the centre of the
cell, shifted by the dimension:* $`H_{q+n}(P_j, \partial P_j; R) \cong H_q(p^{-1}(\chi_j(0)); R)`.
-/
def cellDiskPullbackPairSingularHomologyIso (n q : ℕ) (j : cell C n) :
    (cellDiskPullbackPair p C n j).singularHomology (ModuleCat.of R R) (q + n) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (p ⁻¹' {map n j 0} : Set E)) :=
  singularHomologyPreimageSphereIso (ModuleCat.of R R)
      (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j)) q (q + n) (by simp) ≪≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
      (ModuleCat.of R R)).mapIso
      (_root_.TopCat.isoOfHomeo (cellDiskPullbackFiberHomeomorph p C n j))

/-- The relative homology of the pullback over an {lean}`m`-cell in degree $`k \ge m` is the
homology of the fibre over the centre of the cell in degree $`k - m`. -/
def cellDiskPullbackPairSingularHomologyIsoSub {m k : ℕ} (j : cell C m) (hmk : m ≤ k) :
    (cellDiskPullbackPair p C m j).singularHomology (ModuleCat.of R R) k ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) (k - m)).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (p ⁻¹' {map m j 0} : Set E)) :=
  eqToIso (congrArg ((cellDiskPullbackPair p C m j).singularHomology (ModuleCat.of R R))
      (Nat.sub_add_cancel hmk).symm) ≪≫
    cellDiskPullbackPairSingularHomologyIso hp R m (k - m) j

/-- *The pullback over an {lean}`m`-cell has no relative homology below degree {lean}`m`.* -/
theorem isZero_singularHomology_cellDiskPullbackPair (M : ModuleCat.{u} R) {m k : ℕ}
    (j : cell C m) (hk : k < m) : IsZero ((cellDiskPullbackPair p C m j).singularHomology M k) :=
  isZero_singularHomology_preimage_sphere M
    (mem_serreFibrations_pullbackFst hp (cellULiftMap C m j)) (by simpa using hk)

variable {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'} in
/-- The identifications $`H_{q+n}(P_j, \partial P_j) \cong H_q(F_j)` are natural in maps {lean}`f`
over {lean}`B`: through them, the map induced by {lean}`f` on $`H_{q+n}(P_j, \partial P_j)` is the
map induced on $`H_q` by any map {lean}`g` of the fibres over the centre of the cell that agrees
with {lean}`f`. -/
@[reassoc]
lemma cellDiskPullbackPairSingularHomologyIso_hom_naturality (hp' : serreFibrations p')
    (hf : f ≫ p' = p) (n q : ℕ) (j : cell C n)
    (g : _root_.TopCat.of (p ⁻¹' {map n j 0} : Set E) ⟶
      _root_.TopCat.of (p' ⁻¹' {map n j 0} : Set E'))
    (hg : ∀ x, (g x : E') = f x) :
    TopPair.singularHomologyMap (cellDiskPullbackPairHom hf n j) (ModuleCat.of R R) (q + n) ≫
        (cellDiskPullbackPairSingularHomologyIso hp' R n q j).hom =
      (cellDiskPullbackPairSingularHomologyIso hp R n q j).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
          (ModuleCat.of R R)).map g := by
  have hfP := _root_.TopCat.pullbackMapOfCompEq_comp_pullbackFst (cellULiftMap C n j) hf
  -- The map of the fibres of the pullbacks over the centre of the disk.
  let g₀ := TopCat.Hom.preimageMap _ hfP {x | (x : ULift.{u} (Fin n → ℝ)) = 0}
  have nat := singularHomologyPreimageSphereIso_hom_naturality (ModuleCat.of R R)
    (mem_serreFibrations_pullbackFst hp (cellULiftMap C n j))
    (mem_serreFibrations_pullbackFst hp' (cellULiftMap C n j)) hfP g₀
    (TopCat.Hom.coe_preimageMap_apply _ hfP _) q (q + n) (by simp)
  -- Through the identifications of the fibres over the centres, `g₀` is `g`.
  have hg₀ : g₀ ≫ (_root_.TopCat.isoOfHomeo (cellDiskPullbackFiberHomeomorph p' C n j)).hom =
      (_root_.TopCat.isoOfHomeo (cellDiskPullbackFiberHomeomorph p C n j)).hom ≫ g := by
    ext x
    -- Both sides send `x` to `f x.1.1.2`.
    calc (cellDiskPullbackFiberHomeomorph p' C n j (g₀ x) : E') = (g₀ x).val.val.2 :=
          coe_cellDiskPullbackFiberHomeomorph_apply n j (g₀ x)
      _ = f x.val.val.2 := by
          rw [TopCat.Hom.coe_preimageMap_apply, _root_.TopCat.coe_pullbackMapOfCompEq_apply]
      _ = f (cellDiskPullbackFiberHomeomorph p C n j x) :=
          congrArg f (coe_cellDiskPullbackFiberHomeomorph_apply n j x).symm
      _ = g (cellDiskPullbackFiberHomeomorph p C n j x) := (hg _).symm
  rw [cellDiskPullbackPairSingularHomologyIso, cellDiskPullbackPairSingularHomologyIso,
    Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom, cellDiskPullbackPairHom,
    reassoc_of% nat, ← Functor.map_comp, hg₀, Functor.map_comp, Category.assoc]

end CellDisk

section Homology

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] {C D : Set B} [RelCWComplex C D]

/-- The characteristic map of an {lean}`n`-cell on the lifted closed ball lands in $`X^n`. -/
lemma cellULiftMap_mem_skeletonLT_succ {n : ℕ} (j : cell C n)
    (x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1) :
    cellULiftMap C n j x ∈ skeletonLT C ((n + 1 : ℕ) : ℕ∞) := by
  rw [cellULiftMap_apply]
  exact map_mem_skeletonLT_succ j
    (by rw [ULift.norm_down]; exact mem_closedBall_zero_iff.1 x.property)

/-- The characteristic map of an {lean}`n`-cell on the lifted closed ball sends the boundary sphere
to $`X^{n-1}`. -/
lemma cellULiftMap_mem_skeletonLT {n : ℕ} (j : cell C n)
    {x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1}
    (hx : (x : ULift.{u} (Fin n → ℝ)) ∈ sphere (0 : ULift.{u} (Fin n → ℝ)) 1) :
    cellULiftMap C n j x ∈ skeletonLT C (n : ℕ∞) := by
  rw [cellULiftMap_apply]
  exact map_mem_skeletonLT_of_norm_eq_one j
    (by rw [ULift.norm_down]; exact mem_sphere_zero_iff_norm.1 hx)

omit [T2Space B] in
/-- The characteristic map of an {lean}`m`-cell on the lifted closed ball sends the boundary sphere
into the frontier of the cell. -/
lemma cellULiftMap_mem_cellFrontier {m : ℕ} (j : cell C m)
    {x : closedBall (0 : ULift.{u} (Fin m → ℝ)) 1}
    (hx : (x : ULift.{u} (Fin m → ℝ)) ∈ sphere (0 : ULift.{u} (Fin m → ℝ)) 1) :
    cellULiftMap C m j x ∈ cellFrontier m j := by
  rw [cellULiftMap_apply]
  refine mem_image_of_mem _ ?_
  rw [mem_sphere_zero_iff_norm, ULift.norm_down]
  exact mem_sphere_zero_iff_norm.1 hx

/-- A point of the pullback over an {lean}`m`-cell lies over $`X^{n-1}` for every $`n > m`. -/
lemma cellDiskPullback_mem_preimage_skeletonLT {m n : ℕ} (hmn : m < n) (j : cell C m)
    (x : (cellDiskPullbackPair p C m j).fst) :
    x.val.snd ∈ p ⁻¹' (skeletonLT C (n : ℕ∞) : Set B) := by
  rw [mem_preimage, ← x.property]
  exact skeletonLT_mono (by exact_mod_cast hmn) (cellULiftMap_mem_skeletonLT_succ j x.val.fst)

variable (C) in
/-- The characteristic map of the {lean}`n`-cell {lean}`j` on the lifted closed ball, as a map of
pairs $`(D^n, S^{n-1}) \longrightarrow (X^n, X^{n-1})`. The boundary sphere is written as its
preimage under the identity of the ball, the form of the base pair in
{name (scope := "TauCeti.AlgebraicTopology.Singular.Fibration.FiberComponents.Disk")}`TauCeti.TopCat.serreDiskFiberClassMap`;
the source pair is the closed unit ball of the sup norm on {lean}`ULift (Fin n → ℝ)`, relative to
its unit sphere, in the same form. -/
-- The body is exposed so that its ambient map, read in `B`, is `TauCeti.TopCat.cellULiftMap`:
-- local systems pulled back along the two agree definitionally.
@[expose] def cellULiftPairMap (n : ℕ) (j : cell C n) :
    TopPair.ofSubset ((𝟙 (_root_.TopCat.of (closedBall (0 : ULift.{u} (Fin n → ℝ)) 1))) ⁻¹'
      {x | (x : ULift.{u} (Fin n → ℝ)) ∈ sphere (0 : ULift.{u} (Fin n → ℝ)) 1}) ⟶
        skeletonPair C n :=
  TopPair.ofHom
    (_root_.TopCat.ofHom ⟨fun x ↦ ⟨cellULiftMap C n j x, cellULiftMap_mem_skeletonLT_succ j x⟩,
      (cellULiftMap C n j).hom.continuous.subtype_mk _⟩)
    (_root_.TopCat.ofHom
      ⟨fun x ↦ ⟨cellULiftMap C n j x.val, cellULiftMap_mem_skeletonLT j x.property⟩,
      ((cellULiftMap C n j).hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩)
    rfl

-- Not `@[simp]`: simp rewrites the preimage under the identity in the source pair to the sphere, so
-- the left-hand side is not in simp-normal form.
/-- On ambient spaces, {name}`TauCeti.TopCat.cellULiftPairMap` is the characteristic map of the cell
on the lifted closed ball. -/
lemma coe_cellULiftPairMap_fst_apply (n : ℕ) (j : cell C n)
    (x : closedBall (0 : ULift.{u} (Fin n → ℝ)) 1) :
    (ConcreteCategory.hom (Y := _root_.TopCat.of (skeletonLT C ((n + 1 : ℕ) : ℕ∞)))
      (TopPair.Hom.fst (cellULiftPairMap C n j)) x : B) = cellULiftMap C n j x :=
  (rfl)

variable (p C) in
/-- The projection $`(P_j, \partial P_j) \longrightarrow (p^{-1}(X^n), p^{-1}(X^{n-1}))` from the
pullback of {lean}`p` along the characteristic map of the {lean}`n`-cell {lean}`j` to consecutive
stages of the skeletal filtration. -/
def cellDiskPullbackPairMap (n : ℕ) (j : cell C n) :
    cellDiskPullbackPair p C n j ⟶ preimageSkeletonPair p C n :=
  cellDiskPullbackPairι p C n j ≫ cellPullbackPairMap p C n

variable (p C) in
/-- The projection from the pullback over the cell {lean}`j` factors through the pullback over the
disks of all {lean}`n`-cells. -/
lemma cellDiskPullbackPairMap_def (n : ℕ) (j : cell C n) :
    cellDiskPullbackPairMap p C n j = cellDiskPullbackPairι p C n j ≫ cellPullbackPairMap p C n :=
  (rfl)

@[simp]
lemma coe_cellDiskPullbackPairMap_fst_apply (n : ℕ) (j : cell C n)
    (x : (cellDiskPullbackPair p C n j).fst) :
    (ConcreteCategory.hom (Y := _root_.TopCat.of
      (p ⁻¹' (skeletonLT C ((n + 1 : ℕ) : ℕ∞) : Set B)))
      (TopPair.Hom.fst (cellDiskPullbackPairMap p C n j)) x).val = x.val.2 :=
  (coe_cellPullbackPairMap_fst_apply n _).trans (cellDiskPullbackPairι_fst_apply_snd n j x)

/-- The projections from the pullbacks along the characteristic maps of the cells are natural in
maps {lean}`f` over {lean}`B`: they commute with the maps of pairs
$`(p^{-1}(X^n), p^{-1}(X^{n-1})) \longrightarrow (p'^{-1}(X^n), p'^{-1}(X^{n-1}))` induced by
{lean}`f`. -/
@[reassoc]
lemma cellDiskPullbackPairMap_comp_preimagePairMap {E' : _root_.TopCat.{u}} {p' : E' ⟶ B}
    {f : E ⟶ E'} (hf : f ≫ p' = p) (n : ℕ) (j : cell C n) :
    cellDiskPullbackPairMap p C n j ≫
        TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n) =
      cellDiskPullbackPairHom hf n j ≫ cellDiskPullbackPairMap p' C n j :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.Hom.preimagePairMap_fst,
      cellDiskPullbackPairHom_fst]
    -- Both sides send a point `x` of `Pⱼ` to `f x.1.2`.
    calc ((f.preimageMap hf _ (TopPair.Hom.fst (cellDiskPullbackPairMap p C n j) x) : E'))
        = f (TopPair.Hom.fst (cellDiskPullbackPairMap p C n j) x).val :=
          f.coe_preimageMap_apply hf _ _
      _ = f x.val.2 := congrArg f (coe_cellDiskPullbackPairMap_fst_apply n j x)
      _ = (_root_.TopCat.pullbackMapOfCompEq (cellULiftMap C n j) hf x).val.2 :=
          congrArg Prod.snd (_root_.TopCat.coe_pullbackMapOfCompEq_apply _ hf x).symm
      _ = _ := (coe_cellDiskPullbackPairMap_fst_apply (p := p') n j _).symm)

variable (p) in
/-- The total space of the pullback of {lean}`p` along the characteristic map of a cell {lean}`j` of
a subcomplex {lean}`S` of {lean}`C` is that of its pullback along the characteristic map of the same
cell of {lean}`C`. -/
private def cellDiskPullbackSubcomplexHomeomorph (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) :
    (cellDiskPullbackPair p (S : Set B) k j).fst ≃ₜ (cellDiskPullbackPair p C k j.val).fst :=
  (Homeomorph.refl _).subtype fun x ↦ by
    rw [Homeomorph.refl_apply, id_eq, cellULiftMap_apply, cellULiftMap_apply,
      RelCWComplex.Subcomplex.map_def]

variable (p) in
/-- The pullback of {lean}`p` along the characteristic map of a cell {lean}`j` of a subcomplex
{lean}`S` of {lean}`C` is its pullback along the characteristic map of the same cell of {lean}`C`.
Both pairs are relative to the part over the boundary sphere of the same disk, so their second
components agree by {name}`Iff.rfl`. -/
def cellDiskPullbackPairSubcomplexIso (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) :
    cellDiskPullbackPair p (S : Set B) k j ≅ cellDiskPullbackPair p C k j.val :=
  TopPair.ofSubsetIso (cellDiskPullbackSubcomplexHomeomorph p S k j) fun _ ↦ Iff.rfl

/-- The identification of the pullbacks along a cell of {lean}`S` and along the same cell of
{lean}`C` is the identity on points. -/
@[simp]
lemma coe_cellDiskPullbackPairSubcomplexIso_hom_fst_apply (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) (x : (cellDiskPullbackPair p (S : Set B) k j).fst) :
    (TopPair.Hom.fst (cellDiskPullbackPairSubcomplexIso p S k j).hom x).val = x.val :=
  congrArg Subtype.val ((congrArg (fun f ↦ TopPair.Hom.fst f x)
    (TopPair.ofSubsetIso_hom (cellDiskPullbackSubcomplexHomeomorph p S k j) fun _ ↦ Iff.rfl)).trans
      (TopPair.ofSubsetMap_fst_apply _ _ x))

/-- The projection from the pullback of {lean}`p` along the characteristic map of a cell {lean}`j`
of a subcomplex {lean}`S` of {lean}`C`, followed by the inclusion of the preimages of the skeleta of
{lean}`S` into those of {lean}`C`, is the projection from the pullback along the same cell of
{lean}`C`: both send a point to its point of {lean}`E`. -/
@[reassoc]
lemma cellDiskPullbackPairMap_comp_preimageSkeletonPairSubcomplexMap (S : Subcomplex C) (k : ℕ)
    (j : cell (S : Set B) k) :
    cellDiskPullbackPairMap p (S : Set B) k j ≫ preimageSkeletonPairSubcomplexMap p S k =
      (cellDiskPullbackPairSubcomplexIso p S k j).hom ≫ cellDiskPullbackPairMap p C k j.val :=
  TopPair.hom_ext_of_fst _ (by
    ext x
    apply Subtype.ext
    rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    refine (coe_preimageSkeletonPairSubcomplexMap_fst_apply S k _).trans
      ((coe_cellDiskPullbackPairMap_fst_apply k j x).trans ?_)
    refine Eq.trans ?_ (coe_cellDiskPullbackPairMap_fst_apply (C := C) k j.val _).symm
    exact (congrArg Prod.snd (coe_cellDiskPullbackPairSubcomplexIso_hom_fst_apply S k j x)).symm)

variable (hp : serreFibrations p) (R : Type u) [Ring R]
include hp

variable (C) in
/-- *The relative homology of consecutive stages of the skeletal filtration of a Serre fibration is
the direct sum of the contributions of the cells.* The projections
$`(P_j, \partial P_j) \longrightarrow (p^{-1}(X^n), p^{-1}(X^{n-1}))` from the pullbacks of
{lean}`p` along the characteristic maps of the {lean}`n`-cells exhibit
$`H_k(p^{-1}(X^n), p^{-1}(X^{n-1}); R)` as the coproduct of the $`H_k(P_j, \partial P_j; R)`. -/
def isColimitCofanSingularHomologyPreimageSkeletonPair (n k : ℕ) :
    IsColimit (Cofan.mk ((preimageSkeletonPair p C n).singularHomology (ModuleCat.of R R) k)
      fun j ↦ (cellDiskPullbackPair p C n j).singularHomologyMap (cellDiskPullbackPairMap p C n j)
        (ModuleCat.of R R) k) :=
  have := isIso_singularHomologyMap_cellPullbackPairMap C hp R n k
  IsColimit.ofIsoColimit (TopPair.isColimitCofanSingularHomologyOfIsColimit (ModuleCat.{u} R)
      (ModuleCat.of R R) k (isColimitCofanCellDiskPullbackPairι p C n))
    (Cofan.ext (asIso ((cellPullbackPair p C n).singularHomologyMap (cellPullbackPairMap p C n)
      (ModuleCat.of R R) k)) fun j ↦ by
        simp [cellDiskPullbackPairMap, TopPair.singularHomologyMap_comp])

variable (C) in
/-- *The first page of the skeletal filtration of a Serre fibration.* For a Serre fibration
$`p : E \longrightarrow B` and a relative CW complex $`C \subseteq B` with skeleta $`X^n`,
$`H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \cong \bigoplus_j H_q(p^{-1}(\chi_j(0)); R)`, the sum
running over the {lean}`n`-cells $`j` of {lean}`C` and $`\chi_j(0)` being the centre of the cell
$`j`. On the summand of $`j` the inverse is
$`H_q(p^{-1}(\chi_j(0))) \cong H_{q+n}(P_j, \partial P_j) \longrightarrow H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}))`
({forward}`TauCeti.TopCat.ι_preimageSkeletonPairSingularHomologyIsoSigma_inv`). -/
def preimageSkeletonPairSingularHomologyIsoSigma (n q : ℕ) :
    (preimageSkeletonPair p C n).singularHomology (ModuleCat.of R R) (q + n) ≅
      ∐ fun j : cell C n ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj (_root_.TopCat.of (p ⁻¹' {map n j 0} : Set E)) :=
  (isColimitCofanSingularHomologyPreimageSkeletonPair C hp R n (q + n)).coconePointUniqueUpToIso
      (coproductIsCoproduct _) ≪≫
    Sigma.mapIso fun j ↦ cellDiskPullbackPairSingularHomologyIso hp R n q j

@[reassoc (attr := simp)]
lemma ι_preimageSkeletonPairSingularHomologyIsoSigma_inv (n q : ℕ) (j : cell C n) :
    Sigma.ι _ j ≫ (preimageSkeletonPairSingularHomologyIsoSigma C hp R n q).inv =
      (cellDiskPullbackPairSingularHomologyIso hp R n q j).inv ≫
        (cellDiskPullbackPair p C n j).singularHomologyMap (cellDiskPullbackPairMap p C n j)
          (ModuleCat.of R R) (q + n) := by
  rw [preimageSkeletonPairSingularHomologyIsoSigma, Iso.trans_inv, Sigma.ι_mapIso_inv_assoc]
  exact congrArg _ ((isColimitCofanSingularHomologyPreimageSkeletonPair C hp R n
    (q + n)).comp_coconePointUniqueUpToIso_inv (coproductIsCoproduct _) ⟨j⟩)

variable {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} {f : E ⟶ E'} in
/-- *Naturality of the first page of the skeletal filtration of a Serre fibration.* For a map
{lean}`f` over {lean}`B` between Serre fibrations {lean}`p` and {lean}`p'`, the identifications
$`H_{q+n}(p^{-1}(X^n), p^{-1}(X^{n-1}); R) \cong \bigoplus_j H_q(p^{-1}(\chi_j(0)); R)` intertwine
the map induced by {lean}`f` on the consecutive stages of the skeletal filtrations with the sum of
the maps induced on $`H_q` by any maps $`g(j)` of the fibres over the centres of the cells that
agree with {lean}`f`. -/
@[reassoc]
theorem preimageSkeletonPairSingularHomologyIsoSigma_hom_naturality (hp' : serreFibrations p')
    (hf : f ≫ p' = p) (n q : ℕ)
    (g : ∀ j : cell C n, _root_.TopCat.of (p ⁻¹' {map n j 0} : Set E) ⟶
      _root_.TopCat.of (p' ⁻¹' {map n j 0} : Set E'))
    (hg : ∀ j x, (g j x : E') = f x) :
    TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C n))
        (ModuleCat.of R R) (q + n) ≫
        (preimageSkeletonPairSingularHomologyIsoSigma C hp' R n q).hom =
      (preimageSkeletonPairSingularHomologyIsoSigma C hp R n q).hom ≫
        Limits.Sigma.map fun j ↦
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
            (ModuleCat.of R R)).map (g j) := by
  rw [← cancel_epi (preimageSkeletonPairSingularHomologyIsoSigma C hp R n q).inv,
    Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  -- On the summand of `j`, this is the naturality of `Hq+n(Pⱼ, ∂Pⱼ) ≅ Hq(Fⱼ)`.
  have hι : TopPair.singularHomologyMap (cellDiskPullbackPairMap p' C n j) (ModuleCat.of R R)
        (q + n) ≫ (preimageSkeletonPairSingularHomologyIsoSigma C hp' R n q).hom =
      (cellDiskPullbackPairSingularHomologyIso hp' R n q j).hom ≫
        Sigma.ι (fun j : cell C n ↦ ((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} R) q).obj (ModuleCat.of R R)).obj
            (_root_.TopCat.of (p' ⁻¹' {map n j 0} : Set E'))) j := by
    rw [← Iso.inv_comp_eq, ← ι_preimageSkeletonPairSingularHomologyIsoSigma_inv_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [ι_preimageSkeletonPairSingularHomologyIsoSigma_inv_assoc, Sigma.ι_map,
    ← TopPair.singularHomologyMap_comp_assoc, cellDiskPullbackPairMap_comp_preimagePairMap,
    TopPair.singularHomologyMap_comp_assoc, hι,
    cellDiskPullbackPairSingularHomologyIso_hom_naturality_assoc hp R hp' hf n q j (g j) (hg j),
    Iso.inv_hom_id_assoc]

end Homology

end TopCat

end TauCeti
