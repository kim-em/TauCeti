/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding
public import TauCeti.Topology.CWComplex.Abstract.Hausdorff
public import TauCeti.Topology.ContinuousMap.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of disks and handle attachments

A handle of index $`k` and dimension $`k + l` is the product $`\mathbb{D} k \times \mathbb{D} l` of
two Euclidean disks, attached along its attaching region $`\partial\mathbb{D} k \times \mathbb{D} l`
through the map $`\partial\mathbb{D} k \times \mathbb{D} l \to \mathbb{D} k \times \mathbb{D} l`
given by {name}`ContinuousMap.prodMap` of {name}`TopCat.diskBoundaryInclusion` $`k` and
{name}`ContinuousMap.id`. This is the convention of the handle attachment across a critical level of
a Morse function
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.HandlePushout")}`TauCeti.IsMorse.exists_isPushout_sublevel_handles`).
This file records the point-set topology of handles and of handle attachments.

* A handle is a disk: $`\mathbb{D} k \times \mathbb{D} l` is homeomorphic to the closed unit ball of
  every real normed space of dimension $`k + l`
  ({forward}`TauCeti.TopCat.diskProdHomeomorphClosedBall`), by a homeomorphism carrying the boundary
  $`\partial\mathbb{D} k \times \mathbb{D} l \cup \mathbb{D} k \times \partial\mathbb{D} l` of the
  handle onto the unit sphere
  ({forward}`TauCeti.TopCat.norm_diskProdHomeomorphClosedBall_eq_one_iff`). The closed unit ball of
  the product norm on the product of the two Euclidean spaces is the product of their closed unit
  balls, and {name}`TauCeti.closedBallHomeomorphOfFinrankEq` compares it with the closed unit ball
  of any other norm by rescaling rays. For a handle of index $`k \le m` in dimension $`m`, take
  $`l = m - k` and {forward_lean}`F = EuclideanSpace ℝ (Fin m)`.
* Attaching any family of handles to a space $`X` along any map $`\varphi` gives a space $`P`
  containing $`X` as a closed subspace
  ({forward}`TauCeti.TopCat.isClosedEmbedding_of_isPushout_handles`), and $`P` is Hausdorff when
  $`X` is ({forward}`TauCeti.TopCat.t2Space_of_isPushout_handles`). No finiteness of the family and
  no condition on $`\varphi` are needed, and the second factor $`\mathbb{D} (l(i))` of each handle
  may be replaced by any space $`Y(i)`, regular and Hausdorff for the second statement. The
  attaching regions are closed in the handles, and each has a neighbourhood $`\|x\| > 1 / 2`
  retracting onto it radially, so its inclusion extends disjoint open sets
  ({name}`TauCeti.TopCat.extendsDisjointOpens_diskBoundaryInclusion_prodMap`); the attachment is
  then Hausdorff by the argument for cell attachments
  ({name}`HomotopicalAlgebra.AttachCells.t2Space`).

The handle of index $`l` in dimension $`m` is also given its own name, as a type:
{forward_lean}`TauCeti.TopCat.handle l m` is $`\mathbb{D} l \times \mathbb{D} (m - l)`,
{forward_lean}`TauCeti.TopCat.attachingRegion l m` is
$`\partial\mathbb{D} l \times \mathbb{D} (m - l)`, and for indices $`k : \iota \to \mathbb{N}` the
map {forward_lean}`TauCeti.TopCat.attachingRegionIncl k m` includes the disjoint union
$`\Sigma(i), \operatorname{attachingRegion}(k(i), m)` of the attaching regions into the disjoint
union $`\Sigma(i), \operatorname{handle}(k(i), m)` of the handles, summand by summand. A handle is
compact, Hausdorff and contractible, and for $`l \le m` it is homeomorphic to the closed unit ball
of every real normed space of dimension $`m`
({forward}`TauCeti.TopCat.diskProdHomeomorphClosedBall`). Its attaching region is compact, and it is
nonempty exactly when $`l \ne 0` ({forward}`TauCeti.TopCat.nonempty_attachingRegion_iff`), so a
handle of index $`0` is attached along nothing; it is the point $`\mathbb{D} 0` times the disk
$`\mathbb{D} m` ({name}`Homeomorph.uniqueProd`), and attaching it adds a new component. The
attaching sphere $`\partial\mathbb{D} 0` is the unit sphere of the zero space, which is empty since
$`\|0\| = 0 \ne 1`; a sphere of radius $`0` would be the point $`\{0\}` instead
({name}`Metric.sphere_zero`), and would glue the handle to $`X`. In the lowest nontrivial case, the
handle $`\mathbb{D} 1 \times \mathbb{D} 0` of index $`1` in dimension $`1` is the interval
$`[-1, 1]` ({forward}`TauCeti.TopCat.handleOneOneHomeomorphIcc`), its attaching region has two
points ({forward}`TauCeti.TopCat.natCard_attachingRegion_one_one`), and these go to the endpoints
$`\pm1` ({forward}`TauCeti.TopCat.abs_handleOneOneHomeomorphIcc_eq_one_iff`): attaching it joins two
points of $`X` by an arc. With these names, attaching handles to $`X` along a map $`\varphi` is the
pushout in {name}`TopCat` of $`\varphi` and
{forward_lean (ns := TauCeti.TopCat)}`attachingRegionIncl k m`. Such a square is the same as the
square of coproducts above ({forward}`TauCeti.TopCat.isPushout_attachingRegionIncl_iff`), read
through Mathlib's identification {name}`TopCat.sigmaIsoSigma` of coproducts in {name}`TopCat` with
disjoint unions. So {forward_lean (ns := TauCeti.TopCat)}`attachingRegionIncl k m` is a closed
embedding ({forward}`TauCeti.TopCat.isClosedEmbedding_attachingRegionIncl`), the pushout contains
$`X` as a closed subspace
({forward}`TauCeti.TopCat.isClosedEmbedding_pushout_inl_attachingRegionIncl`), and the pushout is
Hausdorff when $`X` is ({forward}`TauCeti.TopCat.t2Space_pushout_attachingRegionIncl`). It
deformation retracts, relative to $`X`, onto $`X` with the cores $`\mathbb{D} (k(i)) \times \{0\}`
of the handles attached
({name (scope := "TauCeti.AlgebraicTopology.Disk.Handle")}`CategoryTheory.IsPushout.exists_strong_deformation_retraction_cores`,
in {module -checked}`TauCeti.AlgebraicTopology.Disk.Handle`).

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (handles $`D^k \times D^{n-k}` attached along $`\partial D^k \times D^{n-k}`).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Appendix, proof of Proposition A.3: separating the points of an attachment space by radially
  extended open sets.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology

universe u v

namespace TauCeti.TopCat

section Homeomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The product $`\mathbb{D} k \times \mathbb{D} l` of two Euclidean disks is homeomorphic to the
closed unit ball of every real normed space {lean}`F` of dimension $`k + l`. The two disks form the
closed unit ball of the product norm on {lean}`EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l)`,
which {name}`TauCeti.closedBallHomeomorphOfFinrankEq` carries onto the closed unit ball of {lean}`F`
({forward}`TauCeti.TopCat.coe_diskProdHomeomorphClosedBall_apply`). The boundary of the product goes
to the unit sphere ({forward}`TauCeti.TopCat.norm_diskProdHomeomorphClosedBall_eq_one_iff`). -/
def diskProdHomeomorphClosedBall (k l : ℕ) (hF : Module.finrank ℝ F = k + l) :
    TopCat.disk.{u} k × TopCat.disk.{v} l ≃ₜ closedBall (0 : F) 1 :=
  (Homeomorph.ulift.prodCongr Homeomorph.ulift).trans <|
    ((Homeomorph.Set.prod _ _).symm.trans
      (Homeomorph.setCongr (closedBall_prod_same (0 : EuclideanSpace ℝ (Fin k))
        (0 : EuclideanSpace ℝ (Fin l)) 1))).trans <|
      closedBallHomeomorphOfFinrankEq (by simp [hF])

/-- {name}`TauCeti.TopCat.diskProdHomeomorphClosedBall` is the radial rescaling
{name}`ContinuousLinearEquiv.unitBallHomeomorph` of a linear equivalence, applied to the pair of
underlying vectors. -/
@[simp]
theorem coe_diskProdHomeomorphClosedBall_apply {k l : ℕ} (hF : Module.finrank ℝ F = k + l)
    (z : TopCat.disk.{u} k × TopCat.disk.{v} l) :
    (diskProdHomeomorphClosedBall k l hF z : F) =
      (ContinuousLinearEquiv.ofFinrankEq (E := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin l))
        (by simp [hF])).unitBallHomeomorph
        (((z.1 : ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)).down :
            EuclideanSpace ℝ (Fin k)),
          ((z.2 : ULift.{v} (closedBall (0 : EuclideanSpace ℝ (Fin l)) 1)).down :
            EuclideanSpace ℝ (Fin l))) :=
  coe_closedBallHomeomorphOfFinrankEq_apply _ _

/-- A point of $`\mathbb{D} k \times \mathbb{D} l` is sent to the unit sphere by
{name}`TauCeti.TopCat.diskProdHomeomorphClosedBall` exactly when it lies on the boundary of the
product, that is, when one of its two coordinates lies on the boundary sphere of its disk. -/
theorem norm_diskProdHomeomorphClosedBall_eq_one_iff {k l : ℕ} (hF : Module.finrank ℝ F = k + l)
    (z : TopCat.disk.{u} k × TopCat.disk.{v} l) :
    ‖(diskProdHomeomorphClosedBall k l hF z : F)‖ = 1 ↔
      z.1 ∈ range (TopCat.diskBoundaryInclusion.{u} k) ∨
        z.2 ∈ range (TopCat.diskBoundaryInclusion.{v} l) := by
  rw [coe_diskProdHomeomorphClosedBall_apply,
    ContinuousLinearEquiv.norm_unitBallHomeomorph_eq_one_iff, mem_range_diskBoundaryInclusion_iff,
    mem_range_diskBoundaryInclusion_iff, Prod.norm_def]
  have h₁ := mem_closedBall_zero_iff.1
    (z.1 : ULift.{u} (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)).down.property
  have h₂ := mem_closedBall_zero_iff.1
    (z.2 : ULift.{v} (closedBall (0 : EuclideanSpace ℝ (Fin l)) 1)).down.property
  rw [max_eq_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    · exact Or.inl ⟨h, by rw [h]; exact h₂⟩
    · exact Or.inr ⟨h, by rw [h]; exact h₁⟩

end Homeomorph

section Handle

/-- The *handle* of index {lean}`l` in dimension {lean}`m`: the product
$`\mathbb{D} l \times \mathbb{D} (m - l)` of the closed unit balls of
{lean}`EuclideanSpace ℝ (Fin l)` and {lean}`EuclideanSpace ℝ (Fin (m - l))`. It is compact,
Hausdorff and contractible, and for $`l \le m` it is homeomorphic to the closed unit ball of every
real normed space of dimension {lean}`m` ({forward}`TauCeti.TopCat.diskProdHomeomorphClosedBall`
applied to {lean}`l` and {lean}`m - l`).
-/
abbrev handle (l m : ℕ) : Type u :=
  TopCat.disk.{u} l × TopCat.disk.{u} (m - l)

/-- The *attaching region* $`\partial\mathbb{D} l \times \mathbb{D} (m - l)` of the handle of index
{lean}`l` in dimension {lean}`m`: the product of the unit sphere of {lean}`EuclideanSpace ℝ (Fin l)`
and the closed unit ball of {lean}`EuclideanSpace ℝ (Fin (m - l))`. It is compact, and empty exactly
when $`l = 0` ({forward}`TauCeti.TopCat.nonempty_attachingRegion_iff`). -/
abbrev attachingRegion (l m : ℕ) : Type u :=
  TopCat.diskBoundary.{u} l × TopCat.disk.{u} (m - l)

/-- For handles of indices $`k(i)` in dimension {lean}`m`, the inclusion of the disjoint union of
their attaching regions $`\partial\mathbb{D} (k(i)) \times \mathbb{D} (m - k(i))` into the disjoint
union of the handles $`\mathbb{D} (k(i)) \times \mathbb{D} (m - k(i))`, summand by summand. -/
def attachingRegionIncl {ι : Type v} (k : ι → ℕ) (m : ℕ) :
    C((i : ι) × attachingRegion.{u} (k i) m, (i : ι) × handle.{u} (k i) m) where
  toFun := Sigma.map id fun i ↦ Prod.map (TopCat.diskBoundaryInclusion (k i)) id
  continuous_toFun := continuous_sigma_map.2 fun i ↦
    (TopCat.diskBoundaryInclusion (k i)).hom.continuous.prodMap continuous_id

/-- {name}`TauCeti.TopCat.attachingRegionIncl` is the map of disjoint unions induced by the
inclusions
$`\partial\mathbb{D} (k(i)) \times \mathbb{D} (m - k(i)) \to \mathbb{D} (k(i)) \times \mathbb{D} (m - k(i))`.
-/
theorem coe_attachingRegionIncl {ι : Type v} (k : ι → ℕ) (m : ℕ) :
    ⇑(attachingRegionIncl.{u} k m) =
      Sigma.map id fun (i : ι) ↦ Prod.map (TopCat.diskBoundaryInclusion (k i)) id :=
  (rfl)

/-- {name}`TauCeti.TopCat.attachingRegionIncl` keeps the summand and includes the sphere factor into
the disk. -/
@[simp]
theorem attachingRegionIncl_apply {ι : Type v} (k : ι → ℕ) (m : ℕ) (i : ι)
    (q : attachingRegion.{u} (k i) m) :
    attachingRegionIncl k m ⟨i, q⟩ = ⟨i, TopCat.diskBoundaryInclusion (k i) q.1, q.2⟩ :=
  (rfl)

/-- The attaching region $`\partial\mathbb{D} l \times \mathbb{D} (m - l)` is nonempty exactly when
$`l \ne 0`: a handle of index $`0` is attached along the empty set. -/
theorem nonempty_attachingRegion_iff {l m : ℕ} : Nonempty (attachingRegion.{u} l m) ↔ l ≠ 0 := by
  rw [nonempty_prod, nonempty_diskBoundary_iff]
  exact and_iff_left ⟨diskCenter _⟩

/-- The inclusion of the attaching regions into the handles is a closed embedding. -/
theorem isClosedEmbedding_attachingRegionIncl {ι : Type v} (k : ι → ℕ) (m : ℕ) :
    IsClosedEmbedding (attachingRegionIncl.{u} k m) := by
  rw [coe_attachingRegionIncl]
  exact (Topology.isClosedEmbedding_sigmaMap Function.injective_id).2 fun i ↦
    (isClosedEmbedding_diskBoundaryInclusion (k i)).prodMap IsClosedEmbedding.id

/-- The handle $`\mathbb{D} 1 \times \mathbb{D} 0` of index $`1` in dimension $`1` is the interval
$`[-1, 1]`, by the coordinate of its first factor ({name}`TauCeti.diskOneHomeomorphIcc`). Its
attaching region $`\partial\mathbb{D} 1 \times \mathbb{D} 0` goes onto the two endpoints $`\pm1`
({forward}`TauCeti.TopCat.abs_handleOneOneHomeomorphIcc_eq_one_iff`). -/
def handleOneOneHomeomorphIcc : handle.{u} 1 1 ≃ₜ Icc (-1 : ℝ) 1 :=
  -- The second factor `𝔻 (1 - 1)` is the point `𝔻 0`.
  letI : Unique (TopCat.disk.{u} (1 - 1)) := uniqueDiskZero
  (Homeomorph.prodUnique _ _).trans diskOneHomeomorphIcc

theorem handleOneOneHomeomorphIcc_apply (z : handle.{u} 1 1) :
    handleOneOneHomeomorphIcc z = diskOneHomeomorphIcc z.1 :=
  (rfl)

@[simp]
theorem coe_handleOneOneHomeomorphIcc_apply (z : handle.{u} 1 1) :
    (handleOneOneHomeomorphIcc z : ℝ) = z.1.down.val 0 := by
  rw [handleOneOneHomeomorphIcc_apply, coe_diskOneHomeomorphIcc_apply]

/-- The point of the handle $`\mathbb{D} 1 \times \mathbb{D} 0` over $`t \in [-1, 1]` has first
factor the point of $`\mathbb{D} 1` with coordinate {lean}`t`; its second factor is the only point
of $`\mathbb{D} 0`. -/
@[simp]
theorem handleOneOneHomeomorphIcc_symm_apply_fst (t : Icc (-1 : ℝ) 1) :
    (handleOneOneHomeomorphIcc.{u}.symm t).1 = diskOneHomeomorphIcc.symm t :=
  (rfl)

/-- A point of the handle $`\mathbb{D} 1 \times \mathbb{D} 0` lies on its attaching region
$`\partial\mathbb{D} 1 \times \mathbb{D} 0` exactly when
{name}`TauCeti.TopCat.handleOneOneHomeomorphIcc` sends it to an endpoint $`\pm1` of $`[-1, 1]`. -/
theorem abs_handleOneOneHomeomorphIcc_eq_one_iff (z : handle.{u} 1 1) :
    |(handleOneOneHomeomorphIcc z : ℝ)| = 1 ↔
      z.1 ∈ range (TopCat.diskBoundaryInclusion.{u} 1) := by
  rw [handleOneOneHomeomorphIcc_apply, abs_diskOneHomeomorphIcc_eq_one_iff]

/-- The attaching region $`\partial\mathbb{D} 1 \times \mathbb{D} 0` of the handle of index $`1` in
dimension $`1` consists of exactly two points, the poles $`\pm1` of $`S^0` times the point
$`\mathbb{D} 0`. -/
theorem natCard_attachingRegion_one_one : Nat.card (attachingRegion.{u} 1 1) = 2 := by
  have : Unique (TopCat.disk.{u} (1 - 1)) := uniqueDiskZero
  rw [Nat.card_prod, natCard_diskBoundary_one, Nat.card_unique, mul_one]

end Handle

section Attachment

variable {ι : Type u} {k : ι → ℕ} {Y : ι → TopCat.{u}} {X P : TopCat.{u}}
  {φ : ∐ (fun i ↦ TopCat.of (TopCat.diskBoundary.{u} (k i) × Y i)) ⟶ X}
  {j : X ⟶ P} {χ : ∐ (fun i ↦ TopCat.of (TopCat.disk.{u} (k i) × Y i)) ⟶ P}

/-- Attaching handles $`\mathbb{D} (k(i)) \times Y(i)` to a space {lean}`X` along their attaching
regions $`\partial\mathbb{D} (k(i)) \times Y(i)`, by any map {lean}`φ`, gives a space {lean}`P`
containing {lean}`X` as a closed subspace: in a pushout square in {name}`TopCat` of {lean}`φ` and
the inclusion of the attaching regions, the map $`j : X \longrightarrow P` is a closed embedding. In
Morse theory $`Y(i)` is the disk $`\mathbb{D} (l(i))`. -/
theorem isClosedEmbedding_of_isPushout_handles
    (sq : IsPushout φ (Limits.Sigma.map fun i ↦ TopCat.ofHom
      ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id (Y i)))) j χ) :
    IsClosedEmbedding j :=
  isClosedEmbedding_of_isPushout sq <| isClosedEmbedding_sigmaMap _ fun i ↦
    (isClosedEmbedding_diskBoundaryInclusion (k i)).prodMap IsClosedEmbedding.id

/-- Attaching handles $`\mathbb{D} (k(i)) \times Y(i)` to a Hausdorff space {lean}`X` along their
attaching regions $`\partial\mathbb{D} (k(i)) \times Y(i)`, by any map {lean}`φ`, gives a Hausdorff
space when each $`Y(i)` is regular and Hausdorff, for instance the disk $`\mathbb{D} (l(i))` of
Morse theory: in a pushout square in {name}`TopCat` of {lean}`φ` and the inclusion of the attaching
regions, the corner {lean}`P` is Hausdorff. -/
theorem t2Space_of_isPushout_handles [T2Space X] [∀ i, T2Space (Y i)] [∀ i, RegularSpace (Y i)]
    (sq : IsPushout φ (Limits.Sigma.map fun i ↦ TopCat.ofHom
      ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id (Y i)))) j χ) :
    T2Space P :=
  -- The square presents `P` as `X` with cells attached along closed embeddings which extend
  -- disjoint open sets, into regular Hausdorff handles.
  HomotopicalAlgebra.AttachCells.t2Space
    (g := fun i ↦ TopCat.ofHom
      ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap (ContinuousMap.id (Y i))))
    { ι := ι
      π := id
      cofan₁ := Cofan.mk _ (Sigma.ι _)
      cofan₂ := Cofan.mk _ (Sigma.ι _)
      isColimit₁ := coproductIsCoproduct _
      isColimit₂ := coproductIsCoproduct _
      m := _
      g₁ := φ
      g₂ := χ
      isPushout := sq }
    (fun i ↦ extendsDisjointOpens_diskBoundaryInclusion_prodMap _ _)
    (fun i ↦ (isClosedEmbedding_diskBoundaryInclusion (k i)).prodMap IsClosedEmbedding.id)

end Attachment

section Pushout

variable {ι : Type u} {k : ι → ℕ} {m : ℕ} {X P : _root_.TopCat.{u}}

/-- *Handle attachments along disjoint unions and along coproducts.* A square in {name}`TopCat` with
the inclusion {lean}`attachingRegionIncl k m` of the disjoint union of the attaching regions into
that of the handles, a map {lean}`φ` out of the attaching regions and a map {lean}`χ` out of the
handles, is a pushout exactly when the corresponding square of coproducts is one, with the
restrictions of {lean}`φ` and {lean}`χ` to the summands. The second form is the one of
{name}`TauCeti.TopCat.isClosedEmbedding_of_isPushout_handles`,
{name}`TauCeti.TopCat.t2Space_of_isPushout_handles` and
{name (scope := "TauCeti.AlgebraicTopology.Disk.Handle")}`CategoryTheory.IsPushout.exists_coreAttachment_deformation`.
-/
theorem isPushout_attachingRegionIncl_iff
    {φ : _root_.TopCat.of ((i : ι) × attachingRegion.{u} (k i) m) ⟶ X} {j : X ⟶ P}
    {χ : _root_.TopCat.of ((i : ι) × handle.{u} (k i) m) ⟶ P} :
    IsPushout φ (TopCat.ofHom (attachingRegionIncl k m)) j χ ↔
      IsPushout (Sigma.desc fun i ↦ TopCat.ofHom
          (φ.hom.comp (ContinuousMap.sigmaMk (X := fun i ↦ attachingRegion.{u} (k i) m) i)))
        (Limits.Sigma.map fun i ↦ TopCat.ofHom ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap
          (ContinuousMap.id (TopCat.disk.{u} (m - k i)))))
        j (Sigma.desc fun i ↦ TopCat.ofHom
          (χ.hom.comp (ContinuousMap.sigmaMk (X := fun i ↦ handle.{u} (k i) m) i))) := by
  let A (i : ι) := TopCat.of (attachingRegion.{u} (k i) m)
  let B (i : ι) := TopCat.of (handle.{u} (k i) m)
  -- Mathlib's identification `TopCat.sigmaIsoSigma` of the coproducts with the disjoint unions
  -- carries each map out of a disjoint union to the map glued from its restrictions.
  have hφ : (TopCat.sigmaIsoSigma A).hom ≫ φ = Sigma.desc fun i ↦ TopCat.ofHom
      (φ.hom.comp (ContinuousMap.sigmaMk (X := fun i ↦ attachingRegion.{u} (k i) m) i)) :=
    sigmaIsoSigma_hom_comp_eq_desc (X := A) φ
  have hincl : (TopCat.sigmaIsoSigma A).hom ≫ TopCat.ofHom (attachingRegionIncl k m) =
      Limits.Sigma.map (fun i ↦ TopCat.ofHom ((TopCat.diskBoundaryInclusion (k i)).hom.prodMap
        (ContinuousMap.id (TopCat.disk.{u} (m - k i))))) ≫ (TopCat.sigmaIsoSigma B).hom :=
    Sigma.hom_ext _ _ fun i ↦ by
      rw [TopCat.sigmaIsoSigma_hom_ι_assoc, Sigma.ι_map_assoc, TopCat.sigmaIsoSigma_hom_ι]
      -- Both maps send `q` to `⟨i, (TopCat.diskBoundaryInclusion (k i) q.1, q.2)⟩`.
      exact TopCat.hom_ext (ContinuousMap.ext fun q ↦ attachingRegionIncl_apply k m i q)
  have hχ : (TopCat.sigmaIsoSigma B).hom ≫ χ = Sigma.desc fun i ↦ TopCat.ofHom
      (χ.hom.comp (ContinuousMap.sigmaMk (X := fun i ↦ handle.{u} (k i) m) i)) :=
    sigmaIsoSigma_hom_comp_eq_desc (X := B) χ
  refine ⟨fun h ↦ h.of_iso' (TopCat.sigmaIsoSigma A) (Iso.refl X) (TopCat.sigmaIsoSigma B)
    (Iso.refl P) (by simpa using hφ) hincl (by simp) (by simpa using hχ), fun h ↦ h.of_iso
    (TopCat.sigmaIsoSigma A) (Iso.refl X) (TopCat.sigmaIsoSigma B) (Iso.refl P)
    (by simpa using hφ.symm) hincl.symm (by simp) (by simpa using hχ.symm)⟩

/-- Attaching handles to a space {lean}`X` along any map {lean}`φ` of their attaching regions gives
a space containing {lean}`X` as a closed subspace: the first inclusion of the pushout of {lean}`φ`
and {lean}`attachingRegionIncl k m` is a closed embedding. -/
theorem isClosedEmbedding_pushout_inl_attachingRegionIncl
    (φ : _root_.TopCat.of ((i : ι) × attachingRegion.{u} (k i) m) ⟶ X) :
    IsClosedEmbedding (pushout.inl φ (TopCat.ofHom (attachingRegionIncl k m))) :=
  isClosedEmbedding_of_isPushout (IsPushout.of_hasPushout _ _)
    (isClosedEmbedding_attachingRegionIncl k m)

/-- Attaching handles to a Hausdorff space {lean}`X` along any map {lean}`φ` of their attaching
regions gives a Hausdorff space: the pushout of {lean}`φ` and {lean}`attachingRegionIncl k m` is
Hausdorff. No finiteness of the family of handles is needed. -/
instance t2Space_pushout_attachingRegionIncl [T2Space X]
    (φ : _root_.TopCat.of ((i : ι) × attachingRegion.{u} (k i) m) ⟶ X) :
    T2Space (pushout φ (TopCat.ofHom (attachingRegionIncl k m)) : _root_.TopCat.{u}) := by
  have h := (isPushout_attachingRegionIncl_iff (φ := φ)).1
    (IsPushout.of_hasPushout φ (TopCat.ofHom (attachingRegionIncl k m)))
  exact t2Space_of_isPushout_handles h

end Pushout

end TauCeti.TopCat
