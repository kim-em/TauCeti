/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.DiscBundle
public import TauCeti.Topology.CWComplex.Classical.Pushout
public import TauCeti.Topology.FiberBundle.Separation
public import TauCeti.Topology.VectorBundle.Thom.Space
import TauCeti.Topology.CWComplex.Classical.FiniteCWType
import scripts.DocRoles

set_option doc.verso true

/-!
# Cell structures of disc-bundle attachments and Thom spaces

Let $`E \to B` be a real vector bundle of rank $`r` over a Hausdorff CW complex $`B`, with
finite-dimensional model fibre and fibre inner products whose norm is continuous on the total space.
The unit disc bundle $`D(E)` is a CW complex relative to the unit sphere bundle $`S(E)`, with one
$`(m + r)`-cell for each $`m`-cell of $`B` ({name}`TauCeti.relCWComplexDiscBundleSphereBundle`, the
case of an absolute CW complex in {name}`TauCeti.relCWComplexDiscBundle`). This file draws the two
consequences for spaces built by gluing $`D(E)` along $`S(E)`.

* *Attaching a disc bundle.* For any continuous map $`g : S(E) \to Z`, the space $`Z \cup_g D(E)`,
  or more precisely any pushout $`P` of $`S(E) \to D(E)` along $`g`, is a CW complex relative to the
  image of $`Z` ({name}`CategoryTheory.IsPushout.relCWComplex`), whose $`n`-cells are the $`m`-cells
  of $`B` with $`m + r = n` ({forward}`TauCeti.discBundleAttachmentCellEquiv`). The characteristic
  map of each is that of the corresponding cell of $`D(E)`, followed by $`D(E) \to P`
  ({forward}`TauCeti.map_discBundleAttachmentCellEquiv_symm`). No CW structure on $`Z` is needed.
  This is how crossing a critical level of a Morse–Bott function, which attaches the negative disc
  bundle of each critical submanifold to the sublevel below it, acquires cells: one for each cell of
  the critical submanifold, raised in dimension by its index.
* *The Thom space.* The Thom space $`\operatorname{Th}(E) = D(E)/S(E)` ({name}`TauCeti.thomSpace`)
  is a CW complex with one $`0`-cell, the basepoint, and one $`(m + r)`-cell for each $`m`-cell of
  $`B` ({forward}`TauCeti.thomSpaceCWComplex`, {forward}`TauCeti.thomSpaceCWComplexCellEquiv`). It
  is finite when $`B` is ({forward}`TauCeti.finite_thomSpaceCWComplex`). Here $`S(E)` is glued to a
  point, whose skeleta contain everything in positive dimensions, so the attaching map is cellular
  ({name}`CategoryTheory.IsPushout.cwComplexOfMapsToSkeletonLT`). In rank zero the cells are those
  of $`B` together with the basepoint, matching {name}`TauCeti.thomSpaceHomeomorphOfSubsingleton`.

No orientation of $`E` is used.

## References

* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton University Press, 1974, §18 (the cell structure of the Thom space of a bundle over a
  CW complex).
* A. Hatcher, _Vector Bundles and K-Theory_, §4.D (disc bundles and Thom spaces).
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Metric Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

variable {B : Type u} [TopologicalSpace B] [T2Space B] (F : Type*) [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] (E : B → Type u) [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] [ContinuousFiberNorm F E] [CWComplex (univ : Set B)]

section Attachment

variable {Z P : TopCat.{u}} {g : TopCat.of (sphereBundle F E) ⟶ Z}
  {i : TopCat.of (discBundle F E) ⟶ P} {j : Z ⟶ P}

/-- *Attaching a disc bundle.* Let {lean}`P` be a pushout of the inclusion $`S(E) \to D(E)` along a
map $`g : S(E) \to Z`, for instance the space obtained from {lean}`Z` by attaching $`D(E)` along
{lean}`g`. If {lean}`B` is a CW complex, then {lean}`P` is a CW complex relative to the image of
{lean}`Z` ({name}`CategoryTheory.IsPushout.relCWComplex`) whose {lean}`n`-cells are the $`m`-cells
of {lean}`B` with $`m + r = n`, where $`r` is the rank of the bundle. The characteristic maps are
those of {name}`TauCeti.relCWComplexDiscBundleSphereBundle` followed by the map $`D(E) \to P`
({name}`CategoryTheory.IsPushout.relCWComplex_map_apply`). -/
def discBundleAttachmentCellEquiv
    (h : IsPushout (TopCat.ofHom (ContinuousMap.inclusion (sphereBundle_subset_discBundle F E)))
      g i j) (n : ℕ) :
    letI := relCWComplexDiscBundleSphereBundle F E
    letI := h.relCWComplex
    cell (univ : Set P) n ≃ Σ m : {m : ℕ // m + Module.finrank ℝ F = n}, cell (univ : Set B) m :=
  letI := relCWComplexDiscBundleSphereBundle F E
  (h.relCWComplexCellEquiv n).trans (relCWComplexDiscBundleSphereBundleCellEquiv F E n)

variable {F E}
  (h : IsPushout (TopCat.ofHom (ContinuousMap.inclusion (sphereBundle_subset_discBundle F E)))
    g i j)
  {n : ℕ} (c : Σ m : {m : ℕ // m + Module.finrank ℝ F = n}, cell (univ : Set B) m)

/-- The cell of a disc-bundle attachment over an $`m`-cell of {lean}`B` is the cell of the pushout
coming from the corresponding cell of the disc bundle. -/
theorem discBundleAttachmentCellEquiv_symm_apply :
    letI := relCWComplexDiscBundleSphereBundle F E
    letI := h.relCWComplex
    (discBundleAttachmentCellEquiv F E h n).symm c =
      (h.relCWComplexCellEquiv n).symm
        ((relCWComplexDiscBundleSphereBundleCellEquiv F E n).symm c) := by
  rw [discBundleAttachmentCellEquiv, Equiv.symm_trans_apply]

/-- The characteristic map of the cell of a disc-bundle attachment over an $`m`-cell of {lean}`B` is
the characteristic map of the corresponding cell of the disc bundle, followed by the map
$`D(E) \to P`. -/
@[simp]
theorem map_discBundleAttachmentCellEquiv_symm (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := relCWComplexDiscBundleSphereBundle F E
    letI := h.relCWComplex
    map n ((discBundleAttachmentCellEquiv F E h n).symm c) x =
      i ⟨map n ((relCWComplexDiscBundleSphereBundleCellEquiv F E n).symm c) x,
        closedCell_subset_complex n _ (mem_image_of_mem _ x.property)⟩ := by
  let := relCWComplexDiscBundleSphereBundle F E
  let := h.relCWComplex
  rw [h.relCWComplex_map_apply, discBundleAttachmentCellEquiv_symm_apply, Equiv.apply_symm_apply]

end Attachment

section ThomSpace

/-- *The Thom space of a bundle over a CW complex is a CW complex.* If {lean}`B` is a CW complex,
the Thom space $`\operatorname{Th}(E) = D(E)/S(E)` is a CW complex with one $`0`-cell, the
basepoint, and one $`(m + r)`-cell for each $`m`-cell of {lean}`B`, where $`r` is the rank of the
bundle ({forward}`TauCeti.thomSpaceCWComplexCellEquiv`). -/
@[instance_reducible]
def thomSpaceCWComplex : CWComplex (univ : Set (thomSpace F E)) :=
  letI := relCWComplexDiscBundleSphereBundle F E
  (isPushout_thomSpace F E).cwComplexOfMapsToSkeletonLT
    (mem_skeletonLT_univ_of_mem_cellFrontier _)

/-- The {lean}`n`-cells of the Thom space are the {lean}`n`-cells of the point, a single $`0`-cell
for the basepoint, together with the $`m`-cells of {lean}`B` with $`m + r = n`, where $`r` is the
rank of the bundle. -/
def thomSpaceCWComplexCellEquiv (n : ℕ) :
    letI := thomSpaceCWComplex F E
    cell (univ : Set (thomSpace F E)) n ≃
      cell (univ : Set PUnit.{u + 1}) n ⊕
        Σ m : {m : ℕ // m + Module.finrank ℝ F = n}, cell (univ : Set B) m :=
  letI := relCWComplexDiscBundleSphereBundle F E
  ((isPushout_thomSpace F E).cwComplexOfMapsToSkeletonLTCellEquiv
    (mem_skeletonLT_univ_of_mem_cellFrontier _) n).trans
      (Equiv.sumCongr (.refl _) (relCWComplexDiscBundleSphereBundleCellEquiv F E n))

/-- The cell of the point in the Thom space is the basepoint. -/
@[simp]
theorem thomSpaceCWComplex_map_inl {n : ℕ} (c : cell (univ : Set PUnit.{u + 1}) n)
    (x : Fin n → ℝ) :
    letI := thomSpaceCWComplex F E
    map n ((thomSpaceCWComplexCellEquiv F E n).symm (.inl c)) x = thomSpaceBasepoint F E :=
  letI := relCWComplexDiscBundleSphereBundle F E
  (isPushout_thomSpace F E).cwComplexOfMapsToSkeletonLT_map_inl
    (mem_skeletonLT_univ_of_mem_cellFrontier _) n c x

/-- The characteristic map of the cell of the Thom space over an $`m`-cell of {lean}`B` is the
characteristic map of the corresponding cell of the disc bundle, followed by the collapse map
$`D(E) \to \operatorname{Th}(E)`. -/
@[simp]
theorem thomSpaceCWComplex_map_inr {n : ℕ}
    (c : Σ m : {m : ℕ // m + Module.finrank ℝ F = n}, cell (univ : Set B) m)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := thomSpaceCWComplex F E
    letI := relCWComplexDiscBundleSphereBundle F E
    map n ((thomSpaceCWComplexCellEquiv F E n).symm (.inr c)) x =
      thomSpaceπ F E ⟨map n ((relCWComplexDiscBundleSphereBundleCellEquiv F E n).symm c) x,
        closedCell_subset_complex n _ (mem_image_of_mem _ x.property)⟩ :=
  letI := relCWComplexDiscBundleSphereBundle F E
  (isPushout_thomSpace F E).cwComplexOfMapsToSkeletonLT_map_inr
    (mem_skeletonLT_univ_of_mem_cellFrontier _) n _ x

/-- The Thom space of a bundle over a finite CW complex is a finite CW complex. -/
theorem finite_thomSpaceCWComplex [RelCWComplex.Finite (univ : Set B)] :
    letI := thomSpaceCWComplex F E
    RelCWComplex.Finite (univ : Set (thomSpace F E)) :=
  letI := relCWComplexDiscBundleSphereBundle F E
  haveI := finite_relCWComplexDiscBundleSphereBundle F E
  (isPushout_thomSpace F E).finite_cwComplexOfMapsToSkeletonLT
    (mem_skeletonLT_univ_of_mem_cellFrontier _)

end ThomSpace

end TauCeti
