/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import TauCeti.LinearAlgebra.Projectivization.Product
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.Algebra.Projectivization.Projector
public import TauCeti.Topology.Instances.Matrix
public import TauCeti.Topology.PiCurry
import scripts.DocRoles

set_option doc.verso true

/-!
# Topology of multiprojective spaces: standard product affine charts and product projector embedding

Over a topological field $`K`, a finite product
$`\prod_{i : \iota} \mathbb{P}_K(\operatorname{Fin}(n(i) + 1) \to K)` of projective spaces is
covered by the standard product affine opens {name}`Projectivization.piAffineOpen` $`I`, which are
open in the product topology when $`\iota` is finite. Each flattened standard product affine chart
{name}`Projectivization.piAffineChart` $`I` is continuous on $`\operatorname{piAffineOpen}(I)` with
continuous inverse, giving an open partial homeomorphism
{forward}`Projectivization.piAffineOpenPartialHomeomorph` $`I` onto the flattened coordinate space
$`\left(\Sigma_i \operatorname{Fin}(n(i))\right) \to K`.

Over a Hausdorff topological ordered field $`K` with continuous inversion, the factorwise product
projector map {name}`Projectivization.piProjector` and its flattened coordinate form
{name}`Projectivization.piProjectorCoords` are closed embeddings onto
{name}`TauCeti.piProjectorLocus` of $`\kappa` and $`K`, and its flattened image
$`\operatorname{piMatrixLinearEquiv}(K, \kappa, \kappa, K)\,''\,\operatorname{piProjectorLocus}(\kappa, K)`,
which are closed (and compact over $`\mathbb{R}`).

## Main declarations

* {forward}`Projectivization.isOpen_piAffineOpen`: for finite $`\iota`, each standard product affine
  open is open.
* {forward}`Projectivization.piAffineOpenPartialHomeomorph`: the standard product affine chart as an
  open partial homeomorphism onto $`\left(\Sigma_i \operatorname{Fin}(n(i))\right) \to K`.
* {forward}`Projectivization.isOpenEmbedding_piAffineChart_symm`: the inverse product chart is an
  open embedding.
* {forward}`Projectivization.interPiAffineOpenHomeomorph`: $`\operatorname{piAffineChart}(I)`
  identifies $`X \cap \operatorname{piAffineOpen}(I)` homeomorphically with its coordinate image.
* {forward}`Projectivization.continuous_piProjector`,
  {forward}`Projectivization.continuous_piProjectorCoords`,
  {forward}`Projectivization.isClosedEmbedding_piProjector`, and
  {forward}`Projectivization.isClosedEmbedding_piProjectorCoords`: continuity and closed embeddings
  of the product projector maps over any Hausdorff topological ordered field with continuous
  inversion.
* {forward}`TauCeti.isClosed_piProjectorLocus`,
  {forward}`TauCeti.isClosed_image_piMatrixLinearEquiv_piProjectorLocus`,
  {forward}`TauCeti.isCompact_piProjectorLocus`, and
  {forward}`TauCeti.isCompact_image_piMatrixLinearEquiv_piProjectorLocus`: closedness and real
  compactness of the product projector locus and its flattened image.

## References

* S. Łojasiewicz, _Triangulation of semi-analytic sets_, Annali della Scuola Normale Superiore di
  Pisa (3) 18 (1964), 449–474, §3, p. 464.
* J. Bochnak, M. Coste and M.-F. Roy, _Real Algebraic Geometry_, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) 36, Springer, 1998, §3.4.
-/

public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

section PiAffineOpen

variable {K : Type*} [DivisionRing K] [TopologicalSpace K] [T1Space K]
  {ι : Type*} [Finite ι] {κ : ι → Type*}

/-- For a finite index type {lean}`ι`, each standard product affine open of
{lean}`(i : ι) → ℙ K (κ i → K)` is open in the product topology. -/
theorem isOpen_piAffineOpen (I : ∀ i, κ i) : IsOpen (piAffineOpen (K := K) I) := by
  rw [piAffineOpen_def]; exact isOpen_set_pi finite_univ fun i _ ↦ isOpen_affineOpen (I i)

end PiAffineOpen

section PiAffineChart

variable {K : Type*} [Field K] [TopologicalSpace K] {ι : Type*} {n : ι → ℕ}

/-- The inverse of a standard product affine chart is continuous. -/
theorem continuous_piAffineChart_symm (I : ∀ i, Fin (n i + 1)) :
    Continuous (piAffineChart (K := K) I).symm :=
  ((Continuous.piMap fun i ↦ continuous_affineChart_symm (I i)).comp
    (TauCeti.piCurryHomeomorph fun (_ : ι) (_ : Fin _) ↦ K).continuous).congr fun z ↦ by
      ext i
      simp [Pi.map, funext (TauCeti.piCurryHomeomorph_apply (fun _ _ ↦ K) z i)]

variable [ContinuousMul K] [ContinuousInv₀ K]

/-- A standard product affine chart is continuous on its domain $`\operatorname{piAffineOpen}(I)`.
-/
theorem continuousOn_piAffineChart (I : ∀ i, Fin (n i + 1)) :
    ContinuousOn (piAffineChart (K := K) I) (piAffineOpen I) := by
  have hpi : ContinuousOn (Pi.map fun i ↦ (affineChart (K := K) (I i) : _ → Fin (n i) → K))
      (piAffineOpen I) :=
    continuousOn_pi.2 fun i ↦ (continuousOn_affineChart (I i)).comp
      (continuous_apply i).continuousOn fun _ hp ↦ mem_piAffineOpen_iff.1 hp i
  exact ((TauCeti.piCurryHomeomorph fun (_ : ι) (_ : Fin _) ↦ K).symm.continuous.comp_continuousOn
    hpi).congr fun p _ ↦ by ext ⟨i, k⟩; simp [Pi.map]

/-- *The affine part of a subset of multiprojective space.* The standard product affine chart at
{lean}`I` restricts to a homeomorphism from {lean}`X ∩ piAffineOpen I` onto its coordinate image
{lean}`Z` in {lean}`(Σ i, Fin (n i)) → K`. -/
noncomputable def interPiAffineOpenHomeomorph
    {X : Set ((i : ι) → ℙ K (Fin (n i + 1) → K))} {I : ∀ i, Fin (n i + 1)}
    {Z : Set ((Σ i, Fin (n i)) → K)} (hZ : piAffineChart I '' (X ∩ piAffineOpen I) = Z) :
    ↥(X ∩ piAffineOpen I) ≃ₜ Z :=
  ({ toPartialEquiv := piAffineChart I
     continuousOn_toFun := by simpa using continuousOn_piAffineChart I
     continuousOn_invFun := (continuous_piAffineChart_symm I).continuousOn } :
    PartialHomeomorph _ _).homeomorphOfImageSubsetSource (by simp) hZ

@[simp]
theorem coe_interPiAffineOpenHomeomorph_apply
    {X : Set ((i : ι) → ℙ K (Fin (n i + 1) → K))} {I : ∀ i, Fin (n i + 1)}
    {Z : Set ((Σ i, Fin (n i)) → K)} (hZ : piAffineChart I '' (X ∩ piAffineOpen I) = Z)
    (y : ↥(X ∩ piAffineOpen I)) :
    (interPiAffineOpenHomeomorph hZ y : (Σ i, Fin (n i)) → K) = piAffineChart I y := by
  simp [interPiAffineOpenHomeomorph, PartialHomeomorph.homeomorphOfImageSubsetSource,
    PartialHomeomorph.toFun', MapsTo.restrict, Subtype.map]

@[simp]
theorem coe_interPiAffineOpenHomeomorph_symm_apply
    {X : Set ((i : ι) → ℙ K (Fin (n i + 1) → K))} {I : ∀ i, Fin (n i + 1)}
    {Z : Set ((Σ i, Fin (n i)) → K)} (hZ : piAffineChart I '' (X ∩ piAffineOpen I) = Z)
    (z : Z) :
    ((interPiAffineOpenHomeomorph hZ).symm z : (i : ι) → ℙ K (Fin (n i + 1) → K)) =
      (piAffineChart I).symm z := by
  simp [interPiAffineOpenHomeomorph, PartialHomeomorph.homeomorphOfImageSubsetSource,
    PartialHomeomorph.toFun', PartialHomeomorph.symm, MapsTo.restrict, Subtype.map]

variable [T1Space K] [Finite ι]

/-- The standard product affine chart of {lean}`(i : ι) → ℙ K (Fin (n i + 1) → K)` at {lean}`I`, as
an open partial homeomorphism from $`\operatorname{piAffineOpen}(I)` onto
{lean}`(Σ i, Fin (n i)) → K`. -/
noncomputable def piAffineOpenPartialHomeomorph (I : ∀ i, Fin (n i + 1)) :
    OpenPartialHomeomorph ((i : ι) → ℙ K (Fin (n i + 1) → K)) ((Σ i, Fin (n i)) → K) :=
  (OpenPartialHomeomorph.pi fun i ↦ affineOpenPartialHomeomorph (I i)).transHomeomorph
    (TauCeti.piCurryHomeomorph fun (_ : ι) (_ : Fin _) ↦ K).symm

@[simp]
theorem piAffineOpenPartialHomeomorph_toPartialEquiv (I : ∀ i, Fin (n i + 1)) :
    (piAffineOpenPartialHomeomorph (K := K) I).toPartialEquiv = piAffineChart I := by
  refine PartialEquiv.ext (fun p ↦ ?_) (fun z ↦ ?_) (by ext p; simp [piAffineOpenPartialHomeomorph])
  · ext ⟨i, k⟩; simp [piAffineOpenPartialHomeomorph]
  · ext i
    simp [piAffineOpenPartialHomeomorph, funext (TauCeti.piCurryHomeomorph_apply (fun _ _ ↦ K) z i)]

@[simp]
theorem coe_piAffineOpenPartialHomeomorph (I : ∀ i, Fin (n i + 1)) :
    ⇑(piAffineOpenPartialHomeomorph (K := K) I) = piAffineChart I := by
  rw [← OpenPartialHomeomorph.coe_toPartialEquiv, piAffineOpenPartialHomeomorph_toPartialEquiv]

@[simp]
theorem coe_piAffineOpenPartialHomeomorph_symm (I : ∀ i, Fin (n i + 1)) :
    ⇑(piAffineOpenPartialHomeomorph (K := K) I).symm = (piAffineChart I).symm := by
  rw [← OpenPartialHomeomorph.coe_toPartialEquiv_symm, piAffineOpenPartialHomeomorph_toPartialEquiv]

/-- For finite {lean}`ι`, the inverse of a standard product affine chart is an open embedding onto
$`\operatorname{piAffineOpen}(I)`. -/
theorem isOpenEmbedding_piAffineChart_symm (I : ∀ i, Fin (n i + 1)) :
    IsOpenEmbedding (piAffineChart (K := K) I).symm :=
  coe_piAffineOpenPartialHomeomorph_symm (K := K) I ▸
    (piAffineOpenPartialHomeomorph (K := K) I).symm.isOpenEmbedding (by simp)

end PiAffineChart

section PiProjector

open TauCeti

@[simp]
theorem piMatrixHomeomorph_piProjector {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {K : Type*} [Field K] [TopologicalSpace K] (p : (i : ι) → ℙ K (κ i → K)) :
    piMatrixHomeomorph κ κ K (piProjector p) = piProjectorCoords p := by
  rw [coe_piMatrixHomeomorph_eq_piMatrixLinearEquiv κ κ K K, piMatrixLinearEquiv_piProjector]

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]
  {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K]

/-- The factorwise product projector map is continuous for the product topologies. -/
theorem continuous_piProjector :
    Continuous (piProjector : ((i : ι) → ℙ K (κ i → K)) → (i : ι) → Matrix (κ i) (κ i) K) := by
  rw [piProjector_def]; exact Continuous.piMap fun _ ↦ continuous_projector

/-- The flattened product projector map into {lean}`(Σ i, κ i × κ i) → K` is continuous. -/
theorem continuous_piProjectorCoords :
    Continuous (piProjectorCoords : ((i : ι) → ℙ K (κ i → K)) → (Σ i, κ i × κ i) → K) := by
  rw [piProjectorCoords_def, ← coe_piMatrixHomeomorph_eq_piMatrixLinearEquiv κ κ K K]
  exact (piMatrixHomeomorph κ κ K).continuous.comp continuous_piProjector

/-- Over a Hausdorff topological ordered field with continuous inversion, the factorwise product
projector map is a closed embedding onto {lean}`TauCeti.piProjectorLocus κ K`. -/
theorem isClosedEmbedding_piProjector [T2Space K] :
    IsClosedEmbedding
      (piProjector : ((i : ι) → ℙ K (κ i → K)) → (i : ι) → Matrix (κ i) (κ i) K) := by
  rw [piProjector_def]; exact IsClosedEmbedding.piMap fun _ ↦ isClosedEmbedding_projector

/-- Over a Hausdorff topological ordered field with continuous inversion, the flattened product
projector map is a closed embedding into {lean}`(Σ i, κ i × κ i) → K`. -/
theorem isClosedEmbedding_piProjectorCoords [T2Space K] :
    IsClosedEmbedding
      (piProjectorCoords : ((i : ι) → ℙ K (κ i → K)) → (Σ i, κ i × κ i) → K) := by
  rw [piProjectorCoords_def, ← coe_piMatrixHomeomorph_eq_piMatrixLinearEquiv κ κ K K]
  exact (piMatrixHomeomorph κ κ K).isClosedEmbedding.comp isClosedEmbedding_piProjector

end PiProjector

end Projectivization

namespace TauCeti

section PiProjectorLocus

variable {ι : Type*} {κ : ι → Type*} [∀ i, Fintype (κ i)]

/-- Over $`\mathbb{R}`, the product projector locus is compact. -/
theorem isCompact_piProjectorLocus : IsCompact (piProjectorLocus κ ℝ) := by
  rw [piProjectorLocus_def]; exact isCompact_univ_pi fun i ↦ isCompact_projectorLocus

/-- Over $`\mathbb{R}`, the flattened product projector locus is compact. -/
theorem isCompact_image_piMatrixLinearEquiv_piProjectorLocus :
    IsCompact (piMatrixLinearEquiv ℝ κ κ ℝ '' piProjectorLocus κ ℝ) :=
  isCompact_piProjectorLocus.image continuous_piMatrixLinearEquiv

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

/-- The product projector locus is closed over a Hausdorff topological ring. -/
theorem isClosed_piProjectorLocus : IsClosed (piProjectorLocus κ K) := by
  rw [piProjectorLocus_def]; exact isClosed_set_pi fun i _ ↦ isClosed_projectorLocus

/-- The flattened product projector locus is closed over a Hausdorff topological ring. -/
theorem isClosed_image_piMatrixLinearEquiv_piProjectorLocus :
    IsClosed (piMatrixLinearEquiv K κ κ K '' piProjectorLocus κ K) := by
  rw [← coe_piMatrixHomeomorph_eq_piMatrixLinearEquiv κ κ K K]
  exact (piMatrixHomeomorph κ κ K).isClosed_image.2 isClosed_piProjectorLocus

end PiProjectorLocus

end TauCeti
