/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ArchimedeanCoordinates
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Archimedean coordinates read through a CM type

For a framed hermitian space $`V` ({name}`TauCeti.FramedHermitianSpace`) over a CM field $`E` with a
CM type $`\Phi`, reading the inverse-frame coordinates of a rational vector $`y \in E^{\iota}` at an
infinite place $`w` through the embedding $`\Phi_w` ({name}`TauCeti.CMType.infiniteAdeleToComplex`)
gives a complex vector $`\operatorname{cmArchCoordsAt}_V(\Phi, w, y) : \iota \to \mathbb{C}`. Its
coordinates have the same norms as {name}`TauCeti.FramedHermitianSpace.archCoordsAt` of $`V` at $`w`
and $`y`, so summing their squared norms over all infinite places recovers
$`\operatorname{vectorLength}_V(y)^2`, and the signed Hermitian pairing against
{name}`TauCeti.Fock.signMatrix` of a sign vector $`s` recovers $`\Phi_w(\langle y, y\rangle_J)`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.cmArchCoordsAt`: the inverse-frame coordinates of $`y` at
  $`w` read through a CM type $`\Phi`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.cmArchCoordsAt_apply`: coordinate formula for
  {forward (full := TauCeti.FramedHermitianSpace.cmArchCoordsAt)}`cmArchCoordsAt`.
* {forward}`TauCeti.FramedHermitianSpace.norm_cmArchCoordsAt`: $`\Phi`-coordinates have the same
  entrywise norms as {name (full := TauCeti.FramedHermitianSpace.archCoordsAt)}`archCoordsAt`.
* {forward}`TauCeti.FramedHermitianSpace.sum_norm_cmArchCoordsAt_sq`: summing squared norms over all
  infinite places recovers $`\operatorname{vectorLength}_V(y)^2`.
* {forward}`TauCeti.FramedHermitianSpace.star_dotProduct_signMatrix_mulVec_cmArchCoordsAt`: the
  signed pairing of {forward}`TauCeti.FramedHermitianSpace.cmArchCoordsAt` $`V` Φ $`w` $`y` with
  itself is $`\Phi_w(\langle y, y\rangle_J)`.
-/

public noncomputable section

open Matrix NumberField

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
  (V : FramedHermitianSpace E s)

/-- The archimedean inverse-frame coordinates of $`y \in E^{\iota}` at an infinite place {lean}`w`,
read in $`\mathbb{C}` through a CM type {lean}`Φ`. -/
def cmArchCoordsAt (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) : ι → ℂ :=
  fun i ↦ Φ.infiniteAdeleToComplex w
    (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
      (algebraMap E (InfiniteAdeleRing E) ∘ y)) i)

/-- A single coordinate of {lean}`V.cmArchCoordsAt Φ w y`. -/
@[simp]
theorem cmArchCoordsAt_apply (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) (i : ι) :
    V.cmArchCoordsAt Φ w y i = Φ.infiniteAdeleToComplex w
      (((↑V.frame.1⁻¹ : Matrix ι ι (InfiniteAdeleRing E)) *ᵥ
        (algebraMap E (InfiniteAdeleRing E) ∘ y)) i) :=
  (rfl)

/-- The {lean}`Φ`-coordinates at {lean}`w` have the same entrywise norms as
{lean}`V.archCoordsAt w y`. -/
theorem norm_cmArchCoordsAt (Φ : CMType E) (w : InfinitePlace E) (y : ι → E) (i : ι) :
    ‖V.cmArchCoordsAt Φ w y i‖ = ‖V.archCoordsAt w y i‖ := by
  rw [cmArchCoordsAt_apply, CMType.infiniteAdeleToComplex_apply, Φ.norm_completionEmbedding,
    archCoordsAt_apply, archCoords_apply,
    (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]

/-- Summing the squared Euclidean norms of {forward}`TauCeti.FramedHermitianSpace.cmArchCoordsAt`
$`V` Φ $`w` $`y` over all infinite places $`w` recovers {lean}`V.vectorLength y ^ 2`. -/
theorem sum_norm_cmArchCoordsAt_sq (Φ : CMType E) (y : ι → E) :
    ∑ w : InfinitePlace E, ∑ i : ι, ‖V.cmArchCoordsAt Φ w y i‖ ^ 2 = V.vectorLength y ^ 2 := by
  rw [V.vectorLength_sq_eq_sum_norm_archCoordsAt_sq]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [V.norm_cmArchCoordsAt Φ w y i]

/-- In {lean}`Φ`-coordinates at {lean}`w`, the signed pairing of {lean}`y` with itself is
$`\Phi_w(\langle y, y\rangle_J)`. -/
theorem star_dotProduct_signMatrix_mulVec_cmArchCoordsAt (Φ : CMType E)
    (w : InfinitePlace E) (y : ι → E) :
    star (V.cmArchCoordsAt Φ w y) ⬝ᵥ Fock.signMatrix s *ᵥ V.cmArchCoordsAt Φ w y =
      Φ.embedding w (star y ⬝ᵥ V.gram *ᵥ y) := by
  have h := congrArg (Φ.infiniteAdeleToComplex w) (V.algebraMap_star_dotProduct_gram_mulVec y y)
  rw [Φ.infiniteAdeleToComplex_algebraMap] at h
  rw [h, Fock.signMatrix_eq_diagonal]
  simp [cmArchCoordsAt_apply, dotProduct, mulVec_diagonal, map_sum, map_mul,
    Φ.infiniteAdeleToComplex_star]

end TauCeti.FramedHermitianSpace
