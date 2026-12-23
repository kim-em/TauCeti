/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.MeasureTheory.Group.Convolution.Ordered
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable
import scripts.DocRoles

set_option doc.verso true

/-!
# The measure of the group and the convolutions over the floors

Let $`F` be a place datum ({name}`TauCeti.PlaceData`) for the unitary group $`G` of the split form
of $`T`, with floor measures $`\theta_l` = {name}`TauCeti.PlaceData.floorMeasure` of $`F` at $`l`
and Heisenberg measures $`\eta_l` ({name}`TauCeti.HermitianPlace.floorHeisenbergMeasureAt`), and let
$`G_l` = {forward_lean}`TauCeti.floorFixingSubgroup ϱ T l` be the fixer of the basis vectors of
floor below $`l`. The measure of the group is the convolution
$`(\eta_{\varrho+1} * \theta_{\varrho+1}) * \cdots * (\eta_0 * \theta_0)`. The convolutions of the
factors $`\eta_a * \theta_a` of some consecutive floors, and of the $`\theta_a` from a floor $`l`
on, are also defined, and those over floors from $`l` on are carried by $`G_l`.

## Main definitions

* {forward}`TauCeti.PlaceData.partialGroupMeasure`: the convolution of the $`\eta_a * \theta_a` over
  the $`i` floors from $`l` on.
* {forward}`TauCeti.PlaceData.groupMeasure`: the measure of the group, the convolution over all
  floors.
* {forward}`TauCeti.PlaceData.quotientMeasureFrom`: the convolution
  $`\theta_{\varrho+1} * \cdots * \theta_l`.

## Main results

* {forward}`TauCeti.PlaceData.groupMeasure_eq_mconv`: $`M` splits after the floors below $`j`.
* {forward}`TauCeti.PlaceData.partialGroupMeasure_add`: the convolution over $`i + j` floors splits
  after $`i`.
* {forward}`TauCeti.PlaceData.partialGroupMeasure_of_gt`: above the top floors the convolution is
  the unit mass at $`1`.
* {forward}`TauCeti.PlaceData.quotientMeasureFrom_eq_mconv`,
  {forward}`TauCeti.PlaceData.quotientMeasureFrom_of_gt`:
  $`\theta_{\ge l} = \theta_{\ge l+1} * \theta_l` for $`l \le \varrho + 1`, and the unit mass at
  $`1` above.
* {forward}`TauCeti.ae_descConv_mem_floorFixingSubgroup`: a descending convolution whose factor of
  floor $`a` is carried by $`G_a` is carried by $`G_l` from floor $`l` on.
* {forward}`TauCeti.PlaceData.ae_partialGroupMeasure_mem_floorFixingSubgroup`,
  {forward}`TauCeti.PlaceData.ae_quotientMeasureFrom_mem_floorFixingSubgroup`: the convolutions over
  floors from $`l` on are carried by $`G_l`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/New/Spanning/Frames/Levels.lean][Levels], declarations
New.Floors.PlaceData.partialGroupMeasure (here {forward}`TauCeti.PlaceData.partialGroupMeasure`),
New.Floors.PlaceData.groupMeasure (here {forward}`TauCeti.PlaceData.groupMeasure`),
New.Floors.PlaceData.quotientMeasureFrom (here {forward}`TauCeti.PlaceData.quotientMeasureFrom`) and
New.Floors.PlaceData.ae_partialGroupMeasure_mem.

[Levels]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Frames/Levels.lean
-/

public section

open MeasureTheory Matrix
open scoped MeasureTheory Pointwise

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData P ϱ hT ι m)

/-- The convolution $`(\eta_{l+i-1} * \theta_{l+i-1}) * \cdots * (\eta_l * \theta_l)` of the
Heisenberg and floor measures of the {lean}`i` floors from {lean}`l` on. For $`l = 0` it is the
convolution of the factors of the floors below {lean}`i`. -/
noncomputable def partialGroupMeasure (l i : ℕ) : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  descConv (fun a ↦ P.floorHeisenbergMeasureAt ϱ hT a ∗ₘ F.floorMeasure a) l i

/-- {name}`partialGroupMeasure` as a descending convolution. -/
theorem partialGroupMeasure_def (l i : ℕ) : F.partialGroupMeasure l i =
    descConv (fun a ↦ P.floorHeisenbergMeasureAt ϱ hT a ∗ₘ F.floorMeasure a) l i := (rfl)

/-- The convolution over no floors is the unit mass at $`1`. -/
@[simp]
theorem partialGroupMeasure_zero (l : ℕ) : F.partialGroupMeasure l 0 = .dirac 1 := by
  rw [partialGroupMeasure_def, descConv_zero]

/-- The convolution over the $`i + 1` floors from {lean}`l` on ends with the factor
$`\eta_l * \theta_l` of floor {lean}`l`. -/
theorem partialGroupMeasure_succ (l i : ℕ) :
    F.partialGroupMeasure l (i + 1) =
      F.partialGroupMeasure (l + 1) i ∗ₘ
        (P.floorHeisenbergMeasureAt ϱ hT l ∗ₘ F.floorMeasure l) := by
  rw [partialGroupMeasure_def, partialGroupMeasure_def, descConv_succ]

/-- The measure $`(\eta_{\varrho+1} * \theta_{\varrho+1}) * \cdots * (\eta_0 * \theta_0)` of the
group, the convolution over all floors. -/
noncomputable def groupMeasure : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  F.partialGroupMeasure 0 (ϱ + 2)

/-- The convolution $`\theta_{\varrho+1} * \cdots * \theta_l` of the floor measures from {lean}`l`
on. -/
noncomputable def quotientMeasureFrom (l : ℕ) : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  descConv F.floorMeasure l (ϱ + 2 - l)

/-- {name}`quotientMeasureFrom` as a descending convolution. -/
theorem quotientMeasureFrom_def (l : ℕ) :
    F.quotientMeasureFrom l = descConv F.floorMeasure l (ϱ + 2 - l) := (rfl)

/-- $`M` is the convolution of the factors of all floors below $`\varrho + 2`. -/
theorem groupMeasure_eq_partialGroupMeasure : F.groupMeasure = F.partialGroupMeasure 0 (ϱ + 2) :=
  (rfl)

/-- For $`l \le \varrho + 1`, $`\theta_{\ge l} = \theta_{\ge l+1} * \theta_l`. -/
theorem quotientMeasureFrom_eq_mconv {l : ℕ} (h : l ≤ ϱ + 1) :
    F.quotientMeasureFrom l = F.quotientMeasureFrom (l + 1) ∗ₘ F.floorMeasure l := by
  rw [quotientMeasureFrom_def, quotientMeasureFrom_def, show ϱ + 2 - l = ϱ + 2 - (l + 1) + 1 by
    omega, descConv_succ]

/-- $`\theta_{\ge l}` is the unit mass at $`1` above the top floors. -/
@[simp]
theorem quotientMeasureFrom_of_gt {l : ℕ} (h : ϱ + 1 < l) : F.quotientMeasureFrom l = .dirac 1 := by
  rw [quotientMeasureFrom_def, show ϱ + 2 - l = 0 by omega, descConv_zero]

/-- The convolutions over the floors are s-finite. -/
instance (l i : ℕ) : SFinite (F.partialGroupMeasure l i) := by
  unfold partialGroupMeasure
  infer_instance

instance : SFinite F.groupMeasure := by
  unfold groupMeasure
  infer_instance

instance (l : ℕ) : SFinite (F.quotientMeasureFrom l) := by
  unfold quotientMeasureFrom
  infer_instance

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

omit [ContinuousStar A] in
/-- The convolution over $`i + j` floors from {lean}`l` on splits after the first {lean}`i` of them.
-/
theorem partialGroupMeasure_add (l i j : ℕ) :
    F.partialGroupMeasure l (i + j) =
      F.partialGroupMeasure (l + i) j ∗ₘ F.partialGroupMeasure l i := by
  simp only [partialGroupMeasure_def]
  exact descConv_add _ l i j

omit [ContinuousStar A] in
/-- Above the top floors the convolution of the factors is the unit mass at $`1`. -/
@[simp]
theorem partialGroupMeasure_of_gt {l : ℕ} (h : ϱ + 1 < l) (i : ℕ) :
    F.partialGroupMeasure l i = .dirac 1 := by
  induction i generalizing l with
  | zero => exact F.partialGroupMeasure_zero l
  | succ i ih =>
    rw [partialGroupMeasure_succ, ih (by omega), P.floorHeisenbergMeasureAt_of_ge ϱ hT (by omega),
      F.floorMeasure_of_gt h, Measure.dirac_one_mconv, Measure.dirac_one_mconv]

omit [ContinuousStar A] in
/-- $`M` splits after the floors below {lean}`j`: it is the convolution of the factors of the floors
from {lean}`j` on with $`m_j` = {lean}`F.partialGroupMeasure 0 j`. -/
theorem groupMeasure_eq_mconv (j : ℕ) :
    F.groupMeasure = F.partialGroupMeasure j (ϱ + 2 - j) ∗ₘ F.partialGroupMeasure 0 j := by
  rcases le_or_gt j (ϱ + 2) with hj | hj
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    rw [groupMeasure_eq_partialGroupMeasure, hk, partialGroupMeasure_add, Nat.zero_add,
      Nat.add_sub_cancel_left]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj.le
    rw [groupMeasure_eq_partialGroupMeasure, F.partialGroupMeasure_add 0 (ϱ + 2) k, Nat.zero_add,
      F.partialGroupMeasure_of_gt (l := ϱ + 2) (by omega) k, Measure.dirac_one_mconv,
      Nat.sub_eq_zero_of_le hj.le, partialGroupMeasure_zero, Measure.dirac_one_mconv]

omit [LocallyCompactSpace A] [ContinuousStar A] in
/-- A descending convolution whose factor of floor $`a` is carried by $`G_a`, for every $`a`, is
carried by $`G_l` when it starts at floor {lean}`l`. -/
theorem _root_.TauCeti.ae_descConv_mem_floorFixingSubgroup
    {σ : ℕ → Measure (unitaryGroupOf (splitGram ϱ T))}
    (hσ : ∀ a, ∀ᵐ x ∂σ a, x ∈ floorFixingSubgroup ϱ T a) (l i : ℕ) :
    ∀ᵐ x ∂descConv σ l i, x ∈ floorFixingSubgroup ϱ T l :=
  ae_mem_descConv_of_antitone
    (C := fun a ↦ (floorFixingSubgroup ϱ T a : Set (unitaryGroupOf (splitGram ϱ T))))
    (measurableSet_floorFixingSubgroup T l) (floorFixingSubgroup ϱ T l).one_mem
    (coe_mul_coe _).subset (fun _ _ _ _ h ↦ floorFixingSubgroup_antitone h) fun a _ _ ↦ hσ a

/-- The convolution $`\eta_l * \theta_l` of a floor is carried by $`G_l`. -/
private theorem ae_heisenbergMeasure_mconv_floorMeasure_mem (l : ℕ) :
    ∀ᵐ σ ∂P.floorHeisenbergMeasureAt ϱ hT l ∗ₘ F.floorMeasure l, σ ∈ floorFixingSubgroup ϱ T l :=
  Measure.ae_mem_mconv_of_ae_mem (measurableSet_floorFixingSubgroup T l)
    (coe_mul_coe _).subset
    ((P.ae_floorHeisenbergMeasureAt_mem_floorUnipotent ϱ hT l).mono
      fun _ h ↦ (mem_floorUnipotent.1 h).1)
    (F.ae_floorMeasure_mem_floorFixingSubgroup l)

/-- The convolution of the $`\eta_a * \theta_a` over the {lean}`i` floors from {lean}`l` on is
carried by $`G_l`. -/
theorem ae_partialGroupMeasure_mem_floorFixingSubgroup (l i : ℕ) :
    ∀ᵐ σ ∂F.partialGroupMeasure l i, σ ∈ floorFixingSubgroup ϱ T l :=
  ae_descConv_mem_floorFixingSubgroup F.ae_heisenbergMeasure_mconv_floorMeasure_mem l i

/-- The convolution $`\theta_{\varrho+1} * \cdots * \theta_l` is carried by $`G_l`. -/
theorem ae_quotientMeasureFrom_mem_floorFixingSubgroup (l : ℕ) :
    ∀ᵐ σ ∂F.quotientMeasureFrom l, σ ∈ floorFixingSubgroup ϱ T l :=
  ae_descConv_mem_floorFixingSubgroup F.ae_floorMeasure_mem_floorFixingSubgroup l _

end PlaceData

end TauCeti
