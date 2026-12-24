/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.OfMatrix
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.Energy
public import TauCeti.MeasureTheory.Constructions.UnitInterval.CellPartition
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Step graphons induced by finite vertex partitions

Given a partition $`P` of {forward_lean}`Fin m` with $`0 < m` and a symmetric $`[0, 1]`-valued
matrix $`\operatorname{val}` indexed by {name}`Finpartition.parts` of $`P`,
{forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition` applied to $`P`, $`\operatorname{val}`
and the symmetry proof hsymm is the step graphon on $`(I, \operatorname{volume})` over the lifted
cell partition {name}`Finpartition.cellPartition` of $`P`. On the product of the cells of $`A` and
$`B`, it takes the prescribed value $`\operatorname{val}(A, B)`.

Because {name}`Finpartition.cellPartition` of $`P` has non-null parts in bijection with
{name}`Finpartition.parts` of $`P`, finite-partition step graphons match general step graphons on
{name}`Finpartition.cellPartition` of $`P` in both directions:
* {forward (full := TauCeti.DenseGraphLimits.stepGraphonOfFinpartition_def)}`stepGraphonOfFinpartition_def`
  and
  {forward (full := TauCeti.DenseGraphLimits.stepGraphon_cellPartition_eq_stepGraphonOfFinpartition)}`stepGraphon_cellPartition_eq_stepGraphonOfFinpartition`
  identify {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition` applied to $`P` with
  {name}`TauCeti.DenseGraphLimits.stepGraphon` on {name}`Finpartition.cellPartition` of $`P`;
* {forward (full := TauCeti.DenseGraphLimits.stepGraphonOfFinpartition_eq_comap_ofMatrix)}`stepGraphonOfFinpartition_eq_comap_ofMatrix`
  identifies it with the pullback along $`\operatorname{cellFin}(m) : I \to \operatorname{Fin}(m)`
  of the corresponding discrete weighted graph on {forward_lean}`Fin m`;
* {forward (full := TauCeti.DenseGraphLimits.stepGraphonAvg_stepGraphonOfFinpartition)}`stepGraphonAvg_stepGraphonOfFinpartition`
  and
  {forward (full := TauCeti.DenseGraphLimits.blockAverage_cellPartition_stepGraphonOfFinpartition)}`blockAverage_cellPartition_stepGraphonOfFinpartition`
  show that it is its own block average over {name}`Finpartition.cellPartition` of $`P` and that
  block averaging recovers $`\operatorname{val}`;
* {forward (full := TauCeti.DenseGraphLimits.rectIntegral_stepGraphonOfFinpartition)}`rectIntegral_stepGraphonOfFinpartition`,
  {forward (full := TauCeti.DenseGraphLimits.rectIntegral_stepGraphonOfFinpartition_preimage)}`rectIntegral_stepGraphonOfFinpartition_preimage`,
  and
  {forward (full := TauCeti.DenseGraphLimits.l2sq_stepGraphonOfFinpartition)}`l2sq_stepGraphonOfFinpartition`
  express its single-block and cell-preimage rectangle integrals and squared $`L^2` norm in terms of
  {name}`Finpartition.parts` of $`P`.

## Main definitions

* {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition`: the step graphon on
  $`(I, \operatorname{volume})` associated to a partition of {forward_lean}`Fin m` and a symmetric
  $`[0, 1]`-valued matrix on its parts.

## Main results

* {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition_apply` and
  {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition_apply_part`: pointwise evaluation on
  cells.
* {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition_inj`: injectivity in the block
  matrix.
* {forward}`TauCeti.DenseGraphLimits.stepGraphon_cellPartition_eq_stepGraphonOfFinpartition`: every
  step graphon on {name}`Finpartition.cellPartition` of $`P` is a
  {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition` applied to $`P`.
* {forward}`TauCeti.DenseGraphLimits.stepGraphonOfFinpartition_eq_comap_ofMatrix`: pullback form
  from the uniform probability space on {forward_lean}`Fin m`.
* {forward}`TauCeti.DenseGraphLimits.stepGraphonAvg_stepGraphonOfFinpartition` and
  {forward}`TauCeti.DenseGraphLimits.stepGraphonAvg_cellPartition_eq_stepGraphonOfFinpartition`:
  compatibility with {name}`TauCeti.DenseGraphLimits.stepGraphonAvg` and
  {name}`TauCeti.DenseGraphLimits.blockAverage`.
* {forward}`TauCeti.DenseGraphLimits.rectIntegral_stepGraphonOfFinpartition`,
  {forward}`TauCeti.DenseGraphLimits.rectIntegral_stepGraphonOfFinpartition_preimage`, and
  {forward}`TauCeti.DenseGraphLimits.l2sq_stepGraphonOfFinpartition`: rectangle integrals and
  squared $`L^2` norm.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory TauCeti.unitInterval
open scoped unitInterval

namespace TauCeti.DenseGraphLimits

variable {m : ℕ} [NeZero m]

/-- The step graphon on $`(I, \operatorname{volume})` associated to a partition {lean}`P` of
{lean}`Fin m` with $`0 < m` and a symmetric $`[0, 1]`-valued matrix {name}`val` indexed by
{lean}`P.parts`. On the cells of $`A` and $`B`, it takes the value $`\operatorname{val}(A, B)`. -/
def stepGraphonOfFinpartition (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A) :
    Graphon I (volume : Measure I) :=
  stepGraphon (μ := volume) P.cellPartition P.measurableSet_of_mem_cellPartition
    (fun p q => val (P.partsCellPartitionEquiv.symm p) (P.partsCellPartitionEquiv.symm q))
    (fun _ _ => hsymm _ _)

/-- Unfolding lemma relating {name}`stepGraphonOfFinpartition` to {name}`stepGraphon` on
{lean}`P.cellPartition`. -/
theorem stepGraphonOfFinpartition_def (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A) :
    stepGraphonOfFinpartition P val hsymm =
      stepGraphon (μ := volume) P.cellPartition P.measurableSet_of_mem_cellPartition
        (fun p q => val (P.partsCellPartitionEquiv.symm p) (P.partsCellPartitionEquiv.symm q))
        (fun _ _ => hsymm _ _) := by
  rw [stepGraphonOfFinpartition]

/-- On the cells of two parts {lean}`A` and {lean}`B` of {lean}`P`,
{name}`stepGraphonOfFinpartition` takes the value {lean}`val A B`. -/
theorem stepGraphonOfFinpartition_apply (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A)
    {A B : P.parts} {x y : I} (hx : cellFin m x ∈ A.val) (hy : cellFin m y ∈ B.val) :
    stepGraphonOfFinpartition P val hsymm x y = (val A B : ℝ) := by
  have hx' : x ∈ (P.partsCellPartitionEquiv A : Set I) := by simpa using hx
  have hy' : y ∈ (P.partsCellPartitionEquiv B : Set I) := by simpa using hy
  rw [stepGraphonOfFinpartition_def, stepGraphon_apply _ _ _ _ hx' hy',
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- At an arbitrary pair $`(x, y)`, {name}`stepGraphonOfFinpartition` evaluates {name}`val` on the
parts of {lean}`P` containing the cells of {lean}`x` and {lean}`y`. -/
@[simp]
theorem stepGraphonOfFinpartition_apply_part (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A) (x y : I) :
    stepGraphonOfFinpartition P val hsymm x y =
      (val ⟨P.part (cellFin m x), P.part_mem.2 (mem_univ _)⟩
        ⟨P.part (cellFin m y), P.part_mem.2 (mem_univ _)⟩ : ℝ) :=
  stepGraphonOfFinpartition_apply P val hsymm (P.mem_part (mem_univ _)) (P.mem_part (mem_univ _))

/-- Two finite-partition step graphons on a fixed partition {lean}`P` are equal if and only if their
block matrices agree. -/
@[simp]
theorem stepGraphonOfFinpartition_inj (P : Finpartition (univ : Finset (Fin m)))
    (val val' : P.parts → P.parts → Set.Icc (0 : ℝ) 1)
    (hsymm : ∀ A B, val A B = val B A) (hsymm' : ∀ A B, val' A B = val' B A) :
    stepGraphonOfFinpartition P val hsymm = stepGraphonOfFinpartition P val' hsymm' ↔
      val = val' := by
  rw [stepGraphonOfFinpartition_def, stepGraphonOfFinpartition_def, stepGraphon_inj]
  constructor
  · intro h
    funext A B
    simpa only [Equiv.symm_apply_apply] using
      congr_fun₂ h (P.partsCellPartitionEquiv A) (P.partsCellPartitionEquiv B)
  · rintro rfl
    rfl

/-- A finite-partition step graphon with constant block matrix is the constant graphon. -/
@[simp]
theorem stepGraphonOfFinpartition_const (P : Finpartition (univ : Finset (Fin m)))
    (c : Set.Icc (0 : ℝ) 1) :
    stepGraphonOfFinpartition P (fun _ _ => c) (fun _ _ => rfl) = Graphon.const volume c := by
  rw [stepGraphonOfFinpartition_def, stepGraphon_const]

/-- Every step graphon on {lean}`P.cellPartition` is a {name}`stepGraphonOfFinpartition` on
{lean}`P`, obtained by reading its block matrix along {lean}`P.partsCellPartitionEquiv`. -/
theorem stepGraphon_cellPartition_eq_stepGraphonOfFinpartition
    (P : Finpartition (univ : Finset (Fin m)))
    (hP : ∀ p ∈ P.cellPartition.parts, MeasurableSet p)
    (val : P.cellPartition.parts → P.cellPartition.parts → Set.Icc (0 : ℝ) 1)
    (hsymm : ∀ p q, val p q = val q p) :
    stepGraphon (μ := volume) P.cellPartition hP val hsymm =
      stepGraphonOfFinpartition P
        (fun A B => val (P.partsCellPartitionEquiv A) (P.partsCellPartitionEquiv B))
        (fun _ _ => hsymm _ _) := by
  ext x y
  have hx := P.cellPartition.indexedPartition.mem_index x
  have hy := P.cellPartition.indexedPartition.mem_index y
  rw [stepGraphon_apply P.cellPartition hP val hsymm hx hy, stepGraphonOfFinpartition_def,
    stepGraphon_apply _ _ _ _ hx hy, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- *Pullback compatibility.* {name}`stepGraphonOfFinpartition` is the pullback along
{lean}`cellFin m` of the weighted graph on {lean}`Fin m` with the measure
{lean}`uniformOn (Set.univ : Set (Fin m))` assigning
$`\operatorname{val}(\operatorname{part}_P(i), \operatorname{part}_P(j))` to $`(i, j)`.
-/
theorem stepGraphonOfFinpartition_eq_comap_ofMatrix (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A) :
    stepGraphonOfFinpartition P val hsymm =
      (Graphon.ofMatrix (uniformOn Set.univ)
        (fun i j => val ⟨P.part i, P.part_mem.2 (mem_univ i)⟩
          ⟨P.part j, P.part_mem.2 (mem_univ j)⟩)
        (fun _ _ => hsymm _ _)).comap (cellFin m) measurable_cellFin volume := by
  ext x y
  simp

/-- *A finite-partition step graphon is its own block average* over {lean}`P.cellPartition`, since
every part of {lean}`P.cellPartition` has positive volume. -/
@[simp]
theorem stepGraphonAvg_stepGraphonOfFinpartition (P : Finpartition (univ : Finset (Fin m)))
    (hP : ∀ p ∈ P.cellPartition.parts, MeasurableSet p)
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A) :
    stepGraphonAvg (μ := volume) P.cellPartition hP (stepGraphonOfFinpartition P val hsymm) =
      stepGraphonOfFinpartition P val hsymm := by
  obtain rfl : hP = P.measurableSet_of_mem_cellPartition := Subsingleton.elim _ _
  rw [stepGraphonOfFinpartition_def]
  exact stepGraphonAvg_stepGraphon _ _ _ _ fun _ hp => P.volume_ne_zero_of_mem_cellPartition hp

/-- Block averaging {lean}`stepGraphonOfFinpartition P val hsymm` over the lifted parts
corresponding to {lean}`A` and {lean}`B` recovers {lean}`val A B`. -/
@[simp]
theorem blockAverage_cellPartition_stepGraphonOfFinpartition
    (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A)
    (A B : P.parts) :
    blockAverage P.cellPartition (stepGraphonOfFinpartition P val hsymm)
        (P.partsCellPartitionEquiv A) (P.partsCellPartitionEquiv B) = val A B := by
  have h := stepGraphonAvg_stepGraphonOfFinpartition P P.measurableSet_of_mem_cellPartition
    val hsymm
  conv_rhs at h => rw [stepGraphonOfFinpartition_def]
  rw [stepGraphonAvg_def, stepGraphon_inj] at h
  simpa only [Equiv.symm_apply_apply] using
    congr_fun₂ h (P.partsCellPartitionEquiv A) (P.partsCellPartitionEquiv B)

/-- For any graphon {lean}`W` on $`(I, \operatorname{volume})`, its block-average step graphon over
{lean}`P.cellPartition` is the {name}`stepGraphonOfFinpartition` of its rectangle averages pulled
back to {lean}`P.parts`. -/
theorem stepGraphonAvg_cellPartition_eq_stepGraphonOfFinpartition
    (P : Finpartition (univ : Finset (Fin m)))
    (hP : ∀ p ∈ P.cellPartition.parts, MeasurableSet p) (W : Graphon I (volume : Measure I)) :
    stepGraphonAvg (μ := volume) P.cellPartition hP W =
      stepGraphonOfFinpartition P
        (fun A B => blockAverage P.cellPartition W
          (P.partsCellPartitionEquiv A) (P.partsCellPartitionEquiv B))
        (fun _ _ => blockAverage_comm _ _ _ _) := by
  rw [stepGraphonAvg_def, stepGraphon_cellPartition_eq_stepGraphonOfFinpartition]

/-- *Single-block rectangle integral.* Over the cells of two parts {lean}`A` and {lean}`B` of
{lean}`P`, {name}`stepGraphonOfFinpartition` integrates to
{lean}`(#A.1 / m : ℝ) * (#B.1 / m) * (val A B : ℝ)`. -/
@[simp]
theorem rectIntegral_stepGraphonOfFinpartition (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A)
    (A B : P.parts) :
    (stepGraphonOfFinpartition P val hsymm).toSymmKernel.rectIntegral volume
        (cellFin m ⁻¹' (A.val : Set (Fin m))) (cellFin m ⁻¹' (B.val : Set (Fin m))) =
      (#A.val / m) * (#B.val / m) * (val A B : ℝ) := by
  rw [← P.partsCellPartitionEquiv_apply_coe, ← P.partsCellPartitionEquiv_apply_coe,
    stepGraphonOfFinpartition_def, rectIntegral_stepGraphon,
    P.volume_real_partsCellPartitionEquiv, P.volume_real_partsCellPartitionEquiv,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- *Rectangle integral over cell preimages.* Over the cells of two vertex sets {lean}`S` and
{lean}`T`, {name}`stepGraphonOfFinpartition` integrates to the trace-weighted block sum divided by
$`m^2`. -/
theorem rectIntegral_stepGraphonOfFinpartition_preimage (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A)
    (S T : Finset (Fin m)) :
    (stepGraphonOfFinpartition P val hsymm).toSymmKernel.rectIntegral volume
        (cellFin m ⁻¹' (S : Set (Fin m))) (cellFin m ⁻¹' (T : Set (Fin m))) =
      (∑ A : P.parts, ∑ B : P.parts, (val A B : ℝ) * #(S ∩ A.val) * #(T ∩ B.val)) / (m : ℝ) ^ 2
          := by
  rw [stepGraphonOfFinpartition_eq_comap_ofMatrix, Graphon.toSymmKernel_comap,
    SymmKernel.rectIntegral_comap_preimage _ measurePreserving_cellFin _
      S.measurableSet T.measurableSet,
    SymmKernel.rectIntegral_uniformOn_univ, Fintype.card_fin]
  congr 1
  simp only [Graphon.coe_toSymmKernel, Graphon.ofMatrix_apply]
  have hT (A : P.parts) :
      ∑ j ∈ T, (val A ⟨P.part j, P.part_mem.2 (mem_univ j)⟩ : ℝ) =
        ∑ B : P.parts, (#(T ∩ B.val) : ℝ) * val A B := by
    rw [P.sum_apply_part_subtype T fun B => (val A B : ℝ)]
    simp_rw [nsmul_eq_mul]
  simp_rw [sum_congr rfl fun i _ => hT ⟨P.part i, P.part_mem.2 (mem_univ i)⟩]
  rw [P.sum_apply_part_subtype S fun A => ∑ B : P.parts, (#(T ∩ B.val) : ℝ) * val A B]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun B _ => by ring

/-- *Squared $`L^2` norm of {name}`stepGraphonOfFinpartition`.* Each pair of parts $`(A, B)`
contributes $`\frac{|A||B|}{m^2} \cdot \operatorname{val}(A, B)^2`. -/
theorem l2sq_stepGraphonOfFinpartition (P : Finpartition (univ : Finset (Fin m)))
    (val : P.parts → P.parts → Set.Icc (0 : ℝ) 1) (hsymm : ∀ A B, val A B = val B A) :
    l2sq volume (stepGraphonOfFinpartition P val hsymm).toSymmKernel =
      ∑ A : P.parts, ∑ B : P.parts, (#A.val * #B.val / (m : ℝ) ^ 2) * (val A B : ℝ) ^ 2 := by
  rw [stepGraphonOfFinpartition_def, l2sq_stepGraphon, ← P.partsCellPartitionEquiv.sum_comp]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← P.partsCellPartitionEquiv.sum_comp]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [P.volume_real_partsCellPartitionEquiv, P.volume_real_partsCellPartitionEquiv,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  ring

end TauCeti.DenseGraphLimits
