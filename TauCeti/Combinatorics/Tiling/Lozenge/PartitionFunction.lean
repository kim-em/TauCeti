/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Tiling
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Data.Set.BoolIndicator
public import TauCeti.MeasureTheory.Measure.Dirac
import scripts.DocRoles

set_option doc.verso true

/-!
# Partition functions and Boltzmann measures of lozenge tilings

Let {forward_lean (ns := TauCeti)}`(w : TriEdge → ℝ)` be an edge weight. A tiling $`M` of a region
$`R` has the weight $`\prod_{e \in M} w(e)`, and the partition function $`Z_R(w)` of $`R` is the sum
of the weights of its tilings. A finite region has finitely many tilings, each a finite set of
edges, so these are finite sums and products; they are written with {name}`finsum` and
{name}`finprod` so that {forward (full := TauCeti.partitionFunction)}`partitionFunction` is defined
for every region. The Boltzmann measure of a finite region is the measure on configurations
{forward_lean (ns := TauCeti)}`TriEdge → Bool` giving each tiling, read as its indicator
configuration, the mass {name}`ENNReal.ofReal` of $`\prod_{e \in M} w(e) / Z_R(w)`. When $`w` is
nonnegative and $`Z_R(w)` is positive, this mass is $`\prod_{e \in M} w(e) / Z_R(w)` and the
Boltzmann measure is a probability measure. With unit weights it is the uniform measure on the
tilings of $`R`. It is an instance of the finite Boltzmann measure
{name}`TauCeti.finiteBoltzmannMeasure` of a finite set of configurations, with masses proportional
to a weight on configurations, which also underlies the Boltzmann measures of torus tilings.

The Kasteleyn matrix of {module -checked}`TauCeti.Combinatorics.Tiling.Lozenge.Kasteleyn` computes
$`Z_R(w)`.

## Main definitions

* {forward}`TauCeti.partitionFunction`: the partition function
  $`Z_R(w) = \sum_{M \text{ tiling of } R} \prod_{e \in M} w(e)`.
* {forward}`TauCeti.boltzmannMeasure`: the Boltzmann measure of a finite region on
  {forward_lean (ns := TauCeti)}`TriEdge → Bool`.

## Main statements

* {forward}`TauCeti.finite_setOf_isTiling`: a finite region has finitely many tilings.
* {forward}`TauCeti.partitionFunction_pos`: for a positive weight, a finite tileable region has
  positive partition function.
* {forward}`TauCeti.partitionFunction_vadd`, {forward}`TauCeti.partitionFunction_rot`: translations
  and the rotation $`\rho` preserve the partition function, with translated or rotated weights.
* {forward}`TauCeti.boltzmannMeasure_singleton`,
  {forward}`TauCeti.boltzmannMeasure_setOf_not_isTiling`: the Boltzmann measure gives a tiling the
  mass {name}`ENNReal.ofReal` of $`\prod_{e \in M} w(e) / Z_R(w)` and is carried by tilings.
* {forward}`TauCeti.isProbabilityMeasure_boltzmannMeasure`: for a nonnegative weight with positive
  partition function, it is a probability measure.

## References

* V. Gorin, _Lectures on random lozenge tilings_, Cambridge Stud. Adv. Math. 193 (2021),
  Lecture 3.
* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Sections 3.1 and 3.4.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Pointwise

namespace TauCeti

/-! ### The partition function -/

/-- The partition function $`Z_R(w)` of a region {lean}`R` for an edge weight {lean}`w`: the sum,
over the tilings $`M` of {lean}`R`, of the weights $`\prod_{e \in M} w(e)`. For a finite region
these are finite sums of finite products ({forward}`TauCeti.finite_setOf_isTiling`,
{name}`TauCeti.IsTiling.finite`). -/
def partitionFunction (R : Set TriFace) (w : TriEdge → ℝ) : ℝ :=
  ∑ᶠ M ∈ {M | IsTiling R M}, ∏ᶠ e ∈ M, w e

theorem partitionFunction_def (R : Set TriFace) (w : TriEdge → ℝ) :
    partitionFunction R w = ∑ᶠ M ∈ {M | IsTiling R M}, ∏ᶠ e ∈ M, w e :=
  (rfl)

/-- A finite region has finitely many tilings: they are sets of edges of the region. -/
theorem finite_setOf_isTiling (R : Finset TriFace) : {M | IsTiling (R : Set TriFace) M}.Finite :=
  (finite_regionEdges R).finite_subsets.subset fun _ hM => hM.isFreeTiling.subset_regionEdges

/-- The empty region has exactly one tiling, the empty one, of weight $`1`. -/
@[simp] theorem partitionFunction_empty (w : TriEdge → ℝ) : partitionFunction ∅ w = 1 := by
  have h : {M : Set TriEdge | IsTiling ∅ M} = {∅} := by
    ext M
    simp
  rw [partitionFunction_def, h, finsum_mem_singleton, finprod_mem_empty]

/-- A region without tilings has partition function $`0`. -/
theorem partitionFunction_eq_zero (R : Set TriFace) (w : TriEdge → ℝ)
    (h : ∀ M, ¬IsTiling R M) : partitionFunction R w = 0 := by
  rw [partitionFunction_def, finsum_mem_eq_zero_of_forall_eq_zero]
  exact fun M hM => (h M hM).elim

theorem partitionFunction_nonneg (R : Set TriFace) {w : TriEdge → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ partitionFunction R w :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => finprod_nonneg fun _ => finprod_nonneg fun _ =>
    hw _

/-- For a positive weight, a finite tileable region has positive partition function. -/
theorem partitionFunction_pos (R : Finset TriFace) {w : TriEdge → ℝ} (hw : ∀ e, 0 < w e)
    {M : Set TriEdge} (hM : IsTiling (R : Set TriFace) M) : 0 < partitionFunction R w := by
  rw [partitionFunction_def, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_isTiling R)]
  refine Finset.sum_pos (fun M' _ => ?_) ⟨M, (finite_setOf_isTiling R).mem_toFinset.2 hM⟩
  exact finprod_mem_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun _ _ => hw _

/-! ### Symmetries -/

/-- Transport of the partition function along a permutation {lean}`ψ` of the edges mapping the
tilings of {lean}`R` exactly onto those of {lean}`R'`. -/
private theorem partitionFunction_image (ψ : Equiv.Perm TriEdge) {R R' : Set TriFace}
    (h : ∀ M, IsTiling R' (ψ '' M) ↔ IsTiling R M) (w : TriEdge → ℝ) :
    partitionFunction R' w = partitionFunction R (fun e => w (ψ e)) := by
  refine (finsum_mem_eq_of_bijOn (fun M => ψ '' M) ⟨fun M hM => (h M).2 hM,
    (Set.image_injective.2 ψ.injective).injOn, fun M' hM' => ⟨ψ.symm '' M', ?_, ?_⟩⟩
    fun M _ => (finprod_mem_image ψ.injective.injOn).symm).symm
  · rw [Set.mem_ofPred_eq, ← h, ψ.image_symm_image]
    exact hM'
  · exact ψ.image_symm_image M'

/-- Translating a region and the weight together preserves the partition function. -/
theorem partitionFunction_vadd (u : ℤ × ℤ) (R : Set TriFace) (w : TriEdge → ℝ) :
    partitionFunction (u +ᵥ R) w = partitionFunction R (fun e => w (u +ᵥ e)) :=
  partitionFunction_image (AddAction.toPerm u) (fun _ => isTiling_vadd_iff u) w

/-- Rotating a region by $`\rho` and the weight together preserves the partition function. -/
theorem partitionFunction_rot (R : Set TriFace) (w : TriEdge → ℝ) :
    partitionFunction (TriFace.rot '' R) w = partitionFunction R (fun e => w (TriEdge.rot e)) :=
  partitionFunction_image TriEdge.rot (fun _ => isTiling_rot_iff) w

/-! ### The Boltzmann measure -/

/-- The configurations $`\omega` : {lean}`TriEdge → Bool` whose edge sets
$`\{e \mid \omega(e) = \mathrm{true}\}` tile a finite region form a finite set. -/
theorem finite_setOf_isTiling_setOf_eq_true (R : Finset TriFace) :
    {ω : TriEdge → Bool | IsTiling (R : Set TriFace) {e | ω e = true}}.Finite :=
  finite_setOf_setOf_eq_true (finite_setOf_isTiling R)

/-- The partition function of a finite region, as a sum over the configurations of its
tilings. -/
private theorem partitionFunction_eq_sum_setOf_eq_true (R : Finset TriFace) (w : TriEdge → ℝ) :
    partitionFunction R w = ∑ ω ∈ (finite_setOf_isTiling_setOf_eq_true R).toFinset,
      ∏ᶠ e ∈ {e | ω e = true}, w e :=
  finsum_mem_setOf_eq_sum_setOf_eq_true (finite_setOf_isTiling R) _

/-- The Boltzmann measure of a finite region {lean}`R` for an edge weight {lean}`w`: the measure on
configurations giving the indicator configuration of each tiling $`M` of {lean}`R` the mass
{name}`ENNReal.ofReal` of $`\prod_{e \in M} w(e) / Z_R(w)`, which truncates a negative ratio to
$`0`. When {lean}`w` is nonnegative and $`Z_R(w) > 0`, this mass is
$`\prod_{e \in M} w(e) / Z_R(w)` and the measure is a probability measure
({forward}`TauCeti.isProbabilityMeasure_boltzmannMeasure`); for $`w \equiv 1` it is the uniform
measure on the tilings of {lean}`R`. -/
def boltzmannMeasure (R : Finset TriFace) (w : TriEdge → ℝ) : Measure (TriEdge → Bool) :=
  finiteBoltzmannMeasure (finite_setOf_isTiling_setOf_eq_true R) fun ω =>
    ∏ᶠ e ∈ {e | ω e = true}, w e

theorem boltzmannMeasure_def (R : Finset TriFace) (w : TriEdge → ℝ) :
    boltzmannMeasure R w = finiteBoltzmannMeasure (finite_setOf_isTiling_setOf_eq_true R)
      fun ω => ∏ᶠ e ∈ {e | ω e = true}, w e :=
  (rfl)

/-- The mass of a set {lean}`A` of configurations under the Boltzmann measure is the sum, over the
tilings $`M` in {lean}`A`, of {name}`ENNReal.ofReal` of $`\prod_{e \in M} w(e) / Z_R(w)`. -/
theorem boltzmannMeasure_apply (R : Finset TriFace) (w : TriEdge → ℝ) (A : Set (TriEdge → Bool)) :
    boltzmannMeasure R w A = ∑ ω ∈ (finite_setOf_isTiling_setOf_eq_true R).toFinset,
      A.indicator (fun ω =>
        ENNReal.ofReal ((∏ᶠ e ∈ {e | ω e = true}, w e) / partitionFunction R w)) ω := by
  rw [boltzmannMeasure_def, finiteBoltzmannMeasure_apply, partitionFunction_eq_sum_setOf_eq_true]

/-- The Boltzmann measure gives a tiling $`M` of {lean}`R`, read as the configuration {lean}`ω` with
{lean}`{e | ω e = true}` $`= M`, the mass {name}`ENNReal.ofReal` of
$`\prod_{e \in M} w(e) / Z_R(w)`. -/
theorem boltzmannMeasure_singleton (R : Finset TriFace) (w : TriEdge → ℝ) {ω : TriEdge → Bool}
    (hω : IsTiling (R : Set TriFace) {e | ω e = true}) :
    boltzmannMeasure R w {ω} =
      ENNReal.ofReal ((∏ᶠ e ∈ {e | ω e = true}, w e) / partitionFunction R w) := by
  rw [boltzmannMeasure_def, finiteBoltzmannMeasure_singleton _ _ hω,
    partitionFunction_eq_sum_setOf_eq_true]

/-- The Boltzmann measure is carried by the tilings of {lean}`R`. -/
theorem boltzmannMeasure_setOf_not_isTiling (R : Finset TriFace) (w : TriEdge → ℝ) :
    boltzmannMeasure R w {ω | ¬IsTiling (R : Set TriFace) {e | ω e = true}} = 0 :=
  finiteBoltzmannMeasure_compl_eq_zero _ _

/-- For a nonnegative weight with positive partition function, the Boltzmann measure is a
probability measure. -/
theorem isProbabilityMeasure_boltzmannMeasure (R : Finset TriFace) {w : TriEdge → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hZ : 0 < partitionFunction R w) :
    IsProbabilityMeasure (boltzmannMeasure R w) := by
  rw [partitionFunction_eq_sum_setOf_eq_true] at hZ
  exact isProbabilityMeasure_finiteBoltzmannMeasure _
    (fun _ _ => finprod_nonneg fun _ => finprod_nonneg fun _ => hw _) hZ

end TauCeti
