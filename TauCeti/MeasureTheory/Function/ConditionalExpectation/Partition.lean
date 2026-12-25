/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Algebra.BigOperators.Finset.Fiber.Average
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.MeasurableSpace.Discrete
import TauCeti.MeasureTheory.Measure.Trim
import scripts.DocRoles

set_option doc.verso true

/-!
# The conditional expectation for a partition

The σ-algebra pulled back along a map $`q : \alpha \to \beta` is the σ-algebra of the partition of
$`\alpha` into the fibres of $`q`. The conditional expectation with respect to it averages over each
fibre. On a finite discrete space with counting measure this holds exactly. For a countable
partition into fibres of finite measure, the nonnegative conditional expectation
{name}`MeasureTheory.condLExp` agrees almost everywhere with the average over the fibre of each
point; dyadic filtrations are of this kind.

More generally, let $`a` be a sub-σ-algebra containing finitely many disjoint cells $`D(i)` such
that every set of $`a` agrees almost everywhere with a union of cells, for instance the levels of a
dyadic filtration
({name (scope := "TauCeti.MeasureTheory.Measure.DyadicLevel")}`TauCeti.DyadicLevel`). For a finite
measure, the conditional expectation with respect to $`a` is almost everywhere the function equal on
each cell to the average over it. In particular it has a version with finitely many values. The
σ-algebra $`a` may contain further null sets, so it need not be the σ-algebra pulled back along the
index of the cells.

The same cell averages produce operator-measurable representatives of operator fields. Let $`v`, a
map sending each point of $`\Omega` to a continuous $`\Bbbk`-linear map from $`E` to $`Y`, be an
operator field whose orbits $`\omega \mapsto v \omega x` are almost everywhere strongly
$`a`-measurable and bounded by $`C \|x\|`, where the exceptional null set may depend on $`x`. Such a
field need not be strongly measurable as a map into the operators. Averaging each orbit over each
cell gives a field that is strongly $`a`-measurable as a map into the operators, is bounded by $`C`
everywhere, and has the same orbits as $`v` almost everywhere. Continuous images of it, such as its
field of Banach-space adjoints, are then strongly $`a`-measurable as well.

For an arbitrary finite measure and sub-σ-algebra of a finite discrete space, the conditional
expectation is still given by a single real matrix, the conditional expectations of the point
masses, for functions with values in every real Banach space. Operators assembled from conditional
expectations, such as martingale differences, therefore act on every Banach space by the same
scalar matrix.

## Main declarations

* {forward}`TauCeti.measurable_fiberAverage`: the fibre average $`\operatorname{fiberAverage}(q, g)`
  is measurable for the σ-algebra of the fibres of $`q`.
* {forward}`TauCeti.condExp_comap_count`: on a finite discrete space with counting measure, the
  conditional expectation $`\mu[g \mid \operatorname{comap}(q, \top)]` of any function $`g` is
  $`\operatorname{fiberAverage}(q, g)`.
* {forward}`TauCeti.condLExp_comap_ae_eq_setLAverage`: for a countable partition into fibres of
  finite measure, the nonnegative conditional expectation of any $`[0, \infty]`-valued function
  agrees almost everywhere with its average over the fibre of each point.
* {forward}`TauCeti.condExp_ae_eq_sum_indicator_setAverage`: for a finite measure and cells
  generating $`a` up to null sets, $`\mu[f | a]` is almost everywhere the sum over the cells of the
  indicator of the average of $`f` over each cell.
* {forward}`TauCeti.exists_finite_range_ae_eq_condExp`: in the same situation, $`\mu[f | a]` has an
  $`a`-strongly measurable version with finitely many values.
* {forward}`TauCeti.exists_stronglyMeasurable_clm_ae_apply_eq`: for cells generating $`a` up to null
  sets, an operator field with almost everywhere strongly $`a`-measurable bounded orbits agrees
  orbitwise almost everywhere with the strongly $`a`-measurable field of its cell averages.
* {forward}`TauCeti.condExp_ae_eq_sum_smul`: on a finite discrete space, $`\mu[g | m]` is almost
  everywhere
  $`x \mapsto \sum_{y} \mu[\operatorname{indicator}(\{y\}, \_ \mapsto 1) \mid m](x) \cdot g(y)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §3.5, pp. 232–234 (atom averages of operator-valued multipliers on finite
  filtrations, which make their adjoints predictable).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Partition

variable {α β E : Type*} [Fintype α] [DecidableEq β] [AddCommGroup E] [Module ℝ E]
  (q : α → β)

open Function

/-- The fibre average of {lean}`g` is measurable for the σ-algebra of the fibres of {lean}`q`. -/
theorem measurable_fiberAverage [MeasurableSpace E] (g : α → E) :
    Measurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
  rw [fiberAverage_eq_comp]
  exact measurable_from_top.comp (comap_measurable q)

variable [MeasurableSpace α] [DiscreteMeasurableSpace α]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- *The conditional expectation for the partition into the fibres of {lean}`q`.* On a finite
discrete space with counting measure, the conditional expectation with respect to the σ-algebra
pulled back along {lean}`q` averages over each fibre. -/
@[simp]
theorem condExp_comap_count (g : α → F) :
    (Measure.count : Measure α)[g | MeasurableSpace.comap q ⊤] = fiberAverage q g := by
  have hm : StronglyMeasurable[MeasurableSpace.comap q ⊤] (fiberAverage q g) := by
    borelize F
    exact stronglyMeasurable_iff_measurable_separable.2
      ⟨measurable_fiberAverage q g, (Set.finite_range _).isSeparable⟩
  refine funext (Measure.ae_count_iff.1 (ae_eq_condExp_of_forall_setIntegral_eq
    (MeasurableSpace.le_of_discrete _) Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hm.aestronglyMeasurable).symm)
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  simp only [setIntegral_count_eq_sum, Finset.sum_indicator_preimage, sum_filter_fiberAverage]

end Partition

section CountablePartition

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [Countable ι] {cell : Ω → ι}

/-- *Conditioning on a countable partition.* Let the sub-σ-algebra be generated by the partition of
the space into the fibres of a map {lean}`cell` to a countable type, and let every fibre have finite
measure. Then the nonnegative conditional expectation of {lean}`X` is almost everywhere the average
of {lean}`X` over the fibre of each point. No measurability of {lean}`X` is needed. Without the
finiteness of the fibres the statement fails: the trimmed measure is then not σ-finite, so the
conditional expectation is $`0`, while the averages over the fibres of finite measure need not be.

This is the nonnegative counterpart of
{name (scope := "TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative")}`TauCeti.isRelativeCondExp_comap_iff`
for relative conditional expectations of Banach-valued functions. -/
theorem condLExp_comap_ae_eq_setLAverage (hm : MeasurableSpace.comap cell ⊤ ≤ m₀)
    (hfin : ∀ i, P (cell ⁻¹' {i}) ≠ ∞) (X : Ω → ℝ≥0∞) :
    P⁻[X | MeasurableSpace.comap cell ⊤] =ᵐ[P] fun x => ⨍⁻ y in cell ⁻¹' {cell x}, X y ∂P := by
  have : SigmaFinite (P.trim hm) := (sigmaFinite_trim_comap_iff hm).2 hfin
  have hfib (i : ι) : MeasurableSet (cell ⁻¹' {i}) :=
    hm _ (MeasurableSpace.measurableSet_comap.2 ⟨{i}, trivial, rfl⟩)
  refine (ae_eq_condLExp hm P X
    ((measurable_from_top (f := fun i => ⨍⁻ y in cell ⁻¹' {i}, X y ∂P)).comp
      (comap_measurable cell)) ?_).symm
  intro s hs
  obtain ⟨S, -, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
  -- Split both integrals along the fibres; on each fibre the average integrates to the integral.
  rw [← Set.biUnion_preimage_singleton cell S,
    lintegral_biUnion S.to_countable (fun i _ => hfib i) (Set.pairwiseDisjoint_fiber cell S),
    lintegral_biUnion S.to_countable (fun i _ => hfib i) (Set.pairwiseDisjoint_fiber cell S)]
  refine tsum_congr fun ⟨i, _⟩ => ?_
  rw [setLIntegral_congr_fun (g := fun _ => ⨍⁻ y in cell ⁻¹' {i}, X y ∂P) (hfib i)
    fun x hx => by simp [Set.mem_singleton_iff.1 hx], setLIntegral_const, mul_comm,
    measure_mul_setLAverage _ (hfin i)]

end CountablePartition

section AePartition

open Function Set

variable {Ω ι E : Type*} {a m : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Set Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- *The conditional expectation for cells generating a σ-algebra up to null sets.* Let the disjoint
cells $`D(i)` of a sub-σ-algebra {lean}`a` generate {lean}`a` up to {lean}`μ`-null sets: every set
of {lean}`a` agrees almost everywhere with a union of cells. For a finite measure, the conditional
expectation of an integrable {lean}`f` is almost everywhere equal on each cell to the average of
{lean}`f` over it. -/
theorem condExp_ae_eq_sum_indicator_setAverage [Fintype ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {f : Ω → E}
    (hf : Integrable f μ) :
    μ[f | a] =ᵐ[μ] fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω := by
  classical
  set g : Ω → E := fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ ⨍ x in D i, f x ∂μ) ω
  have hg : Integrable g μ :=
    integrable_finsetSum _ fun i _ ↦ (integrable_const _).indicator (ha _ (hD i))
  -- On a cell, `g` and `f` have the same integral.
  have hcell (i : ι) : ∫ x in D i, g x ∂μ = ∫ x in D i, f x ∂μ := by
    rw [setIntegral_congr_fun (ha _ (hD i)) fun ω hω ↦ Finset.sum_indicator_apply_of_mem
        (hdisj.set_pairwise _) (Finset.mem_univ i) hω _, setIntegral_setAverage]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (g := g) ha hf
    (fun _ _ _ ↦ hg.integrableOn) (fun s hs _ ↦ ?_) (Finset.stronglyMeasurable_fun_sum (m := a)
      _ fun i _ ↦ stronglyMeasurable_const.indicator (hD i)).aestronglyMeasurable).symm
  -- A set of `a` is almost everywhere a union of cells, so its integrals split along the cells.
  obtain ⟨I, hI⟩ := hae s hs
  have hsplit (u : Ω → E) (hu : Integrable u μ) :
      ∫ x in s, u x ∂μ = ∑ i ∈ I.toFinset, ∫ x in D i, u x ∂μ := by
    rw [setIntegral_congr_set hI, ← integral_biUnion_finset _ (fun i _ ↦ ha _ (hD i))
      (fun i _ j _ hij ↦ hdisj hij) fun i _ ↦ hu.integrableOn]
    simp
  rw [hsplit g hg, hsplit f hf]
  exact Finset.sum_congr rfl fun i _ ↦ hcell i

/-- In the situation of {name}`TauCeti.condExp_ae_eq_sum_indicator_setAverage`, the conditional
expectation of any function has an {lean}`a`-strongly measurable version with finitely many values.
-/
theorem exists_finite_range_ae_eq_condExp [Finite ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) (f : Ω → E) :
    ∃ g : Ω → E, StronglyMeasurable[a] g ∧ (range g).Finite ∧ g =ᵐ[μ] μ[f | a] := by
  classical
  have := Fintype.ofFinite ι
  by_cases hf : Integrable f μ
  swap
  · exact ⟨0, stronglyMeasurable_zero, finite_range_const, by rw [condExp_of_not_integrable hf]⟩
  refine ⟨_, Finset.stronglyMeasurable_fun_sum (m := a) _
      fun i _ ↦ stronglyMeasurable_const.indicator (hD i),
    ((finite_range fun i ↦ ⨍ x in D i, f x ∂μ).insert 0).subset ?_,
    (condExp_ae_eq_sum_indicator_setAverage ha hD hdisj hae hf).symm⟩
  -- Each value is the average over the cell of the point, or zero off the cells.
  rintro _ ⟨ω, rfl⟩
  by_cases hω : ∃ i, ω ∈ D i
  · obtain ⟨i, hi⟩ := hω
    exact mem_insert_of_mem _ ⟨i, (Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _)
      (Finset.mem_univ i) hi fun j _ ↦ ⨍ x in D j, f x ∂μ).symm⟩
  · exact mem_insert_iff.2 (Or.inl (Finset.sum_eq_zero fun j _ ↦
      indicator_of_notMem (fun hj ↦ hω ⟨j, hj⟩) _))

end AePartition

section OperatorField

open Function Set
open scoped ENNReal NNReal

variable {Ω ι 𝕜 E Y : Type*} {a m : MeasurableSpace Ω} {μ : Measure Ω} {D : ι → Set Ω}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedSpace 𝕜 Y] [SMulCommClass ℝ 𝕜 Y] [CompleteSpace Y]

/-- *Cell averages of an operator field.* Let finitely many disjoint cells $`D(i)` of a
sub-σ-algebra {lean}`a` generate {lean}`a` up to {lean}`μ`-null sets, for a finite measure
{lean}`μ`. Let {lean}`v` be an operator field whose orbits $`\omega \mapsto v \omega x` are almost
everywhere strongly {lean}`a`-measurable and bounded by $`C \|x\|`, with an exceptional set that may
depend on $`x`. Then there is a field $`w` that equals the operator
$`x \mapsto \frac{1}{\mu(D(i))} \int_{D(i)} v(y, x) \, d\mu(y)` on each cell $`D(i)`, is strongly
{lean}`a`-measurable as a map into the operators, is bounded by {lean}`C` everywhere, and has the
same orbits as {lean}`v` almost everywhere.

Strong measurability of $`w` itself, rather than of its orbits, makes every continuous image of $`w`
strongly {lean}`a`-measurable too ({name}`Continuous.comp_stronglyMeasurable`). An example is the
field of Banach-space adjoints $`\omega \mapsto` {name}`ContinuousLinearMap.flip` of
{lean}`ContinuousLinearMap.compL 𝕜 E Y 𝕜` applied to $`w(\omega)`, which sends a functional
$`\mathcal{l}` to $`\ell \circ w(\omega)`. -/
theorem exists_stronglyMeasurable_clm_ae_apply_eq [Finite ι] [IsFiniteMeasure μ] (ha : a ≤ m)
    (hD : ∀ i, MeasurableSet[a] (D i)) (hdisj : Pairwise (Disjoint on D))
    (hae : ∀ A, MeasurableSet[a] A → ∃ I : Set ι, A =ᵐ[μ] ⋃ i ∈ I, D i) {v : Ω → E →L[𝕜] Y}
    (hv : ∀ x, AEStronglyMeasurable[a] (fun ω ↦ v ω x) μ) {C : ℝ≥0}
    (hC : ∀ x, ∀ᵐ ω ∂μ, ‖v ω x‖ ≤ C * ‖x‖) :
    ∃ w : Ω → E →L[𝕜] Y, StronglyMeasurable[a] w ∧ (∀ ω, ‖w ω‖ ≤ C) ∧
      (∀ i, ∀ ω ∈ D i, ∀ x, w ω x = ⨍ y in D i, v y x ∂μ) ∧
      ∀ x, ∀ᵐ ω ∂μ, w ω x = v ω x := by
  classical
  have := Fintype.ofFinite ι
  have hint (x : E) : Integrable (fun ω ↦ v ω x) μ :=
    (MemLp.of_bound ((hv x).mono ha) _ (hC x)).integrable le_top
  -- On each cell, the averages of the orbits are the values of one operator of norm at most `C`.
  have hcell (i : ι) : ∃ A : E →L[𝕜] Y, (∀ x, A x = ⨍ y in D i, v y x ∂μ) ∧ ‖A‖ ≤ C := by
    let B := ContinuousLinearMap.pointwiseIntegral (μ.restrict (D i)) v
    have hB := ContinuousLinearMap.pointwiseIntegral_apply_of_bound (μ := μ.restrict (D i))
      (fun x ↦ (hint x).integrableOn) fun x ↦ ae_restrict_of_ae (hC x)
    have hBC := ContinuousLinearMap.norm_pointwiseIntegral_le (μ := μ.restrict (D i))
      (fun x ↦ (hint x).integrableOn) fun x ↦ ae_restrict_of_ae (hC x)
    -- Real multiples of `𝕜`-linear operators need the scalar actions to commute this way round.
    have : SMulCommClass 𝕜 ℝ Y := .symm _ _ _
    refine ⟨(μ.real (D i))⁻¹ • B, fun x ↦ by rw [FunLike.coe_smul, Pi.smul_apply, hB,
      setAverage_eq], ?_⟩
    rw [measureReal_restrict_apply_univ] at hBC
    rw [norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
    rcases (measureReal_nonneg (μ := μ) (s := D i)).eq_or_lt' with h | h
    · rw [h, inv_zero, zero_mul]
      exact C.coe_nonneg
    · rw [inv_mul_le_iff₀ h, mul_comm]
      exact hBC
  choose A hA hAC using hcell
  set w : Ω → E →L[𝕜] Y := fun ω ↦ ∑ i, (D i).indicator (fun _ ↦ A i) ω with hw_def
  have hw (i : ι) {ω : Ω} (hω : ω ∈ D i) : w ω = A i :=
    Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _) (Finset.mem_univ i) hω
      fun j _ ↦ A j
  have hw' {ω : Ω} (hω : ∀ i, ω ∉ D i) : w ω = 0 := by
    simp [hw_def, indicator_of_notMem (hω _)]
  refine ⟨w,
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyMeasurable_const.indicator (hD i),
    fun ω ↦ ?_, fun i ω hω x ↦ by rw [hw i hω, hA], fun x ↦ ?_⟩
  · by_cases h : ∃ i, ω ∈ D i
    · obtain ⟨i, hi⟩ := h
      rw [hw i hi]
      exact hAC i
    · rw [hw' (not_exists.1 h), norm_zero]
      exact C.coe_nonneg
  -- Each orbit is its own conditional expectation, which averages over the cells.
  filter_upwards [(condExp_of_aestronglyMeasurable' ha (hv x) (hint x)).symm.trans
    (condExp_ae_eq_sum_indicator_setAverage ha hD hdisj hae (hint x))] with ω hω
  rw [hω]
  by_cases h : ∃ i, ω ∈ D i
  · obtain ⟨i, hi⟩ := h
    rw [hw i hi, hA, Finset.sum_indicator_apply_of_mem (hdisj.set_pairwise _) (Finset.mem_univ i)
      hi fun j _ ↦ ⨍ y in D j, v y x ∂μ]
  · simp [hw' (not_exists.1 h), indicator_of_notMem (not_exists.1 h _)]

end OperatorField

section Matrix

variable {α F : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- *The conditional expectation on a finite discrete space is a scalar matrix.* For a finite
measure {lean}`μ` and a sub-σ-algebra {lean}`m`, the conditional expectation of every function
{lean}`g` with values in a real Banach space is almost everywhere
$`x \mapsto \sum_{y} a(x, y) \cdot g(y)`, where
$`a(x, y) = \mu[\operatorname{indicator}(\{y\}, \_ \mapsto 1) \mid m](x)` is the conditional
expectation of each singleton indicator. The matrix $`a` depends neither on {lean}`g` nor on its
target space. -/
theorem condExp_ae_eq_sum_smul (μ : Measure α) [IsFiniteMeasure μ] (m : MeasurableSpace α)
    (g : α → F) :
    μ[g | m] =ᵐ[μ] fun x ↦ ∑ y, μ[Set.indicator {y} (fun _ ↦ (1 : ℝ)) | m] x • g y := by
  classical
  -- `g` is the image of the point masses under the linear map `c ↦ ∑ y, c y • g y`.
  set L : (α → ℝ) →L[ℝ] F := ∑ y, (ContinuousLinearMap.proj y).smulRight (g y)
  have hL (c : α → ℝ) : L c = ∑ y, c y • g y := by simp [L]
  have hg : L ∘ (fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ)) = g := by
    funext z
    simp [hL, Pi.single_apply, ite_smul]
  have h := L.comp_condExp_comm (m := m) (μ := μ) (f := fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ))
    Integrable.of_finite
  rw [hg] at h
  have hproj : ∀ᵐ x ∂μ, ∀ y : α,
      μ[fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ) | m] x y =
        μ[Set.indicator {y} (fun _ ↦ (1 : ℝ)) | m] x := by
    rw [ae_all_iff]
    intro y
    have hind : (fun z : α ↦ (Pi.single z (1 : ℝ) : α → ℝ) y) =
        Set.indicator {y} (fun _ ↦ (1 : ℝ)) := by
      funext z
      simp [Pi.single_apply, Set.indicator_apply, Set.mem_singleton_iff, eq_comm]
    have hp := (ContinuousLinearMap.proj y : (α → ℝ) →L[ℝ] ℝ).comp_condExp_comm
      (m := m) (μ := μ) (f := fun z ↦ (Pi.single z (1 : ℝ) : α → ℝ))
      Integrable.of_finite
    simp only [Function.comp_def, ContinuousLinearMap.proj_apply, hind] at hp
    filter_upwards [hp] with x hx using hx
  filter_upwards [h, hproj] with x hx hp
  rw [← hx, Function.comp_apply, hL]
  simp_rw [hp]

end Matrix

end TauCeti
