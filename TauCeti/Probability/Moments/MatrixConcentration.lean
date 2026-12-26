/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
public import TauCeti.Probability.Moments.Chebyshev
public import TauCeti.Probability.Moments.Sample.Mean
import scripts.DocRoles

set_option doc.verso true

/-!
# Elementary concentration of random matrices from entrywise second moments

Let $`\mu` be any measure, {forward_lean}`(S : Ω → Matrix m n E)` a matrix-valued function and $`A`
a fixed matrix. Suppose every squared entrywise deviation is integrable with
$`\int \|S(\omega, k, l) - A(k, l)\|^2 \, d\mu \le v`. For $`\eta > 0`, Chebyshev's inequality for
each of the $`\operatorname{card} m \cdot \operatorname{card} n` entries, followed by a union bound,
bounds the measure of the deviation event:

$$`\mu\{\omega \mid \exists k\, l,\ \eta < \|S(\omega, k, l) - A(k, l)\|\} \le \operatorname{ENNReal.ofReal}(\operatorname{card} m \cdot \operatorname{card} n \cdot v / \eta^2)`.

On a probability space, every deterministic consequence of entrywise $`\eta`-closeness therefore
holds with probability at least
$`1 - \operatorname{card} m \cdot \operatorname{card} n \cdot v / \eta^2`. For square matrices over
$`\mathbb{R}` or $`\mathbb{C}` the entrywise-to-spectral comparison of
{module}`TauCeti.Analysis.Matrix.Eigenvalues.Basic` turns this into simultaneous high-probability
control of every sorted eigenvalue, up to the dimension factor $`\operatorname{card} n`. For
rectangular matrices over $`\mathbb{R}` or $`\mathbb{C}` the entrywise-to-operator comparison of
{module}`TauCeti.Analysis.Matrix.EntrywiseOpNorm` bounds the operator norm of the Euclidean action
of $`S - A` by $`\sqrt{\operatorname{card} m} \cdot \eta \cdot \sqrt{\operatorname{card} n}`, which
is $`\operatorname{card} n \cdot \eta` for square matrices.

The entrywise measure bound needs no measurability assumption on the entries: Chebyshev's inequality
uses the integrability of the squared deviations. For the probability conclusions,
$`1 - \mu s^c \le \mu s` holds for every set on a probability space. Measurability of the deviation
event is recorded separately.

Finally, for real samples $`V(i)`, every entry of the empirical second-moment matrix
{name}`TauCeti.sampleSecondMoment` is the sample mean of the products $`V(i, k) \cdot V(i, l)`. When
those products are pairwise independent with common mean $`M(k, l)` and second moments about it at
most $`v`, the entry has mean-square error at most $`v / r` for $`r` samples. Feeding this into the
eigenvalue bound with $`\eta = c / (2 d)`, where $`d` is the dimension, shows that, with probability
at least $`1 - 4 d^4 v / (r c^2)`, every eigenvalue of the population matrix $`M` that is at least
$`c` stays at least $`c / 2` for the empirical matrix.

## Main statements

* {forward}`TauCeti.measure_exists_lt_norm_sub_le`: the entrywise Chebyshev union bound.
* {forward}`TauCeti.measurableSet_exists_lt_norm_sub`: the entrywise deviation event is measurable
  when the entries are.
* {forward}`TauCeti.one_sub_le_measure_of_entry_le`: with probability at least
  $`1 - \operatorname{card} m \cdot \operatorname{card} n \cdot v / \eta^2`, every consequence of
  entrywise $`\eta`-closeness holds.
* {forward}`TauCeti.one_sub_le_measure_forall_abs_eigenvalues₀_sub_le`: eigenvalue concentration.
* {forward}`TauCeti.one_sub_le_measure_forall_eigenvalues₀_sub_le`: the one-sided eigenvalue floor.
* {forward}`TauCeti.one_sub_le_measure_forall_norm_toEuclideanLin_sub_le`: rectangular operator
  concentration.
* {forward}`TauCeti.one_sub_le_measure_forall_norm_toEuclideanLin_sub_le_square`: square operator
  concentration.
* {forward}`TauCeti.integral_sampleSecondMoment_apply_sub_sq_le`: the mean-square error of an entry
  of the empirical second-moment matrix.
* {forward}`TauCeti.one_sub_le_measure_forall_half_le_eigenvalues₀_sampleSecondMoment`: the
  empirical second-moment matrix keeps every population eigenvalue above $`c` above $`c / 2`.

## References

* R. Vershynin, _High-Dimensional Probability_ (2018), §1.2 (Chebyshev's inequality) and §4.7
  (covariance estimation).
* R. A. Horn, C. R. Johnson, _Matrix Analysis_, 2nd ed. (2013), Theorem 4.3.1 (Weyl's inequality).
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti

variable {Ω m n : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype m] [Fintype n]

section Entrywise

variable {E : Type*} {S : Ω → Matrix m n E} {A : Matrix m n E} {v η : ℝ}

/-- *Entrywise Chebyshev union bound.* For any measure {lean}`μ`, if every squared entrywise
deviation of a matrix-valued function {lean}`S` from a fixed matrix {lean}`A` is integrable with
integral at most {lean}`v`, then the measure of the event where some entry deviates by more than
$`\eta > 0` is at most
$`\operatorname{ENNReal.ofReal}(\operatorname{card} m \cdot \operatorname{card} n \cdot v / \eta^2)`. -/
theorem measure_exists_lt_norm_sub_le [Norm E] [Sub E]
    (hint : ∀ k l, Integrable (fun ω ↦ ‖S ω k l - A k l‖ ^ 2) μ)
    (hmoment : ∀ k l, ∫ ω, ‖S ω k l - A k l‖ ^ 2 ∂μ ≤ v) (hη : 0 < η) :
    μ {ω | ∃ k l, η < ‖S ω k l - A k l‖} ≤
      ENNReal.ofReal (Fintype.card m * Fintype.card n * v / η ^ 2) := by
  have hentry (k : m) (l : n) : μ {ω | η < ‖S ω k l - A k l‖} ≤ ENNReal.ofReal (v / η ^ 2) :=
    meas_gt_le_div_sq_of_integral_sq_le (hint k l) (hmoment k l) hη
  calc μ {ω | ∃ k l, η < ‖S ω k l - A k l‖}
      = μ (⋃ k, ⋃ l, {ω | η < ‖S ω k l - A k l‖}) := by simp only [Set.ofPred_exists]
    _ ≤ ∑ k, ∑ l, μ {ω | η < ‖S ω k l - A k l‖} :=
        (measure_iUnion_fintype_le μ _).trans
          (Finset.sum_le_sum fun k _ ↦ measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _k : m, ∑ _l : n, ENNReal.ofReal (v / η ^ 2) := by gcongr with k _ l _; exact hentry k l
    _ = ENNReal.ofReal (Fintype.card m * Fintype.card n * v / η ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

omit [Fintype m] [Fintype n] in
/-- For countable row and column index types, the event that some entry of a random matrix deviates
from a fixed matrix by more than {lean}`η` is measurable when every entry is measurable. -/
theorem measurableSet_exists_lt_norm_sub [SeminormedAddGroup E] [Countable m] [Countable n]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSub E]
    (hS : ∀ k l, Measurable fun ω ↦ S ω k l) (η : ℝ) :
    MeasurableSet {ω | ∃ k l, η < ‖S ω k l - A k l‖} := by
  simp only [Set.ofPred_exists]
  exact .iUnion fun k ↦ .iUnion fun l ↦
    measurableSet_lt measurable_const
      (continuous_norm.measurable.comp ((hS k l).sub_const (A k l)))

/-- *High-probability entrywise closeness.* On a probability space, if every entrywise deviation of
a random matrix {lean}`S` from a fixed matrix {lean}`A` has second moment at most {lean}`v`, then
any set {lean}`s` containing every outcome at which all entries of {lean}`S` are within $`\eta > 0`
of those of {lean}`A` has probability at least
$`1 - \operatorname{card} m \cdot \operatorname{card} n \cdot v / \eta^2`. -/
theorem one_sub_le_measure_of_entry_le [Norm E] [Sub E] [IsProbabilityMeasure μ] {s : Set Ω}
    (hint : ∀ k l, Integrable (fun ω ↦ ‖S ω k l - A k l‖ ^ 2) μ)
    (hmoment : ∀ k l, ∫ ω, ‖S ω k l - A k l‖ ^ 2 ∂μ ≤ v) (hη : 0 < η)
    (hs : ∀ ω, (∀ k l, ‖S ω k l - A k l‖ ≤ η) → ω ∈ s) :
    1 - ENNReal.ofReal (Fintype.card m * Fintype.card n * v / η ^ 2) ≤ μ s := by
  have hcompl : sᶜ ⊆ {ω | ∃ k l, η < ‖S ω k l - A k l‖} := fun ω hω ↦
    by_contra fun h ↦ hω (hs ω fun k l ↦ not_lt.1 fun hlt ↦ h ⟨k, l, hlt⟩)
  calc 1 - ENNReal.ofReal (Fintype.card m * Fintype.card n * v / η ^ 2)
      ≤ 1 - μ sᶜ :=
        tsub_le_tsub_left ((measure_mono hcompl).trans
          (measure_exists_lt_norm_sub_le hint hmoment hη)) 1
    _ ≤ μ s := Measure.one_sub_measure_compl_le μ s

end Entrywise

section Spectral

variable {𝕜 : Type*} [RCLike 𝕜] [DecidableEq n] [IsProbabilityMeasure μ]
  {S : Ω → Matrix n n 𝕜} {A : Matrix n n 𝕜} {v η : ℝ}

/-- *Eigenvalue concentration.* If every entrywise deviation of a random Hermitian matrix {lean}`S`
from a fixed Hermitian matrix {lean}`A` has second moment at most {lean}`v`, then with probability
at least $`1 - (\operatorname{card} n)^2 v / \eta^2` every sorted eigenvalue of {lean}`S` is within
$`\operatorname{card} n \cdot \eta` of the corresponding eigenvalue of {lean}`A`. -/
theorem one_sub_le_measure_forall_abs_eigenvalues₀_sub_le (hS : ∀ ω, (S ω).IsHermitian)
    (hA : A.IsHermitian) (hint : ∀ k l, Integrable (fun ω ↦ ‖S ω k l - A k l‖ ^ 2) μ)
    (hmoment : ∀ k l, ∫ ω, ‖S ω k l - A k l‖ ^ 2 ∂μ ≤ v) (hη : 0 < η) :
    1 - ENNReal.ofReal (Fintype.card n ^ 2 * v / η ^ 2) ≤
      μ {ω | ∀ k, |(hS ω).eigenvalues₀ k - hA.eigenvalues₀ k| ≤ Fintype.card n * η} := by
  rw [sq (Fintype.card n : ℝ)]
  exact one_sub_le_measure_of_entry_le hint hmoment hη fun ω h k ↦
    (hS ω).abs_eigenvalues₀_sub_le_of_entry_le hA h k

/-- *One-sided eigenvalue floor.* Under the hypotheses of
{name}`TauCeti.one_sub_le_measure_forall_abs_eigenvalues₀_sub_le`, with probability at least
$`1 - (\operatorname{card} n)^2 v / \eta^2` every sorted eigenvalue of {lean}`S` is at least the
corresponding eigenvalue of {lean}`A` minus $`\operatorname{card} n \cdot \eta`. -/
theorem one_sub_le_measure_forall_eigenvalues₀_sub_le (hS : ∀ ω, (S ω).IsHermitian)
    (hA : A.IsHermitian) (hint : ∀ k l, Integrable (fun ω ↦ ‖S ω k l - A k l‖ ^ 2) μ)
    (hmoment : ∀ k l, ∫ ω, ‖S ω k l - A k l‖ ^ 2 ∂μ ≤ v) (hη : 0 < η) :
    1 - ENNReal.ofReal (Fintype.card n ^ 2 * v / η ^ 2) ≤
      μ {ω | ∀ k, hA.eigenvalues₀ k - Fintype.card n * η ≤ (hS ω).eigenvalues₀ k} :=
  (one_sub_le_measure_forall_abs_eigenvalues₀_sub_le hS hA hint hmoment hη).trans <|
    measure_mono fun _ h k ↦ by linarith [(abs_le.1 (h k)).1]

/-- *Operator concentration for rectangular matrices.* If every entrywise deviation of a random
$`m \times n` matrix {lean}`S` from a fixed matrix {lean}`A` has second moment at most {lean}`v`,
then with probability at least
$`1 - \operatorname{card} m \cdot \operatorname{card} n \cdot v / \eta^2` the Euclidean action of
$`S - A` has operator norm at most
$`\sqrt{\operatorname{card} m} \cdot \eta \cdot \sqrt{\operatorname{card} n}`, that is,
$`\|(S - A) x\| \le \sqrt{\operatorname{card} m} \cdot \eta \cdot \sqrt{\operatorname{card} n} \cdot \|x\|`
for every $`x`. -/
theorem one_sub_le_measure_forall_norm_toEuclideanLin_sub_le
    {S : Ω → Matrix m n 𝕜} {A : Matrix m n 𝕜}
    (hint : ∀ k l, Integrable (fun ω ↦ ‖S ω k l - A k l‖ ^ 2) μ)
    (hmoment : ∀ k l, ∫ ω, ‖S ω k l - A k l‖ ^ 2 ∂μ ≤ v) (hη : 0 < η) :
    1 - ENNReal.ofReal (Fintype.card m * Fintype.card n * v / η ^ 2) ≤
      μ {ω | ∀ x : EuclideanSpace 𝕜 n,
        ‖toEuclideanLin (S ω - A) x‖ ≤
          √(Fintype.card m) * η * √(Fintype.card n) * ‖x‖} :=
  one_sub_le_measure_of_entry_le hint hmoment hη fun ω h x ↦
    norm_toEuclideanLin_le_of_entry_le (A := S ω - A) (fun k l ↦ by
      simpa only [Matrix.sub_apply] using h k l) x

/-- *Operator concentration for square matrices.* If every entrywise deviation of a random square
matrix {lean}`S` from a fixed matrix {lean}`A` has second moment at most {lean}`v`, then with
probability at least $`1 - (\operatorname{card} n)^2 v / \eta^2` the Euclidean action of $`S - A`
has operator norm at most $`\operatorname{card} n \cdot \eta`. -/
theorem one_sub_le_measure_forall_norm_toEuclideanLin_sub_le_square
    (hint : ∀ k l, Integrable (fun ω ↦ ‖S ω k l - A k l‖ ^ 2) μ)
    (hmoment : ∀ k l, ∫ ω, ‖S ω k l - A k l‖ ^ 2 ∂μ ≤ v) (hη : 0 < η) :
    1 - ENNReal.ofReal (Fintype.card n ^ 2 * v / η ^ 2) ≤
      μ {ω | ∀ x : EuclideanSpace 𝕜 n,
        ‖toEuclideanLin (S ω - A) x‖ ≤ Fintype.card n * η * ‖x‖} := by
  rw [sq (Fintype.card n : ℝ)]
  exact one_sub_le_measure_of_entry_le hint hmoment hη fun ω h ↦
    norm_toEuclideanLin_le_of_entry_le_square (A := S ω - A) fun k l ↦ by
      simpa only [Matrix.sub_apply] using h k l

end Spectral

section SampleSecondMoment

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq n] [IsProbabilityMeasure μ]
  {V : ι → Ω → n → ℝ}
  {M : Matrix n n ℝ} {v : ℝ}

omit [Fintype n] [DecidableEq n] in
/-- *Mean-square error of an empirical second moment.* For real random vectors $`V(i)`, if the
products $`V(i, k) \cdot V(i, l)` of two fixed coordinates are square-integrable, pairwise
independent and have a common mean {lean}`M k l`, and each has second moment about {lean}`M k l` at
most {lean}`v`, then the $`(k, l)` entry of the empirical second-moment matrix has mean-square error
at most $`v / r`, where $`r` is the number of samples. -/
theorem integral_sampleSecondMoment_apply_sub_sq_le {k l : n}
    (hV : ∀ i, MemLp (fun ω ↦ V i ω k * V i ω l) 2 μ)
    (hmean : ∀ i, μ[fun ω ↦ V i ω k * V i ω l] = M k l)
    (hindep : Pairwise fun i j ↦ (fun ω ↦ V i ω k * V i ω l) ⟂ᵢ[μ] fun ω ↦ V j ω k * V j ω l)
    (hv : ∀ i, ∫ ω, (V i ω k * V i ω l - M k l) ^ 2 ∂μ ≤ v) :
    ∫ ω, (sampleSecondMoment (V · ω) k l - M k l) ^ 2 ∂μ ≤ v / Fintype.card ι := by
  simp only [sampleSecondMoment_apply, star_trivial]
  simpa only [Real.norm_eq_abs, sq_abs] using
    integral_norm_finiteMean_sub_sq_le_of_forall_le hV hmean hindep
      (by simpa only [Real.norm_eq_abs, sq_abs] using hv)

/-- *Eigenvalue floor for the empirical second-moment matrix.* Let $`V(i)` be $`r` real random
vectors of dimension $`d`. Suppose that for every pair of coordinates $`k, l` the products
$`V(i, k) \cdot V(i, l)` are square-integrable, pairwise independent and have a common mean
$`M(k, l)`, with second moments about it at most {lean}`v`, and that {lean}`M` is symmetric. Then
for every $`c > 0`, with probability at least $`1 - 4 d^4 v / (r c^2)`, every sorted eigenvalue of
{lean}`M` that is at least {lean}`c` has the corresponding eigenvalue of the empirical second-moment
matrix at least $`c / 2`. -/
theorem one_sub_le_measure_forall_half_le_eigenvalues₀_sampleSecondMoment (hM : M.IsHermitian)
    (hV : ∀ k l i, MemLp (fun ω ↦ V i ω k * V i ω l) 2 μ)
    (hmean : ∀ k l i, μ[fun ω ↦ V i ω k * V i ω l] = M k l)
    (hindep : ∀ k l,
      Pairwise fun i j ↦ (fun ω ↦ V i ω k * V i ω l) ⟂ᵢ[μ] fun ω ↦ V j ω k * V j ω l)
    (hv : ∀ k l i, ∫ ω, (V i ω k * V i ω l - M k l) ^ 2 ∂μ ≤ v) {c : ℝ} (hc : 0 < c) :
    1 - ENNReal.ofReal (4 * Fintype.card n ^ 4 * v / (Fintype.card ι * c ^ 2)) ≤
      μ {ω | ∀ k, c ≤ hM.eigenvalues₀ k →
        c / 2 ≤ (isHermitian_sampleSecondMoment (V · ω)).eigenvalues₀ k} := by
  set d := Fintype.card n
  -- In dimension `0` there are no eigenvalues, so the event is certain.
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have huniv : {ω | ∀ k : Fin d, c ≤ hM.eigenvalues₀ k →
        c / 2 ≤ (isHermitian_sampleSecondMoment (V · ω)).eigenvalues₀ k} = Set.univ :=
      Set.eq_univ_of_forall fun _ k ↦ (Fin.cast hd k).elim0
    rw [huniv, measure_univ]
    exact tsub_le_self
  have _ : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- Each entry of the empirical matrix is a square-integrable sample mean with mean-square
  -- error at most `v / r`.
  have hmemLp (k l : n) : MemLp (fun ω ↦ sampleSecondMoment (V · ω) k l - M k l) 2 μ := by
    simp only [sampleSecondMoment_apply, star_trivial, finiteMean_eq_inv_smul_sum, smul_eq_mul]
    exact ((memLp_finsetSum _ fun i _ ↦ hV k l i).const_mul _).sub (memLp_const _)
  have hfloor := one_sub_le_measure_forall_eigenvalues₀_sub_le
    (S := fun ω ↦ sampleSecondMoment (V · ω)) (v := v / Fintype.card ι) (η := c / (2 * d))
    (fun ω ↦ isHermitian_sampleSecondMoment (V · ω)) hM
    (fun k l ↦ by simpa only [Real.norm_eq_abs, sq_abs] using (hmemLp k l).integrable_sq)
    (fun k l ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using
        integral_sampleSecondMoment_apply_sub_sq_le (hV k l) (hmean k l) (hindep k l) (hv k l))
    (by positivity)
  have hbound : (d : ℝ) ^ 2 * (v / Fintype.card ι) / (c / (2 * d)) ^ 2 =
      4 * d ^ 4 * v / (Fintype.card ι * c ^ 2) := by
    field_simp
    ring
  have hshift : (d : ℝ) * (c / (2 * d)) = c / 2 := by
    field_simp
  rw [hbound, hshift] at hfloor
  exact hfloor.trans <| measure_mono fun _ h k hk ↦ by linarith [h k]

end SampleSecondMoment

end TauCeti
