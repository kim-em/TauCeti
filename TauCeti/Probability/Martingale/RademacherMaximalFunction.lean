/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Maximal
public import TauCeti.Probability.Martingale.MaximalInequality.Lp
import TauCeti.Data.ENNReal.Mul
import TauCeti.MeasureTheory.Function.StronglyMeasurable.PartialSups
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Rademacher maximal function of a discrete path

For a sequence of functions $`f : \mathbb{N} \to \Omega \to E` and a horizon $`N`, the Rademacher
maximal function $`R_N f(\omega)` = {forward}`TauCeti.rademacherMaximalNorm` over 𝕜 of
$`(f_0(\omega), \ldots, f_N(\omega))` is the largest quadratic Rademacher average
$`\left(\mathbb{E}_\varepsilon \left\|\sum_{j \le N} \varepsilon_j a_j f_j(\omega)\right\|^2\right)^{1/2}`
over scalar coefficients with $`\sum_j \|a_j\|^2 \le 1`. It was introduced by Hytönen, McIntosh and
Portal and studied further by Kemppainen. A Banach space has the Rademacher maximal function (RMF)
property when this function is bounded on $`L^p` martingales,
$`\|\sup_N R_N f\|_p \le C \sup_N \|f_N\|_p`, that is, when Doob's maximal inequality continues to
hold with $`R_N f` in place of the running maximum $`f_N^\star = \max_{j \le N} \|f_j\|`.

This file records the measure-theoretic facts used in the theory of the Rademacher maximal function
property. The function $`R_N f` is strongly measurable whenever $`f_0, \ldots, f_N` are, so it is
strongly adapted to any filtration to which $`f` is. It is monotone in the horizon and dominates the
running maximum, pointwise and hence in every {name (full := MeasureTheory.eLpNorm)}`eLpNorm`. In an
inner product space it equals the running maximum, so Doob's maximal inequality bounds its $`L^p`
norm by $`p / (p - 1)` times that of the terminal value of a martingale with values in a complete
inner product space on a finite measure space, for $`1 < p < \infty`. If two paths are within
$`\delta` of each other in $`L^p` up to time $`N`, then the $`L^p` norm of the Rademacher maximal
function of the first exceeds that of the second by at most $`(N + 1) \delta`. Hence a bound
$`\|R_N g\|_p \le C \|g N\|_p` with $`C < \infty` passes to $`L^p` limits of paths up to the horizon
$`N`.

The predicate {forward}`TauCeti.RMFBound` with field 𝕜, space $`X`, exponent $`p` and constant $`C`
records the RMF property of $`X` with exponent $`p` and constant $`C`, tested on martingales on
finite probability spaces. For a positive exponent its constant is at least $`1` on a nontrivial
space, and for $`1 < p` complete inner product spaces satisfy it with Doob's constant
$`p / (p - 1)`. The extension to general filtrations, to all horizons and to two-sided paths is in
{module -checked}`TauCeti.Probability.Martingale.RademacherMaximalFunction.OnCover`.

## Main declarations

* {forward}`TauCeti.rademacherMaximalFunction`: the Rademacher maximal function $`R_N f`.
* {forward}`TauCeti.rademacherMaximalFunction_congr`: $`R_N f (\omega)` depends only on
  $`f_0(\omega), \ldots, f_N(\omega)`.
* {forward}`TauCeti.rademacherMaximalFunction_monotone`: $`R_N f` increases with the horizon $`N`.
* {forward}`TauCeti.partialSups_norm_le_rademacherMaximalFunction` and
  {forward}`TauCeti.eLpNorm_partialSups_norm_le_eLpNorm_rademacherMaximalFunction`: domination of
  the running maximum.
* {forward}`TauCeti.rademacherMaximalFunction_eq_partialSups_norm`: in an inner product space
  $`R_N f` is the running maximum.
* {forward}`TauCeti.stronglyMeasurable_rademacherMaximalFunction`,
  {forward}`TauCeti.aestronglyMeasurable_rademacherMaximalFunction` and
  {forward}`MeasureTheory.StronglyAdapted.rademacherMaximalFunction`: measurability.
* {forward}`TauCeti.memLp_rademacherMaximalFunction`: the Rademacher maximal function of a path in
  $`L^p` is in $`L^p`.
* {forward}`TauCeti.eLpNorm_rademacherMaximalFunction_le_add`: perturbing the path by at most
  $`\delta` in $`L^p` up to the horizon $`N` raises the $`L^p` norm of its Rademacher maximal
  function by at most $`(N + 1) \delta`.
* {forward}`TauCeti.eLpNorm_rademacherMaximalFunction_le_of_forall_approx`: a bound
  $`\|R_N g\|_p \le C \|g N\|_p` passes to $`L^p` limits of paths up to the horizon $`N`.
* {forward}`MeasureTheory.Martingale.eLpNorm_rademacherMaximalFunction_le`: Doob's inequality for
  the Rademacher maximal function of a martingale with values in a complete inner product space on a
  finite measure space.
* {forward}`TauCeti.RMFBound`: the RMF property with exponent $`p` and constant $`C`.
* {forward}`TauCeti.RMFBound.one_le`, {forward}`TauCeti.rmfBound_of_innerProductSpace`: for a
  positive exponent the constant is at least $`1`, and complete inner product spaces have the RMF
  property with constant $`p / (p - 1)` for $`1 < p`.

## References

* T. Hytönen, A. McIntosh and P. Portal, _Kato's square root problem in Banach spaces_,
  J. Funct. Anal. 254 (2008), 675–726.
* M. Kemppainen, _On the Rademacher maximal function_, Studia Math. 203 (2011), 1–31.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces I_, Springer, 2016,
  §3.6.b.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*}

section NormedSpace

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

variable (𝕜) in
/-- The Rademacher maximal function $`R_N f (\omega)` of the path
$`f_0(\omega), \ldots, f_N(\omega)`: the Rademacher maximal norm of the family $`(f j \omega)`
indexed by $`j \le N`. -/
def rademacherMaximalFunction (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) : ℝ :=
  rademacherMaximalNorm 𝕜 fun j : Fin (N + 1) ↦ f j ω

variable (𝕜) in
/-- The Rademacher maximal function is the Rademacher maximal norm of the path up to time {lean}`N`.
-/
theorem rademacherMaximalFunction_def (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    rademacherMaximalFunction 𝕜 f N ω = rademacherMaximalNorm 𝕜 fun j : Fin (N + 1) ↦ f j ω :=
  (rfl)

/-- The Rademacher maximal function is nonnegative. -/
theorem rademacherMaximalFunction_nonneg (f : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    0 ≤ rademacherMaximalFunction 𝕜 f N ω :=
  rademacherMaximalNorm_nonneg _

/-- The Rademacher maximal function of a path at {lean}`ω` depends only on the values of the path at
{lean}`ω` up to time {lean}`N`: paths agreeing there, possibly at points of different spaces, have
the same Rademacher maximal function. -/
theorem rademacherMaximalFunction_congr {Ω' : Type*} {f : ℕ → Ω → E} {g : ℕ → Ω' → E} {N : ℕ}
    {ω : Ω} {ω' : Ω'} (h : ∀ j ≤ N, f j ω = g j ω') :
    rademacherMaximalFunction 𝕜 f N ω = rademacherMaximalFunction 𝕜 g N ω' :=
  congrArg (rademacherMaximalNorm 𝕜) (funext fun j ↦ h j (Nat.le_of_lt_succ j.isLt))

/-- Every value of the path up to time {lean}`N` has norm at most the Rademacher maximal function.
-/
theorem norm_le_rademacherMaximalFunction (f : ℕ → Ω → E) {j N : ℕ} (hj : j ≤ N) (ω : Ω) :
    ‖f j ω‖ ≤ rademacherMaximalFunction 𝕜 f N ω :=
  norm_le_rademacherMaximalNorm (fun i : Fin (N + 1) ↦ f i ω) ⟨j, Nat.lt_succ_of_le hj⟩

/-- The Rademacher maximal function increases with the horizon. -/
theorem rademacherMaximalFunction_monotone (f : ℕ → Ω → E) (ω : Ω) :
    Monotone fun N ↦ rademacherMaximalFunction 𝕜 f N ω := fun _ _ hMN ↦
  (Fin.castLE_injective (Nat.succ_le_succ hMN)).rademacherMaximalNorm_comp_le
    (fun j : Fin (_ + 1) ↦ f j ω)

/-- The running maximum $`\max_{j \le N} \|f_j\|` is at most the Rademacher maximal function. -/
theorem partialSups_norm_le_rademacherMaximalFunction (f : ℕ → Ω → E) (N : ℕ) :
    partialSups (fun j ω ↦ ‖f j ω‖) N ≤ rademacherMaximalFunction 𝕜 f N :=
  partialSups_le _ _ _ fun _ hj ω ↦ norm_le_rademacherMaximalFunction f hj ω

/-- The {name}`eLpNorm` of the running maximum is at most that of the Rademacher maximal function.
-/
theorem eLpNorm_partialSups_norm_le_eLpNorm_rademacherMaximalFunction [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → E} {N : ℕ} (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ)
    (p : ℝ≥0∞) :
    eLpNorm (partialSups (fun j ω ↦ ‖f j ω‖) N) p μ ≤
      eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ := by
  refine eLpNorm_mono_real (aestronglyMeasurable_partialSups fun j hj ↦ (hf j hj).norm)
    fun ω ↦ ?_
  have h0 : 0 ≤ partialSups (fun j ω ↦ ‖f j ω‖) N ω :=
    (norm_nonneg _).trans (le_partialSups_of_le (fun j ω ↦ ‖f j ω‖) (Nat.zero_le N) ω)
  rw [Real.norm_of_nonneg h0]
  exact partialSups_norm_le_rademacherMaximalFunction f N ω

end NormedSpace

/-- In an inner product space the Rademacher maximal function is the running maximum
$`\max_{j \le N} \|f_j\|`. -/
theorem rademacherMaximalFunction_eq_partialSups_norm {𝕜 H : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H] (f : ℕ → Ω → H) (N : ℕ) :
    rademacherMaximalFunction 𝕜 f N = partialSups (fun j ω ↦ ‖f j ω‖) N := by
  refine le_antisymm (fun ω ↦ ?_) (partialSups_norm_le_rademacherMaximalFunction f N)
  rw [rademacherMaximalFunction_def, rademacherMaximalNorm_eq_iSup_norm]
  have hle (j : Fin (N + 1)) : ‖f j ω‖ ≤ partialSups (fun j ω ↦ ‖f j ω‖) N ω :=
    le_partialSups_of_le (fun j ω ↦ ‖f j ω‖) (Nat.le_of_lt_succ j.isLt) ω
  exact Real.iSup_le hle ((norm_nonneg _).trans (hle 0))

section Measurability

variable {m : MeasurableSpace Ω} {μ : Measure Ω}

section SeminormedAddCommGroup

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : ℕ → Ω → E} {N : ℕ}

/-- The Rademacher maximal function of strongly measurable functions is strongly measurable. -/
theorem stronglyMeasurable_rademacherMaximalFunction
    (hf : ∀ j ≤ N, StronglyMeasurable (f j)) :
    StronglyMeasurable (rademacherMaximalFunction 𝕜 f N) :=
  (continuous_rademacherMaximalNorm 𝕜).comp_stronglyMeasurable <|
    StronglyMeasurable.of_eval fun j ↦ hf j (Nat.le_of_lt_succ j.isLt)

/-- The Rademacher maximal function of a.e. strongly measurable functions is a.e. strongly
measurable. -/
theorem aestronglyMeasurable_rademacherMaximalFunction
    (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ) :
    AEStronglyMeasurable (rademacherMaximalFunction 𝕜 f N) μ :=
  (continuous_rademacherMaximalNorm 𝕜).comp_aestronglyMeasurable <|
    AEStronglyMeasurable.of_eval fun j ↦ hf j (Nat.le_of_lt_succ j.isLt)

end SeminormedAddCommGroup

/-- The Rademacher maximal function of a path in $`L^p` is in $`L^p`. -/
theorem memLp_rademacherMaximalFunction {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {f : ℕ → Ω → E} {N : ℕ} {p : ℝ≥0∞} (hf : ∀ j ≤ N, MemLp (f j) p μ) :
    MemLp (rademacherMaximalFunction 𝕜 f N) p μ := by
  have hsum : MemLp (fun ω ↦ ∑ j : Fin (N + 1), ‖f j ω‖) p μ :=
    memLp_finsetSum _ fun j _ ↦ (hf j (Nat.le_of_lt_succ j.isLt)).norm
  refine hsum.of_le (aestronglyMeasurable_rademacherMaximalFunction fun j hj ↦
    (hf j hj).aestronglyMeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rademacherMaximalFunction_nonneg f N ω),
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)]
  exact rademacherMaximalNorm_le_sum_norm _

/-- If two paths are within {lean}`δ` of each other in $`L^p` up to time {lean}`N`, $`1 \le p`, then
the $`L^p` norm of the Rademacher maximal function of the first is at most that of the second plus
$`(N + 1) \delta`. -/
theorem eLpNorm_rademacherMaximalFunction_le_add {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f g : ℕ → Ω → E} {N : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ) (hg : ∀ j ≤ N, AEStronglyMeasurable (g j) μ)
    {δ : ℝ≥0∞} (hfg : ∀ j ≤ N, eLpNorm (f j - g j) p μ ≤ δ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ ≤
      eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + (N + 1) * δ := by
  -- Pointwise, `R f ≤ R g + R (f - g) ≤ R g + ∑ j ≤ N, ‖f j - g j‖`.
  have hpt (ω : Ω) : rademacherMaximalFunction 𝕜 f N ω ≤
      rademacherMaximalFunction 𝕜 g N ω + ∑ j : Fin (N + 1), ‖(f j - g j) ω‖ := by
    have h := rademacherMaximalNorm_add_le (𝕜 := 𝕜) (fun j : Fin (N + 1) ↦ g j ω)
      (fun j : Fin (N + 1) ↦ f j ω - g j ω)
    -- The sum of the two families is `j ↦ f j ω`.
    simp only [Pi.add_def, add_sub_cancel] at h
    exact h.trans (add_le_add le_rfl (rademacherMaximalNorm_le_sum_norm _))
  calc eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ
      ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N +
          ∑ j : Fin (N + 1), fun ω ↦ ‖(f j - g j) ω‖) p μ := by
        refine eLpNorm_mono_real (aestronglyMeasurable_rademacherMaximalFunction hf) fun ω ↦ ?_
        rw [Real.norm_of_nonneg (rademacherMaximalFunction_nonneg f N ω)]
        simpa [Finset.sum_apply] using hpt ω
    _ ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ +
          ∑ j : Fin (N + 1), eLpNorm (fun ω ↦ ‖(f j - g j) ω‖) p μ :=
        (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_sum_le hp))
    _ ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + ∑ _j : Fin (N + 1), δ := by
        gcongr with j
        have hj := Nat.le_of_lt_succ j.isLt
        have hd := (hf j hj).sub (hg j hj)
        exact (eLpNorm_congr_eNorm_ae hd.norm hd (.of_forall fun _ ↦ eNorm_norm _)).trans_le
          (hfg j hj)
    _ = eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + (N + 1) * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- *Approximation preserves a Rademacher maximal bound.* Let $`1 \le p` and $`C < \infty`. If a
path {lean}`f` can be approximated in $`L^p` up to time {lean}`N`, within every $`\delta > 0`, by
paths $`g` with $`\|R_N g\|_p \le C \|g N\|_p`, then $`\|R_N f\|_p \le C \|f N\|_p`. -/
theorem eLpNorm_rademacherMaximalFunction_le_of_forall_approx {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℕ → Ω → E} {N : ℕ} {p C : ℝ≥0∞}
    (hp : 1 ≤ p) (hC : C ≠ ∞) (hf : ∀ j ≤ N, AEStronglyMeasurable (f j) μ)
    (h : ∀ δ : NNReal, 0 < δ → ∃ g : ℕ → Ω → E, (∀ j ≤ N, AEStronglyMeasurable (g j) μ) ∧
      (∀ j ≤ N, eLpNorm (f j - g j) p μ ≤ δ) ∧
      eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ ≤ C * eLpNorm (g N) p μ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ ≤ C * eLpNorm (f N) p μ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  -- Approximate within `δ`, where `(C + N + 1) δ < ε`.
  have hK : C + (N + 1) ≠ ∞ := by finiteness
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hK (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨g, hg, hfg, hR⟩ := h δ hδ
  calc eLpNorm (rademacherMaximalFunction 𝕜 f N) p μ
      ≤ eLpNorm (rademacherMaximalFunction 𝕜 g N) p μ + (N + 1) * δ :=
        eLpNorm_rademacherMaximalFunction_le_add hp hf hg hfg
    _ ≤ C * (eLpNorm (f N) p μ + δ) + (N + 1) * δ := by
        gcongr
        refine hR.trans (mul_le_mul_right ?_ C)
        calc eLpNorm (g N) p μ
            ≤ eLpNorm (f N) p μ + eLpNorm (g N - f N) p μ := by
              simpa using eLpNorm_add_le (f := f N) (g := g N - f N) hp
          _ ≤ eLpNorm (f N) p μ + δ := by
              rw [eLpNorm_congr_eNorm_ae ((hg N le_rfl).sub (hf N le_rfl))
                ((hf N le_rfl).sub (hg N le_rfl)) (.of_forall fun _ ↦ eNorm_sub_rev _ _)]
              exact add_le_add le_rfl (hfg N le_rfl)
    _ = C * eLpNorm (f N) p μ + (C + (N + 1)) * δ := by ring
    _ ≤ C * eLpNorm (f N) p μ + ε := by
        gcongr
        rw [mul_comm]
        exact hδε.le

end Measurability

end TauCeti

namespace MeasureTheory

open TauCeti

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}

/-- The Rademacher maximal function of a strongly adapted sequence is strongly adapted. -/
theorem StronglyAdapted.rademacherMaximalFunction {𝕜 E : Type*} [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {f : ℕ → Ω → E} {ℱ : Filtration ℕ m}
    (hf : StronglyAdapted ℱ f) : StronglyAdapted ℱ (TauCeti.rademacherMaximalFunction 𝕜 f) :=
  fun _ ↦ stronglyMeasurable_rademacherMaximalFunction fun j hj ↦ (hf j).mono (ℱ.mono hj)

/-- *Doob's inequality for the Rademacher maximal function in an inner product space.* For a
martingale with values in a complete inner product space on a finite measure space and
$`1 < p < \infty`, the $`L^p` norm of the Rademacher maximal function up to time {lean}`N` is at
most $`p / (p - 1)` times the $`L^p` norm of the value at time {lean}`N`. -/
theorem Martingale.eLpNorm_rademacherMaximalFunction_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H]
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m}
    {f : ℕ → Ω → H} (hf : Martingale f ℱ μ) (N : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (TauCeti.rademacherMaximalFunction 𝕜 f N) p μ ≤ p / (p - 1) * eLpNorm (f N) p μ := by
  rw [rademacherMaximalFunction_eq_partialSups_norm]
  exact hf.eLpNorm_partialSups_norm_le N hp hp_top

end MeasureTheory

namespace TauCeti

open scoped NNReal

section RMF

variable (𝕜 X : Type*) [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X]

/-- {lean}`X` has the _Rademacher maximal function property_ (RMF) over {lean}`𝕜` with exponent
{lean}`p` and constant {lean}`C`: for every martingale $`f` on a finite probability space and every
horizon $`N`, $`\|R_N f\|_{L^p} \le C \|f N\|_{L^p}`, where $`R_N f` is
{name}`TauCeti.rademacherMaximalFunction`.

The exponent is meant to be at least $`1` and {lean}`X` complete. For $`p \le 0` both sides are
$`\operatorname{eLpNorm}(\_, 0, \_) = 0`, so the predicate holds trivially. For an incomplete
{lean}`X`, {name}`Martingale` uses Mathlib's conditional expectation, which degenerates there (its
$`L^1` part is $`0`), so the predicate tests a different class of sequences and is only a junk
value. Theorems about it assume what they need. -/
def RMFBound (p : ℝ) (C : ℝ≥0) : Prop :=
  ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ N : ℕ,
    eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν ≤ C * eLpNorm (f N) (.ofReal p) ν

variable {𝕜 X} {p : ℝ} {C : ℝ≥0}

/-- Characterization of {name}`TauCeti.RMFBound` by its defining inequality. -/
theorem rmfBound_iff : RMFBound 𝕜 X p C ↔
    ∀ (S : Type) [Fintype S] [a : MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (F : Filtration ℕ a) (f : ℕ → S → X), Martingale f F ν → ∀ N : ℕ,
      eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν ≤
        C * eLpNorm (f N) (.ofReal p) ν :=
  Iff.rfl

/-- An RMF bound applied to a martingale on a finite probability space. -/
theorem RMFBound.eLpNorm_le (h : RMFBound 𝕜 X p C) {S : Type} [Finite S] [a : MeasurableSpace S]
    {ν : Measure S} [IsProbabilityMeasure ν] {F : Filtration ℕ a} {f : ℕ → S → X}
    (hf : Martingale f F ν) (N : ℕ) :
    eLpNorm (rademacherMaximalFunction 𝕜 f N) (.ofReal p) ν ≤ C * eLpNorm (f N) (.ofReal p) ν :=
  have := Fintype.ofFinite S
  h S ν F f hf N

/-- An RMF bound holds for every larger constant. -/
theorem RMFBound.mono (h : RMFBound 𝕜 X p C) {D : ℝ≥0} (hCD : C ≤ D) : RMFBound 𝕜 X p D :=
  fun S _ _ ν _ F f hf N ↦ (h S ν F f hf N).trans (mul_le_mul' (by exact_mod_cast hCD) le_rfl)

/-- An RMF bound of a nontrivial space with positive exponent has constant at least $`1`, as the
constant martingales show. -/
theorem RMFBound.one_le [Nontrivial X] (h : RMFBound 𝕜 X p C) (hp : 0 < p) : 1 ≤ C := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hR : eLpNorm (fun _ : Unit ↦ x) (.ofReal p) (Measure.dirac ()) ≤
      eLpNorm (rademacherMaximalFunction 𝕜 (fun _ _ ↦ x) 0) (.ofReal p) (Measure.dirac ()) :=
    eLpNorm_mono aestronglyMeasurable_const fun ω ↦
      (norm_le_rademacherMaximalFunction (𝕜 := 𝕜) (fun _ _ ↦ x) le_rfl ω).trans
        (Real.le_norm_self _)
  have hb : ‖x‖ₑ ≤ C * ‖x‖ₑ := by
    have := hR.trans (h.eLpNorm_le (martingale_const (Filtration.const ℕ _ le_rfl) _ x) 0)
    simpa [eLpNorm_const _ hp' (NeZero.ne _)] using this
  exact_mod_cast ENNReal.one_le_of_le_mul_left (by simpa using hx) eNorm_ne_top hb

/-- *Inner product spaces have the RMF property.* For $`1 < p`, a complete inner product space over
{lean}`𝕜` has the RMF property with exponent {lean}`p` and Doob's constant $`p / (p - 1)`, since
there the Rademacher maximal function is the running maximum. -/
theorem rmfBound_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H] (hp : 1 < p) :
    RMFBound 𝕜 H p (p / (p - 1)).toNNReal := by
  intro S _ _ ν _ F f hf N
  have hp' : 1 < ENNReal.ofReal p := by simpa using hp
  refine (hf.eLpNorm_rademacherMaximalFunction_le N hp' ENNReal.ofReal_ne_top).trans_eq ?_
  -- `ENNReal.ofReal p / (ENNReal.ofReal p - 1) = ENNReal.ofReal (p / (p - 1))`, and
  -- `ENNReal.ofReal x` is by definition the coercion of `x.toNNReal`.
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
    ← ENNReal.ofReal_div_of_pos (sub_pos.2 hp), ENNReal.ofReal]

end RMF

end TauCeti
