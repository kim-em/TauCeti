/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p` integral is bounded by the $`p`-th power of the $`L^p` seminorm

For a finite exponent $`p \ne 0`, Mathlib's {name}`MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral`
identifies $`\operatorname{eLpNorm}(f, p, \mu)^p` with $`\int^{-} \|f\|_e^p \, d\mu` for an almost
everywhere strongly measurable $`f`. Without measurability the seminorm is $`\infty` by convention,
so the inequality $`\int^{-} \|f\|_e^p \, d\mu \le \operatorname{eLpNorm}(f, p, \mu)^p` holds for
every $`f` ({forward}`TauCeti.lintegral_rpow_enorm_le_rpow_eLpNorm`). This is the form in which a
bound on the $`L^p` seminorm is used to bound an integral, with no measurability side condition. For
a natural exponent $`n \ne 0` and measurable $`f` the identity reads
$`\int^{-} \|f\|_e^n \, d\mu = \operatorname{eLpNorm}(f, n, \mu)^n`
({forward}`TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow`); for $`n = 2` and $`f` with values in
$`[0, \infty]` it reads $`\operatorname{eLpNorm}(f, 2, \mu)^2 = \int^{-} f^2 \, d\mu`
({forward}`TauCeti.eLpNorm_two_sq_eq_lintegral_sq`). For an almost everywhere strongly measurable
$`f` and $`p \ne 0, \infty` in $`\mathbb{R}\ge0\infty`, the two sides agree
({forward}`MeasureTheory.lintegral_rpow_enorm_eq_eLpNorm_rpow`), so
$`\int^{-} \|f\|_e^p \, d\mu \le t^p` gives $`\operatorname{eLpNorm}(f, p, \mu) \le t`
({forward}`MeasureTheory.eLpNorm_le_of_lintegral_rpow_le`). In particular a pointwise bound
$`\|k x\|^q \le t^{q - p} \|f x\|^p` with $`t = \|f\|_p` integrates to $`\|k\|_q \le t`
({forward}`MeasureTheory.eLpNorm_le_of_rpow_le_rpow_mul`). For $`p \ne 0`, dividing by a constant
$`c` divides the seminorm by $`c`:
$`\operatorname{eLpNorm}(\|f\|_e / c, p, \mu) = \operatorname{eLpNorm}(f, p, \mu) / c`
({forward}`MeasureTheory.eLpNorm_enorm_div_const`).

For finite nonzero exponents $`p` and $`q`, the same identification turns a comparison
$`\|f\|_q \le K \|f\|_p` of seminorms into the inequality
$`\int^{-} \|f\|_e^q \le K^q \left(\int^{-} \|f\|_e^p\right)^{q / p}` between lintegrals of powers
({forward}`MeasureTheory.eLpNorm_le_mul_eLpNorm_iff_lintegral_rpow`).

Consequently a function in $`L^p` for $`p \ne 0` is finite almost everywhere
({forward}`MeasureTheory.MemLp.ae_enorm_lt_top`), including for $`p = \infty`. For a real exponent
$`p > 0`, a function in $`L^{\operatorname{ofReal}(p)}` has finite $`p`-th power integral
$`\int^{-} \|f\|_e^p \, d\mu` ({forward}`MeasureTheory.MemLp.lintegral_enorm_rpow_ne_top`).

For an almost everywhere strongly measurable function, square integrability is equivalent to
finiteness of the lower integral of its squared extended norm
({forward}`MeasureTheory.AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top`). Hence
adding a square integrable function to one that is not square integrable gives a function whose
squared extended norm has lower integral $`\infty`
({forward}`MeasureTheory.lintegral_enorm_add_sq_eq_top_of_not_memLp`).

The same identification gives monotone convergence for the seminorm: the $`L^p` seminorm of the
supremum of an increasing sequence of functions with values in $`[0, \infty]` is the supremum of
their seminorms ({forward}`MeasureTheory.eLpNorm_iSup_eq_iSup_eLpNorm`), also for $`p = \infty`.
Fatou's lemma bounds the seminorm of an almost everywhere limit of such functions by the $`\liminf`
of their seminorms ({forward}`MeasureTheory.eLpNorm_le_liminf_eLpNorm_of_ae_tendsto`), also for
$`p = \infty`. More generally, a function dominated almost everywhere by the pointwise $`\liminf` of
such functions has seminorm at most the $`\liminf` of their seminorms
({forward}`MeasureTheory.eLpNorm_le_liminf_of_ae_le_liminf`), even when the sequence itself does not
converge. With the triangle inequality the identification gives Minkowski's inequality for series:
for $`1 \le p` the $`L^p` seminorm of the sum of a countable family of functions with values in
$`[0, \infty]` is at most the sum of their seminorms ({forward}`MeasureTheory.eLpNorm_tsum_le`). In
particular a step function $`\sum_i c_i 1_{A_i}` has $`L^p` seminorm at most
$`\sum_i c_i \mu(A_i)^{1 / p}` ({forward}`MeasureTheory.eLpNorm_tsum_indicator_const_le`).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]

namespace TauCeti

/-- For $`p \ne 0`, the integral $`\int^{-} \|f\|_e^p \, d\mu` is at most
$`\operatorname{eLpNorm}(f, p, \mu)^p`, whether or not {lean}`f` is almost everywhere strongly
measurable. -/
theorem lintegral_rpow_enorm_le_rpow_eLpNorm {p : ℝ≥0} (hp : p ≠ 0) (f : α → ε) :
    ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ ≤ eLpNorm f p μ ^ (p : ℝ) := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_nnreal_pow_eq_lintegral hp hf).ge
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.top_rpow_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))]
    exact le_top

/-- For $`n \ne 0`, the {lean}`n`-th power of the $`L^n` seminorm of an almost everywhere strongly
measurable function is the integral of $`\|f\|_e^n`. -/
theorem lintegral_enorm_pow_eq_eLpNorm_pow {n : ℕ} (hn : n ≠ 0) {f : α → ε}
    (hf : AEStronglyMeasurable f μ) : ∫⁻ x, ‖f x‖ₑ ^ n ∂μ = eLpNorm f n μ ^ n := by
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0)) (Nat.cast_ne_zero.2 hn) hf).symm

/-- The square of the $`L^2` seminorm of an almost everywhere measurable function into
$`[0, \infty]` is the integral of its square. -/
theorem eLpNorm_two_sq_eq_lintegral_sq {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  simpa using (lintegral_enorm_pow_eq_eLpNorm_pow two_ne_zero hf.aestronglyMeasurable).symm

end TauCeti

namespace MeasureTheory

/-- An almost everywhere strongly measurable function is in $`L^2` exactly when the lower
integral of its squared extended norm is finite. -/
theorem AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top
    {ε : Type*} [TopologicalSpace ε] [ENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- If an almost everywhere strongly measurable {lean}`f` is not in $`L^2` and {lean}`g` is, then
$`f + g` is not in $`L^2` either: the lower integral of its squared extended norm is $`\infty`. -/
theorem lintegral_enorm_add_sq_eq_top_of_not_memLp {E : Type*} [NormedAddCommGroup E]
    {f g : α → E} (hf : AEStronglyMeasurable f μ) (hf₂ : ¬MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ 2 ∂μ = ∞ :=
  not_lt_top_iff.1 <| mt (hf.add hg.aestronglyMeasurable).memLp_two_iff_lintegral_enorm_sq_lt_top.2
    (mt (memLp_add_iff_memLp_left hg).1 hf₂)

/-- For $`p \ne 0, \infty`, the integral of $`\|f\|_e^p` is the {lean}`p`-th power of the $`L^p`
seminorm of {lean}`f`. -/
theorem lintegral_rpow_enorm_eq_eLpNorm_rpow {f : α → ε} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ = eLpNorm f p μ ^ p.toReal := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp hf,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' (ENNReal.toReal_pos hp0 hp)]

/-- If $`\int \|k\|^q \le t^q` then $`\|k\|_q \le t`. -/
theorem eLpNorm_le_of_lintegral_rpow_le {k : α → ε} {q : ℝ≥0∞} {t : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hk : AEStronglyMeasurable k μ) (h : ∫⁻ x, ‖k x‖ₑ ^ q.toReal ∂μ ≤ t ^ q.toReal) :
    eLpNorm k q μ ≤ t := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [← ENNReal.rpow_le_rpow_iff hq', ← lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hk]
  exact h

/-- For $`p \ne 0`, the $`L^p` seminorm of {lean}`fun x => ‖f x‖ₑ / c` is {lean}`eLpNorm f p μ / c`.
-/
theorem eLpNorm_enorm_div_const {f : α → ε} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hf : AEStronglyMeasurable f μ) (c : ℝ≥0∞) :
    eLpNorm (fun x => ‖f x‖ₑ / c) p μ = eLpNorm f p μ / c := by
  simp_rw [div_eq_mul_inv, mul_comm _ c⁻¹]
  rw [eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hp), eLpNorm_eNorm _ hf]

/-- If $`\|f\|_q \le M` for $`M \ne 0, \infty`, then $`\int M^{r - q} \|f\|^q \le M^r` for every
real {lean}`r`. -/
theorem lintegral_rpow_sub_mul_rpow_enorm_le {f : α → ε} {q M : ℝ≥0∞} (r : ℝ) (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (hM0 : M ≠ 0) (hM : M ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hfM : eLpNorm f q μ ≤ M) :
    ∫⁻ x, M ^ (r - q.toReal) * ‖f x‖ₑ ^ q.toReal ∂μ ≤ M ^ r := by
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_ne_zero hM0 hM),
    lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hf]
  calc M ^ (r - q.toReal) * eLpNorm f q μ ^ q.toReal
      ≤ M ^ (r - q.toReal) * M ^ q.toReal := by gcongr
    _ = M ^ r := by rw [← ENNReal.rpow_add _ _ hM0 hM, sub_add_cancel]

/-- If $`\|k x\|^q \le t^{q - p} \|f x\|^p` pointwise, where $`t = \|f\|_p`, then $`\|k\|_q \le t`.
-/
theorem eLpNorm_le_of_rpow_le_rpow_mul {f k : α → ε} {p q : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (hf : AEStronglyMeasurable f μ)
    (hk : AEStronglyMeasurable k μ) (ht0 : eLpNorm f p μ ≠ 0) (ht : eLpNorm f p μ ≠ ∞)
    (hkf : ∀ x, ‖k x‖ₑ ^ q.toReal ≤
      eLpNorm f p μ ^ (q.toReal - p.toReal) * ‖f x‖ₑ ^ p.toReal) :
    eLpNorm k q μ ≤ eLpNorm f p μ :=
  eLpNorm_le_of_lintegral_rpow_le hq0 hq hk <| (lintegral_mono hkf).trans <|
    lintegral_rpow_sub_mul_rpow_enorm_le _ hp0 hp ht0 ht hf le_rfl

/-- *Monotone convergence for the $`L^p` seminorm.* The $`L^p` seminorm of the pointwise supremum
of an almost everywhere increasing sequence of almost everywhere measurable functions with values
in $`[0, \infty]` is the supremum of their $`L^p` seminorms. -/
theorem eLpNorm_iSup_eq_iSup_eLpNorm {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x) {p : ℝ≥0∞} :
    eLpNorm (fun x ↦ ⨆ n, f n x) p μ = ⨆ n, eLpNorm (f n) p μ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- At `p = ∞` each `f n` is bounded almost everywhere by its essential supremum.
    refine le_antisymm ?_ (iSup_le fun n ↦
      eLpNorm_mono_eNorm (hf n).aestronglyMeasurable fun x ↦ ?_)
    · rw [eLpNorm_exponent_top (AEMeasurable.iSup hf).aestronglyMeasurable, eLpNormEssSup]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_all_iff.2 fun n ↦ ae_le_eLpNormEssSup (f := f n) (μ := μ)] with x hx
      simp only [eNorm_eq_self] at hx ⊢
      exact iSup_mono fun n ↦
        (hx n).trans_eq (eLpNorm_exponent_top (hf n).aestronglyMeasurable).symm
    · simpa only [eNorm_eq_self] using le_iSup (fun n ↦ f n x) n
  rcases eq_or_ne p 0 with rfl | hp0
  · simp only [eLpNorm_exponent_zero (AEMeasurable.iSup hf).aestronglyMeasurable,
      eLpNorm_exponent_zero (hf _).aestronglyMeasurable, iSup_const]
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (AEMeasurable.iSup hf).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hf _).aestronglyMeasurable, eNorm_eq_self,
    ENNReal.iSup_rpow_of_pos hr]
  rw [lintegral_iSup' (fun n ↦ (hf n).pow_const _)
    (hmono.mono fun x hx m n hmn ↦ ENNReal.rpow_le_rpow (hx hmn) hr.le),
    ENNReal.iSup_rpow_of_pos (by positivity)]

/-- *Minkowski's inequality for series.* For $`1 \le p`, the $`L^p` seminorm of the pointwise sum of
a countable family of almost everywhere measurable functions with values in $`[0, \infty]` is at
most the sum of their $`L^p` seminorms. -/
theorem eLpNorm_tsum_le {ι : Type*} [Countable ι] {f : ι → α → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f i) μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∑' i, f i x) p μ ≤ ∑' i, eLpNorm (f i) p μ := by
  have := Encodable.ofCountable ι
  -- The indices of code below `n` form an increasing sequence of finite sets exhausting `ι`.
  set s : ℕ → Finset ι := fun n ↦
    (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
    ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
      simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
  have hmono : Monotone s := fun m n hmn i ↦ by
    simpa [s] using fun h ↦ h.trans_le hmn
  simp_rw [tsum_eq_iSup_sum' s hs]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun n ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦ hf i)
    (ae_of_all _ fun x m n hmn ↦ Finset.sum_le_sum_of_subset (hmono hmn))]
  exact iSup_mono fun n ↦ by
    simpa only [Finset.sum_fn] using eLpNorm_sum_le (s := s n) (f := f) (μ := μ) hp

/-- For $`1 \le p`, the $`L^p` seminorm of a step function $`\sum_i c_i 1_{A_i}` over countably many
null measurable sets is at most $`\sum_i c_i \mu(A_i)^{1 / p}`. -/
theorem eLpNorm_tsum_indicator_const_le {ι : Type*} [Countable ι] {A : ι → Set α}
    (hA : ∀ i, NullMeasurableSet (A i) μ) (c : ι → ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∑' i, (A i).indicator (fun _ ↦ c i) x) p μ ≤
      ∑' i, c i * μ (A i) ^ (1 / p.toReal) :=
  (eLpNorm_tsum_le (fun i ↦ aemeasurable_const.indicator₀ (hA i)) hp).trans <|
    tsum_le_tsum fun i ↦ by
      simpa only [eNorm_eq_self] using eLpNorm_indicator_const_le (c i) p (hA i)

/-- *Fatou's inequality with domination.* If $`H \le \liminf h n` almost everywhere, then its
$`L^p` seminorm is at most $`\liminf \|h n\|_p`, including at $`p = \infty`. -/
theorem eLpNorm_le_liminf_of_ae_le_liminf {p : ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} {H : α → ℝ≥0∞}
    (hh : ∀ n, AEMeasurable (h n) μ) (hH : AEMeasurable H μ)
    (hle : ∀ᵐ x ∂μ, H x ≤ liminf (fun n ↦ h n x) atTop) :
    eLpNorm H p μ ≤ liminf (fun n ↦ eLpNorm (h n) p μ) atTop := by
  simp_rw [liminf_eq_iSup_iInf_of_nat] at hle ⊢
  refine (eLpNorm_mono_eNorm_ae (g := fun x ↦ ⨆ n, ⨅ k ≥ n, h k x)
    hH.aestronglyMeasurable (by
      simpa only [eNorm_eq_self] using hle)).trans ?_
  rw [eLpNorm_iSup_eq_iSup_eLpNorm
    (fun n ↦ .iInf fun k ↦ .iInf fun _ ↦ hh k) (ae_of_all _ fun x a b hab ↦ ?_)]
  · refine iSup_le fun n ↦ le_iSup_of_le n (le_iInf fun k ↦ le_iInf fun hnk ↦ ?_)
    exact eLpNorm_mono_eNorm_ae (AEMeasurable.iInf fun k ↦ .iInf fun _ ↦ hh k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        simpa only [eNorm_eq_self] using iInf_le_of_le k (iInf_le_of_le hnk le_rfl))
  · exact le_iInf fun k ↦ le_iInf fun hbk ↦
      iInf_le_of_le k (iInf_le_of_le (hab.trans hbk) le_rfl)

/-- For finite nonzero exponents {lean}`p` and {lean}`q`, the comparison $`\|f\|_q \le K \|f\|_p` of
extended $`L^p` seminorms is the inequality
$`\int^{-} \|f\|_e^q \le K^q \left(\int^{-} \|f\|_e^p\right)^{q / p}` between lintegrals of powers.
-/
theorem eLpNorm_le_mul_eLpNorm_iff_lintegral_rpow {f : α → ε} (hf : AEStronglyMeasurable f μ)
    {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hq0 : q ≠ 0) (hq : q ≠ ∞) (K : ℝ≥0∞) :
    eLpNorm f q μ ≤ K * eLpNorm f p μ ↔
      ∫⁻ a, ‖f a‖ₑ ^ q.toReal ∂μ ≤
        K ^ q.toReal * (∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ) ^ (q.toReal / p.toReal) := by
  have hr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hf, one_div, one_div,
    ENNReal.rpow_inv_le_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.rpow_mul,
    inv_mul_eq_div]

/-- *Fatou's lemma for the $`L^p` seminorm.* If functions {lean}`fun n => h n` with values in
$`[0, \infty]` converge almost everywhere to {lean}`H`, then $`\|H\|_q \le \liminf \|h n\|_q`, for
every exponent {lean}`q`. -/
theorem eLpNorm_le_liminf_eLpNorm_of_ae_tendsto {q : ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} {H : α → ℝ≥0∞}
    (hh : ∀ n, AEMeasurable (h n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (H x))) :
    eLpNorm H q μ ≤ liminf (fun n ↦ eLpNorm (h n) q μ) atTop :=
  eLpNorm_le_liminf_of_ae_le_liminf hh (aemeasurable_of_tendsto_metrizable_ae' hh hlim)
    (hlim.mono fun _ hx ↦ hx.liminf_eq.ge)

end MeasureTheory

namespace MeasureTheory.MemLp

/-- A function in $`L^p` with $`p \ne 0` is finite almost everywhere. -/
theorem ae_enorm_lt_top {f : α → ε} {p : ℝ≥0∞} (hf : MemLp f p μ) (hp : p ≠ 0) :
    ∀ᵐ x ∂μ, ‖f x‖ₑ < ∞ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
    exact hx.trans_lt (eLpNormEssSup_le_eLpNorm_top.trans_lt hf.eLpNorm_lt_top)
  have hlt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp hp_top hf.eLpNorm_lt_top
  filter_upwards [ae_lt_top' (hf.aestronglyMeasurable.eNorm.pow_const _) hlt.ne] with x hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp hp_top)).1 hx

/-- For a real exponent $`p > 0`, a function in $`L^{\operatorname{ofReal}(p)}` has finite
{lean}`p`-th power integral $`\int^{-} \|f\|_e^p \, d\mu`. -/
theorem lintegral_enorm_rpow_ne_top {f : α → ε} {p : ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hp : 0 < p) : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ∞ := by
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hp.le] at h
  exact h.ne

end MeasureTheory.MemLp
