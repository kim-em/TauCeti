/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.MeanInequalities.Holder
import TauCeti.MeasureTheory.Function.ConditionalLExpectation
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob
import scripts.DocRoles

set_option doc.verso true

/-!
# Conditional differences in mixed $`L^r(\mathcal{l}^s)` norms

Let $`\mathcal{F}` be a filtration, on a countable linearly ordered index set, such that the
restriction of $`\mu` to each $`\mathcal{F} i` is σ-finite, and let $`u_i` be Banach-valued
functions. Writing $`E_i` for the relative conditional expectation with respect to $`\mathcal{F} i`
({name}`TauCeti.IsRelativeCondExp`), the diagonal map $`(u_i) \mapsto (E_i u_i)` is bounded on the
mixed norm space $`L^r(\mathcal{l}^s)` for $`1 \le s \le r`:

$`\|(\sum_i \|E_i u_i\|^s)^{1/s}\|_r \le (r / s)^{1/s} \|(\sum_i \|u_i\|^s)^{1/s}\|_r`

({forward}`TauCeti.eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp`). Conditional Jensen bounds
$`\|E_i u_i\|` by the nonnegative conditional expectation $`E[\|u_i\| | \mathcal{F} i]`, so it
suffices to treat nonnegative functions $`a_i` and their nonnegative conditional expectations
$`E[a_i | \mathcal{F} i]` ({forward}`TauCeti.eLpNorm_rpow_tsum_condLExp_rpow_le`). There conditional
Jensen bounds $`E[a_i | \mathcal{F} i]^s` by $`E[a_i^s | \mathcal{F} i]`, and the dual Doob
inequality ({name}`TauCeti.eLpNorm_tsum_condLExp_le`) at the exponent $`r / s \ge 1` bounds the sum
of these.

Below the diagonal, for Hölder conjugate pairs $`(r, r')` and $`(s, s')` with
$`1 < r \le s < \infty`, the same map satisfies

$`\|(\sum_i \|E_i u_i\|^s)^{1/s}\|_r \le (r' / s')^{1/s'} \|(\sum_i \|u_i\|^s)^{1/s}\|_r`

({forward}`TauCeti.eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp_of_le_exponent`), by duality. The
nonnegative conditional expectations are self-adjoint,
$`\int E[a \mid \mathcal{F} i]\, c = \int a\, E[c \mid \mathcal{F} i]`, so Hölder's inequality in
$`\mathcal{l}^s` and in $`L^r` pairs the left side with the diagonal bound at the exponents
$`s' \le r'` ({forward}`TauCeti.eLpNorm_rpow_tsum_condLExp_rpow_le_of_le_exponent`). The test
sequences are built from the extremal weights $`g_i^{s - 1}` of $`\mathcal{l}^s` on finitely many
terms, each truncated at a finite height, and the norm of the left side is recovered by monotone
convergence and by norming $`L^r` with nonnegative functions of $`L^{r'}`.

For a filtration indexed by $`\mathbb{N}` the coordinatewise conditional differences

$`(u_0, u_1, u_2, \ldots) \mapsto (E_0 u_0, (E_1 - E_0) u_1, (E_2 - E_1) u_2, \ldots)`

therefore satisfy the same bounds with the constants $`2 (r / s)^{1 / s}` for $`s \le r` and
$`2 (r' / s')^{1 / s'}` for $`r \le s`, by Minkowski's inequality in $`\mathcal{l}^s` and in $`L^r`
({forward}`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp` and
{forward}`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent`). These are
the estimates behind the conditional difference projection on $`L^r(S; \mathcal{l}^s(X))`, which
compares martingale type and cotype at different exponents.

The ambient measure may be infinite, and the $`u_i` are only assumed to be almost everywhere
strongly measurable: conditional Jensen holds for relative conditional expectations of such
functions without any integrability. All sums are taken in $`\mathbb{R}\ge0\infty`, so no
summability is assumed either. At $`r = \infty` the constant of the first range is infinite.

## Main results

* {forward}`TauCeti.eLpNorm_rpow_tsum_condLExp_rpow_le`,
  {forward}`TauCeti.eLpNorm_rpow_tsum_condLExp_rpow_le_of_le_exponent`: the nonnegative diagonal map
  $`(a_i) \mapsto (E[a_i | \mathcal{F} i])` on $`L^r(\mathcal{l}^s)`, for $`1 \le s \le r` and for
  $`1 < r \le s < \infty`.
* {forward}`TauCeti.eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp`,
  {forward}`TauCeti.eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp_of_le_exponent`: the diagonal map
  $`(u_i) \mapsto (E_i u_i)` on $`L^r(\mathcal{l}^s)` in the two ranges.
* {forward}`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp`,
  {forward}`TauCeti.eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent`: the
  conditional differences $`(E_0 u_0, (E_1 - E_0) u_1, \ldots)` on $`L^r(\mathcal{l}^s)` in the two
  ranges.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Volume I,
  Springer, 2016, §3.2 (dual Doob inequality) and §3.5, pp. 238–244 (martingale type and
  cotype, including the duality argument for the conditional difference projection).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

section Diagonal

variable [LinearOrder ι] [Countable ι] {ℱ : Filtration ι m₀} [SigmaFiniteFiltration μ ℱ]

/-- *Conditional expectations on mixed norm sequence spaces, nonnegative form.* For a countable
family of nonnegative functions $`a_i` and $`1 \le s \le r \le \infty`,

$`\|(\sum_i E[a_i \mid \mathcal{F} i]^s)^{1/s}\|_r \le (r / s)^{1/s} \|(\sum_i a_i^s)^{1/s}\|_r`,

with both series summed in $`\mathbb{R}\ge0\infty` and $`E[\cdot | \mathcal{F} i]` the nonnegative
conditional expectation {name}`MeasureTheory.condLExp`. The measure may be infinite and the $`a_i`
need not be integrable. At $`r = \infty` the constant is infinite, so the bound only asserts that
the left side vanishes when the right side does. -/
theorem eLpNorm_rpow_tsum_condLExp_rpow_le {a : ι → Ω → ℝ≥0∞} (ha : ∀ i, AEMeasurable (a i) μ)
    {s : ℝ} (hs : 1 ≤ s) {r : ℝ≥0∞} (hsr : ENNReal.ofReal s ≤ r) :
    eLpNorm (fun ω ↦ (∑' i, μ⁻[a i | ℱ i] ω ^ s) ^ (1 / s)) r μ ≤
      (r / ENNReal.ofReal s) ^ (1 / s) * eLpNorm (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) r μ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hp : 1 ≤ r / ENNReal.ofReal s := by
    rwa [ENNReal.le_div_iff_mul_le (by simp [hs0]) (by simp), one_mul]
  -- The `Lʳ` norm of a `1 / s`-th power is the `1 / s`-th power of an `L^(r / s)` norm.
  have hpow (F : Ω → ℝ≥0∞) (hF : AEMeasurable F μ) :
      eLpNorm (fun ω ↦ F ω ^ (1 / s)) r μ = eLpNorm F (r / ENNReal.ofReal s) μ ^ (1 / s) := by
    have := eLpNorm_eNorm_rpow (p := r) F hF.aestronglyMeasurable (one_div_pos.2 hs0)
    simp only [eNorm_eq_self] at this
    rw [this, ENNReal.ofReal_div_of_pos hs0, ENNReal.ofReal_one, mul_one_div]
  have ham : ∀ i, AEMeasurable (fun ω ↦ a i ω ^ s) μ := fun i ↦ (ha i).pow_const s
  have hEm : AEMeasurable (fun ω ↦ ∑' i, μ⁻[a i | ℱ i] ω ^ s) μ :=
    (Measurable.tsum fun i ↦ (measurable_condLExp' (ℱ i) μ (a i)).pow_const s).aemeasurable
  rw [hpow _ hEm, hpow _ (AEMeasurable.tsum ham),
    ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le)]
  gcongr
  -- Conditional Jensen bounds each term, and dual Doob bounds the sum at the exponent `r / s`.
  refine le_trans (eLpNorm_mono_eNorm_ae hEm.aestronglyMeasurable ?_)
    (eLpNorm_tsum_condLExp_le (ℱ := ℱ) ham hp)
  filter_upwards [ae_all_iff.2 fun i ↦
    MeasureTheory.condLExp_le_rpow_condLExp_rpow (m := ℱ i) (ha i) hs] with ω hω
  simp only [eNorm_eq_self]
  refine tsum_le_tsum fun i ↦ ?_
  grw [hω i, ← ENNReal.rpow_mul, inv_mul_cancel₀ hs0.ne', ENNReal.rpow_one]

/-- Conditional Jensen at the exponent $`1` compares the Banach-valued mixed norm with the
nonnegative one: $`\|E_i u_i\| \le E[\|u_i\| | \mathcal{F} i]` almost everywhere. -/
private theorem eLpNorm_rpow_tsum_rpow_le_eLpNorm_rpow_tsum_condLExp_rpow {u h : ι → Ω → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hh : ∀ i, IsRelativeCondExp (ℱ.le i) μ (u i) (h i))
    {s : ℝ} (hs : 0 < s) (r : ℝ≥0∞) :
    eLpNorm (fun ω ↦ (∑' i, ‖h i ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      eLpNorm (fun ω ↦ (∑' i, μ⁻[fun x ↦ ‖u i x‖ₑ | ℱ i] ω ^ s) ^ (1 / s)) r μ := by
  refine eLpNorm_mono_eNorm_ae ((AEMeasurable.tsum fun i ↦ ((hh i).aestronglyMeasurable.mono
    (ℱ.le i)).eNorm.pow_const s).pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (hh i).ae_eNorm_rpow_le_condLExp (hu i) le_rfl] with ω hω
  simp only [ENNReal.rpow_one, eNorm_eq_self] at hω ⊢
  gcongr with i
  exact hω i

/-- *Conditional expectations on mixed norm sequence spaces.* Let $`h_i` be a relative conditional
expectation of $`u_i` with respect to $`\mathcal{F} i` for each $`i` of a countable index set. For
$`1 \le s \le r \le \infty`,

$`\|(\sum_i \|h_i\|^s)^{1/s}\|_r \le (r / s)^{1/s} \|(\sum_i \|u_i\|^s)^{1/s}\|_r`,

with both series summed in $`\mathbb{R}\ge0\infty`. The measure may be infinite and the $`u_i` need
not be integrable. At $`r = \infty` the constant is infinite, so the bound only asserts that the
left side vanishes when the right side does. -/
theorem eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp {u h : ι → Ω → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hh : ∀ i, IsRelativeCondExp (ℱ.le i) μ (u i) (h i))
    {s : ℝ} (hs : 1 ≤ s) {r : ℝ≥0∞} (hsr : ENNReal.ofReal s ≤ r) :
    eLpNorm (fun ω ↦ (∑' i, ‖h i ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      (r / ENNReal.ofReal s) ^ (1 / s) * eLpNorm (fun ω ↦ (∑' i, ‖u i ω‖ₑ ^ s) ^ (1 / s)) r μ :=
  (eLpNorm_rpow_tsum_rpow_le_eLpNorm_rpow_tsum_condLExp_rpow hu hh
    (zero_lt_one.trans_le hs) r).trans
    (eLpNorm_rpow_tsum_condLExp_rpow_le (fun i ↦ (hu i).eNorm) hs hsr)

/-! ### The range $`r \le s`, by duality -/

/-- Self-adjointness of the nonnegative conditional expectations, followed by Hölder's inequality in
$`\mathcal{l}^s` and in $`L^r`: the pairing of $`(E[a_i | \mathcal{F} i])` with $`(c_i)` is at most
the $`L^r(\mathcal{l}^s)` norm of $`(a_i)` times the $`L^{r'}(\mathcal{l}^{s'})` norm of
$`(E[c_i | \mathcal{F} i])`.
-/
private theorem lintegral_tsum_condLExp_mul_le {a c : ι → Ω → ℝ≥0∞}
    (ha : ∀ i, AEMeasurable (a i) μ) (hc : ∀ i, AEMeasurable (c i) μ) {r s r' s' : ℝ}
    (hr : r.HolderConjugate r') (hs : s.HolderConjugate s') :
    ∫⁻ ω, ∑' i, μ⁻[a i | ℱ i] ω * c i ω ∂μ ≤
      eLpNorm (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ *
        eLpNorm (fun ω ↦ (∑' i, μ⁻[c i | ℱ i] ω ^ s') ^ (1 / s')) (ENNReal.ofReal r') μ := by
  have hEc : ∀ i, Measurable (μ⁻[c i | ℱ i]) := fun i ↦ measurable_condLExp' (ℱ i) μ (c i)
  have hA : AEMeasurable (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) μ :=
    (AEMeasurable.tsum fun i ↦ (ha i).pow_const s).pow_const _
  have hB : AEMeasurable (fun ω ↦ (∑' i, μ⁻[c i | ℱ i] ω ^ s') ^ (1 / s')) μ :=
    ((Measurable.tsum fun i ↦ (hEc i).pow_const s').pow_const _).aemeasurable
  have hnorm {t : ℝ} (ht : 0 < t) {F : Ω → ℝ≥0∞} (hF : AEMeasurable F μ) :
      eLpNorm F (ENNReal.ofReal t) μ = (∫⁻ ω, F ω ^ t ∂μ) ^ (1 / t) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using ht) ENNReal.ofReal_ne_top
      hF.aestronglyMeasurable, ENNReal.toReal_ofReal ht.le]
    simp only [eNorm_eq_self]
  calc ∫⁻ ω, ∑' i, μ⁻[a i | ℱ i] ω * c i ω ∂μ
      = ∫⁻ ω, ∑' i, a i ω * μ⁻[c i | ℱ i] ω ∂μ := by
        rw [lintegral_tsum (f := fun i ω ↦ μ⁻[a i | ℱ i] ω * c i ω) fun i ↦
            (measurable_condLExp' (ℱ i) μ (a i)).aemeasurable.mul (hc i),
          lintegral_tsum (f := fun i ω ↦ a i ω * μ⁻[c i | ℱ i] ω) fun i ↦
            (ha i).mul (hEc i).aemeasurable]
        exact tsum_congr fun i ↦ MeasureTheory.lintegral_condLExp_mul (ℱ.le i) (ha i) (hc i)
    _ ≤ ∫⁻ ω, (∑' i, a i ω ^ s) ^ (1 / s) * (∑' i, μ⁻[c i | ℱ i] ω ^ s') ^ (1 / s') ∂μ :=
        lintegral_mono fun ω ↦ ENNReal.inner_le_Lp_mul_Lq_tsum _ _ hs
    _ ≤ _ := by
        rw [hnorm hr.pos hA, hnorm hr.symm.pos hB]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hr hA hB

/-- The duality step at a finite truncation: the $`\mathcal{l}^s` norm of finitely many conditional
expectations, each truncated at height {lean}`N`, paired with $`f \in L^{r'}`. -/
private theorem lintegral_rpow_sum_min_condLExp_rpow_mul_le {a : ι → Ω → ℝ≥0∞}
    (ha : ∀ i, AEMeasurable (a i) μ) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) {r s r' s' : ℝ}
    (hr : r.HolderConjugate r') (hs : s.HolderConjugate s') (hsr' : s' ≤ r') (T : Finset ι)
    (N : ℕ) :
    ∫⁻ ω, (∑ i ∈ T, min (μ⁻[a i | ℱ i] ω) N ^ s) ^ (1 / s) * f ω ∂μ ≤
      (ENNReal.ofReal r' / ENNReal.ofReal s') ^ (1 / s') *
        eLpNorm (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ *
          eLpNorm f (ENNReal.ofReal r') μ := by
  set G : ι → Ω → ℝ≥0∞ := fun i ω ↦ min (μ⁻[a i | ℱ i] ω) N
  set b : ι → Ω → ℝ≥0∞ := fun i ω ↦ G i ω ^ (s - 1) * ((∑ j ∈ T, G j ω ^ s) ^ (1 / s'))⁻¹
  -- The test sequence `cᵢ = bᵢ f` on `T`, where the weights `bᵢ` norm `(Gᵢ)` in `ℓˢ`.
  set c : ι → Ω → ℝ≥0∞ := fun i ω ↦ if i ∈ T then b i ω * f ω else 0 with hc
  have hGm (i : ι) : Measurable (G i) := (measurable_condLExp' (ℱ i) μ (a i)).min measurable_const
  have hcm (i : ι) : AEMeasurable (c i) μ := by
    by_cases hi : i ∈ T
    · simp only [hc, hi, ↓reduceIte]
      exact (((hGm i).pow_const _).mul ((Finset.measurable_sum T
        fun j _ ↦ (hGm j).pow_const s).pow_const _).inv).aemeasurable.mul hf
    · simpa only [hc, hi, ↓reduceIte] using aemeasurable_const
  have hfin (ω : Ω) : ∑ i ∈ T, G i ω ^ s ≠ ∞ := ENNReal.sum_ne_top.2 fun i _ ↦
    ENNReal.rpow_ne_top_of_nonneg hs.nonneg
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
  have hcf (ω : Ω) : (∑' i, c i ω ^ s') ^ (1 / s') ≤ f ω := by
    rw [tsum_eq_sum (s := T) fun i hi ↦ by simp [hc, hi, ENNReal.zero_rpow_of_pos hs.symm.pos]]
    calc (∑ i ∈ T, c i ω ^ s') ^ (1 / s') = ((∑ i ∈ T, b i ω ^ s') * f ω ^ s') ^ (1 / s') := by
          rw [Finset.sum_mul]
          refine congr($(Finset.sum_congr rfl fun i hi ↦ ?_) ^ (1 / s'))
          simp only [hc, hi, ↓reduceIte]
          exact ENNReal.mul_rpow_of_nonneg _ _ hs.symm.nonneg
      _ ≤ (1 * f ω ^ s') ^ (1 / s') := by
          gcongr
          · exact hs.symm.one_div_nonneg
          · exact ENNReal.sum_rpow_sub_one_mul_inv_rpow_le_one hs
      _ = f ω := by
          rw [one_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hs.symm.ne_zero, ENNReal.rpow_one]
  calc ∫⁻ ω, (∑ i ∈ T, G i ω ^ s) ^ (1 / s) * f ω ∂μ
      ≤ ∫⁻ ω, ∑' i, μ⁻[a i | ℱ i] ω * c i ω ∂μ := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.sum_mul_rpow_sub_one_mul_inv_eq hs (hfin ω), Finset.sum_mul,
          tsum_eq_sum (s := T) fun i hi ↦ by simp [hc, hi]]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [hc, hi, ↓reduceIte]
        rw [mul_assoc]
        gcongr ?_ * _
        exact min_le_left _ _
    _ ≤ eLpNorm (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ *
          eLpNorm (fun ω ↦ (∑' i, μ⁻[c i | ℱ i] ω ^ s') ^ (1 / s')) (ENNReal.ofReal r') μ :=
        lintegral_tsum_condLExp_mul_le ha hcm hr hs
    _ ≤ eLpNorm (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ *
          ((ENNReal.ofReal r' / ENNReal.ofReal s') ^ (1 / s') *
            eLpNorm f (ENNReal.ofReal r') μ) := by
        gcongr
        refine (eLpNorm_rpow_tsum_condLExp_rpow_le hcm hs.symm.lt.le
          (ENNReal.ofReal_le_ofReal hsr')).trans ?_
        gcongr
        exact eLpNorm_mono_eNorm_ae ((AEMeasurable.tsum fun i ↦
          (hcm i).pow_const s').pow_const _).aestronglyMeasurable (.of_forall fun ω ↦ by
            simpa only [eNorm_eq_self] using hcf ω)
    _ = _ := by ring

/-- *Conditional expectations on mixed norm sequence spaces below the diagonal, nonnegative
form.* For a countable family of nonnegative functions $`a_i`, Hölder conjugate pairs $`(r, r')`
and $`(s, s')` with $`r \le s`,

$`\|(\sum_i E[a_i \mid \mathcal{F} i]^s)^{1/s}\|_r \le (r' / s')^{1/s'} \|(\sum_i a_i^s)^{1/s}\|_r`,

with both series summed in $`\mathbb{R}\ge0\infty`. The conditional expectations are self-adjoint,
so this is the dual of {name}`TauCeti.eLpNorm_rpow_tsum_condLExp_rpow_le` at the exponents
$`s' \le r'`. The measure may be infinite and the $`a_i` need not be integrable. -/
theorem eLpNorm_rpow_tsum_condLExp_rpow_le_of_le_exponent {a : ι → Ω → ℝ≥0∞}
    (ha : ∀ i, AEMeasurable (a i) μ) {r s r' s' : ℝ} (hr : r.HolderConjugate r')
    (hs : s.HolderConjugate s') (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ (∑' i, μ⁻[a i | ℱ i] ω ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ ≤
      (ENNReal.ofReal r' / ENNReal.ofReal s') ^ (1 / s') *
        eLpNorm (fun ω ↦ (∑' i, a i ω ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [ENNReal.zero_rpow_of_pos (inv_pos.2 hs.pos)]
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le (Classical.arbitrary ι))
  have : (ENNReal.ofReal r').HolderConjugate (ENNReal.ofReal r) := hr.symm.ennrealOfReal
  -- Duality reverses the order of the exponents: `s' ≤ r'`.
  have hsr' : s' ≤ r' := by
    have := inv_anti₀ hr.pos hrs
    have := hr.inv_add_inv_eq_one
    have := hs.inv_add_inv_eq_one
    exact (inv_le_inv₀ hr.symm.pos hs.symm.pos).1 (by linarith)
  -- Norm the left side by testing it against every `f ∈ Lʳ'`.
  refine AEMeasurable.eLpNorm_le_of_forall_lintegral_mul_le (p := ENNReal.ofReal r')
    ((Measurable.tsum fun i ↦ (measurable_condLExp' (ℱ i) μ (a i)).pow_const s).pow_const
      _).aemeasurable fun f hf _ ↦ ?_
  -- Each test is the supremum of the tests of the finite truncations, which are bounded by
  -- duality.
  have hmono : Monotone fun (p : Finset ι × ℕ) ω ↦
      (∑ i ∈ p.1, min (μ⁻[a i | ℱ i] ω) p.2 ^ s) ^ (1 / s) * f ω := fun p q hpq ω ↦ by
    dsimp only
    gcongr ?_ ^ _ * _
    · exact hs.one_div_nonneg
    calc ∑ i ∈ p.1, min (μ⁻[a i | ℱ i] ω) p.2 ^ s ≤ ∑ i ∈ p.1, min (μ⁻[a i | ℱ i] ω) q.2 ^ s := by
          gcongr with i
          · exact hs.nonneg
          · exact_mod_cast hpq.2
      _ ≤ _ := Finset.sum_le_sum_of_subset hpq.1
  calc ∫⁻ ω, (∑' i, μ⁻[a i | ℱ i] ω ^ s) ^ (1 / s) * f ω ∂μ
      = ∫⁻ ω, ⨆ p : Finset ι × ℕ,
          (∑ i ∈ p.1, min (μ⁻[a i | ℱ i] ω) p.2 ^ s) ^ (1 / s) * f ω ∂μ :=
        lintegral_congr fun ω ↦ by
          simp only [ENNReal.tsum_rpow_eq_iSup_sum_min_rpow _ hs.pos,
            ENNReal.iSup_rpow_of_pos hs.one_div_pos, ENNReal.iSup_mul]
    _ = ⨆ p : Finset ι × ℕ,
          ∫⁻ ω, (∑ i ∈ p.1, min (μ⁻[a i | ℱ i] ω) p.2 ^ s) ^ (1 / s) * f ω ∂μ :=
        lintegral_iSup_directed (fun p ↦ ((Finset.measurable_sum p.1 fun i _ ↦
          ((measurable_condLExp' (ℱ i) μ (a i)).min measurable_const).pow_const s).pow_const
            _).aemeasurable.mul hf) hmono.directed_le
    _ ≤ _ := iSup_le fun p ↦ lintegral_rpow_sum_min_condLExp_rpow_mul_le ha hf hr hs hsr' p.1 p.2

/-- *Conditional expectations on mixed norm sequence spaces below the diagonal.* Let $`h_i` be a
relative conditional expectation of $`u_i` with respect to $`\mathcal{F} i` for each $`i` of a
countable index set. For Hölder conjugate pairs $`(r, r')` and $`(s, s')` with $`r \le s`,

$`\|(\sum_i \|h_i\|^s)^{1/s}\|_r \le (r' / s')^{1/s'} \|(\sum_i \|u_i\|^s)^{1/s}\|_r`,

with both series summed in $`\mathbb{R}\ge0\infty`. The measure may be infinite and the $`u_i` need
not be integrable. -/
theorem eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp_of_le_exponent {u h : ι → Ω → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ) (hh : ∀ i, IsRelativeCondExp (ℱ.le i) μ (u i) (h i))
    {r s r' s' : ℝ} (hr : r.HolderConjugate r') (hs : s.HolderConjugate s') (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ (∑' i, ‖h i ω‖ₑ ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ ≤
      (ENNReal.ofReal r' / ENNReal.ofReal s') ^ (1 / s') *
        eLpNorm (fun ω ↦ (∑' i, ‖u i ω‖ₑ ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ :=
  (eLpNorm_rpow_tsum_rpow_le_eLpNorm_rpow_tsum_condLExp_rpow hu hh hs.pos _).trans
    (eLpNorm_rpow_tsum_condLExp_rpow_le_of_le_exponent (fun i ↦ (hu i).eNorm) hr hs hrs)

end Diagonal

section Differences

variable {ℱ : Filtration ℕ m₀} [SigmaFiniteFiltration μ ℱ]

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- Minkowski's inequality in $`\mathcal{l}^s` and in $`L^r` reduces the conditional differences to
two instances of a diagonal bound with constant {lean}`C`, one for $`(u_j)` and one for
$`(u_{j+1})`. -/
private theorem eLpNorm_rpow_add_tsum_rpow_sub_le_two_mul {u h k : ℕ → Ω → E}
    (hu : ∀ j, AEStronglyMeasurable (u j) μ)
    (hh : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u j) (h j))
    (hk : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u (j + 1)) (k j)) {s : ℝ} (hs : 1 ≤ s) {r : ℝ≥0∞}
    (hr : 1 ≤ r) {C : ℝ≥0∞}
    (hdiag : ∀ {v w : ℕ → Ω → E}, (∀ j, AEStronglyMeasurable (v j) μ) →
      (∀ j, IsRelativeCondExp (ℱ.le j) μ (v j) (w j)) →
        eLpNorm (fun ω ↦ (∑' j, ‖w j ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
          C * eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ s) ^ (1 / s)) r μ) :
    eLpNorm (fun ω ↦ (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      2 * C * eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hhm : ∀ j, AEStronglyMeasurable (h j) μ := fun j ↦ (hh j).aestronglyMeasurable.mono (ℱ.le j)
  have hkm : ∀ j, AEStronglyMeasurable (k j) μ := fun j ↦ (hk j).aestronglyMeasurable.mono (ℱ.le j)
  -- Minkowski's inequality in `ℓˢ`, after padding the `kⱼ` by a zero in front.
  have hpt (ω : Ω) : (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s) ≤
      (∑' j, ‖h j ω‖ₑ ^ s) ^ (1 / s) + (∑' j, ‖k j ω‖ₑ ^ s) ^ (1 / s) := by
    let b : ℕ → ℝ≥0∞ := fun | 0 => 0 | j + 1 => ‖k j ω‖ₑ
    have hb : ∑' j, b j ^ s = ∑' j, ‖k j ω‖ₑ ^ s := by
      rw [tsum_eq_zero_add' CompleteLattice.summable]
      simp [b, ENNReal.zero_rpow_of_pos hs0]
    rw [← hb]
    refine le_trans ?_ (ENNReal.Lp_add_le_tsum (fun j ↦ ‖h j ω‖ₑ) b hs)
    gcongr
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine add_le_add ?_ ?_
    · simp [b]
    · exact tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow eNorm_sub_le hs0.le
  -- Both pieces are bounded by the diagonal estimate.
  have hU : eLpNorm (fun ω ↦ (∑' j, ‖u (j + 1) ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
    refine eLpNorm_mono_eNorm_ae (((AEMeasurable.tsum fun j ↦
      (hu (j + 1)).eNorm.pow_const s).pow_const _).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    simp only [eNorm_eq_self]
    gcongr ?_ ^ _
    exact tsum_comp_le_tsum_of_injective (add_left_injective 1) fun j ↦ ‖u j ω‖ₑ ^ s
  calc eLpNorm (fun ω ↦ (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s)) r μ
      ≤ eLpNorm ((fun ω ↦ (∑' j, ‖h j ω‖ₑ ^ s) ^ (1 / s)) +
          fun ω ↦ (∑' j, ‖k j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
        refine eLpNorm_mono_eNorm_ae ?_ (.of_forall fun ω ↦ ?_)
        · exact ((((hhm 0).eNorm.pow_const s).add (AEMeasurable.tsum fun j ↦
            ((hhm (j + 1)).sub (hkm j)).eNorm.pow_const s)).pow_const _).aestronglyMeasurable
        · simpa only [eNorm_eq_self, Pi.add_apply] using hpt ω
    _ ≤ eLpNorm (fun ω ↦ (∑' j, ‖h j ω‖ₑ ^ s) ^ (1 / s)) r μ +
          eLpNorm (fun ω ↦ (∑' j, ‖k j ω‖ₑ ^ s) ^ (1 / s)) r μ := eLpNorm_add_le hr
    _ ≤ C * eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ +
          C * eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ := by
        gcongr
        · exact hdiag hu hh
        · exact (hdiag (fun j ↦ hu (j + 1)) hk).trans (by gcongr)
    _ = _ := by rw [← two_mul, mul_assoc]

/-- *Conditional differences on mixed norm sequence spaces.* Let {lean}`ℱ` be a filtration indexed
by $`\mathbb{N}`. For each $`j` let $`h_j` be a relative conditional expectation of $`u_j` with
respect to $`\mathcal{F} j` and $`k_j` one of $`u_{j+1}` with respect to $`\mathcal{F} j`, so that
$`h_{j+1} - k_j = (E_{j+1} - E_j) u_{j+1}`. For $`1 \le s \le r \le \infty` the sequence
$`(h_0, h_1 - k_0, h_2 - k_1, \ldots)` of conditional differences satisfies

$`\|(\|h_0\|^s + \sum_j \|h_{j+1} - k_j\|^s)^{1/s}\|_r \le 2 (r / s)^{1/s} \|(\sum_j \|u_j\|^s)^{1/s}\|_r`,

with both series summed in $`\mathbb{R}\ge0\infty`. The measure may be infinite and the $`u_j` need
not be integrable. At $`r = \infty` the constant is infinite. -/
theorem eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp {u h k : ℕ → Ω → E}
    (hu : ∀ j, AEStronglyMeasurable (u j) μ) (hh : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u j) (h j))
    (hk : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u (j + 1)) (k j)) {s : ℝ} (hs : 1 ≤ s) {r : ℝ≥0∞}
    (hsr : ENNReal.ofReal s ≤ r) :
    eLpNorm (fun ω ↦ (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s)) r μ ≤
      2 * (r / ENNReal.ofReal s) ^ (1 / s) *
        eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) r μ :=
  eLpNorm_rpow_add_tsum_rpow_sub_le_two_mul hu hh hk hs
    (le_trans (by simpa using ENNReal.ofReal_le_ofReal hs) hsr)
    fun hv hw ↦ eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp hv hw hs hsr

/-- *Conditional differences on mixed norm sequence spaces below the diagonal.* Let {lean}`ℱ` be a
filtration indexed by $`\mathbb{N}`. For each $`j` let $`h_j` be a relative conditional expectation
of $`u_j` with respect to $`\mathcal{F} j` and $`k_j` one of $`u_{j+1}` with respect to
$`\mathcal{F} j`. For Hölder conjugate pairs $`(r, r')` and $`(s, s')` with $`r \le s`, the sequence
$`(h_0, h_1 - k_0, h_2 - k_1, \ldots)` of conditional differences satisfies

$`\|(\|h_0\|^s + \sum_j \|h_{j+1} - k_j\|^s)^{1/s}\|_r \le 2 (r' / s')^{1/s'} \|(\sum_j \|u_j\|^s)^{1/s}\|_r`,

with both series summed in $`\mathbb{R}\ge0\infty`. The measure may be infinite and the $`u_j` need
not be integrable. -/
theorem eLpNorm_rpow_add_tsum_rpow_sub_le_of_isRelativeCondExp_of_le_exponent {u h k : ℕ → Ω → E}
    (hu : ∀ j, AEStronglyMeasurable (u j) μ) (hh : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u j) (h j))
    (hk : ∀ j, IsRelativeCondExp (ℱ.le j) μ (u (j + 1)) (k j)) {r s r' s' : ℝ}
    (hr : r.HolderConjugate r') (hs : s.HolderConjugate s') (hrs : r ≤ s) :
    eLpNorm (fun ω ↦ (‖h 0 ω‖ₑ ^ s + ∑' j, ‖h (j + 1) ω - k j ω‖ₑ ^ s) ^ (1 / s))
        (ENNReal.ofReal r) μ ≤
      2 * (ENNReal.ofReal r' / ENNReal.ofReal s') ^ (1 / s') *
        eLpNorm (fun ω ↦ (∑' j, ‖u j ω‖ₑ ^ s) ^ (1 / s)) (ENNReal.ofReal r) μ :=
  eLpNorm_rpow_add_tsum_rpow_sub_le_two_mul hu hh hk hs.lt.le
    (by simpa using ENNReal.ofReal_le_ofReal hr.lt.le)
    fun hv hw ↦ eLpNorm_rpow_tsum_rpow_le_of_isRelativeCondExp_of_le_exponent hv hw hr hs hrs

end Differences

end TauCeti
