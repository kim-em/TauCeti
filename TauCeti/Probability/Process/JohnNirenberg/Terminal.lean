/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.Probability.Process.JohnNirenberg.Centered
public import TauCeti.Probability.Process.JohnNirenberg.Inequality
import TauCeti.MeasureTheory.Integral.Average.PowerMean
import scripts.DocRoles

set_option doc.verso true

/-!
# The terminal conditional oscillation and martingale BMO

Let $`\mathcal{F}` be a filtration indexed by $`\mathbb{Z}`, $`f : \mathbb{Z} \to \Omega \to E` a
sequence and $`g : \Omega \to E` a function, thought of as the terminal value of $`f`. The *terminal
conditional $`p`-oscillation* {forward}`TauCeti.terminalConditionalOscillation` μ ℱ f g p, written
$`T_p` is the supremum, over times $`n` and $`\mathcal{F}_n`-measurable sets $`A` of positive finite
measure, of the $`p`-th power mean
$`\left(\frac{1}{\mu(A)} \int_A \|g - f_n\|^p \, d\mu\right)^{1 / p}`. When $`f_n` is a conditional
expectation of $`g` given $`\mathcal{F}_n`, this is the martingale $`\mathrm{BMO}_p` norm of $`g`:
on an $`\mathcal{F}_n`-measurable set it measures the oscillation of $`g` about its conditional
expectation. On the dyadic filtration of a cube it is the supremum of the mean $`p`-oscillations
$`\left(\frac{1}{\mu(D)} \int_D \|g - g_D\|^p \, d\mu\right)^{1 / p}` over dyadic subcubes $`D`, so
it is at most the Euclidean $`\mathrm{BMO}_p` seminorm of $`g`.

The terminal oscillation increases with the exponent
({forward}`TauCeti.terminalConditionalOscillation_le_terminalConditionalOscillation_of_exponent_le`).
This file proves the converse on regular filtrations, the John–Nirenberg inequality for martingale
$`\mathrm{BMO}`. Suppose that every $`\mathcal{F}_k`-measurable set $`A` of positive finite measure
lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with $`\mu G \le K \mu A` (for the dyadic
filtration of $`\mathbb{R}^d`, $`K = 2^d`), that the levels of $`\mathcal{F}` are σ-finite, that
$`f` is strongly adapted and that $`f_n \to g` almost everywhere. Write $`\kappa(p, q)` given by
{name}`TauCeti.johnNirenbergFactor` applied to $`p` and $`q` for the constant of the John–Nirenberg
inequality for adapted sequences. Then for $`p > 0`:

* $`T_p \le \kappa(p, q) (1 + K)^{1 / q} T_q` for $`0 < q \le 1`
  ({forward}`TauCeti.terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_le_one`);
* $`T_p \le \kappa(p, q) K^{1 / q} T_q` for $`q \ge 1`, if moreover each $`f_n` is a relative
  conditional expectation of $`g` given $`\mathcal{F}_n` and $`g` is σ-integrable at every level of
  $`\mathcal{F}`
  ({forward}`TauCeti.terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_one_le`).

The proof compares the terminal oscillation with the conditional oscillations of $`f`
({name}`TauCeti.conditionalOscillation`, {name}`TauCeti.maximalConditionalOscillation`), which are
linked by {name}`TauCeti.maximalConditionalOscillation_le_johnNirenbergFactor_mul`:

* if $`f_n \to g` almost everywhere, then $`\|g - f_n\|` is at most the running oscillation
  $`\sup_{m > n} \|f_m - f_n\|`, so the terminal $`p`-oscillation is at most the maximal conditional
  $`p`-oscillation $`B_p`
  ({forward}`TauCeti.terminalConditionalOscillation_le_maximalConditionalOscillation`);
* for $`q \ge 1` and $`f_n` the conditional expectations of $`g`, conditional Jensen bounds
  $`\int_A \|f_n - f_k\|^q` by $`\int_A \|g - f_k\|^q` for $`A \in \mathcal{F}_k` and $`k < n`, so
  the centered conditional $`q`-oscillation is at most $`T_q`
  ({forward}`TauCeti.centeredConditionalOscillation_le_terminalConditionalOscillation`), and
  regularity gives $`A_q \le K^{1 / q} T_q`
  ({forward}`TauCeti.conditionalOscillation_le_mul_terminalConditionalOscillation`);
* for $`q \le 1`, the subadditivity of $`t \mapsto t^q` splits $`\|f_n - f_{k-1}\|^q` into
  $`\|f_n - g\|^q + \|g - f_{k-1}\|^q`; the first term is controlled on $`A` itself and the second
  on the $`\mathcal{F}_{k-1}`-measurable set $`G \supseteq A`, which gives
  $`A_q \le (1 + K)^{1 / q} T_q` without any martingale property
  ({forward}`TauCeti.conditionalOscillation_le_one_add_mul_terminalConditionalOscillation`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces_, Vol. I,
  Section 3.2, pp. 187–191 and 196–199.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

section Seminormed

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {g : Ω → E} {p q : ℝ} {n : ℤ} {A : Set Ω}

/-- The terminal conditional {lean}`p`-oscillation of {lean}`g` about a sequence {lean}`f` indexed
by $`\mathbb{Z}`: the supremum, over times $`n` and $`\mathcal{F}_n`-measurable sets $`A` of
positive finite measure, of the {lean}`p`-th power mean over $`A` of $`\|g - f_n\|`. When each
$`f_n` is a conditional expectation of {lean}`g` given $`\mathcal{F}_n`, this is the martingale
$`\mathrm{BMO}_p` norm of {lean}`g`. -/
noncomputable def terminalConditionalOscillation (μ : Measure Ω) (F : Filtration ℤ m)
    (f : ℤ → Ω → E) (g : Ω → E) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℤ) (A : Set Ω) (_ : MeasurableSet[F n] A) (_ : 0 < μ A) (_ : μ A < ∞),
    (⨍⁻ ω in A, ‖g ω - f n ω‖ₑ ^ p ∂μ) ^ p⁻¹

/-- The terminal conditional oscillation is at most {lean}`c` exactly when every test of it is. -/
theorem terminalConditionalOscillation_le_iff {c : ℝ≥0∞} :
    terminalConditionalOscillation μ F f g p ≤ c ↔ ∀ (n : ℤ) (A : Set Ω), MeasurableSet[F n] A →
      0 < μ A → μ A < ∞ → (⨍⁻ ω in A, ‖g ω - f n ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ c := by
  simp only [terminalConditionalOscillation, iSup_le_iff]

/-- Each test of the terminal conditional oscillation is bounded by it. -/
theorem le_terminalConditionalOscillation (hA : MeasurableSet[F n] A) (h₀ : 0 < μ A)
    (h_top : μ A < ∞) :
    (⨍⁻ ω in A, ‖g ω - f n ω‖ₑ ^ p ∂μ) ^ p⁻¹ ≤ terminalConditionalOscillation μ F f g p :=
  terminalConditionalOscillation_le_iff.1 le_rfl n A hA h₀ h_top

/-- The terminal conditional oscillation increases with the exponent: $`T_p \le T_r` for
$`0 < p \le r`, since power means do. -/
theorem terminalConditionalOscillation_le_terminalConditionalOscillation_of_exponent_le {r : ℝ}
    (hp : 0 < p) (hpr : p ≤ r) :
    terminalConditionalOscillation μ F f g p ≤ terminalConditionalOscillation μ F f g r :=
  terminalConditionalOscillation_le_iff.2 fun _ _ hA h₀ h_top ↦
    (laverage_rpow_rpow_inv_le_of_exponent_le hp hpr).trans
      (le_terminalConditionalOscillation hA h₀ h_top)

/-- A test of the terminal conditional {lean}`q`-oscillation, written as a set integral: for an
$`\mathcal{F}_n`-measurable set {lean}`A` of finite measure,
$`\int_A \|g - f_n\|^q \le T_q^q \mu(A)`. -/
theorem setLIntegral_eNorm_sub_rpow_le_terminalConditionalOscillation (hq : 0 ≤ q)
    (hA : MeasurableSet[F n] A) (hA_top : μ A ≠ ∞) :
    ∫⁻ ω in A, ‖g ω - f n ω‖ₑ ^ q ∂μ ≤ terminalConditionalOscillation μ F f g q ^ q * μ A := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  rcases eq_or_ne (μ A) 0 with h₀ | h₀
  · simp [setLIntegral_measure_zero _ _ h₀, h₀]
  rw [← measure_mul_setLAverage _ hA_top, mul_comm]
  gcongr
  exact (ENNReal.rpow_inv_le_iff hq).1
    (le_terminalConditionalOscillation hA (pos_iff_ne_zero.2 h₀) hA_top.lt_top)

/-- If $`f_n \to g` almost everywhere, the terminal conditional {lean}`p`-oscillation is at most the
maximal conditional {lean}`p`-oscillation $`B_p`: the distance $`\|g - f_n\|` is the limit of
$`\|f_m - f_n\|`, which is at most the running oscillation $`\sup_{m > n} \|f_m - f_n\|`, and an
$`\mathcal{F}_n`-measurable set is a test of $`B_p` at time $`n + 1`. -/
theorem terminalConditionalOscillation_le_maximalConditionalOscillation
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    terminalConditionalOscillation μ F f g p ≤ maximalConditionalOscillation μ F f p := by
  refine terminalConditionalOscillation_le_iff.2 fun n A hA h₀ h_top ↦ ?_
  have h := le_maximalConditionalOscillation (f := f) (p := p)
    (F.mono (le_add_of_nonneg_right zero_le_one) _ hA) h₀ h_top
  rw [add_sub_cancel_right] at h
  refine le_trans ?_ h
  have hle : ∀ᵐ ω ∂μ, ‖g ω - f n ω‖ₑ ≤ ⨆ m ≥ n + 1, ‖f m ω - f n ω‖ₑ := by
    refine hlim.mono fun ω hω ↦ ?_
    refine le_of_tendsto ((hω.sub_const (f n ω)).eNorm) ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    exact le_iSup₂_of_le (f := fun m (_ : m ≥ n + 1) ↦ ‖f m ω - f n ω‖ₑ) k hk le_rfl
  exact laverage_rpow_rpow_inv_mono_ae (ae_restrict_of_ae hle)

/-- *Regular filtrations, exponents at most one.* Suppose that every $`\mathcal{F}_k`-measurable set
$`A` of positive finite measure lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with
$`\mu G \le K \mu A`. For $`0 \le q \le 1`, the conditional {lean}`q`-oscillation of {lean}`f` is at
most $`(1 + K)^{1 / q}` times the terminal conditional {lean}`q`-oscillation of {lean}`g` about
{lean}`f`. No relation between {lean}`f` and {lean}`g` is needed. -/
theorem conditionalOscillation_le_one_add_mul_terminalConditionalOscillation
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    conditionalOscillation μ F f q ≤
      (1 + (K : ℝ≥0∞)) ^ q⁻¹ * terminalConditionalOscillation μ F f g q := by
  refine conditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  rcases hq.eq_or_lt with rfl | hq
  · -- For `q = 0` every power mean is `1`.
    simpa using le_terminalConditionalOscillation (f := f) (g := g) (p := 0) hA h₀ h_top
  obtain ⟨G, hG, hAG, hGK⟩ := hK k A hA h₀ h_top
  have hG_top : μ G ≠ ∞ := (hGK.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h_top)).ne
  set T := terminalConditionalOscillation μ F f g q
  -- Split the increment at the terminal value; the first part is a test on `A` at time `n`, the
  -- second a test on `G ⊇ A` at time `k - 1`.
  have hsplit : ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤
      ∫⁻ ω in A, ‖g ω - f n ω‖ₑ ^ q ∂μ + ∫⁻ ω in A, ‖g ω - f (k - 1) ω‖ₑ ^ q ∂μ := by
    have hm : AEMeasurable (fun ω ↦ ‖g ω - f n ω‖ₑ ^ q) (μ.restrict A) :=
      ((hg.sub (hf n)).eNorm.pow_const q).restrict
    rw [← lintegral_add_left' hm]
    refine lintegral_mono fun ω ↦ (ENNReal.rpow_le_rpow ?_ hq.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hq.le hq1)
    rw [← sub_sub_sub_cancel_left (f (k - 1) ω) (f n ω) (g ω), add_comm]
    exact eNorm_sub_le
  have hint : ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ ≤ (1 + K) * T ^ q * μ A :=
    calc ∫⁻ ω in A, ‖f n ω - f (k - 1) ω‖ₑ ^ q ∂μ
        ≤ T ^ q * μ A + T ^ q * μ G := hsplit.trans (add_le_add
          (setLIntegral_eNorm_sub_rpow_le_terminalConditionalOscillation hq.le
            (F.mono hkn _ hA) h_top.ne)
          ((lintegral_mono_set hAG).trans
            (setLIntegral_eNorm_sub_rpow_le_terminalConditionalOscillation hq.le hG hG_top)))
      _ ≤ T ^ q * μ A + T ^ q * (K * μ A) := by gcongr
      _ = (1 + K) * T ^ q * μ A := by ring
  rw [setLAverage_eq, ← ENNReal.rpow_rpow_inv hq.ne' T,
    ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le)]
  exact ENNReal.rpow_le_rpow (ENNReal.div_le_of_le_mul hint) (inv_nonneg.2 hq.le)

/-- *The John–Nirenberg inequality for terminal oscillations, exponents $`q \le 1`.* Let {lean}`f`
be strongly adapted to a filtration indexed by $`\mathbb{Z}` with σ-finite levels, with $`f_n \to g`
almost everywhere. Suppose that every $`\mathcal{F}_k`-measurable set $`A` of positive finite
measure lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with $`\mu G \le K \mu A`. Then for
$`p > 0` and $`0 < q \le 1`, the terminal conditional oscillations satisfy
$`T_p \le \kappa(p, q) (1 + K)^{1 / q} T_q`, with $`\kappa(p, q)` given by
{name}`TauCeti.johnNirenbergFactor` applied to $`p` and $`q`. No martingale property is needed. -/
theorem terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_le_one
    [SigmaFiniteFiltration μ F] (hfa : StronglyAdapted F f)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) (hp : 0 < p) (hq : 0 < q)
    (hq1 : q ≤ 1) :
    terminalConditionalOscillation μ F f g p ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
      (1 + (K : ℝ≥0∞)) ^ q⁻¹ * terminalConditionalOscillation μ F f g q := by
  have hfm (n : ℤ) : AEStronglyMeasurable (f n) μ := ((hfa n).mono (F.le n)).aestronglyMeasurable
  have hgm : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae _ hfm hlim
  calc terminalConditionalOscillation μ F f g p
      ≤ maximalConditionalOscillation μ F f p :=
        terminalConditionalOscillation_le_maximalConditionalOscillation hlim
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) * conditionalOscillation μ F f q :=
        maximalConditionalOscillation_le_johnNirenbergFactor_mul hfa hp hq
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          ((1 + (K : ℝ≥0∞)) ^ q⁻¹ * terminalConditionalOscillation μ F f g q) := by
        gcongr
        exact conditionalOscillation_le_one_add_mul_terminalConditionalOscillation hfm hgm hq.le
          hq1 hK
    _ = _ := (mul_assoc _ _ _).symm

end Seminormed

section Normed

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω} {F : Filtration ℤ m} {f : ℤ → Ω → E} {g : Ω → E} {p q : ℝ}

/-- *Martingales generated by a function.* If each $`f_n` is a relative conditional expectation of
{lean}`g` given $`\mathcal{F}_n`, on a filtration with σ-finite levels at every one of which
{lean}`g` is σ-integrable, then for $`q \ge 1` the centered conditional {lean}`q`-oscillation of
{lean}`f` is at most the terminal conditional {lean}`q`-oscillation of {lean}`g` about {lean}`f`:
for $`k < n` and $`A \in \mathcal{F}_k`, conditional Jensen bounds $`\int_A \|f_n - f_k\|^q` by
$`\int_A \|g - f_k\|^q`. -/
theorem centeredConditionalOscillation_le_terminalConditionalOscillation
    [SigmaFiniteFiltration μ F] (hf : ∀ n, IsRelativeCondExp (F.le n) μ g (f n))
    (hg : ∀ n, SigmaIntegrable (F n) g μ) (hq : 1 ≤ q) :
    centeredConditionalOscillation μ F f q ≤ terminalConditionalOscillation μ F f g q := by
  refine centeredConditionalOscillation_le_iff.2 fun k A hA h₀ h_top n hkn ↦ ?_
  refine le_trans ?_ (le_terminalConditionalOscillation hA h₀ h_top)
  have hkn' : F k ≤ F n := F.mono hkn.le
  -- `fₙ - fₖ` is a relative conditional expectation of `g - fₖ` given `ℱₙ`.
  have hfk : SigmaIntegrable (F n) (f k) μ := (hf k).sigmaIntegrable.mono_measurableSpace hkn'
  have hrel : IsRelativeCondExp (F.le n) μ (g - f k) (f n - f k) :=
    (hf n).sub (hfk.isRelativeCondExp_self ((hf k).aestronglyMeasurable.mono hkn')) (hg n) hfk
  have hint : ∫⁻ ω in A, ‖f n ω - f k ω‖ₑ ^ q ∂μ ≤ ∫⁻ ω in A, ‖g ω - f k ω‖ₑ ^ q ∂μ :=
    hrel.setLIntegral_eNorm_rpow_le
      ((hg n).aestronglyMeasurable.sub ((hf k).aestronglyMeasurable.mono (F.le k)))
      (hkn' _ hA) hq
  rw [setLAverage_eq, setLAverage_eq]
  gcongr

/-- *Regular filtrations, exponents at least one.* Suppose that every $`\mathcal{F}_k`-measurable
set $`A` of positive finite measure lies in an $`\mathcal{F}_{k-1}`-measurable set $`G` with
$`\mu G \le K \mu A`, and that each $`f_n` is a relative conditional expectation of {lean}`g` given
$`\mathcal{F}_n`, on a filtration with σ-finite levels at every one of which {lean}`g` is
σ-integrable. Then for $`q \ge 1` the conditional {lean}`q`-oscillation of {lean}`f` is at most
$`K^{1 / q}` times the terminal conditional {lean}`q`-oscillation of {lean}`g` about {lean}`f`. -/
theorem conditionalOscillation_le_mul_terminalConditionalOscillation
    [SigmaFiniteFiltration μ F] (hf : ∀ n, IsRelativeCondExp (F.le n) μ g (f n))
    (hg : ∀ n, SigmaIntegrable (F n) g μ) (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) :
    conditionalOscillation μ F f q ≤ (K : ℝ≥0∞) ^ q⁻¹ * terminalConditionalOscillation μ F f g q :=
  (conditionalOscillation_le_mul_centeredConditionalOscillation (zero_le_one.trans hq) hK).trans
    (by gcongr; exact centeredConditionalOscillation_le_terminalConditionalOscillation hf hg hq)

/-- *The John–Nirenberg inequality for martingale $`\mathrm{BMO}`, exponents $`q \ge 1`.* Let
{lean}`f` be strongly adapted to a filtration indexed by $`\mathbb{Z}` with σ-finite levels, with
each $`f_n` a relative conditional expectation of {lean}`g` given $`\mathcal{F}_n`, {lean}`g`
σ-integrable at every level of $`\mathcal{F}` and $`f_n \to g` almost everywhere. Suppose that every
$`\mathcal{F}_k`-measurable set $`A` of positive finite measure lies in an
$`\mathcal{F}_{k-1}`-measurable set $`G` with $`\mu G \le K \mu A`. Then for $`p > 0` and
$`q \ge 1`, the terminal conditional oscillations satisfy $`T_p \le \kappa(p, q) K^{1 / q} T_q`,
with $`\kappa(p, q)` given by {name}`TauCeti.johnNirenbergFactor` applied to $`p` and $`q`. -/
theorem terminalConditionalOscillation_le_johnNirenbergFactor_mul_of_one_le
    [SigmaFiniteFiltration μ F] (hfa : StronglyAdapted F f)
    (hf : ∀ n, IsRelativeCondExp (F.le n) μ g (f n)) (hg : ∀ n, SigmaIntegrable (F n) g μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) {K : ℝ≥0}
    (hK : ∀ (k : ℤ) (A : Set Ω), MeasurableSet[F k] A → 0 < μ A → μ A < ∞ →
      ∃ G, MeasurableSet[F (k - 1)] G ∧ A ⊆ G ∧ μ G ≤ K * μ A) (hp : 0 < p) (hq : 1 ≤ q) :
    terminalConditionalOscillation μ F f g p ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
      (K : ℝ≥0∞) ^ q⁻¹ * terminalConditionalOscillation μ F f g q := by
  calc terminalConditionalOscillation μ F f g p
      ≤ maximalConditionalOscillation μ F f p :=
        terminalConditionalOscillation_le_maximalConditionalOscillation hlim
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) * conditionalOscillation μ F f q :=
        maximalConditionalOscillation_le_johnNirenbergFactor_mul hfa hp
          (zero_lt_one.trans_le hq)
    _ ≤ ENNReal.ofReal (johnNirenbergFactor p q) *
          ((K : ℝ≥0∞) ^ q⁻¹ * terminalConditionalOscillation μ F f g q) := by
        gcongr
        exact conditionalOscillation_le_mul_terminalConditionalOscillation hf hg hq hK
    _ = _ := (mul_assoc _ _ _).symm

end Normed

end TauCeti
