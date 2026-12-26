/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.MixedNorm
import TauCeti.MeasureTheory.Function.SimpleFunc.Fubini
import TauCeti.Probability.Martingale.TypeCotype.ChangeExponent
import TauCeti.Probability.Martingale.LpValued
import scripts.DocRoles

set_option doc.verso true

/-!
# Martingale type and cotype of Bochner spaces

Let $`X` be a Banach space and $`(T, \mu)` a measure space, and fix an outer exponent
$`1 \le r < \infty`. A martingale type bound for $`X` with inner exponent $`s` and outer exponent
$`r` passes to the Bochner space $`L^r(T; X)` with the same constant, at the inner exponent
$`\min(s, r)`; a martingale cotype bound passes with the same constant at the inner exponent
$`\max(s, r)`:

* {forward}`TauCeti.martingaleTypeBound_Lp`: {name}`TauCeti.MartingaleTypeBound` for $`X`, $`s`,
  $`r`, $`C` implies $`\operatorname{MartingaleTypeBound}(L^r(T; X), \min(s, r), r, C)`;
* {forward}`TauCeti.martingaleCotypeBound_Lp`: {name}`TauCeti.MartingaleCotypeBound` for $`X`, $`s`,
  $`r`, $`C` implies $`\operatorname{MartingaleCotypeBound}(L^r(T; X), \max(s, r), r, C)`.

The proof works fibrewise. A martingale $`f` on a finite probability space $`S` with values in
$`L^r(T; X)` has, for almost every $`t \in T`, an $`X`-valued fibre martingale
$`\omega \mapsto f i \omega t` ({name}`MeasureTheory.Martingale.ae_martingale_coeFn`). Since the
outer exponent equals the exponent of the Bochner space, the $`r`-th power of the
$`L^r(S; L^r(T; X))` norm of $`f(n)` is the iterated integral of $`\|f n \omega t\|^r`
({name}`MeasureTheory.Lp.eLpNorm_rpow_eq_lintegral_lintegral`), and the order of integration can be
exchanged because $`\omega` ranges over a finite space
({name}`MeasureTheory.lintegral_lintegral_swap_of_finite`). Applying the bound for $`X` to every
fibre and integrating over $`t` leaves a comparison, at each $`\omega`, between the $`L^r(T)` norm
of the pointwise jump norm of the fibres and the jump norm of the $`L^r(T; X)` norms. Minkowski's
inequality in mixed norms gives this comparison when the inner exponent is at most $`r` for type
({name}`TauCeti.eLpNorm_rpow_sum_rpow_le`) and at least $`r` for cotype
({name}`TauCeti.rpow_sum_eLpNorm_rpow_le`).

The transfer preserves the constant exactly, and no σ-finiteness of $`\mu` is needed. For
$`r = \infty` the outer exponent {name}`ENNReal.toReal` of $`r` is $`0`, so both predicates hold
trivially and the statements say nothing.

Changing the outer exponent from $`s` to $`r` before the transfer and from $`r` back to
$`\min(s, r)` (type) or $`\max(s, r)` (cotype) after it
({name}`TauCeti.MartingaleTypeBound.change_outer_exponent`,
{name}`TauCeti.MartingaleCotypeBound.change_outer_exponent`) turns this into ordinary (diagonal)
martingale type and cotype of $`L^r(T; X)` for $`1 < r < \infty`, with the constant multiplied by a
factor depending only on $`s` and $`r`.

## Main results

* {forward}`TauCeti.eLpNorm_jumpNorm_coeFn_le`,
  {forward}`TauCeti.jumpNorm_le_eLpNorm_jumpNorm_coeFn`: the two mixed-norm comparisons for the jump
  norm of a sequence in $`L^r(T; X)`.
* {forward}`TauCeti.martingaleTypeBound_Lp`, {forward}`TauCeti.martingaleCotypeBound_Lp`: martingale
  type and cotype bounds pass from $`X` to $`L^r(T; X)` with the same constant.
* {forward}`TauCeti.martingaleTypeBound_Lp_min`: if $`X` has martingale type $`s > 1` with constant
  $`C`, then for $`1 < r < \infty` the space $`L^r(T; X)` has martingale type $`\min(s, r)`, with a
  constant $`K C` where $`K` depends only on $`s` and $`r`. For $`s = 1` there is nothing to prove,
  since every normed space has martingale type $`1` with constant $`1`
  ({name}`TauCeti.martingaleTypeBound_one`).
* {forward}`TauCeti.martingaleCotypeBound_Lp_max`: if $`X` has martingale cotype $`s \ge 1` with
  constant $`C`, then for $`1 < r < \infty` the space $`L^r(T; X)` has martingale cotype
  $`\max(s, r)`, with a constant $`K C` where $`K` depends only on $`s` and $`r`.
* {forward}`TauCeti.exists_martingaleTypeBound_Lp_min_two`,
  {forward}`TauCeti.exists_martingaleCotypeBound_Lp_max_two`: for a Hilbert space $`H`, the Bochner
  space $`L^r(T; H)`, in particular the scalar space $`L^r(T)`, has martingale type
  {forward_lean}`min 2 r` and martingale cotype {forward_lean}`max 2 r`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces I_, Springer,
  2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω T X : Type*} [MeasurableSpace T] {μ : Measure T} [NormedAddCommGroup X] {r : ℝ≥0∞}

/-- The $`L^r(T)` norms of the jump terms of the representatives of a sequence in $`L^r(T; X)` are
the jump terms of the sequence. -/
private theorem eLpNorm_jumpTerm_coeFn [Fact (1 ≤ r)] (f : ℕ → Ω → Lp X r μ) (ω : Ω) (i : ℕ) :
    eLpNorm (jumpTerm (fun k ↦ ⇑(f k ω)) · i) r μ = jumpTerm f ω i := by
  cases i with
  | zero =>
    simp only [jumpTerm_zero, Lp.eNorm_def]
    exact eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)
  | succ j =>
    simp only [jumpTerm_succ, Lp.eNorm_def]
    exact (eLpNorm_eNorm _ ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))).trans
      (eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm)

/-- The jump norm of the representatives of a sequence in $`L^r(T; X)`, as the pointwise
$`\mathcal{l}^s` norm of the jump terms. -/
private theorem jumpNorm_coeFn_eq (f : ℕ → Ω → Lp X r μ) (N : ℕ) (s : ℝ) (ω : Ω) :
    jumpNorm (fun k ↦ ⇑(f k ω)) N s =
      fun t ↦ (∑ i ∈ range (N + 1), jumpTerm (fun k ↦ ⇑(f k ω)) t i ^ s) ^ (1 / s) :=
  funext fun t ↦ jumpNorm_eq_sum_jumpTerm _ N s t

/-- *The jump norm below the diagonal, fibrewise.* For a sequence {lean}`f` in $`L^r(T; X)` and an
inner exponent $`0 < s \le r`, the $`L^r(T)` norm of the pointwise jump norm of the representatives
is at most the jump norm of the sequence. -/
theorem eLpNorm_jumpNorm_coeFn_le [Fact (1 ≤ r)] (f : ℕ → Ω → Lp X r μ) (N : ℕ) {s : ℝ}
    (hs : 0 < s) (hsr : ENNReal.ofReal s ≤ r) (ω : Ω) :
    eLpNorm (jumpNorm (fun k ↦ ⇑(f k ω)) N s) r μ ≤ jumpNorm f N s ω := by
  rw [jumpNorm_coeFn_eq, jumpNorm_eq_sum_jumpTerm]
  refine (eLpNorm_rpow_sum_rpow_le _ (fun i _ ↦ aemeasurable_jumpTerm
    fun k _ ↦ Lp.aestronglyMeasurable _) hs hsr).trans_eq ?_
  simp_rw [eLpNorm_jumpTerm_coeFn]

/-- *The jump norm above the diagonal, fibrewise.* For a sequence {lean}`f` in $`L^r(T; X)` and an
inner exponent $`s \ge r` (so $`s \ge 1`), the jump norm of the sequence is at most the $`L^r(T)`
norm of the pointwise jump norm of the representatives. -/
theorem jumpNorm_le_eLpNorm_jumpNorm_coeFn [Fact (1 ≤ r)] (f : ℕ → Ω → Lp X r μ) (N : ℕ)
    {s : ℝ} (hrs : r ≤ ENNReal.ofReal s) (ω : Ω) :
    jumpNorm f N s ω ≤ eLpNorm (jumpNorm (fun k ↦ ⇑(f k ω)) N s) r μ := by
  have hs : 0 < s :=
    zero_lt_one.trans_le (ENNReal.one_le_ofReal.1 ((Fact.out : 1 ≤ r).trans hrs))
  rw [jumpNorm_coeFn_eq, jumpNorm_eq_sum_jumpTerm]
  refine le_of_eq_of_le ?_ (rpow_sum_eLpNorm_rpow_le _ (fun i _ ↦ aemeasurable_jumpTerm
    fun k _ ↦ Lp.aestronglyMeasurable _) hs hrs)
  simp_rw [eLpNorm_jumpTerm_coeFn]

section Transfer

variable [NormedSpace ℝ X] [CompleteSpace X] [Fact (1 ≤ r)] {S : Type} [Finite S]
  {a : MeasurableSpace S} {ν : Measure S}

/-- The martingale type bound of {lean}`X`, applied to almost every fibre of an $`L^r(T; X)`-valued
martingale, in integrated form. -/
private theorem ae_lintegral_rpow_le_of_martingaleTypeBound {s : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X s r.toReal C) {F : Filtration ℕ a} [IsProbabilityMeasure ν]
    {f : ℕ → S → Lp X r μ} (hf : Martingale f F ν) (n : ℕ) (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    ∀ᵐ t ∂μ, ∫⁻ ω, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂ν ≤
      C ^ r.toReal * ∫⁻ ω, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂ν := by
  have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  filter_upwards [hf.ae_martingale_coeFn (μ := μ)] with t ht
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun ω ↦ (f k ω : T → X) t) ν :=
    ((ht.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable
  have hbound := h.eLpNorm_le ht n
  rw [ENNReal.ofReal_toReal hr] at hbound
  calc ∫⁻ ω, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂ν
      = eLpNorm (fun ω ↦ (f n ω : T → X) t) r ν ^ r.toReal :=
        lintegral_rpow_enorm_eq_eLpNorm_rpow hr0 hr (hmeas n)
    _ ≤ (C * eLpNorm (jumpNorm (fun k ω ↦ (f k ω : T → X) t) n s) r ν) ^ r.toReal :=
        ENNReal.rpow_le_rpow hbound hR.le
    _ = C ^ r.toReal * ∫⁻ ω, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hR.le, eLpNorm_rpow_eq_lintegral hr0 hr
          (aemeasurable_jumpNorm (fun k _ ↦ hmeas k) s)]
        simp only [jumpNorm_def]

/-- The martingale cotype bound of {lean}`X`, applied to almost every fibre of an
$`L^r(T; X)`-valued martingale, in integrated form. -/
private theorem ae_lintegral_rpow_le_of_martingaleCotypeBound {s : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X s r.toReal C) {F : Filtration ℕ a} [IsProbabilityMeasure ν]
    {f : ℕ → S → Lp X r μ} (hf : Martingale f F ν) (n : ℕ) (hr0 : r ≠ 0) (hr : r ≠ ∞) :
    ∀ᵐ t ∂μ, ∫⁻ ω, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂ν ≤
      C ^ r.toReal * ∫⁻ ω, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂ν := by
  have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  filter_upwards [hf.ae_martingale_coeFn (μ := μ)] with t ht
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun ω ↦ (f k ω : T → X) t) ν :=
    ((ht.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable
  have hbound := h.eLpNorm_jumpNorm_le ht n
  rw [ENNReal.ofReal_toReal hr] at hbound
  calc ∫⁻ ω, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂ν
      = eLpNorm (jumpNorm (fun k ω ↦ (f k ω : T → X) t) n s) r ν ^ r.toReal := by
        rw [eLpNorm_rpow_eq_lintegral hr0 hr (aemeasurable_jumpNorm (fun k _ ↦ hmeas k) s)]
        simp only [jumpNorm_def]
    _ ≤ (C * eLpNorm (fun ω ↦ (f n ω : T → X) t) r ν) ^ r.toReal :=
        ENNReal.rpow_le_rpow hbound hR.le
    _ = C ^ r.toReal * ∫⁻ ω, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hR.le,
          lintegral_rpow_enorm_eq_eLpNorm_rpow hr0 hr (hmeas n)]

/-- *Martingale type passes to Bochner spaces.* If {lean}`X` has martingale type $`s > 0` with outer
exponent {lean}`r` and constant {lean}`C`, then for every measure space $`(T, \mu)` the Bochner
space $`L^r(T; X)` has martingale type $`\min(s, r)` with outer exponent {lean}`r` and the same
constant {lean}`C`. Here $`1 \le r`, and the statement is meaningful for $`r < \infty`: at
$`r = \infty` both predicates hold trivially. -/
theorem martingaleTypeBound_Lp (μ : Measure T) {s : ℝ} (hs : 0 < s) {C : ℝ≥0}
    (h : MartingaleTypeBound X s r.toReal C) :
    MartingaleTypeBound (Lp X r μ) (min s r.toReal) r.toReal C := by
  rw [martingaleTypeBound_iff]
  intro S _ a ν _ F f hf n
  have hfm (k : ℕ) : StronglyMeasurable (f k) := (hf.stronglyMeasurable k).mono (F.le k)
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [ENNReal.toReal_top, ENNReal.ofReal_zero, eLpNorm_exponent_zero (hfm n).aestronglyMeasurable]
    exact zero_le
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hCR : (C : ℝ≥0∞) ^ r.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hR.le ENNReal.coe_ne_top
  have ht : 0 < min s r.toReal := lt_min hs hR
  have htr : ENNReal.ofReal (min s r.toReal) ≤ r :=
    (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_eq (ENNReal.ofReal_toReal hr)
  rw [ENNReal.ofReal_toReal hr, ← ENNReal.rpow_le_rpow_iff hR, ENNReal.mul_rpow_of_nonneg _ _ hR.le]
  have hpt := ae_lintegral_rpow_le_of_martingaleTypeBound (μ := μ) h hf n hr0 hr
  calc eLpNorm (f n) r ν ^ r.toReal
      = ∫⁻ ω, ∫⁻ t, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂μ ∂ν :=
        Lp.eLpNorm_rpow_eq_lintegral_lintegral hr (hfm n).aestronglyMeasurable
    _ = ∫⁻ t, ∫⁻ ω, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂ν ∂μ :=
        lintegral_lintegral_swap_of_finite hfm (Ψ := fun y t ↦ ‖(y n : T → X) t‖ₑ ^ r.toReal)
          fun y ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const _
    _ ≤ ∫⁻ t, C ^ r.toReal * ∫⁻ ω, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂ν ∂μ :=
        lintegral_mono_ae hpt
    _ = C ^ r.toReal * ∫⁻ ω, ∫⁻ t, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂μ ∂ν := by
        rw [lintegral_const_mul' _ _ hCR, lintegral_lintegral_swap_of_finite hfm
          (Ψ := fun y t ↦ jumpNorm (fun k ↦ ⇑(y k)) n s t ^ r.toReal)
          fun y ↦ (aemeasurable_jumpNorm (fun k _ ↦ Lp.aestronglyMeasurable _) s).pow_const _]
    _ ≤ C ^ r.toReal * ∫⁻ ω, jumpNorm f n (min s r.toReal) ω ^ r.toReal ∂ν := by
        gcongr with ω
        -- Fibrewise: lower the inner exponent to `min s r`, then use Minkowski below the diagonal.
        refine le_of_eq_of_le ?_ (ENNReal.rpow_le_rpow ((eLpNorm_jumpNorm_le_of_exponent_le
          (fun k _ ↦ Lp.aestronglyMeasurable _) ht (min_le_left _ _) r).trans
          (eLpNorm_jumpNorm_coeFn_le f n ht htr ω)) hR.le)
        exact (eLpNorm_rpow_eq_lintegral hr0 hr
          (aemeasurable_jumpNorm (fun k _ ↦ Lp.aestronglyMeasurable _) s)).symm
    _ = C ^ r.toReal * eLpNorm (jumpNorm f n (min s r.toReal)) r ν ^ r.toReal := by
        rw [← eLpNorm_rpow_eq_lintegral hr0 hr
          (aemeasurable_jumpNorm (fun k _ ↦ (hfm k).aestronglyMeasurable) _)]

/-- *Martingale cotype passes to Bochner spaces.* If {lean}`X` has martingale cotype $`s > 0` with
outer exponent {lean}`r` and constant {lean}`C`, then for every measure space $`(T, \mu)` the
Bochner space $`L^r(T; X)` has martingale cotype $`\max(s, r)` with outer exponent {lean}`r` and the
same constant {lean}`C`. Here $`1 \le r`, and the statement is meaningful for $`r < \infty`: at
$`r = \infty` both predicates hold trivially. -/
theorem martingaleCotypeBound_Lp (μ : Measure T) {s : ℝ} (hs : 0 < s) {C : ℝ≥0}
    (h : MartingaleCotypeBound X s r.toReal C) :
    MartingaleCotypeBound (Lp X r μ) (max s r.toReal) r.toReal C := by
  rw [martingaleCotypeBound_iff]
  intro S _ a ν _ F f hf n
  have hfm (k : ℕ) : StronglyMeasurable (f k) := (hf.stronglyMeasurable k).mono (F.le k)
  have hJm (q : ℝ) : AEMeasurable (jumpNorm f n q) ν :=
    aemeasurable_jumpNorm (fun k _ ↦ (hfm k).aestronglyMeasurable) _
  rcases eq_or_ne r ∞ with rfl | hr
  · rw [ENNReal.toReal_top, ENNReal.ofReal_zero, eLpNorm_exponent_zero (hJm _).aestronglyMeasurable]
    exact zero_le
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hR : 0 < r.toReal := ENNReal.toReal_pos hr0 hr
  have hCR : (C : ℝ≥0∞) ^ r.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hR.le ENNReal.coe_ne_top
  have hrq : r ≤ ENNReal.ofReal (max s r.toReal) :=
    (ENNReal.ofReal_toReal hr).symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [ENNReal.ofReal_toReal hr, ← ENNReal.rpow_le_rpow_iff hR, ENNReal.mul_rpow_of_nonneg _ _ hR.le]
  have hpt := ae_lintegral_rpow_le_of_martingaleCotypeBound (μ := μ) h hf n hr0 hr
  calc eLpNorm (jumpNorm f n (max s r.toReal)) r ν ^ r.toReal
      = ∫⁻ ω, jumpNorm f n (max s r.toReal) ω ^ r.toReal ∂ν :=
        eLpNorm_rpow_eq_lintegral hr0 hr (hJm _)
    _ ≤ ∫⁻ ω, ∫⁻ t, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂μ ∂ν := by
        refine lintegral_mono fun ω ↦ ?_
        -- Fibrewise: Minkowski above the diagonal, then lower the inner exponent to `s`.
        refine (ENNReal.rpow_le_rpow ((jumpNorm_le_eLpNorm_jumpNorm_coeFn f n hrq ω).trans
          (eLpNorm_jumpNorm_le_of_exponent_le (fun k _ ↦ Lp.aestronglyMeasurable _) hs
            (le_max_left _ _) r)) hR.le).trans_eq ?_
        exact eLpNorm_rpow_eq_lintegral hr0 hr
          (aemeasurable_jumpNorm (fun k _ ↦ Lp.aestronglyMeasurable _) s)
    _ = ∫⁻ t, ∫⁻ ω, jumpNorm (fun k ↦ ⇑(f k ω)) n s t ^ r.toReal ∂ν ∂μ :=
        lintegral_lintegral_swap_of_finite hfm
          (Ψ := fun y t ↦ jumpNorm (fun k ↦ ⇑(y k)) n s t ^ r.toReal)
          fun y ↦ (aemeasurable_jumpNorm (fun k _ ↦ Lp.aestronglyMeasurable _) s).pow_const _
    _ ≤ ∫⁻ t, C ^ r.toReal * ∫⁻ ω, ‖(f n ω : T → X) t‖ₑ ^ r.toReal ∂ν ∂μ :=
        lintegral_mono_ae hpt
    _ = C ^ r.toReal * eLpNorm (f n) r ν ^ r.toReal := by
        rw [lintegral_const_mul' _ _ hCR, ← lintegral_lintegral_swap_of_finite hfm
          (Ψ := fun y t ↦ ‖(y n : T → X) t‖ₑ ^ r.toReal)
          fun y ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const _,
          Lp.eLpNorm_rpow_eq_lintegral_lintegral hr (hfm n).aestronglyMeasurable]

end Transfer

section Bochner

variable [NormedSpace ℝ X] [Fact (1 ≤ r)]

/-- *Martingale type of Bochner spaces.* If a Banach space {lean}`X` has martingale type $`s > 1`
with constant {lean}`C`, then for every measure space $`(T, \mu)` and every $`1 < r < \infty` the
Bochner space $`L^r(T; X)` has martingale type $`t = \min(s, r)` with constant $`K_2 K_1 C`, where
$`K_1 = 226 r (1 + r / s) r' \max (s, s')` and $`K_2 = 226 t (1 + t / r) t' \max (r, r')` depend
only on {lean}`s` and {lean}`r`; primes denote conjugate exponents. -/
theorem martingaleTypeBound_Lp_min [CompleteSpace X] {s : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X s s C) (hs : 1 < s) (hr : 1 < r.toReal) (μ : Measure T) :
    MartingaleTypeBound (Lp X r μ) (min s r.toReal) (min s r.toReal)
      ((226 * min s r.toReal * (1 + min s r.toReal / r.toReal) *
          (min s r.toReal / (min s r.toReal - 1)) *
          max r.toReal (r.toReal / (r.toReal - 1))).toNNReal *
        ((226 * r.toReal * (1 + r.toReal / s) * (r.toReal / (r.toReal - 1)) *
          max s (s / (s - 1))).toNNReal * C)) :=
  (martingaleTypeBound_Lp (r := r) μ (zero_lt_one.trans hs)
    (h.change_outer_exponent hs.le hs hr)).change_outer_exponent (le_min hs.le hr.le) hr
    (lt_min hs hr)

/-- *Martingale cotype of Bochner spaces.* If a Banach space {lean}`X` has martingale cotype
$`s \ge 1` with constant {lean}`C`, then for every measure space $`(T, \mu)` and every
$`1 < r < \infty` the Bochner space $`L^r(T; X)` has martingale cotype $`u = \max(s, r)` with
constant $`K_2 K_1 C`, where $`K_1 = 113 r (1 + r / s) r'` and $`K_2 = 113 u (1 + u / r) u'` depend
only on {lean}`s` and {lean}`r`; primes denote conjugate exponents. -/
theorem martingaleCotypeBound_Lp_max [CompleteSpace X] {s : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X s s C) (hs : 1 ≤ s) (hr : 1 < r.toReal) (μ : Measure T) :
    MartingaleCotypeBound (Lp X r μ) (max s r.toReal) (max s r.toReal)
      ((113 * max s r.toReal * (1 + max s r.toReal / r.toReal) *
          (max s r.toReal / (max s r.toReal - 1))).toNNReal *
        ((113 * r.toReal * (1 + r.toReal / s) * (r.toReal / (r.toReal - 1))).toNNReal * C)) :=
  (martingaleCotypeBound_Lp (r := r) μ (zero_lt_one.trans_le hs)
    (h.change_outer_exponent hs hs hr)).change_outer_exponent (hs.trans (le_max_left _ _)) hr.le
    (hr.trans_le (le_max_right _ _))

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ H] [CompleteSpace H]

variable (H) in
include 𝕜 in
/-- For a Hilbert space {lean}`H` over {lean}`𝕜`, a measure space $`(T, \mu)` and $`1 < r < \infty`,
the Bochner space $`L^r(T; H)` has martingale type {lean}`min 2 r`. A constant is given by
{name}`TauCeti.martingaleTypeBound_Lp_min` with $`s = 2` and $`C = 1`. -/
theorem exists_martingaleTypeBound_Lp_min_two (hr : 1 < r.toReal) (μ : Measure T) :
    ∃ C, MartingaleTypeBound (Lp H r μ) (min 2 r.toReal) (min 2 r.toReal) C :=
  ⟨_, martingaleTypeBound_Lp_min (martingaleTypeBound_two 𝕜 H) one_lt_two hr μ⟩

variable (H) in
include 𝕜 in
/-- For a Hilbert space {lean}`H` over {lean}`𝕜`, a measure space $`(T, \mu)` and $`1 < r < \infty`,
the Bochner space $`L^r(T; H)` has martingale cotype {lean}`max 2 r`. A constant is given by
{name}`TauCeti.martingaleCotypeBound_Lp_max` with $`s = 2` and $`C = 1`. -/
theorem exists_martingaleCotypeBound_Lp_max_two (hr : 1 < r.toReal) (μ : Measure T) :
    ∃ C, MartingaleCotypeBound (Lp H r μ) (max 2 r.toReal) (max 2 r.toReal) C :=
  ⟨_, martingaleCotypeBound_Lp_max (martingaleCotypeBound_two 𝕜 H) one_le_two hr μ⟩

end Bochner

end TauCeti
