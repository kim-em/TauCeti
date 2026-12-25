/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import scripts.DocRoles

set_option doc.verso true

/-!
# Mixed norms of $`L^2`-valued functions

Let $`\Phi : \beta \to L^2(X, \mu)` be a family of square integrable functions, for instance the
orbit $`t \mapsto U(t) f` of a unitary group. Its mixed norm $`L^q_b L^r_x` is

$`\|\Phi\|_{L^q L^r} = \|b \mapsto \|\Phi b\|_{L^r(\mu)}\|_{L^q(\rho)}`,

which is meaningful because $`b \mapsto \|\Phi b\|_{L^r(\mu)}` is measurable
({name}`MeasureTheory.AEStronglyMeasurable.aemeasurable_eLpNorm_Lp`). For Hölder conjugate pairs
$`(q, q')` and $`(r, r')`, Hölder's inequality in $`x` and then in $`b` bounds the pairings
$`\int \langle \Phi b, G b \rangle \, d\rho` by $`\|\Phi\|_{L^q L^r} \|G\|_{L^{q'} L^{r'}}`.

This file proves the testing step of the converse bound
({forward}`MeasureTheory.eLpNorm_le_of_enorm_rpow_le_re_inner`): for $`f \in L^q(\rho)` with
$`q < \infty`, a test function $`G` with
$`\|f b\|^q \le \operatorname{re} \langle \Phi b, G b \rangle` and
$`\|G b\|_{r'} \le \|f b\|^{q - 1}` turns a bound
$`\left|\int \langle \Phi b, G b \rangle \, d\rho\right| \le M \|G\|_{L^{q'} L^{r'}}` into
$`\|f\|_q \le M`. The converse bound itself, at all exponents, is proved in
{module -checked}`TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded`.

The file also records six elementary properties of mixed norms of families of $`L^p` functions:
Minkowski's inequality $`\|\Phi + \Psi\|_{L^q L^r} \le \|\Phi\|_{L^q L^r} + \|\Psi\|_{L^q L^r}` for
$`1 \le q, r` ({forward}`MeasureTheory.eLpNorm_eLpNorm_add_le`), vanishing for families that are
zero almost everywhere ({forward}`MeasureTheory.eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero`), homogeneity
$`\|a \cdot \Phi\|_{L^q L^r} = \|a\| \|\Phi\|_{L^q L^r}` for $`q \ne 0`
({forward}`MeasureTheory.eLpNorm_eLpNorm_const_smul`), the bound
$`\|T \circ \Phi\|_{L^q L^s} \le K \|\Phi\|_{L^q L^r}` for a continuous map $`T` of $`L^p` spaces
with $`\|T f\|_s \le K \|f\|_r` ({forward}`MeasureTheory.eLpNorm_eLpNorm_apply_le`), the identity
$`\|T \circ (1_s \Phi)\|_{L^q(\rho) L^r} = \|T \circ \Phi\|_{L^q(\rho|_s) L^r}` for a map $`T` with
$`T(0) = 0` ({forward}`MeasureTheory.eLpNorm_eLpNorm_apply_indicator`), and invariance under the
reflection $`b \mapsto -b` of the parameter when $`\rho` is invariant under negation
({name}`MeasureTheory.Measure.IsNegInvariant`), as Lebesgue measure on the time line is
({forward}`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_comp_neg`); the latter reverses time
in such estimates. A family continuous at a point $`b_0` of the support of $`\rho` has
$`\|u b_0\|_{L^r} \le \|u\|_{L^{\infty} L^r}`
({forward}`MeasureTheory.eLpNorm_le_eLpNorm_top_eLpNorm_of_continuousAt`), since the $`L^r` norm is
lower semicontinuous on $`L^p`.

Finitely many families $`B k i : \beta \to L^p(\mu)`, $`k \in s`, converging in $`L^q_b L^r_x` to
$`U k` along a countably generated filter have a sum converging to $`\sum_{k \in s} U k`, whose
mixed norm is at most the sum of the $`\|U k\|_{L^q L^r}`
({forward}`MeasureTheory.tendsto_eLpNorm_eLpNorm_sum_sub`). The $`L^r` distances from
$`\sum_{k \in s} U k b` to the sums are at most the sum of the distances
({forward}`MeasureTheory.eLpNorm_sum_sub_sum_le`), and are measurable in $`b` because the families
converge at almost every $`b` along a sequence.

A family $`u : \beta \to L^p(\mu)` representing an element $`\Phi` of the Bochner space
$`L^q(\rho; L^r(\mu))` has mixed norm $`\|u\|_{L^q L^r} = \|\Phi\|`
({forward}`MeasureTheory.eLpNorm_eLpNorm_eq_eNorm_of_ae_eq`), so bounds in mixed norms of
$`L^2`-valued families are bounds in the Bochner norm.

## References

* G. B. Folland, _Real Analysis_, second edition, Theorem 6.14 (norming $`L^p` by test functions).
* A. Benedek and R. Panzone, _The space $`L^P`, with mixed norm_, Duke Math. J. 28 (1961), 301–324.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

variable {β X 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {mβ : MeasurableSpace β} {ρ : Measure β} {mX : MeasurableSpace X} {μ : Measure X}

/-! ### The testing step -/

/-- *The testing step for mixed norms.* Let $`f \in L^q(\rho)` with $`q < \infty`, and let {lean}`G`
be a test function with integrable pairing such that
$`\|f b\|^q \le \operatorname{re} \langle \Phi b, G b \rangle` almost everywhere and
$`\|G b\|_{r'} \le \|f b\|^{q - 1}`. If
$`\left|\int \langle \Phi b, G b \rangle \, d\rho\right| \le M \|G\|_{L^{q'} L^{r'}}`, then
$`\|f\|_q^q \le M \|f\|_q^{q - 1}`, so $`\|f\|_q \le M`. -/
theorem eLpNorm_le_of_enorm_rpow_le_re_inner {q q' r' : ℝ≥0∞} [q.HolderConjugate q']
    (hq : q ≠ ∞) {Φ G : β → Lp E 2 μ} {M : ℝ≥0∞} {f : β → ℝ} (hf : MemLp f q ρ)
    (hG : AEStronglyMeasurable G ρ) (hpair : Integrable (fun b ↦ ⟪Φ b, G b⟫_𝕜) ρ)
    (hre : ∀ᵐ b ∂ρ, 0 ≤ RCLike.re ⟪Φ b, G b⟫_𝕜)
    (hle : ∀ᵐ b ∂ρ, ‖f b‖ₑ ^ q.toReal ≤ ENNReal.ofReal (RCLike.re ⟪Φ b, G b⟫_𝕜))
    (hGf : ∀ b, eLpNorm (G b) r' μ ≤ ‖‖f b‖ ^ (q.toReal - 1)‖ₑ)
    (hM : ‖∫ b, ⟪Φ b, G b⟫_𝕜 ∂ρ‖ₑ ≤ M * eLpNorm (fun b ↦ eLpNorm (G b) r' μ) q' ρ) :
    eLpNorm f q ρ ≤ M := by
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q q'
  refine ENNReal.le_of_rpow_le_mul_rpow_sub_one (r := q.toReal) hf.eLpNorm_ne_top ?_
  calc eLpNorm f q ρ ^ q.toReal = ∫⁻ b, ‖f b‖ₑ ^ q.toReal ∂ρ :=
        (lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hf.aestronglyMeasurable).symm
    _ ≤ ∫⁻ b, ENNReal.ofReal (RCLike.re ⟪Φ b, G b⟫_𝕜) ∂ρ := lintegral_mono_ae hle
    _ = ENNReal.ofReal (∫ b, RCLike.re ⟪Φ b, G b⟫_𝕜 ∂ρ) :=
        (ofReal_integral_eq_lintegral_ofReal hpair.re hre).symm
    _ ≤ ‖∫ b, ⟪Φ b, G b⟫_𝕜 ∂ρ‖ₑ := by
        rw [integral_re hpair, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (RCLike.re_le_norm _)
    _ ≤ M * eLpNorm (fun b ↦ eLpNorm (G b) r' μ) q' ρ := hM
    _ ≤ M * eLpNorm (fun b ↦ ‖f b‖ ^ (q.toReal - 1)) q' ρ := by
        gcongr
        exact eLpNorm_mono_eNorm
          (hG.aemeasurable_eLpNorm_Lp .rfl r').aestronglyMeasurable
          fun b ↦ by rw [eNorm_eq_self]; exact hGf b
    _ ≤ M * eLpNorm f q ρ ^ (q.toReal - 1) := by
        gcongr
        exact TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hq
          (hf.aestronglyMeasurable.norm.aemeasurable.pow_const _).aestronglyMeasurable
          (ae_of_all _ fun b ↦ (Real.norm_of_nonneg (by positivity)).le)

/-! ### Minkowski's inequality -/

section Elementary

variable {F : Type*} [NormedAddCommGroup F] {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Minkowski's inequality for mixed norms.* For $`1 \le q` and $`1 \le r`, the $`L^q_b L^r_x`
mixed norm of the sum of two almost everywhere strongly measurable families of $`L^p` functions is
at most the sum of their mixed norms. -/
theorem eLpNorm_eLpNorm_add_le {u v : β → Lp F p μ} (hu : AEStronglyMeasurable u ρ)
    (hv : AEStronglyMeasurable v ρ) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    eLpNorm (fun b ↦ eLpNorm (u b + v b) r μ) q ρ ≤
      eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ + eLpNorm (fun b ↦ eLpNorm (v b) r μ) q ρ :=
  calc _ ≤ eLpNorm (fun b ↦ eLpNorm (u b) r μ + eLpNorm (v b) r μ) q ρ :=
        eLpNorm_mono_eNorm ((hu.add hv).aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable
          fun b ↦ by
            simp only [eNorm_eq_self, Pi.add_apply]
            rw [eLpNorm_congr_ae (Lp.coeFn_add _ _)]
            exact eLpNorm_add_le hr
    _ ≤ _ := eLpNorm_add_le hq

/-! ### Finite sums of families converging in mixed norm -/

omit [Fact (1 ≤ p)] in
/-- The $`L^r` distance from a finite sum $`\sum_k u_k \in L^r` to a finite sum
$`\sum_k a_k \in L^p` is at most the sum of the distances from $`u_k` to $`a_k`. -/
theorem eLpNorm_sum_sub_sum_le [Fact (1 ≤ r)] {κ : Type*} (s : Finset κ) (u : κ → Lp F r μ)
    (a : κ → Lp F p μ) :
    eLpNorm (⇑(∑ k ∈ s, u k) - ⇑(∑ k ∈ s, a k)) r μ ≤ ∑ k ∈ s, eLpNorm (⇑(u k) - ⇑(a k)) r μ := by
  have hsplit : ⇑(∑ k ∈ s, u k) - ⇑(∑ k ∈ s, a k) =ᵐ[μ] ∑ k ∈ s, (⇑(u k) - ⇑(a k)) := by
    filter_upwards [Lp.coeFn_finsetSum s u, Lp.coeFn_finsetSum s a] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [eLpNorm_congr_ae hsplit]
  exact eLpNorm_sum_le Fact.out

/-- *Adding finitely many families converging in mixed norm.* Let {lean}`∀ i, A i = ∑ k ∈ s, B k i`
almost everywhere on {lean}`ρ`, simultaneously for all indices $`i`, with each $`A i` almost
everywhere strongly measurable, and let $`B k i \to U k` in $`L^q(\rho; L^r(\mu))` along a countably
generated filter for every $`k \in s`, $`1 \le q`. Then $`A i \to \sum_{k \in s} U k` in
$`L^q(\rho; L^r(\mu))`, and $`\left\|\sum_{k \in s} U k\right\|_{L^q(\rho; L^r(\mu))}` is at most
the sum of the $`\|U k\|_{L^q(\rho; L^r(\mu))}`. -/
theorem tendsto_eLpNorm_eLpNorm_sum_sub [Fact (1 ≤ r)] (hq : 1 ≤ q) {ι κ : Type*}
    {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated] {s : Finset κ} {A : ι → β → Lp F p μ}
    {B : κ → ι → β → Lp F p μ} (hAm : ∀ i, AEStronglyMeasurable (A i) ρ)
    (hA : ∀ᵐ b ∂ρ, ∀ i, A i b = ∑ k ∈ s, B k i b) {U : κ → β → Lp F r μ}
    (h : ∀ k ∈ s,
      Tendsto (fun i ↦ eLpNorm (fun b ↦ eLpNorm (⇑(U k b) - ⇑(B k i b)) r μ) q ρ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (fun b ↦ eLpNorm (⇑(∑ k ∈ s, U k b) - ⇑(A i b)) r μ) q ρ) l
        (𝓝 0) ∧
      eLpNorm (fun b ↦ ‖∑ k ∈ s, U k b‖ₑ) q ρ ≤ ∑ k ∈ s, eLpNorm (fun b ↦ ‖U k b‖ₑ) q ρ := by
  -- The distances to the `B k i` dominate the distance to `A i`.
  have hle : ∀ᵐ b ∂ρ, ∀ i, eLpNorm (⇑(∑ k ∈ s, U k b) - ⇑(A i b)) r μ ≤
      ∑ k ∈ s, eLpNorm (⇑(U k b) - ⇑(B k i b)) r μ := by
    filter_upwards [hA] with b hb i
    rw [hb i]
    exact eLpNorm_sum_sub_sum_le s _ _
  -- Along a sequence the families converge at almost every `b`, so the distances to the
  -- `A i b` and the norms are measurable.
  obtain ⟨ns, -, hae⟩ := exists_seq_tendsto_ae_zero_of_le_sum (zero_lt_one.trans_le hq).ne' hle h
  have hem := TauCeti.aemeasurable_eLpNorm_sub_of_ae_tendsto hAm hae
  refine ⟨tendsto_eLpNorm_of_le_sum hq hem (fun i ↦ hle.mono fun b hb ↦ hb i) h, ?_⟩
  -- The norm is the distance to the zero member of the family extended by `0`.
  have hUm : AEMeasurable (fun b ↦ ‖∑ k ∈ s, U k b‖ₑ) ρ := by
    refine (TauCeti.aemeasurable_eLpNorm_sub_of_ae_tendsto (A := fun o : Option ι ↦ o.elim 0 A)
      (ns := some ∘ ns) (fun o ↦ o.casesOn aestronglyMeasurable_const hAm) hae none).congr
      (.of_forall fun b ↦ ?_)
    simp only [Option.elim_none, Pi.zero_apply, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_zero F p μ] with x hx
    rw [Pi.sub_apply, hx, Pi.zero_apply, sub_zero]
  calc eLpNorm (fun b ↦ ‖∑ k ∈ s, U k b‖ₑ) q ρ
      ≤ eLpNorm (∑ k ∈ s, fun b ↦ ‖U k b‖ₑ) q ρ :=
        eLpNorm_mono_eNorm hUm.aestronglyMeasurable fun b ↦ by
          simpa only [eNorm_eq_self, Finset.sum_apply] using eNorm_sum_le s fun k ↦ U k b
    _ ≤ _ := eLpNorm_sum_le hq

omit [Fact (1 ≤ p)] in
/-- The mixed norm of a family of $`L^p` functions vanishing almost everywhere in the parameter is
zero. -/
theorem eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero {u : β → Lp F p μ} (hu : ∀ᵐ b ∂ρ, u b = 0) :
    eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ = 0 := by
  have h0 : (fun b ↦ eLpNorm (u b) r μ) =ᵐ[ρ] 0 := by
    filter_upwards [hu] with b hb
    rw [hb, eLpNorm_congr_ae (Lp.coeFn_zero F p μ), eLpNorm_zero, Pi.zero_apply]
  rw [eLpNorm_congr_ae h0, eLpNorm_zero]

omit [Fact (1 ≤ p)] in
/-- A constant scalar {lean}`a` comes out of every mixed norm $`L^q_b L^r_x` with $`q \ne 0`:
$`\|a \cdot u\|_{L^q L^r} = \|a\| \|u\|_{L^q L^r}`. -/
theorem eLpNorm_eLpNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (a : 𝕜) (u : β → Lp F p μ) (hq : q ≠ 0) :
    eLpNorm (fun b ↦ eLpNorm (a • u b) r μ) q ρ =
      ‖a‖ₑ * eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ := by
  have hsmul (b : β) : eLpNorm (a • u b) r μ = ‖a‖ₑ * eLpNorm (u b) r μ := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul]
  simp_rw [hsmul]
  exact eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq)

/-! ### Bounded operators -/

/-- *Bounded operators in mixed norms.* A continuous map {lean}`T` from $`L^p(\mu)` to
$`L^{p'}(\nu)` with $`\|T f\|_{L^s(\nu)} \le K \|f\|_{L^r(\mu)}` costs at most the factor {lean}`K`
in every mixed norm: for an almost everywhere strongly measurable $`u : \beta \to L^p(\mu)`,
$`\|T \circ u\|_{L^q_b L^s_y} \le K \|u\|_{L^q_b L^r_x}`. -/
theorem eLpNorm_eLpNorm_apply_le {Y G : Type*} {mY : MeasurableSpace Y} {ν : Measure Y}
    [NormedAddCommGroup G] {p' : ℝ≥0∞} [Fact (1 ≤ p')] {T : Lp F p μ → Lp G p' ν}
    (hTc : Continuous T) {K s : ℝ≥0∞} (hT : ∀ f, eLpNorm (T f) s ν ≤ K * eLpNorm f r μ)
    {u : β → Lp F p μ} (hu : AEStronglyMeasurable u ρ) :
    eLpNorm (fun b ↦ eLpNorm (T (u b)) s ν) q ρ ≤
      K * eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ := by
  have hTu := ((hTc.comp_aestronglyMeasurable hu).aemeasurable_eLpNorm_Lp .rfl
    s).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq
  · simp [eLpNorm_exponent_zero hTu]
  calc _ ≤ eLpNorm (fun b ↦ K * eLpNorm (u b) r μ) q ρ :=
        eLpNorm_mono_eNorm hTu fun b ↦ by simpa only [eNorm_eq_self] using hT (u b)
    _ = _ := eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq)

omit [Fact (1 ≤ p)] in
/-- *Cut-off families in mixed norms.* For a map {lean}`T` from $`L^p(\mu)` to $`L^{p'}(\nu)` with
{lean}`T 0 = 0`, such as a linear map, and a null measurable set {lean}`s`, the mixed norm
$`L^q_b L^r_y` of {lean}`T` applied to $`u : \beta \to L^p(\mu)` cut off to {lean}`s` and extended
by zero is the mixed norm of $`T \circ u` over {lean}`s`. -/
theorem eLpNorm_eLpNorm_apply_indicator {Y G : Type*} {mY : MeasurableSpace Y} {ν : Measure Y}
    [NormedAddCommGroup G] {p' : ℝ≥0∞} {T : Lp F p μ → Lp G p' ν} (hT : T 0 = 0) {s : Set β}
    (hs : NullMeasurableSet s ρ) (u : β → Lp F p μ) :
    eLpNorm (fun b ↦ eLpNorm (T (s.indicator u b)) r ν) q ρ =
      eLpNorm (fun b ↦ eLpNorm (T (u b)) r ν) q (ρ.restrict s) := by
  have hind : (fun b ↦ eLpNorm (T (s.indicator u b)) r ν) =
      s.indicator fun b ↦ eLpNorm (T (u b)) r ν := by
    funext b
    by_cases hb : b ∈ s
    · simp [hb]
    · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, hT,
        eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
  rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hs]

/-! ### Values at points of continuity -/

/-- *Values at points of continuity are bounded by the $`L^{\infty}` mixed norm.* If
$`u : \beta \to L^p(\mu)` is continuous at a point {lean}`b₀` of the support of {lean}`ρ`, then for
every exponent {lean}`r` and every measure $`\nu \ll \mu`,
$`\|u b_0\|_{L^r(\nu)} \le \|u\|_{L^{\infty}_b L^r_x}`, the mixed norm taken over {lean}`ρ`. For
instance, the datum of an evolution that is continuous in $`L^p` at the initial time is bounded in
every $`L^r` by the $`L^{\infty}_t L^r_x` norm of the evolution. -/
theorem eLpNorm_le_eLpNorm_top_eLpNorm_of_continuousAt [TopologicalSpace β] {ν : Measure X}
    (hν : ν ≪ μ) {u : β → Lp F p μ} {b₀ : β} (hu : ContinuousAt u b₀) (hb₀ : b₀ ∈ ρ.support) :
    eLpNorm (u b₀) r ν ≤ eLpNorm (fun b ↦ eLpNorm (u b) r ν) ∞ ρ := by
  refine le_trans ?_ eLpNormEssSup_le_eLpNorm_top
  simp only [eLpNormEssSup, eNorm_eq_self]
  exact TauCeti.le_essSup_of_lowerSemicontinuousAt
    (((TauCeti.lowerSemicontinuous_eLpNorm_Lp hν r).lowerSemicontinuousAt (u b₀)).comp hu) hb₀

/-! ### Representatives of Bochner-space elements -/

omit [Fact (1 ≤ p)] in
/-- The mixed norm $`\|b \mapsto \|u b\|_{L^r(\mu)}\|_{L^q(\rho)}` of a family {lean}`u` of $`L^p`
functions representing an element {lean}`Φ` of the Bochner space $`L^q(\rho; L^r(\mu))`,
$`\Phi(b) = u(b)` almost everywhere for almost every $`b`, is the norm of {lean}`Φ`. -/
theorem eLpNorm_eLpNorm_eq_eNorm_of_ae_eq [Fact (1 ≤ r)] {Φ : Lp (Lp F r μ) q ρ}
    {u : β → Lp F p μ} (hΦu : ∀ᵐ b ∂ρ, (Φ b : X → F) =ᵐ[μ] u b) :
    eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ = ‖Φ‖ₑ := by
  rw [Lp.eNorm_def, ← eLpNorm_eNorm _ (Lp.aestronglyMeasurable Φ)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hΦu] with b hb
  rw [Lp.eNorm_def, eLpNorm_congr_ae hb]

end Elementary

/-! ### Reflection of the parameter -/

/-- Reflecting the parameter, $`b \mapsto -b`, preserves mixed norms when the measure {lean}`ρ` is
invariant under negation, as Lebesgue measure on the time line is. -/
theorem AEStronglyMeasurable.eLpNorm_eLpNorm_comp_neg [InvolutiveNeg β] [MeasurableNeg β]
    [ρ.IsNegInvariant] {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : β → Lp F p μ} (hΦ : AEStronglyMeasurable Φ ρ) {q r : ℝ≥0∞} :
    eLpNorm (fun b ↦ eLpNorm (Φ (-b)) r μ) q ρ = eLpNorm (fun b ↦ eLpNorm (Φ b) r μ) q ρ :=
  eLpNorm_comp_measurePreserving (g := fun b ↦ eLpNorm (Φ b) r μ)
    (hΦ.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable (Measure.measurePreserving_neg ρ)

end MeasureTheory
