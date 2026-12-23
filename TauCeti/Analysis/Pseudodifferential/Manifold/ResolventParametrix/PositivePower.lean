/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower
import TauCeti.Analysis.Pseudodifferential.Composition.Classical
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.DifferentialOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# The positive powers of an operator of Laplace type are chart quantizations of classical symbols

Let $`D` be a real differential operator of order at most $`2` on a compact manifold $`M` modelled
on $`\mathbb{R}^n` whose geometric principal symbol is negative definite (an operator of Laplace
type such as $`1 - \Delta`), $`P` its complexification, and $`A` the realization of $`P` in
$`L^2(M, \mu)`, assumed self-adjoint, strictly positive and with compact resolvent. For every real
$`\sigma \ge 0` this file shows that the positive power $`A^{\sigma}`, whose domain contains
$`H^{2 \sigma}(M)`, is patched from classical pseudodifferential operators of order $`2 \sigma` in
the charts, with principal symbols the powers $`q^{\sigma}` of the principal symbol of $`D`, modulo
an operator mapping $`H^{2 \sigma}(M)` into every $`H^{2 s}(M)`
({forward}`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`):

$`A^{\sigma} = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i - S` on $`H^{2 \sigma}(M)`.

Write $`\sigma = \tau + k` with $`0 \le \tau < 1` and $`k` a natural number. The proof has three
steps.

*The powers $`0 < \sigma < 1`.* By
{name}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
$`A^{-(1 - \sigma)} = \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i - S'` with classical symbols
$`c_i` of order $`-2 (1 - \sigma)` and principal symbols $`\psi_i q^{-(1 - \sigma)}`, vanishing
outside the supports of cutoffs $`\psi_i` on which $`\theta_i = 1`. Since
$`A^{\sigma} = A A^{-(1 - \sigma)}` ({name}`LinearPMap.posPow_apply_eq_apply_negPow`), it remains to
apply $`P` to these chart quantizations.

*The power $`0`.* $`A^0` is the identity, and so is the chart quantization
$`\sum_i \theta_i \operatorname{Op}(\psi_i) \varphi_i` of the symbols $`\psi_i(x)` of order $`0`:
$`\operatorname{Op}(\psi_i)` is multiplication by $`\psi_i`, which is $`1` on the support of
$`\varphi_i`, as is $`\theta_i`, and the $`\varphi_i` add up to $`1`
({name}`TauCeti.chartSobolevQuantization_eq_chartSobolevInclusion`).

*From $`\sigma` to $`\sigma + 1`.* On $`H^{2 (\sigma + 1)}(M)`,
$`A^{\sigma} = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i - S` takes values in $`H^2(M)`, the
domain of $`A`, and $`A^{\sigma + 1} = A A^{\sigma}`
({name}`LinearPMap.posPow_add_one_apply_eq_apply_posPow`). So again it remains to apply $`P`.

*Composing with a differential operator in a chart.* Near the support of $`\psi_i`, $`P` reads in
the chart $`e_i` as the differential operator on $`\mathbb{R}^n` with symbol $`p'_i`, a polynomial
of degree $`2` in the frequency whose summands of order $`2` make up $`q_i`. For a symbol $`c_i`
vanishing outside the support of $`\psi_i`, $`\operatorname{Op}(c_i) f` is supported there, so
$`P((\theta_i \cdot \operatorname{Op}(c_i) f) \circ e_i) = (\theta_i \cdot \operatorname{Op}(p'_i \mathbin{\#} c_i) f) \circ e_i`,
with the composition symbol $`p'_i \mathbin{\#} c_i` ({name}`TauCeti.Symbol.sharp`) and no
remainder, since
$`\operatorname{Op}(p'_i \mathbin{\#} c_i) = \operatorname{Op}(p'_i) \operatorname{Op}(c_i)`
exactly. Extending from smooth functions to the Sobolev scale,
$`P \circ \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i` is the chart quantization of the
$`p'_i \mathbin{\#} c_i`
({name}`TauCeti.chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization`). If
$`c_i` is classical of order $`a` with principal symbol $`\psi_i q_i^r`, these are classical of
order $`a + 2`, with principal symbol $`q_i \cdot \psi_i q_i^r = \psi_i q_i^{r + 1}`
({name}`TauCeti.ClassicalSymbol.principal_sharp`).

## Main results

* {forward}`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`:
  for every $`\sigma \ge 0`, the positive power $`A^{\sigma}` of an operator of Laplace type is, on
  $`H^{2 \sigma}(M)`, the chart quantization of classical symbols of order $`2 \sigma` with
  principal symbol $`\psi_i q^{\sigma}`, modulo an operator mapping $`H^{2 \sigma}(M)` into every
  $`H^{2 s}(M)`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, in _Singular Integrals_, Proc. Sympos.
  Pure Math. *10*, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §§10–11 (the complex powers and their symbols).
-/

public section

noncomputable section

open Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology NNReal Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-! ### The symbols of the positive powers in a chart -/

section Symbol

variable {κ : Type*} {k' : κ → ℕ} {s' : Finset κ} {v' : ∀ α, Fin (k' α) → CoordinateSpace n}
  {b' : κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α))
  (hk' : ∀ α ∈ s', k' α ≤ 2)

/-- *In one chart.* Let $`p'` be the classical symbol of a differential operator of order at most
$`2` on $`\mathbb{R}^n` whose summands of order $`2` make up $`q \cdot id`, with $`q (x, \xi) > 0`
for $`\xi \ne 0`, and let {lean}`c` be a classical symbol of order {lean}`a`, vanishing at the
positions outside the support of {lean}`ψ`, with principal symbol $`\psi(x) q(x, \xi)^r` at
frequencies $`\|\xi\| > 2`. Then the composition $`p' \mathbin{\#} c` is a classical symbol $`d` of
order $`a + 2`, vanishing at the positions outside the support of {lean}`ψ`, with principal symbol
$`\psi(x) q(x, \xi)^{r + 1}` at frequencies $`\|\xi\| > 2`. -/
private theorem exists_classicalSymbol_coefficient_eq_sharp
    {q : CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ x ξ, ξ ≠ 0 → 0 < q (x, ξ))
    (hpq : ∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
      (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    {ψ : CoordinateSpace n → ℝ} {a m r r' : ℝ} (ham : 2 + a = m) (hr : r + 1 = r')
    (c : ClassicalSymbol n ℂ ℂ a) (hc : c.toSymbol.HasCompactSpatialSupport)
    (hcψ : ∀ x ∉ tsupport ψ, ∀ ξ, c.toSymbol.coefficient (x, ξ) = 0)
    (hprin : ∀ x ξ, 2 < ‖ξ‖ → c.principal.coefficient (x, ξ) =
      (ψ x * q (x, ξ) ^ r) • ContinuousLinearMap.id ℂ ℂ) :
    ∃ d : ClassicalSymbol n ℂ ℂ m,
      (∀ p, d.toSymbol.coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb'
        hk').toSymbol.sharp c.toSymbol hc).coefficient p) ∧
      (∀ x ∉ tsupport ψ, ∀ ξ, d.toSymbol.coefficient (x, ξ) = 0) ∧
      (∀ x ξ, 2 < ‖ξ‖ → d.principal.coefficient (x, ξ) =
        (ψ x * q (x, ξ) ^ r') • ContinuousLinearMap.id ℂ ℂ) := by
  have hord : ((2 : ℕ) : ℝ) + a = m - ((0 : ℕ) : ℝ) := by
    push_cast
    linarith
  refine ⟨ClassicalSymbol.inclusion 0 hord
    ((ClassicalSymbol.ofDifferentialSymbol 2 s' v' b' hb' hk').sharp c hc), fun p ↦ by simp,
    fun x hx ξ ↦ ?_, fun x ξ hξ ↦ ?_⟩
  · simp only [ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_sharp]
    exact ClassicalSymbol.coefficient_ofDifferentialSymbol_sharp_eq_zero_of_notMem hb' hk' hc
      (isClosed_tsupport ψ) hcψ hx ξ
  · -- The principal symbol is `q · ψ q ^ r = ψ q ^ (r + 1)`.
    have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (two_pos.trans hξ)
    have hpow : q (x, ξ) * q (x, ξ) ^ r = q (x, ξ) ^ r' := by
      rw [← hr, Real.rpow_add (hq x ξ hξ0), Real.rpow_one, mul_comm]
    simp only [ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal, ClassicalSymbol.principal_sharp,
      HomogeneousSymbol.coefficient_comp,
      ClassicalSymbol.coefficient_principal_ofDifferentialSymbol _ _ _ _ _ _ hξ0, hpq,
      hprin x ξ hξ]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Complex.real_smul, smul_eq_mul]
    rw [← hpow]
    push_cast
    ring

end Symbol

/-! ### The positive powers -/

section PositivePower

variable {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

/-- The conclusion of
{forward}`TauCeti.exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`
for the power {lean}`σ` and the chart symbols $`q(i)`: there are classical symbols $`d_i` of order
$`2 \sigma`, vanishing at the positions outside the supports of the $`\psi_i`, with principal
symbols $`\psi_i(x) q i (x, \xi)^{\sigma}` at frequencies $`\|\xi\| > 2`, such that for every
$`s \ge 0` there is a bounded operator $`S : L^2(M, \mu) \to H^{2 s}(M)` with
$`A^{\sigma} x = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i x - S x` on $`H^{2 \sigma}(M)`. -/
private def PosPowChartQuantization
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
    (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ) (σ : ℝ≥0) : Prop :=
  ∃ (d : ι → ClassicalSymbol n ℂ ℂ (2 * σ)) (hd : ∀ i, (d i).toSymbol.HasCompactSpatialSupport),
    (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (d i).toSymbol.coefficient (x, ξ) = 0) ∧
    (∀ i x ξ, 2 < ‖ξ‖ → (d i).principal.coefficient (x, ξ) =
      (ψ i x * q i (x, ξ) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ) ∧
    ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
      ∀ x : chartSobolevSpace he φ (2 * σ),
        ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
          ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
            (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
            chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ
              (fun i ↦ (d i).toSymbol) hd (2 * σ) x) -
            chartSobolevToLp μ he φ hμ hφ (by positivity)
              (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x))

/-- *Applying $`P` after a chart quantization.* Let $`c_i` be symbols of order {lean}`a`, vanishing
outside the supports of the $`\psi_i`, and $`d_i` symbols of order $`r \ge a + 2` with the
coefficients of the compositions $`p'_i \mathbin{\#} c_i`. For $`x \in H^r(M)` and
$`w \in H^{2 (s + 1)}(M)`, the element $`y = \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i x - w`
of $`H^2(M)` lies in the domain of the realization $`A` of $`P`, and
$`A y = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i x - P w`, with the extension
$`P : H^{2 (s + 1)}(M) \to H^{2 s}(M)`. -/
private theorem chartSobolevRealization_eq_chartSobolevQuantization_sub
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {a r : ℝ} (har : 2 ≤ r - a) {c : ι → Symbol n ℂ ℂ a} (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0)
    {d : ι → Symbol n ℂ ℂ r} (hd : ∀ i, (d i).HasCompactSpatialSupport)
    (hdc : ∀ i p, (d i).coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i)
      (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)).coefficient p)
    {s : ℝ≥0} (x : chartSobolevSpace he φ r) (w : chartSobolevSpace he φ ((s + 1 : ℝ≥0) * 2))
    {f : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).domain}
    (hf : chartSobolevToLp μ he φ hμ hφ zero_le_two
        (chartSobolevInclusion he φ har (chartSobolevQuantization he φ θ φ c hc r x) -
          chartSobolevInclusion he φ (by push_cast; linarith [s.coe_nonneg]) w) = f) :
    chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2) f =
      chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ d hd r x) -
        chartSobolevToLp μ he φ hμ hφ (by positivity)
          (chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
            ((s + 1 : ℝ≥0) * 2) (s * 2) w) := by
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  have hle : ((2 : ℕ) : ℝ) + a ≤ r := by
    push_cast
    linarith
  have h2s : (2 : ℝ) ≤ ((s + 1 : ℝ≥0) : ℝ) * 2 := by
    push_cast
    linarith [s.coe_nonneg]
  have hd₀ (i : ι) := ClassicalSymbol.hasCompactSpatialSupport_ofDifferentialSymbol_sharp
    (v := v' i) (hb' i) (hk' i) (hc i) (ψ i).hasCompactSupport.isCompact (hcψ i)
  rw [chartSobolevRealization_apply hμ he φ hφ _ _ hf, map_sub, map_sub]
  congr 1
  · -- `P ∑ᵢ θᵢ Op(cᵢ) φᵢ = ∑ᵢ θᵢ Op(p'ᵢ # cᵢ) φᵢ`, which is `∑ᵢ θᵢ Op(dᵢ) φᵢ`.
    have hC := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_comp_chartSobolevQuantization he hb' hk'
        hφ hθψ heq hc hcψ (t := 0) har (by norm_num)) x
    have hQd : chartSobolevQuantization he φ θ φ d hd r =
        chartSobolevInclusion he φ (sub_le_sub_left hle _) ∘L
          chartSobolevQuantization he φ θ φ (fun i ↦ (ClassicalSymbol.ofDifferentialSymbol 2
            (s' i) (v' i) (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)) hd₀ r := by
      rw [chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hle _ hd₀
        fun i ↦ (hd₀ i).inclusion hle]
      congr 1
      exact funext fun i ↦ Symbol.ext (funext fun p ↦ by rw [Symbol.coefficient_inclusion, hdc])
    simp only [ContinuousLinearMap.comp_apply] at hC
    rw [hC, hQd, ContinuousLinearMap.comp_apply, chartSobolevToLp_chartSobolevInclusion,
      ← chartSobolevToLp_apply he φ hμ hφ]
  · -- The extension of `P` maps `H^{2 (s + 1)}(M)` into `H^{2 s}(M)`.
    have hE := DFunLike.congr_fun
      (chartSobolevExtension_comp_chartSobolevInclusion_eq_chartSobolevInclusion_comp_of_mem
        (hc' := he) (φ := φ) hP hφ h2s (by positivity : (0 : ℝ) ≤ s * 2) (by norm_num)
        (by push_cast; linarith)) w
    simp only [ContinuousLinearMap.comp_apply] at hE
    rw [hE, ← chartSobolevToLp_apply he φ hμ hφ]

/-! #### The powers $`0 < \sigma < 1` -/

/-- *The negative power lands in $`H^2(M)`.* If
$`A^{-(1 - \sigma)} = \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i - S` with symbols $`c_i` of
order $`-2 (1 - \sigma)` and $`S : L^2(M, \mu) \to H^{2 (s + 1)}(M)`, then for
$`x \in H^{2 \sigma}(M)` the element $`A^{-(1 - \sigma)} x` of $`L^2(M, \mu)` is the image of
$`\sum_i \theta_i \operatorname{Op}(c_i) \varphi_i x - S x \in H^2(M)`. -/
private theorem chartSobolevToLp_sub_eq_negPow_chartSobolevRealization
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    {σ : ℝ≥0} (hσ1 : σ ≤ 1) {c : ι → Symbol n ℂ ℂ (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2)}
    (hc : ∀ i, (c i).HasCompactSpatialSupport) {s : ℝ≥0}
    {S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ ((s + 1 : ℝ≥0) * 2)}
    (hS : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (1 - σ) =
      chartSobolevToLp μ he φ hμ hφ (by linarith [(1 - σ : ℝ≥0).coe_nonneg]) ∘L
          chartSobolevQuantization he φ θ φ c hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
        chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S)
    (x : chartSobolevSpace he φ (2 * σ)) :
    chartSobolevToLp μ he φ hμ hφ zero_le_two
        (chartSobolevInclusion he φ (by rw [NNReal.coe_sub hσ1]; push_cast; linarith)
          (chartSobolevQuantization he φ θ φ c hc (2 * σ) x) -
        chartSobolevInclusion he φ (by push_cast; linarith [s.coe_nonneg])
          (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x))) =
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (1 - σ)
          (chartSobolevToLp μ he φ hμ hφ (by positivity) x) := by
  have hQ0 := DFunLike.congr_fun
    (chartSobolevQuantization_comp_chartSobolevInclusion he θ φ hφ _ hc (by positivity)) x
  simp only [ContinuousLinearMap.comp_apply] at hQ0
  rw [hS]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub,
    chartSobolevToLp_chartSobolevInclusion]
  rw [chartSobolevToLp_apply he φ hμ hφ _ x, ContinuousLinearEquiv.symm_apply_apply, hQ0,
    chartSobolevToLp_chartSobolevInclusion]

/-- *From the negative to the positive power.* Let $`c_i` be symbols of order $`-2 (1 - \sigma)`
vanishing outside the supports of the $`\psi_i`, and suppose that
$`A^{-(1 - \sigma)} = \sum_i \theta_i \operatorname{Op}(c_i) \varphi_i - S` with
$`S : L^2(M, \mu) \to H^{2 (s + 1)}(M)`. If the symbols $`d_i` of order $`2 \sigma` have the
coefficients of the compositions $`p'_i \mathbin{\#} c_i`, then for every $`x \in H^{2 \sigma}(M)`,
$`A^{\sigma} x = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i x - P S x`, with the extension
$`P : H^{2 (s + 1)}(M) \to H^{2 s}(M)`. -/
private theorem posPow_chartSobolevRealization_eq_chartSobolevQuantization_sub
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {σ : ℝ≥0} (hσ1 : σ ≤ 1) {c : ι → Symbol n ℂ ℂ (-2 - 2 * ((1 - σ : ℝ≥0) : ℝ) + 2)}
    (hc : ∀ i, (c i).HasCompactSpatialSupport)
    (hcψ : ∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).coefficient (x, ξ) = 0) {s : ℝ≥0}
    {S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ ((s + 1 : ℝ≥0) * 2)}
    (hS : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h (1 - σ) =
      chartSobolevToLp μ he φ hμ hφ (by linarith [(1 - σ : ℝ≥0).coe_nonneg]) ∘L
          chartSobolevQuantization he φ θ φ c hc 0 ∘L
            ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
        chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S)
    {d : ι → Symbol n ℂ ℂ (2 * σ)} (hd : ∀ i, (d i).HasCompactSpatialSupport)
    (hdc : ∀ i p, (d i).coefficient p = ((ClassicalSymbol.ofDifferentialSymbol 2 (s' i) (v' i)
      (b' i) (hb' i) (hk' i)).toSymbol.sharp (c i) (hc i)).coefficient p)
    (x : chartSobolevSpace he φ (2 * σ)) :
    ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
      ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
          (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
        chartSobolevToLp μ he φ hμ hφ (sub_self _).ge
          (chartSobolevQuantization he φ θ φ d hd (2 * σ) x) -
        chartSobolevToLp μ he φ hμ hφ (by positivity)
          ((chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
            ((s + 1 : ℝ≥0) * 2) (s * 2) ∘L S)
            (chartSobolevToLp μ he φ hμ hφ (by positivity) x)) := by
  -- `A^{-(1 - σ)} x` is the image of `y = ∑ᵢ θᵢ Op(cᵢ) φᵢ x - S x ∈ H²(M)`.
  have hy := chartSobolevToLp_sub_eq_negPow_chartSobolevRealization hμ he hφ hA h hσ1 hc hS x
  have hdom := hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ he φ hφ
    (ContMDiffMap.complexifyLinearMap D.val) zero_le_two _
  -- So `A^σ x = A A^{-(1 - σ)} x = P y`.
  obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_eq_apply_negPow hpos hker hσ1 hdom
  exact ⟨hx, hpow.trans (chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hb'
    hk' heq _ hc hcψ hd hdc x _ hy)⟩

/-- *The powers $`0 < \sigma < 1`.* With the chart symbols $`q(i)` of {lean}`D` read in the charts,
the positive power $`A^{\sigma}` is, on $`H^{2 \sigma}(M)`, the chart quantization of classical
symbols of order $`2 \sigma` with principal symbols $`\psi_i q i^{\sigma}`, modulo operators mapping
$`L^2(M, \mu)` into every $`H^{2 s}(M)`. -/
private theorem exists_posPow_chartSobolevRealization_eq_of_lt_one
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      PosPowChartQuantization hμ he hφ hA h ψ θ q σ := by
  have hσ0' : 0 < (1 - σ : ℝ≥0) := tsub_pos_of_lt hσ1
  have hσ1' : (1 - σ : ℝ≥0) < 1 := tsub_lt_self one_pos hσ
  have hcoe : ((1 - σ : ℝ≥0) : ℝ) = 1 - σ := by rw [NNReal.coe_sub hσ1.le, NNReal.coe_one]
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, c, hc, hcψ, hprin, hS⟩ :=
    exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub hμ he hφ
      hD hφψ hθψ hA h hpos hker hσ0' hσ1'
  -- In the chart `eᵢ`, `dᵢ` is the composition `p'ᵢ # cᵢ` of the symbol `p'ᵢ` of `P` there.
  have hq0 (i : ι) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  choose d hdc hdψ hprin_d using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq0 i) (hpq i) (m := 2 * σ) (r' := σ) (by linarith) (by linarith) (c i) (hc i)
    (hcψ i) fun x ξ hξ ↦ hprin i x ξ (norm_pos_iff.1 (two_pos.trans hξ))
  have hd (i : ι) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, d, hd, hdψ, hprin_d, fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  exact ⟨_, posPow_chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hA h hpos
    hker hb' hk' heq hσ1.le (fun i ↦ hc i) (fun i ↦ hcψ i) hS hd hdc⟩

/-! #### The power $`0` -/

/-- *The power $`0`.* $`A^0` is the identity, the chart quantization of the symbols $`\psi_i(x)` of
order $`0`, whose principal symbols are $`\psi_i q i^0`, with remainder $`0`. -/
private theorem posPowChartQuantization_zero
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ) :
    PosPowChartQuantization hμ he hφ hA h ψ θ q 0 := by
  have hord : (0 : ℝ) = 2 * ((0 : ℝ≥0) : ℝ) - ((0 : ℕ) : ℝ) := by simp
  let d : ι → ClassicalSymbol n ℂ ℂ (2 * ((0 : ℝ≥0) : ℝ)) := fun i ↦
    ClassicalSymbol.inclusion 0 hord (ClassicalSymbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const))
  have hdc (i : ι) (x ξ : CoordinateSpace n) :
      (d i).toSymbol.coefficient (x, ξ) = ψ i x • ContinuousLinearMap.id ℂ ℂ := by
    simp only [d, ClassicalSymbol.toSymbol_inclusion, Symbol.coefficient_inclusion,
      ClassicalSymbol.toSymbol_ofSpatial, Symbol.coefficient_ofSpatial]
  have hdψ (i : ι) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i)) (ξ : CoordinateSpace n) :
      (d i).toSymbol.coefficient (x, ξ) = 0 := by
    rw [hdc, image_eq_zero_of_notMem_tsupport hx]
    simp
  have hd (i : ι) : (d i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hdψ i⟩
  refine ⟨d, hd, hdψ, fun i x ξ hξ ↦ ?_, fun s ↦ ⟨0, fun x ↦ ?_⟩⟩
  · have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (two_pos.trans hξ)
    simp only [d, ClassicalSymbol.coefficient_principal, ClassicalSymbol.term_inclusion_zero,
      HomogeneousSymbol.coefficient_castDegree]
    rw [← ClassicalSymbol.coefficient_principal,
      ClassicalSymbol.coefficient_principal_ofSpatial _ _ hξ0]
    simp
  · -- `A^{-0} = 1`, so `A^0` is the identity.
    obtain ⟨hx, hpow⟩ := LinearPMap.posPow_apply_of_negPow_apply_eq (hA := hA) (h := h) (s := 0)
      hpos hker (f := chartSobolevToLp μ he φ hμ hφ (by positivity) x)
      (by rw [LinearPMap.negPow_zero hpos, one_apply_eq_self])
    refine ⟨hx, hpow.trans ?_⟩
    -- `ψᵢ` and `θᵢ` are `1` on the support of `φᵢ`.
    have hφψ' (i : ι) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) : ψ i y = 1 :=
      (hφψ i).self_of_nhdsSet y hy
    have hφθ (i : ι) (y : CoordinateSpace n) (hy : y ∈ tsupport (φ i)) : θ i y = 1 :=
      hθψ i y (subset_tsupport _ (by rw [Function.mem_support, hφψ' i y hy]; exact one_ne_zero))
    rw [zero_apply, map_zero, sub_zero, chartSobolevQuantization_eq_chartSobolevInclusion he θ hφ
      (χ := fun i ↦ ψ i) hφψ' hφθ (by simp) _ (fun i ↦ hdc i),
      chartSobolevToLp_chartSobolevInclusion]

/-! #### From $`\sigma` to $`\sigma + 1` -/

/-- *From {lean}`σ` to $`\sigma + 1`.* If $`A^{\sigma}` is, on $`H^{2 \sigma}(M)`, the chart
quantization of classical symbols $`d_i` of order $`2 \sigma` with principal symbols
$`\psi_i q i^{\sigma}` modulo smoothing remainders, then $`A^{\sigma + 1} = A A^{\sigma}` is, on
$`H^{2 (\sigma + 1)}(M)`, the chart quantization of the classical symbols $`p'_i \mathbin{\#} d_i`
of order $`2 (\sigma + 1)` with principal symbols $`\psi_i q i^{\sigma + 1}`, modulo the remainders
$`P S`. -/
private theorem PosPowChartQuantization.add_one
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    {hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2))}
    {h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent}
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2) {q : ι → CoordinateSpace n × CoordinateSpace n → ℝ}
    (hq : ∀ i x ξ, ξ ≠ 0 → 0 < q i (x, ξ))
    (hpq : ∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
      (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {σ : ℝ≥0} (H : PosPowChartQuantization hμ he hφ hA h ψ θ q σ) :
    PosPowChartQuantization hμ he hφ hA h ψ θ q (σ + 1) := by
  obtain ⟨d, hd, hdψ, hprin, hS⟩ := H
  -- In the chart `eᵢ`, the new symbol is the composition `p'ᵢ # dᵢ`.
  choose d' hd'c hd'ψ hprin' using fun i ↦ exists_classicalSymbol_coefficient_eq_sharp (hb' i)
    (hk' i) (hq i) (hpq i) (m := 2 * ((σ + 1 : ℝ≥0) : ℝ)) (r' := ((σ + 1 : ℝ≥0) : ℝ))
    (by push_cast; ring) (by push_cast; ring) (d i) (hd i) (hdψ i) (hprin i)
  have hd' (i : ι) : (d' i).toSymbol.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hd'ψ i⟩
  refine ⟨d', hd', hd'ψ, hprin', fun s ↦ ?_⟩
  obtain ⟨S, hS⟩ := hS (s + 1)
  refine ⟨chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
    ((s + 1 : ℝ≥0) * 2) (s * 2) ∘L S, fun x ↦ ?_⟩
  have h2σ : 2 * (σ : ℝ) ≤ 2 * ((σ + 1 : ℝ≥0) : ℝ) := by
    push_cast
    linarith
  have h2 : (2 : ℝ) ≤ 2 * ((σ + 1 : ℝ≥0) : ℝ) - 2 * σ := by
    push_cast
    linarith
  -- On `H^{2 (σ + 1)}(M) ⊆ H^{2 σ}(M)`, `A^σ x = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x`, the image of
  -- `y = ∑ᵢ θᵢ Op(dᵢ) φᵢ x - S x ∈ H²(M)`.
  have hxx : chartSobolevToLp μ he φ hμ hφ (by positivity) (chartSobolevInclusion he φ h2σ x) =
      chartSobolevToLp μ he φ hμ hφ (by positivity) x :=
    chartSobolevToLp_chartSobolevInclusion ..
  rw [← hxx]
  obtain ⟨hx, hσx⟩ := hS (chartSobolevInclusion he φ h2σ x)
  have hQ := DFunLike.congr_fun (chartSobolevQuantization_comp_chartSobolevInclusion he θ φ hφ
    (fun i ↦ (d i).toSymbol) hd h2σ) x
  simp only [ContinuousLinearMap.comp_apply] at hQ
  have hy : chartSobolevToLp μ he φ hμ hφ zero_le_two
      (chartSobolevInclusion he φ h2 (chartSobolevQuantization he φ θ φ (fun i ↦ (d i).toSymbol)
          hd (2 * ((σ + 1 : ℝ≥0) : ℝ)) x) -
        chartSobolevInclusion he φ (by push_cast; linarith [s.coe_nonneg])
          (S (chartSobolevToLp μ he φ hμ hφ (by positivity) (chartSobolevInclusion he φ h2σ x)))) =
      (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ := by
    rw [hσx]
    simp only [map_sub, hQ, chartSobolevToLp_chartSobolevInclusion]
  have hdom := hy ▸ chartSobolevToLp_mem_domain_chartSobolevRealization hμ he φ hφ
    (ContMDiffMap.complexifyLinearMap D.val) zero_le_two _
  -- So `A^{σ + 1} x = A A^σ x = P y`.
  obtain ⟨hx', hpow⟩ := LinearPMap.posPow_add_one_apply_eq_apply_posPow hpos hker σ ⟨_, hx⟩ hdom
  exact ⟨hx', hpow.trans (chartSobolevRealization_eq_chartSobolevQuantization_sub hμ he hφ hθψ hb'
    hk' heq h2 hd hdψ hd' hd'c x _ hy)⟩

/-- *From $`\sigma - \lfloor\sigma\rfloor` to {lean}`σ`.* If the conclusion holds for the fractional
part $`\sigma - \lfloor\sigma\rfloor` of {lean}`σ`, then raising the power by one
$`\lfloor\sigma\rfloor` times ({name}`PosPowChartQuantization.add_one`) gives it for {lean}`σ`. -/
private theorem PosPowChartQuantization.of_tsub_floor
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    {hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2))}
    {h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent}
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    {κ : Type*} {k' : ι → κ → ℕ} {s' : ι → Finset κ} {v' : ∀ i α, Fin (k' i α) → CoordinateSpace n}
    {b' : ι → κ → CoordinateSpace n → ℂ →L[ℂ] ℂ} (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α))
    (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2) {q : ι → CoordinateSpace n × CoordinateSpace n → ℝ}
    {μ' : ℝ} (hμ' : 0 < μ') (hq : ∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ))
    (hpq : ∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
      (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    (heq : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
      (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
        (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ))
    {σ : ℝ≥0} (H : PosPowChartQuantization hμ he hφ hA h ψ θ q (σ - ⌊σ⌋₊)) :
    PosPowChartQuantization hμ he hφ hA h ψ θ q σ := by
  have hq0 (i : ι) (x ξ : CoordinateSpace n) (hξ : ξ ≠ 0) : 0 < q i (x, ξ) :=
    (mul_pos hμ' (pow_pos (norm_pos_iff.2 hξ) 2)).trans_le (hq i x ξ)
  have hk (k : ℕ) : PosPowChartQuantization hμ he hφ hA h ψ θ q (σ - ⌊σ⌋₊ + k) := by
    induction k with
    | zero => simpa using H
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact ih.add_one hμ he hφ hθψ hpos hker hb' hk' hq0 hpq heq
  have hσ : σ - ⌊σ⌋₊ + ⌊σ⌋₊ = σ := tsub_add_cancel_of_le (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))
  exact hσ ▸ hk ⌊σ⌋₊

/-! #### Every power -/

/-- *The positive powers of an operator of Laplace type are chart quantizations of classical
symbols.* Let {lean}`D`, $`P`, the charts $`e_i` and the cutoffs $`\varphi_i`, $`\psi_i`,
$`\theta_i` be as in
{name}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`,
suppose that the realization $`A` of $`P` in $`L^2(M, \mu)` with domain $`H^2(M)` is self-adjoint,
strictly positive and has compact resolvent, and let $`\sigma \ge 0`. Then, with $`q(i)` the
principal symbol of {lean}`D` read in the chart $`e_i`, there are classical symbols $`d_i` of order
$`2 \sigma`, vanishing at the positions outside the support of $`\psi_i`, with principal symbol
$`\psi_i(x) q i (x, \xi)^{\sigma}` at frequencies $`\|\xi\| > 2`, such that for every $`s \ge 0`
there is a bounded operator $`S : L^2(M, \mu) \to H^{2 s}(M)` with

$`A^{\sigma} x = \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i x - S x`

for every $`x \in H^{2 \sigma}(M)`, read in $`L^2(M, \mu)`; in particular $`x` lies in the domain of
$`A^{\sigma}`. Here $`\sum_i \theta_i \operatorname{Op}(d_i) \varphi_i` is the chart quantization
$`H^{2 \sigma}(M) \to H^0(M)` of the $`d_i`. The symbols $`d_i` do not depend on $`s`, so
$`A^{\sigma} - \sum_i \theta_i \operatorname{Op}(d_i) \varphi_i` maps $`H^{2 \sigma}(M)` into every
$`H^{2 s}(M)`. -/
theorem exists_posPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ
      (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2)))
    (h : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
        (zero_le_two : (0 : ℝ) ≤ 2)).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ
        (ContMDiffMap.complexifyLinearMap D.val) (zero_le_two : (0 : ℝ) ≤ 2) u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
      (zero_le_two : (0 : ℝ) ≤ 2)).ker = ⊥)
    (σ : ℝ≥0) :
    ∃ μ' : ℝ, 0 < μ' ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (_ : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (_ : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (d : ι → ClassicalSymbol n ℂ ℂ (2 * σ))
        (hd : ∀ i, (d i).toSymbol.HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (d i).toSymbol.coefficient (x, ξ) = 0) ∧
        (∀ i x ξ, 2 < ‖ξ‖ → (d i).principal.coefficient (x, ξ) =
          (ψ i x * q i (x, ξ) ^ (σ : ℝ)) • ContinuousLinearMap.id ℂ ℂ) ∧
        ∀ s : ℝ≥0, ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
          ∀ x : chartSobolevSpace he φ (2 * σ),
            ∃ hx : chartSobolevToLp μ he φ hμ hφ (by positivity) x ∈
              ((chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
                (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ).domain,
              (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
                  (zero_le_two : (0 : ℝ) ≤ 2)).posPow hA h σ ⟨_, hx⟩ =
                chartSobolevToLp μ he φ hμ hφ (sub_self _).ge (chartSobolevQuantization he φ θ φ
                  (fun i ↦ (d i).toSymbol) hd (2 * σ) x) -
                chartSobolevToLp μ he φ hμ hφ (by positivity)
                  (S (chartSobolevToLp μ he φ hμ hφ (by positivity) x)) := by
  -- Write `σ = τ + k` with `0 ≤ τ < 1` and `k = ⌊σ⌋`.
  have hτ1 : σ - ⌊σ⌋₊ < 1 := (tsub_lt_iff_left (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ σ))).2
    (Nat.lt_floor_add_one σ)
  rcases eq_zero_or_pos (σ - ⌊σ⌋₊) with hτ | hτ
  · -- For `τ = 0` only the chart symbols of `D` are needed, as `A^0` is the identity.
    obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, -⟩ :=
      exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add he hD hφ hφψ hθψ
    refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq,
      PosPowChartQuantization.of_tsub_floor hμ he hφ hθψ hpos hker hb' hk' hμ' hq hpq heq ?_⟩
    rw [hτ]
    exact posPowChartQuantization_zero hμ he hφ hφψ hθψ hA h hpos hker q
  · obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, H⟩ :=
      exists_posPow_chartSobolevRealization_eq_of_lt_one hμ he hφ hD hφψ hθψ hA h hpos hker hτ hτ1
    exact ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq,
      H.of_tsub_floor hμ he hφ hθψ hpos hker hb' hk' hμ' hq hpq heq⟩

end PositivePower

end TauCeti
