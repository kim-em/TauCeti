/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative powers from Seeley's resolvent parametrix on a compact manifold

Let $`D` be a real differential operator of order at most $`2` on a compact manifold $`M` modelled
on $`\mathbb{R}^n`, whose geometric principal symbol is negative definite (an operator of Laplace
type such as $`1 - \Delta`), and $`P` its complexification. Seeley's resolvent parametrix of
$`P - z` ({name}`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`)
is a sum
$`G(z) u = \sum_i (\theta_i \cdot \operatorname{Op}(Q_i(z)) (\varphi_i \cdot (u \circ e_i^{-1}))) \circ e_i`
of local parametrices in charts $`e_i`, with $`(P - z) G(z) = 1 + V(z)` on smooth functions and
remainders $`V(z)` gaining $`N` orders, uniformly in the spectral parameter $`z` down to $`z = 0`.
This file extends these operators to the Sobolev spaces of $`M`, as chart quantizations on the
Sobolev scale ({name}`TauCeti.chartSobolevQuantization`), and uses them to describe the negative
powers $`A^{-\sigma}`, $`0 < \sigma < 1`, of the realization $`A` of $`P` in $`L^2(M, \mu)` by
Balakrishnan's integral.

*The parametrix on the Sobolev scale.* Seeley's parametrix $`G(z) : H^r(M) \to H^{r + 2}(M)` and its
remainder $`V(z) : H^r(M) \to H^{r + N}(M)` satisfy $`(P - z) G(z) = 1 + V(z)` for every real $`r`,
by density of the smooth functions. The remainders are bounded uniformly in $`z`, and $`G(z)`, as an
operator $`H^r(M) \to H^{r + 1}(M)`, depends continuously on $`z`
({forward}`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`).

*Negative powers.* If $`A` is self-adjoint, strictly positive and has compact resolvent, then for
$`0 < \sigma < 1` and $`2 s < N`,

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G(-t) \, dt - S`

with $`G(-t)` read in $`L^2(M, \mu)` and $`S : L^2(M, \mu) \to H^{2 s}(M)` bounded
({forward}`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`).
This is the abstract statement
{name}`TauCeti.IsClassicalElliptic.exists_negPow_chartSobolevRealization_eq_integral_sub` applied to
these approximate resolvents, through its form for right parametrices on the Sobolev scale
({name}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add`). The
remainders $`V(-t)` are continuous in $`t` as operators into $`H^{-1}(M)`, by the parametrix
identity and the continuity of $`G`, and bounded into $`H^N(M)`. Since the inclusion
$`H^N(M) \subseteq H^{2 s}(M)` is compact, Ehrling's inequality makes them continuous into
$`H^{2 s}(M)` ({name}`TauCeti.continuousOn_chartSobolevInclusion_comp_of_sub_smul_eq_add`).

*Seeley's symbol of the negative powers.* The Balakrishnan integral of the chart quantizations
$`G(-t)` of parameter-dependent symbols $`B_i` is the chart quantization of their Balakrishnan
integrals $`B_{\sigma}(B_i) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} B_i(-t) \, dt`
({name}`TauCeti.ParameterSymbol.balakrishnanIntegral`), as operators on $`L^2(M, \mu)`
({forward}`TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral`): in each
chart this is {name}`TauCeti.ParameterSymbol.quantizeSobolev_balakrishnanIntegral`, and composing
with the readings and pullbacks of the charts commutes with the Bochner integral. Hence

$`A^{-\sigma} = \operatorname{Op}_{\chi}(B_{\sigma}(B)) - S`,

where the $`B_{\sigma}(B_i)` are the symbols of order $`-2 \sigma` that Seeley's construction
assigns to $`A^{-\sigma}` in the charts
({forward}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`). That
these symbols are classical up to lower order, with principal symbol $`\sigma(P)^{-\sigma}`, is
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`.

## Main results

* {forward}`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`:
  Seeley's resolvent parametrix on the Sobolev scale of a compact manifold.
* {forward}`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`:
  the negative powers of the realization as Balakrishnan's integral of Seeley's parametrix, modulo
  an operator gaining $`2 s < N` orders.
* {forward}`TauCeti.chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral`: the chart
  quantization of Balakrishnan integrals of symbols is the Balakrishnan integral of their chart
  quantizations, on $`L^2(M, \mu)`.
* {forward}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub`: the
  negative powers of the realization as the chart quantization of Seeley's symbol, modulo an
  operator gaining $`2 s < N` orders.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, in _Singular Integrals_, Proc. Sympos.
  Pure Math. *10*, Amer. Math. Soc., 1967, 288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §§9–11 (the resolvent parametrix and the complex powers).
* A. V. Balakrishnan, _Fractional powers of closed operators and the semigroups generated by them_,
  Pacific J. Math. *10* (1960), 419–437.
-/

public section

noncomputable section

open Filter Finset Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Topology Distributions SchwartzMap NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-! ### Seeley's resolvent parametrix on the Sobolev scale -/

section Parametrix

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- *From smooth functions to the Sobolev scale.* An identity $`P \circ G - z G = 1 + V` between
operators on smooth functions, with $`G` and $`V` chart quantizations of symbols $`Q_i` of order
$`-2` and $`T_i` of order $`-N` and $`P` the complexification of {lean}`D`, holds between their
extensions to $`H^r(M)` for every real {lean}`r`. -/
private theorem chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {N : ℕ}
    {Q : ι → Symbol n ℂ ℂ (0 + -2)} (hQ : ∀ i, (Q i).HasCompactSpatialSupport)
    {T : ι → Symbol n ℂ ℂ (-N)} (hT : ∀ i, (T i).HasCompactSpatialSupport) {z : ℂ}
    (h : ∀ u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContMDiffMap.complexifyLinearMap D.val (∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) -
        z • ∑ i, (e i).complexCutoffPullback (he i) (θ i)
          (ContMDiffMap.ofContDiff (quantizeSchwartzValue (Q i).coefficient
            ((e i).cutoffPushforwardSchwartz (he i) (φ i) u))
            (Symbol.contDiff_quantizeSchwartzValue _ _)) =
      u + ∑ i, (e i).complexCutoffPullback (he i) (θ i)
        (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i).coefficient
          ((e i).cutoffPushforwardSchwartz (he i) (ψ i) u))
          (Symbol.contDiff_quantizeSchwartzValue _ _))) (r : ℝ) :
    chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val) (r - (0 + -2)) r ∘L
        chartSobolevQuantization he φ θ φ Q hQ r -
      z • (chartSobolevInclusion he φ (by norm_num) ∘L chartSobolevQuantization he φ θ φ Q hQ r) =
    1 + chartSobolevInclusion he φ (by simp) ∘L chartSobolevQuantization he φ θ ψ T hT r := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  have hP := complexifyLinearMap_mem_classicalPseudodifferentialOperators D.property
  simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
    one_apply_eq_self]
  rw [chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    chartSobolevQuantization_toChartSobolevSpace he θ ψ hφ,
    chartSobolevExtension_toChartSobolevSpace_of_mem hP hφ (by norm_num)]
  simp only [patchedSymbolQuantization_apply, LinearMap.rangeClosureMap_toRangeClosure]
  rw [← map_smul, ← map_sub, h u, map_add]

open ParameterSymbol in
/-- *Seeley's resolvent parametrix on the Sobolev scale.* Let {lean}`D` be a real differential
operator of order at most $`2` on {lean}`M` whose geometric principal symbol is negative definite,
$`P` its complexification, $`\varphi_i` cutoffs in charts $`e_i` whose readings on {lean}`M` add up
to $`1`, $`\psi_i`, $`\theta_i` cutoffs as in
{name}`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`, and read
the Sobolev spaces $`H^r(M)` through the $`\varphi_i`. On every open set $`\Lambda` of spectral
parameters in a half plane $`\operatorname{Re} z \le r_0` as there, and for every $`N \ge 1`, let
$`Q_i(z)` be the symbols $`\psi_i B_{N,i}(z)` of the local Seeley parametrices and
$`G(z) : H^r(M) \to H^{r + 2}(M)` their chart quantization through the $`\varphi_i` and $`\theta_i`
({name}`TauCeti.chartSobolevQuantization`). Then there are symbols $`T_i(z)` of order $`-N` with
compact spatial support such that, with $`V(z) : H^r(M) \to H^{r + N}(M)` their chart quantization
through the $`\psi_i` and $`\theta_i`, for every real $`r`:

* $`(P - z) G(z) = 1 + V(z)` for $`z \in \Lambda`, where $`P : H^{r + 2}(M) \to H^r(M)` is the
  extension of $`P`;
* the operators $`V(z)` are bounded uniformly in $`z \in \Lambda`;
* $`G(z)`, as an operator $`H^r(M) \to H^{r + 1}(M)`, depends continuously on $`z \in \Lambda`. -/
theorem exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add
    (hD : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint D ξ < 0)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : ι → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : ι → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : ι → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → ℂ →L[ℂ] ℂ)
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic,
          ∀ {N : ℕ}, N ≠ 0 →
          ∃ (Q : ℂ → ι → Symbol n ℂ ℂ (0 + -2)) (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport)
          (T : ℂ → ι → Symbol n ℂ ℂ (-N)) (hT : ∀ z i, (T z i).HasCompactSpatialSupport),
          (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
            ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
              (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
          (∀ r : ℝ, ∃ C, ∀ z ∈ Λ, ‖chartSobolevQuantization he φ θ ψ (T z) (hT z) r‖ ≤ C) ∧
          (∀ r : ℝ, ContinuousOn (fun z ↦ chartSobolevInclusion he φ (by norm_num) ∘L
            chartSobolevQuantization he φ θ φ (Q z) (hQ z) r :
              ℂ → chartSobolevSpace he φ r →L[ℂ] chartSobolevSpace he φ (r - -1)) Λ) ∧
          ∀ r : ℝ, ∀ z ∈ Λ,
            chartSobolevExtension he φ he φ (ContMDiffMap.complexifyLinearMap D.val)
                (r - (0 + -2)) r ∘L chartSobolevQuantization he φ θ φ (Q z) (hQ z) r -
              z • (chartSobolevInclusion he φ (by norm_num) ∘L
                chartSobolevQuantization he φ θ φ (Q z) (hQ z) r) =
            1 + chartSobolevInclusion he φ (by simp) ∘L
              chartSobolevQuantization he φ θ ψ (T z) (hT z) r := by
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add hD he hφ hφψ hθψ
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, -, hT⟩ := hR hN
  set B : ι → ParameterSymbol n Λ ℂ ℂ (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)
  -- The supports of the `ψᵢ` are compact, so symbols vanishing at the positions outside them have
  -- compact spatial support.
  set Kψ : ι → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hcs {k : ℝ} (i : ι) {a : Symbol n ℂ ℂ k}
      (ha : ∀ x ∉ tsupport (ψ i), ∀ ξ, a.coefficient (x, ξ) = 0) : a.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (Kψ i).isCompact, ha⟩
  -- The symbols of `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  have hBψ (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : ((B i).toSymbol z).coefficient (x, ξ) = 0 := by
    rw [coefficient_toSymbol]
    exact coefficient_ofSpatial_smul_id_comp_eq_zero_of_notMem_tsupport (ψ i).contDiff _ hx ξ z
  have hQ (z : ℂ) (i : ι) : ((B i).toSymbol z).HasCompactSpatialSupport := hcs i (hBψ i z)
  -- Outside `Λ` the remainder symbols are replaced by `0`, so that they always have compact
  -- spatial support.
  classical
  set T' : ℂ → ι → Symbol n ℂ ℂ (-N) := fun z i ↦ if z ∈ Λ then T i z else 0 with hT'
  have hT'ψ (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ tsupport (ψ i))
      (ξ : CoordinateSpace n) : (T' z i).coefficient (x, ξ) = 0 := by
    by_cases hz : z ∈ Λ <;> simp [hT', hz, hTψ i z, hx]
  have hTc (z : ℂ) (i : ι) : (T' z i).HasCompactSpatialSupport := hcs i (hT'ψ i z)
  refine ⟨fun z i ↦ (B i).toSymbol z, hQ, T', hTc, fun z i ↦ rfl, fun r ↦ ?_, fun r ↦ ?_,
    fun r z hz ↦ ?_⟩
  · -- The operators `Op(Tᵢ(z))` are bounded uniformly in `z ∈ Λ`, by the seminorms of `Tᵢ(z)`.
    refine exists_forall_norm_chartSobolevQuantization_le he φ θ ψ hTc Kψ (fun z _ i ↦ hT'ψ i z)
      (fun i β ↦ ?_) r
    obtain ⟨M, hM⟩ := hTb i (Kψ i) β []
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [hT', ite_eq_left (show z ∈ Λ from hz)]
    exact hM ⟨⟨z, hz⟩, rfl⟩
  · exact continuousOn_chartSobolevInclusion_comp_chartSobolevQuantization_toSymbol he φ θ φ hφ B
      (by norm_num) hQ Kψ hBψ r
  · -- On smooth functions this is the parametrix identity on `M`.
    have hTz : T' z = fun i ↦ T i z := funext fun i ↦ by simp [hT', hz]
    simp only [hTz]
    exact chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add he hφ (hQ z)
      (fun i ↦ hcs i (hTψ i z hz)) (hT z hz) r

end Parametrix

/-! ### Negative powers -/

section NegativePower

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ 2}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)

open ParameterSymbol in
/-- *Negative powers from Seeley's resolvent parametrix.* Let {lean}`D`, $`P`, the charts and the
cutoffs be as in
{name}`TauCeti.exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add`, let
{lean}`μ` be a finite measure on the compact manifold {lean}`M` with a smooth positive density, and
suppose that the realization $`A` of $`P` in $`L^2(M, \mu)` with domain $`H^2(M)` is self-adjoint,
strictly positive and has compact resolvent, and let $`0 < \sigma < 1`. Then on an open set
$`\Lambda` of spectral parameters containing the closed negative real axis the local Seeley
parametrices are defined, and for all $`s \ge 0` and $`N > 2 s`, with $`G(z) : H^0(M) \to H^2(M)`
the chart quantization of the symbols $`Q_i(z)` of their first $`N` terms, read in $`L^2(M, \mu)`,
there is a bounded operator $`S : L^2(M, \mu) \to H^{2 s}(M)` with

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G(-t) \, dt - S`.

The local operators of Laplace type whose parametrices are used, and the set $`\Lambda`, are the
same for all $`s` and $`N`. -/
theorem exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub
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
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (_ : ∀ t : ℝ, 0 ≤ t → -(t : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic),
        ∀ (s : ℝ≥0) {N : ℕ}, (s : ℝ) * 2 < N →
        ∃ (Q : ℂ → ι → Symbol n ℂ ℂ (0 + -2)) (hQ : ∀ z i, (Q z i).HasCompactSpatialSupport),
        (∀ z i, Q z i = ((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)).toSymbol z) ∧
        ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2),
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ =
            (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) •
              (chartSobolevToLp μ he φ hμ hφ (by norm_num) ∘L
                chartSobolevQuantization he φ θ φ (Q (-t)) (hQ (-t)) 0 ∘L
                  ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
              chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S := by
  set P := ContMDiffMap.complexifyLinearMap D.val
  have hPe : IsClassicalElliptic 2 P := by
    exact_mod_cast (isClassicalElliptic_complexifyLinearMap_iff D.property).2 fun x ξ hξ ↦
      (hD x ξ hξ).ne
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevQuantization_sub_smul_eq_add he hD hφ hφψ hθψ
  -- The half plane `Re z < r₀` contains the closed negative real axis.
  set r₀ : ℝ := min (1 / 8) (μ' / 4)
  have hr₀ : 0 < r₀ := lt_min (by norm_num) (by positivity)
  set Λ : Opens ℂ := ⟨{z | z.re < r₀}, isOpen_lt Complex.continuous_re continuous_const⟩
  have hΛ (t : ℝ) (ht : 0 ≤ t) : -(t : ℂ) ∈ Λ := by
    simp only [Λ, Opens.mem_mk, mem_ofPred_eq, Complex.neg_re, Complex.ofReal_re]
    linarith
  obtain ⟨he', hR⟩ := hR (r₀ := r₀) (by linarith [min_le_left (1 / 8 : ℝ) (μ' / 4)])
    (by linarith [min_le_right (1 / 8 : ℝ) (μ' / 4)]) Λ fun z hz ↦ hz.le
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', fun s N hsN ↦ ?_⟩
  have hN : N ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero] at hsN
    linarith [s.coe_nonneg]
  obtain ⟨Q, hQ, T, hT, hQdef, hTb, hcont, hid⟩ := hR hN
  refine ⟨Q, hQ, hQdef, ?_⟩
  obtain ⟨C, hC⟩ := hTb 0
  exact hPe.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hpos hker s hσ hσ1
    (by norm_num : (2 : ℝ) ≤ 0 - (0 + -2))
    (by norm_num : (0 - -1 : ℝ) ≤ 0 - (0 + -2)) (by linarith)
    (fun t ht ↦ hΛ t ht.le) (G := fun z ↦ chartSobolevQuantization he φ θ φ (Q z) (hQ z) 0)
    (V := fun z ↦ chartSobolevQuantization he φ θ ψ (T z) (hT z) 0) (hid 0) hC (hcont 0)

variable {Λ : Opens ℂ} (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ) {m σ : ℝ} (hσ : σ < 1)
  (hm : m - 2 * σ + 2 < 0) (B : ι → ParameterSymbol n Λ ℂ ℂ m)
  (K : ι → Compacts (CoordinateSpace n))
  (hBK : ∀ i, ∀ x ∉ K i, ∀ ξ z, (B i).coefficient ((x, ξ), z) = 0)

variable (θ ψ) in
include hφ hBK in
/-- *Balakrishnan's formula for chart quantizations on $`L^2`.* Let $`B_i` be parameter-dependent
symbols of order {lean}`m` on a set {lean}`Λ` of spectral parameters containing the closed negative
real axis, vanishing at the positions outside compact sets $`K_i`, and let $`\sigma < 1` with
$`m - 2 \sigma + 2 < 0`. Read in $`L^2(M, \mu)`, the chart quantization of their Balakrishnan
integrals $`B_{\sigma}(B_i)` ({name}`TauCeti.ParameterSymbol.balakrishnanIntegral`), symbols of
order $`m - 2 \sigma + 2`, is the Balakrishnan integral of the chart quantizations $`G(-t)` of the
symbols $`B_i(-t)`:

$`\operatorname{Op}_{\chi}(B_{\sigma}(B)) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G(-t) \, dt`,

a Bochner integral of bounded operators on $`L^2(M, \mu)`. This is the chart form of
{name}`TauCeti.ParameterSymbol.quantizeSobolev_balakrishnanIntegral`. -/
theorem chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral :
    chartSobolevToLp μ he φ hμ hφ (by linarith : (0 : ℝ) ≤ 0 - (m - 2 * σ + 2)) ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ (B i).balakrishnanIntegral hΛ hσ hm)
          (fun i ↦ (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact
            (hBK i)) 0 ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ) •
        (chartSobolevToLp μ he φ hμ hφ (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          chartSobolevQuantization he φ θ ψ (fun i ↦ (B i).toSymbol (-(t : ℂ)))
            (fun i ↦ (B i).hasCompactSpatialSupport_toSymbol _ (K i).isCompact
              fun x hx ξ ↦ hBK i x hx ξ _) 0 ∘L
          ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _)) := by
  -- Both sides are read at the common order `m' = (m - 2 σ + 2) / 2`, where the operators
  -- `Op(Bᵢ(-t))` are integrable against `t ^ (-σ)`.
  set m' := (m - 2 * σ + 2) / 2 with hm'def
  have hm' : m - 2 * σ + 2 < m' := by linarith
  have hm'0 : m' ≤ 0 := by linarith
  have h0 : (0 : ℝ) ≤ 0 - m' := by linarith
  have hT {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h : s₁ ≤ s₂) :
      chartSobolevToLp μ he φ hμ hφ h₁ ∘L chartSobolevInclusion he φ h =
        chartSobolevToLp μ he φ hμ hφ (h₁.trans h) :=
    ContinuousLinearMap.ext fun x ↦ chartSobolevToLp_chartSobolevInclusion he φ hμ hφ h₁ h x
  have hKt (t : ℝ) (i : ι) := (B i).hasCompactSpatialSupport_toSymbol (-(t : ℂ)) (K i).isCompact
    fun x hx ξ ↦ hBK i x hx ξ _
  have hKσ (i : ι) :=
    (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ hσ hm (K i).isCompact (hBK i)
  have hL : chartSobolevToLp μ he φ hμ hφ (by linarith : (0 : ℝ) ≤ 0 - (m - 2 * σ + 2)) ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ (B i).balakrishnanIntegral hΛ hσ hm) hKσ 0 =
      chartSobolevToLp μ he φ hμ hφ h0 ∘L chartSobolevQuantization he φ θ ψ
        (fun i ↦ Symbol.inclusion hm'.le ((B i).balakrishnanIntegral hΛ hσ hm))
        (fun i ↦ (hKσ i).inclusion hm'.le) 0 := by
    rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ ψ hφ hm'.le _ hKσ
      (fun i ↦ (hKσ i).inclusion hm'.le) 0, ← ContinuousLinearMap.comp_assoc, hT]
  have hR (t : ℝ) : chartSobolevToLp μ he φ hμ hφ (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
        chartSobolevQuantization he φ θ ψ (fun i ↦ (B i).toSymbol (-(t : ℂ))) (hKt t) 0 =
      chartSobolevToLp μ he φ hμ hφ h0 ∘L chartSobolevQuantization he φ θ ψ
        (fun i ↦ Symbol.inclusion (m' := m') (by linarith) ((B i).toSymbol (-(t : ℂ))))
        (fun i ↦ (hKt t i).inclusion (by linarith)) 0 := by
    rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ ψ hφ (by linarith) _ (hKt t)
      (fun i ↦ (hKt t i).inclusion (by linarith)) 0, ← ContinuousLinearMap.comp_assoc, hT]
  have hint (i : ι) :=
    (B i).integrableOn_rpow_smul_quantizeSobolev_toSymbol hΛ hσ hm' hm'0 (K i) (hBK i) 0
  -- Pass to the order `m'`; in each chart, this is then `quantizeSobolev_balakrishnanIntegral`.
  simp only [← ContinuousLinearMap.comp_assoc, hL, hR]
  simp only [ContinuousLinearMap.comp_assoc]
  exact comp_chartSobolevQuantization_comp_eq_smul_integral he φ θ ψ 0 hint
    (fun i ↦ (B i).quantizeSobolev_balakrishnanIntegral hΛ hσ hm hm' hm'0 (K i) (hBK i) 0) _ _

open ParameterSymbol in
/-- *The negative powers are chart quantizations of Seeley's symbol.* Let {lean}`D`, $`P`, the
charts, the cutoffs and the realization $`A` of $`P` in $`L^2(M, \mu)` be as in
{name}`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`, so
that $`A` is self-adjoint, strictly positive and has compact resolvent, and let $`0 < \sigma < 1`.
On an open set $`\Lambda` of spectral parameters containing the closed negative real axis, chosen
independently of $`s` and $`N`, let $`s \ge 0` and $`N > 2 s`, and let $`B_i` be the
parameter-dependent symbols $`\psi_i B_{N,i}` of the first $`N` terms of the local Seeley
parametrices. Their Balakrishnan integrals
$`B_{\sigma}(B_i) = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} B_i(-t) \, dt`
({name}`TauCeti.ParameterSymbol.balakrishnanIntegral`), Seeley's symbols of $`A^{-\sigma}` in the
charts, are symbols of order $`-2 \sigma`, and there is a bounded operator
$`S : L^2(M, \mu) \to H^{2 s}(M)` with

$`A^{-\sigma} = \operatorname{Op}_{\chi}(B_{\sigma}(B)) - S`,

where $`\operatorname{Op}_{\chi}(B_{\sigma}(B)) : H^0(M) \to H^{2 \sigma}(M)` is the chart
quantization of these symbols, read in $`L^2(M, \mu)`. So $`A^{-\sigma}` is the chart quantization
of Seeley's symbol up to an operator gaining $`2 s` orders, for any $`s` once the parametrices have
$`N > 2 s` terms. -/
theorem exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_sub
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
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : ι → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ' * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperator ℂ ((e i).chartCompressionDifferentialOperators
          (he i) (θ i) (θ i) 2 D)).toSymbol.coefficient (x, ξ)) ∧
      ∃ (Λ : Opens ℂ) (hΛ : ∀ t : ℝ, t ≤ 0 → (t : ℂ) ∈ Λ)
        (he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic),
        ∀ (s : ℝ≥0) {N : ℕ}, (s : ℝ) * 2 < N → ∃ B : ι → ParameterSymbol n Λ ℂ ℂ (0 + -2),
        (∀ i, B i = (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
            (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)) ∧
        ∃ (hB : ∀ i, ((B i).balakrishnanIntegral (σ := σ) hΛ (by exact_mod_cast hσ1)
            (by linarith [NNReal.coe_pos.2 hσ])).HasCompactSpatialSupport)
          (S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * 2)),
          (chartSobolevRealization hμ he φ hφ (ContMDiffMap.complexifyLinearMap D.val)
              (zero_le_two : (0 : ℝ) ≤ 2)).negPow hA h σ =
            chartSobolevToLp μ he φ hμ hφ (by linarith [NNReal.coe_nonneg σ]) ∘L
                chartSobolevQuantization he φ θ φ (fun i ↦ (B i).balakrishnanIntegral (σ := σ) hΛ
                  (by exact_mod_cast hσ1) (by linarith [NNReal.coe_pos.2 hσ])) hB 0 ∘L
                ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _) -
              chartSobolevToLp μ he φ hμ hφ (by positivity) ∘L S := by
  obtain ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ, he', hR⟩ :=
    exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub hμ he hφ hD
      hφψ hθψ hA h hpos hker hσ hσ1
  have hΛ' (t : ℝ) (ht : t ≤ 0) : (t : ℂ) ∈ Λ := by
    simpa using hΛ (-t) (neg_nonneg.2 ht)
  refine ⟨μ', hμ', k', s', v', b', hb', hk', q, hq, hpq, heq, Λ, hΛ', he', fun s N hsN ↦ ?_⟩
  obtain ⟨Q, hQ, hQB, S, hS⟩ := hR s hsN
  set B : ι → ParameterSymbol n Λ ℂ ℂ (0 + -2) := fun i ↦
    (ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
      ((ψ i).contDiff.smul contDiff_const)).comp (expansionRightParametrix
        (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i)) (he' i) N)
  -- The symbols `Bᵢ` vanish at the positions outside the support of `ψᵢ`.
  set K : ι → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hBK (i : ι) (x : CoordinateSpace n) (hx : x ∉ K i) (ξ : CoordinateSpace n) (z : ℂ) :
      (B i).coefficient ((x, ξ), z) = 0 :=
    coefficient_ofSpatial_smul_id_comp_eq_zero_of_notMem_tsupport (ψ i).contDiff _ hx ξ z
  obtain rfl : Q = fun z i ↦ (B i).toSymbol z := funext₂ hQB
  refine ⟨B, fun i ↦ rfl,
    fun i ↦ (B i).hasCompactSpatialSupport_balakrishnanIntegral hΛ' _ _ (K i).isCompact (hBK i),
    S, ?_⟩
  rw [hS, chartSobolevToLp_comp_chartSobolevQuantization_balakrishnanIntegral hμ he (θ := θ)
    (ψ := φ) hφ hΛ' (by exact_mod_cast hσ1) (by linarith [NNReal.coe_pos.2 hσ]) B K hBK]

end NegativePower

end TauCeti
