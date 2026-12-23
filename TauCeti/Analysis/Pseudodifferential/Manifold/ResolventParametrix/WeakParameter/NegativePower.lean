/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Power.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Basic
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.NegativePower
import scripts.DocRoles

set_option doc.verso true

/-!
# Negative powers of a positive elliptic operator from the weakly parametric parametrix

Let $`P` be a classical pseudodifferential operator of order $`d \ge 0` on a compact manifold $`M`
modelled on $`\mathbb{R}^n` whose principal symbol is positive at every nonzero covector, and let
$`A` be its realization in $`L^2(M, \mu)` with domain $`H^d(M)`
({name}`TauCeti.chartSobolevRealization`), assumed self-adjoint, strictly positive and with compact
resolvent. Seeley's construction of the powers of $`A` integrates parametrices of its resolvent. For
operators of Laplace type these come from the strongly parametric calculus
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.NegativePower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_integral_chartSobolevQuantization_sub`).
For an operator of arbitrary order they come from the weakly parametric calculus of Grubb and
Seeley: the patched right parametrix $`G(r)` of $`1 - r P`
({name}`TauCeti.patchedRightNormalizedResolventParametrix`), built from the truncated parametrices
$`B_{n,i}(r)` of $`1 - r p_i` in finitely many charts, inverts $`1 - r P` up to a remainder gaining
$`N - d` orders, uniformly in the reciprocal spectral parameters $`r = 1 / z` of a sector with
$`\|r\| < r_0`
({name (full := TauCeti.exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace TauCeti). This file moves that parametrix to the Sobolev scale and feeds it into
Balakrishnan's formula.

*The parametrix on the Sobolev scale.* Since $`(P - z)(-r G(r)) = G(r) - r P G(r)` for
$`r = z^{-1}`, the operators $`-z^{-1} G(z^{-1})` are right parametrices of $`P - z`. The patched
parametrix $`G(r)` is that of the expansions $`p_i + 0 + 0 + \cdots` without lower-order terms
({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix_zero_right`), so
$`-z^{-1} G(z^{-1})` extends to the bounded operator $`H^0(M) \to H^d(M)` given by the resolvent
parametrix of these expansions on the Sobolev scale
({forward}`TauCeti.chartSobolevExpansionResolventParametrix` with $`b_{il} = 0`, described below),
which depends continuously on $`z` into $`H^{\rho}(M)`, $`\rho < d`. On the Sobolev scale

$`(P - z) G_z = 1 + V(z)`, $`V(z) : H^0(M) \to H^{N - d}(M)` bounded uniformly in $`z`

for the spectral parameters $`z \ne 0` with $`z^{-1}` in every parameter set
({forward}`TauCeti.exists_isParameterElliptic_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`).

*Negative powers.* These spectral parameters contain the half-line {forward_lean}`{-t | t > T}` for
$`T = \sum_i r_{0i}^{-1}`. For $`0 < \sigma < 1`, $`s \ge 0` and $`(s + 1) d < N`, the abstract
{name}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add`
then describes $`A^{-\sigma}` as Balakrishnan's integral of these parametrices over $`t > T`, plus a
combination of integer powers $`A^{-(k + 1)}` replacing the missing part of the integral, modulo an
operator $`L^2(M, \mu) \to H^{s d}(M)`
({forward}`TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevExpansionResolventParametrix_add_sum_sub`).

*Expansions, on the whole half-line.* The parametrix $`G(r)` above inverts the full chart symbol of
$`P`, which need not be parameter-elliptic at low frequencies, so it serves only for large spectral
parameters. As in Seeley's construction, the patched parametrix of the expansions
$`1 - r (p_i + b_{i0} + b_{i1} + \cdots)` of the chart symbols around parameter-elliptic leading
parts $`p_i` ({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`) inverts $`1 - r P`
up to a remainder gaining $`\min(N, K)` orders uniformly on the whole parameter sets $`R_i`
({name (full := TauCeti.exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le)}`exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le`
in the namespace TauCeti). Its truncated parametrices decay in the parameter too
({name}`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix`),
so $`r B_{n,i}(r)` is a weakly parametric symbol of order $`-d` and $`-z^{-1} G(z^{-1})` extends to
a bounded operator $`H^0(M) \to H^d(M)`
({forward}`TauCeti.chartSobolevExpansionResolventParametrix`), which on smooth functions is
$`-z^{-1} G(z^{-1})`
({forward}`TauCeti.chartSobolevExpansionResolventParametrix_toChartSobolevSpace`), is $`-z^{-1}`
times the chart quantization of the symbols $`\psi_{1i} B_{n,i}(z^{-1})`
({forward}`TauCeti.chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`), and,
followed by the inclusion into $`H^{\rho}(M)`, $`\rho < d`, depends continuously on $`z`
({forward}`TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`),
by the continuity of weakly parametric symbols in the parameter
({name}`TauCeti.WeakParameterSymbol.continuousOn_inclusion_eval`). It is a right parametrix of
$`P - z` with remainders $`H^0(M) \to H^{\min N K}(M)` bounded uniformly in all $`z \ne 0` with
$`z^{-1}` in every $`R_i`
({forward (full := TauCeti.exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add)}`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`
in the namespace TauCeti). When the $`R_i` contain the open negative real axis, these spectral
parameters contain the whole half-line {lean}`{-t | t > 0}`, and
{name}`TauCeti.IsClassicalElliptic.exists_negPow_eq_integral_sub_of_sub_smul_eq_add` describes
$`A^{-\sigma}` as Balakrishnan's integral of the parametrices over all $`t > 0`, with no integer
powers of $`A`, modulo an operator $`L^2(M, \mu) \to H^{s d}(M)` for $`s d < \min(N, K)`
({forward}`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`). Its
integrand is integrable in operator norm
({forward}`TauCeti.integrableOn_rpow_smul_chartSobolevExpansionResolventParametrix`).

## Main definitions

* {forward}`TauCeti.chartSobolevExpansionResolventParametrix`: the resolvent parametrix of the
  expansions on the Sobolev scale, $`H^0(M) \to H^d(M)`.

## Main results

* {forward}`TauCeti.chartSobolevExpansionResolventParametrix_toChartSobolevSpace`: on smooth
  functions it is $`-z^{-1} G(z^{-1})`.
* {forward}`TauCeti.chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`: it is
  $`-z^{-1}` times the chart quantization of the symbols $`\psi_{1i} B_{n,i}(z^{-1})`.
* {forward}`TauCeti.exists_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix_eq_neg`:
  it is minus the chart quantization of weakly parametric symbols $`c_i(z^{-1})` of order $`-d`.
* {forward}`TauCeti.continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix`:
  it is continuous in $`z` into $`H^{\rho}(M)`, $`\rho < d`.
* {forward}`TauCeti.exists_isParameterElliptic_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`:
  for expansions without lower-order terms of the chart symbols of an operator with positive
  principal symbol, it is a right parametrix of $`P - z` on the Sobolev scale with remainders
  bounded uniformly in the large spectral parameters $`z`.
* {forward}`TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevExpansionResolventParametrix_add_sum_sub`:
  the negative powers $`A^{-\sigma}`, $`0 < \sigma < 1`, from these parametrices.
* {forward (full := TauCeti.exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add)}`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`
  in the namespace TauCeti: for general expansions it is a right parametrix of $`P - z` on the
  Sobolev scale, with remainders bounded uniformly in all $`z \ne 0` whose reciprocals lie in the
  parameter sets.
* {forward}`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`: the
  negative powers $`A^{-\sigma}`, $`0 < \sigma < 1`, as Balakrishnan's integral of these
  parametrices over the whole half-line.
* {forward}`TauCeti.integrableOn_rpow_smul_chartSobolevExpansionResolventParametrix`: the integrand
  of that integral is integrable in operator norm.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §§9–11.
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
-/

public section

noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology Distributions SchwartzMap ComplexOrder NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {d : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)

/-! ### Decaying patched quantizations on the Sobolev scale -/

section Decay

variable (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
  (B : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d 0) (hB : ∀ i, (B i).HasParameterDecay)

include hB

/-- *Decaying parametrices gain {lean}`d` orders.* Let $`B_i` be weakly parametric symbols of
frequency order $`0` that decay in the parameter, such as truncated resolvent parametrices. Then
$`r \psi_{1i} B_i(r)` is a weakly parametric symbol $`b_i` of frequency order $`-d`; it vanishes at
the positions outside the support of $`\psi_{1i}`. The chart quantizations of the symbols
$`b_i(z^{-1})`, $`H^0(M) \to H^d(M)`, are $`z^{-1}` times the patched quantization of the
$`\psi_{1i} B_i(z^{-1})` on smooth functions. -/
private theorem exists_chartSobolevQuantization_eq_smul_patchedSymbolQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) :
    ∃ b : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0) ∧
      ∀ (z : ℂ) (hz : ∀ i, z⁻¹ ∈ R i) (hb : ∀ i, ((b i).eval z⁻¹).HasCompactSpatialSupport) u,
        chartSobolevQuantization he φ θ φ (fun i ↦ (b i).eval z⁻¹) hb 0
            (toChartSobolevSpace he φ 0 u) =
          toChartSobolevSpace he φ (0 - (0 + 0 - d))
            (z⁻¹ • patchedSymbolQuantization he φ θ (fun i ↦ ((WeakParameterSymbol.ofSymbol
              (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
                ((ψ₁ i).contDiff.smul contDiff_const))).comp (B i)).toSymbol (hz i)) u) := by
  choose b hbA hb using fun i ↦ exists_smul_complexCutoffPullback_eq_of_hasParameterDecay (he i)
    (φ i) (θ i) ((hB i).comp_right (WeakParameterSymbol.ofSymbol (R := R i) (d := d)
      (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
        ((ψ₁ i).contDiff.smul contDiff_const))))
  refine ⟨b, fun i x hx ξ r ↦ ?_, fun z hz hbc u ↦ ?_⟩
  · by_cases hr : r ∈ R i
    · rw [← WeakParameterSymbol.coefficient_toSymbol _ hr, hbA i ⟨r, hr⟩, Pi.smul_apply,
        WeakParameterSymbol.coefficient_toSymbol_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport
          (ψ₁ i).contDiff _ hr hx, smul_zero]
    · rw [WeakParameterSymbol.coefficient_of_notMem _ _ _ hr]
  rw [chartSobolevQuantization_toChartSobolevSpace he θ φ hφ, patchedSymbolQuantization_apply,
    patchedSymbolQuantization_apply, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [WeakParameterSymbol.eval_eq_toSymbol _ (hz i)]
  exact (hb i ⟨z⁻¹, hz i⟩ u).symm

/-- *Decaying parametrices on smooth functions.* For a spectral parameter {lean}`z` whose reciprocal
lies in every $`R_i`, the extension $`H^0(M) \to H^d(M)` of $`-z^{-1} G`, $`G` the patched
quantization of the symbols $`\psi_{1i} B_i(z^{-1})`, sends a smooth function {lean}`u` to
$`-z^{-1} G u`: the operator $`-z^{-1} G` satisfies the a priori estimate of the chart quantization
of the symbols $`b_i(z^{-1})` of order $`-d`. -/
private theorem chartSobolevExtension_smul_patchedSymbolQuantization_toChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevExtension he φ he φ ((-z⁻¹) • patchedSymbolQuantization he φ θ fun i ↦
        ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (B i)).toSymbol (hz i)) 0 d (toChartSobolevSpace he φ 0 u) =
      toChartSobolevSpace he φ d ((-z⁻¹) • patchedSymbolQuantization he φ θ (fun i ↦
        ((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
          (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (B i)).toSymbol (hz i)) u) := by
  obtain ⟨b, hbK, hb⟩ :=
    exists_chartSobolevQuantization_eq_smul_patchedSymbolQuantization he φ ψ₁ θ B hB hφ
  have hbc (i : ι) : ((b i).eval z⁻¹).HasCompactSpatialSupport :=
    (b i).hasCompactSpatialSupport_eval (ψ₁ i).hasCompactSupport.isCompact (hbK i) _
  refine LinearMap.rangeClosureExtension_toRangeClosure
    ⟨‖chartSobolevQuantization he φ θ φ (fun i ↦ (b i).eval z⁻¹) hbc 0‖, fun v ↦ ?_⟩ u
  have h := (chartSobolevQuantization he φ θ φ _ hbc 0).le_opNorm (toChartSobolevSpace he φ 0 v)
  rw [hb z hz hbc v, LinearMap.norm_toRangeClosure, LinearMap.norm_toRangeClosure] at h
  -- The Sobolev orders `d` and `0 - (0 + 0 - d)` agree.
  have hs (s : ℝ) (hs : s = d) (w : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ‖chartReading he φ s w‖ = ‖chartReading he φ d w‖ := by
    rw [hs]
  rw [LinearMap.smul_apply, neg_smul, map_neg, norm_neg, ← hs (0 - (0 + 0 - d)) (by ring)]
  exact h

/-- *Decaying parametrices are chart quantizations of symbols of order $`-d`.* If $`G_z` is the
extension $`H^0(M) \to H^d(M)` of $`-z^{-1}` times the patched quantization of the symbols
$`\psi_{1i} B_i(z^{-1})` for every $`z` whose reciprocal lies in every $`R_i`, then there are weakly
parametric symbols $`b_i` of frequency order $`-d`, vanishing at the positions outside the support
of $`\psi_{1i}`, with $`G_z` minus the chart quantization of the symbols $`b_i(z^{-1})` for those
$`z`. -/
private theorem exists_chartSobolevInclusion_comp_eq_neg_chartSobolevQuantization
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    {G : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d}
    (hG : ∀ (z : ℂ) (hz : ∀ i, z⁻¹ ∈ R i), G z = chartSobolevExtension he φ he φ
      ((-z⁻¹) • patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp (B i)).toSymbol (hz i)) 0 d) :
    ∃ b : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (b i).coefficient (x, ξ) r = 0) ∧
      ∀ (z : ℂ) (_ : ∀ i, z⁻¹ ∈ R i) (hb : ∀ i, ((b i).eval z⁻¹).HasCompactSpatialSupport),
        chartSobolevInclusion he φ (by linarith : (0 : ℝ) - (0 + 0 - d) ≤ d) ∘L G z =
          -chartSobolevQuantization he φ θ φ (fun i ↦ (b i).eval z⁻¹) hb 0 := by
  obtain ⟨b, hbK, hb⟩ :=
    exists_chartSobolevQuantization_eq_smul_patchedSymbolQuantization he φ ψ₁ θ B hB hφ
  refine ⟨b, hbK, fun z hz hbc ↦ LinearMap.rangeClosure_ext _ fun u ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, neg_apply, hG z hz,
    chartSobolevExtension_smul_patchedSymbolQuantization_toChartSobolevSpace he φ ψ₁ θ B hB hφ hz,
    hb z hz hbc u]
  simp only [LinearMap.rangeClosureMap_toRangeClosure, neg_smul, map_neg]

/-- *Continuity of decaying parametrices in the spectral parameter.* For $`\rho < d`, operators
$`G_z` as in {name}`exists_chartSobolevInclusion_comp_eq_neg_chartSobolevQuantization`, followed by
the inclusion $`H^d(M) \subseteq H^{\rho}(M)`, depend continuously in operator norm on the spectral
parameters $`z \ne 0` whose reciprocals lie in every $`R_i`. -/
private theorem continuousOn_chartSobolevInclusion_comp_of_eq_chartSobolevExtension
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    {G : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d}
    (hG : ∀ (z : ℂ) (hz : ∀ i, z⁻¹ ∈ R i), G z = chartSobolevExtension he φ he φ
      ((-z⁻¹) • patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp (B i)).toSymbol (hz i)) 0 d)
    {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L G z)
      {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
  obtain ⟨b, hbK, hG'⟩ :=
    exists_chartSobolevInclusion_comp_eq_neg_chartSobolevQuantization he φ ψ₁ θ B hB hφ hG
  have hlt : 0 + 0 - d < -ρ := by linarith
  have hK (i : ι) : IsCompact (tsupport (ψ₁ i)) := (ψ₁ i).hasCompactSupport.isCompact
  -- The symbols `bᵢ(z⁻¹)`, viewed as symbols of order `-ρ`, vanish outside `tsupport ψ₁ᵢ`.
  have hTK (i : ι) (z : ℂ) (x : CoordinateSpace n) (hx : x ∉ (⟨_, hK i⟩ : Compacts _))
      (ξ : CoordinateSpace n) :
      (Symbol.inclusion hlt.le ((b i).eval z⁻¹)).coefficient (x, ξ) = 0 := by
    rw [Symbol.coefficient_inclusion, WeakParameterSymbol.coefficient_eval]
    exact hbK i x hx ξ _
  have hT (z : ℂ) (i : ι) : (Symbol.inclusion hlt.le ((b i).eval z⁻¹)).HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, hK i, hTK i z⟩
  have hbc (z : ℂ) (i : ι) : ((b i).eval z⁻¹).HasCompactSpatialSupport :=
    (b i).hasCompactSpatialSupport_eval (hK i) (hbK i) _
  -- On the spectral parameters considered, the operator is minus the chart quantization of the
  -- `bᵢ(z⁻¹)` as symbols of order `-ρ`, followed by the inclusion `H^{0 - (-ρ)}(M) ⊆ H^ρ(M)`.
  have heq : EqOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L G z)
      (fun z ↦ -(chartSobolevInclusion he φ (by linarith : ρ ≤ 0 - -ρ) ∘L
        chartSobolevQuantization he φ θ φ (fun i ↦ Symbol.inclusion hlt.le ((b i).eval z⁻¹))
          (hT z) 0)) {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} := by
    intro z hz
    dsimp only
    rw [← chartSobolevInclusion_comp_chartSobolevQuantization he θ φ hφ hlt.le _ (hbc z) (hT z),
      ← ContinuousLinearMap.comp_assoc, chartSobolevInclusion_comp_chartSobolevInclusion,
      ← ContinuousLinearMap.comp_neg, ← hG' z hz.2 (hbc z), ← ContinuousLinearMap.comp_assoc,
      chartSobolevInclusion_comp_chartSobolevInclusion]
  refine ContinuousOn.congr (continuousOn_const.clm_comp
    (continuousOn_chartSobolevQuantization he φ θ φ hT fun i ↦ ?_)).neg heq
  -- Each `bᵢ(z⁻¹)` is continuous in `z`, by the continuity of `bᵢ` in the parameter.
  rw [continuousOn_iff_continuous_domRestrict]
  have hcont : Continuous fun z : {z : ℂ | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} ↦
      Symbol.inclusion hlt.le ((b i).eval (z : ℂ)⁻¹) :=
    ((b i).continuousOn_inclusion_eval hlt).comp_continuous
      (continuous_subtypeVal.inv₀ fun z ↦ z.property.1) fun z ↦ z.property.2 i
  exact Symbol.continuous_quantizeSobolev hcont (fun z ↦ hTK i z) 0

end Decay

/-! ### The parametrix of an expansion on the Sobolev scale -/

section ExpansionParametrix

variable (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ}
  {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
  (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)

open scoped Classical in
/-- *The weakly parametric resolvent parametrix of an expansion on the Sobolev scale.* For a
spectral parameter {lean}`z` whose reciprocal $`r = z^{-1}` lies in every parameter set $`R_i`, the
continuous extension $`H^0(M) \to H^d(M)` of the operator $`-r G(r)` on smooth functions, where
$`G(r)` is the patched parametrix of the expansions $`1 - r (p_i + b_{i0} + b_{i1} + \cdots)`
({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix`); and $`0` for the other
{lean}`z`. When the $`p_i + b_{i0} + \cdots` are expansions of the chart symbols of $`P`, it is a
right parametrix of $`P - z` uniformly in all spectral parameters whose reciprocals lie in the
$`R_i`
({forward}`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`
in the namespace TauCeti). On smooth functions it is $`-r G(r)`
({forward}`TauCeti.chartSobolevExpansionResolventParametrix_toChartSobolevSpace`). -/
def chartSobolevExpansionResolventParametrix (z : ℂ) :
    chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d :=
  if hz : ∀ i, z⁻¹ ∈ R i then
    chartSobolevExtension he φ he φ
      ((-z⁻¹) • patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N z⁻¹ hz) 0 d
  else 0

/-- For a spectral parameter {lean}`z` whose reciprocal lies outside one of the parameter sets, the
resolvent parametrix of an expansion on the Sobolev scale is $`0`. -/
theorem chartSobolevExpansionResolventParametrix_of_exists_notMem {z : ℂ}
    (hz : ∃ i, z⁻¹ ∉ R i) :
    chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z = 0 := by
  rw [chartSobolevExpansionResolventParametrix, dite_eq_right (not_forall.2 hz)]

/-- The resolvent parametrix of an expansion on the Sobolev scale at {lean}`z`, for $`z^{-1}` in
every parameter set, as the patched quantization of the symbols $`\psi_{1i} B_{n,i}(z^{-1})` times
$`-z^{-1}`, extended to $`H^0(M) \to H^d(M)`. -/
private theorem chartSobolevExpansionResolventParametrix_eq_chartSobolevExtension {z : ℂ}
    (hz : ∀ i, z⁻¹ ∈ R i) :
    chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z = chartSobolevExtension he φ he φ
      ((-z⁻¹) • patchedSymbolQuantization he φ θ fun i ↦ ((WeakParameterSymbol.ofSymbol
        (Symbol.ofSpatial (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
          ((ψ₁ i).contDiff.smul contDiff_const))).comp
            (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
              N)).toSymbol (hz i)) 0 d := by
  rw [chartSobolevExpansionResolventParametrix, dite_eq_left hz,
    patchedExpansionRightNormalizedResolventParametrix_def]

/-- *The resolvent parametrix of an expansion on smooth functions.* For a spectral parameter
{lean}`z` whose reciprocal $`r = z^{-1}` lies in every parameter set, the resolvent parametrix of an
expansion on the Sobolev scale sends a smooth function {lean}`u` to $`-r G(r) u`, where $`G(r)` is
the patched parametrix of the expansions. -/
@[simp]
theorem chartSobolevExpansionResolventParametrix_toChartSobolevSpace
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i)
    (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z (toChartSobolevSpace he φ 0 u) =
      toChartSobolevSpace he φ d
        ((-z⁻¹) •
          patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N z⁻¹ hz u) := by
  rw [chartSobolevExpansionResolventParametrix_eq_chartSobolevExtension he φ ψ₁ θ hp b N hz,
    patchedExpansionRightNormalizedResolventParametrix_def]
  exact chartSobolevExtension_smul_patchedSymbolQuantization_toChartSobolevSpace he φ ψ₁ θ _
    (fun i ↦ WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N) hφ hz u

/-- *The resolvent parametrix of an expansion is a chart quantization.* For a spectral parameter
{lean}`z` whose reciprocal lies in every parameter set, the resolvent parametrix of an expansion on
the Sobolev scale, read in $`H^{-m'}(M)` for $`m' \ge 0` with $`-d \le m'`, is $`-z^{-1}` times the
chart quantization $`H^0(M) \to H^{-m'}(M)` of the symbols $`\psi_{1i} B_{n,i}(z^{-1})` of the
patched parametrix $`G(z^{-1})`, viewed as symbols of order {lean}`m'`. In this form the
Balakrishnan integral of the parametrices is computed by
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.WeakParameter.ClassicalPower")}`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`.
-/
theorem chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {m' : ℝ} (hm' : 0 ≤ m')
    (hdm' : -d ≤ m') {z : ℂ} (hz : ∀ i, z⁻¹ ∈ R i) :
    chartSobolevInclusion he φ (by linarith : (0 : ℝ) - m' ≤ d) ∘L
        chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z =
      (-z⁻¹) • chartSobolevQuantization he φ θ φ
        (fun i ↦ Symbol.inclusion (by linarith : (0 + 0 : ℝ) ≤ m')
          (((WeakParameterSymbol.ofSymbol (Symbol.ofSpatial
            (fun x ↦ ψ₁ i x • ContinuousLinearMap.id ℂ ℂ)
              ((ψ₁ i).contDiff.smul contDiff_const))).comp
                (WeakParameterSymbol.expansionRightNormalizedResolventParametrix (p i) (hp i) (b i)
                  N)).eval z⁻¹))
        (fun i ↦ (WeakParameterSymbol.hasCompactSpatialSupport_eval_ofSymbol_ofSpatial_comp
          (ψ₁ i).contDiff (ψ₁ i).hasCompactSupport _ _).inclusion (by linarith)) 0 := by
  refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply,
    chartSobolevExpansionResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp b N hφ hz,
    smul_apply, chartSobolevQuantization_toChartSobolevSpace he θ φ hφ,
    patchedExpansionRightNormalizedResolventParametrix_def]
  simp only [LinearMap.rangeClosureMap_toRangeClosure, map_smul]
  congr 2
  simp only [patchedSymbolQuantization_apply, Symbol.coefficient_inclusion,
    WeakParameterSymbol.eval_eq_toSymbol _ (hz _)]

/-- *The resolvent parametrix of an expansion is a chart quantization of symbols of order $`-d`.*
There are weakly parametric symbols $`c_i` of frequency order $`-d`, vanishing at the positions
outside the support of $`\psi_{1i}`, such that for every spectral parameter $`z` whose reciprocal
lies in every parameter set, the resolvent parametrix of an expansion on the Sobolev scale is minus
the chart quantization $`H^0(M) \to H^d(M)` of the symbols $`c_i(z^{-1})`. The inclusion on the left
only identifies the Sobolev orders {lean}`d` and $`0 - (0 + 0 - d)`. -/
theorem exists_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix_eq_neg
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) :
    ∃ c : ∀ i, WeakParameterSymbol n (R i) ℂ ℂ d (0 + 0 - d),
      (∀ i, ∀ x ∉ tsupport (ψ₁ i), ∀ ξ r, (c i).coefficient (x, ξ) r = 0) ∧
      ∀ (z : ℂ) (_ : ∀ i, z⁻¹ ∈ R i) (hc : ∀ i, ((c i).eval z⁻¹).HasCompactSpatialSupport),
        chartSobolevInclusion he φ (by linarith : (0 : ℝ) - (0 + 0 - d) ≤ d) ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z =
          -chartSobolevQuantization he φ θ φ (fun i ↦ (c i).eval z⁻¹) hc 0 :=
  exists_chartSobolevInclusion_comp_eq_neg_chartSobolevQuantization he φ ψ₁ θ _
    (fun i ↦ WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N) hφ
    fun _ hz ↦ chartSobolevExpansionResolventParametrix_eq_chartSobolevExtension he φ ψ₁ θ hp b N hz

/-- *Continuity of the resolvent parametrix of an expansion in the spectral parameter.* For
$`\rho < d`, the resolvent parametrix of an expansion on the Sobolev scale, followed by the
inclusion $`H^d(M) \subseteq H^{\rho}(M)`, depends continuously in operator norm on the spectral
parameters $`z \ne 0` whose reciprocals lie in every parameter set. -/
theorem continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {ρ : ℝ} (hρ : ρ < d) :
    ContinuousOn (fun z ↦ chartSobolevInclusion he φ hρ.le ∘L
      chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z) {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i} :=
  continuousOn_chartSobolevInclusion_comp_of_eq_chartSobolevExtension he φ ψ₁ θ _
    (fun i ↦ WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventParametrix
      (hp := hp i) (a := b i) N) hφ
    (fun _ hz ↦
      chartSobolevExpansionResolventParametrix_eq_chartSobolevExtension he φ ψ₁ θ hp b N hz) hρ

end ExpansionParametrix

/-! ### The parametrix identity on the Sobolev scale -/

section Identity

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (φ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}

/-- *Right parametrices of $`P - z` on the Sobolev scale from right parametrices of $`1 - r P`.* Let
$`G(r)`, for $`r` in every $`R_i`, be operators on smooth functions with
$`\|G(r) u - r P G(r) u - u\|_{H^t(M)} \le C \|u\|_{H^0(M)}`, and $`G_z : H^0(M) \to H^d(M)`
extensions of $`-z^{-1} G(z^{-1})` for the $`z` whose reciprocals lie in every $`R_i`. Since
$`(P - z) (-z^{-1} G(z^{-1})) = G(z^{-1}) - z^{-1} P G(z^{-1})`, the $`G_z` are right parametrices
of $`P - z`, $`(P - z) G_z = 1 + V(z)` for $`z \ne 0`, with remainders $`V(z) : H^0(M) \to H^t(M)`
bounded uniformly in $`z`. -/
private theorem exists_chartSobolevExtension_comp_sub_smul_eq_add_of_norm_le
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (hd : 0 ≤ d) {t : ℝ} (ht : 0 ≤ t)
    {R : ι → Opens ℂ}
    (G : ∀ r : ℂ, (∀ i, r ∈ R i) → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) {C : ℝ}
    (hC : ∀ (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      ‖chartReading he φ t (G r hr u - r • P (G r hr u) - u)‖ ≤ C * ‖chartReading he φ 0 u‖)
    {G' : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ d}
    (hG' : ∀ (z : ℂ) (hz : ∀ i, z⁻¹ ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯),
      G' z (toChartSobolevSpace he φ 0 u) = toChartSobolevSpace he φ d ((-z⁻¹) • G z⁻¹ hz u)) :
    ∃ (V : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ t) (C' : ℝ),
      ∀ z : ℂ, z ≠ 0 → (∀ i, z⁻¹ ∈ R i) →
        chartSobolevExtension he φ he φ P d 0 ∘L G' z -
            z • (chartSobolevInclusion he φ hd ∘L G' z) =
          1 + chartSobolevInclusion he φ ht ∘L V z ∧ ‖V z‖ ≤ C' := by
  -- The remainder `E(r) = G(r) - r P G(r) - 1` of the parametrix of `1 - r P` on smooth functions,
  -- and its extension `H⁰(M) → H^t(M)`.
  classical
  set E : ℂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun r ↦
    if hr : ∀ i, r ∈ R i then G r hr - r • (P ∘ₗ G r hr) - LinearMap.id else 0 with hE
  have hEest (r : ℂ) (hr : ∀ i, r ∈ R i) (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
      ‖chartReading he φ t (E r u)‖ ≤ max C 0 * ‖chartReading he φ 0 u‖ := by
    simp only [hE, dite_eq_left hr, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
    exact (hC r hr u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨fun z ↦ chartSobolevExtension he φ he φ (E z⁻¹) 0 t, max C 0,
    fun z hz0 hz ↦ ⟨?_, ?_⟩⟩
  · -- On smooth functions, with `r = z⁻¹` and `g = -r G(r) u`, this is
    -- `P g - z g = G(r) u - r P G(r) u = u + E(r) u`.
    refine LinearMap.rangeClosure_ext _ fun u ↦ ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply, smul_apply, add_apply,
      one_apply_eq_self]
    rw [hG' z hz, chartSobolevExtension_toChartSobolevSpace_of_mem hP hφ (by linarith),
      LinearMap.rangeClosureExtension_toRangeClosure ⟨_, hEest z⁻¹ hz⟩]
    have key : P ((-z⁻¹) • G z⁻¹ hz u) - z • ((-z⁻¹) • G z⁻¹ hz u) = u + E z⁻¹ u := by
      simp only [hE, dite_eq_left hz, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.id_apply, map_smul, smul_smul, mul_neg, mul_inv_cancel₀ hz0]
      module
    simp only [LinearMap.rangeClosureMap_toRangeClosure]
    rw [← map_add, ← key, map_sub]
    exact congrArg _ (map_smul _ z _).symm
  · -- The extensions of the `E(r)` satisfy one a priori estimate.
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun x ↦ ?_
    exact LinearMap.norm_rangeClosureExtension_apply_le (hEest z⁻¹ hz) x

/-- *The weakly parametric resolvent parametrix on the Sobolev scale of a compact manifold.* Let
{lean}`P` be a classical pseudodifferential operator of order $`d \ge 0` whose principal symbol is
positive at every nonzero covector, $`\varphi_i` cutoffs in charts $`e_i` whose readings on
{lean}`M` add up to $`1`, and $`\psi_i`, $`\psi_{1i}`, $`\theta_i` cutoffs in the same charts with
$`\psi_i = 1` near the support of $`\varphi_i`, $`\psi_{1i} = 1` near that of $`\psi_i` and
$`\theta_i = 1` on that of $`\psi_{1i}`. Let {lean}`R` be an open set of reciprocal parameters in a
sector $`\operatorname{Re} r \le c \|r\|` with $`c < 1`, and $`N \ge d` with $`N \ne 0`.

Then there are radii $`r_{0i} > 0` and symbols $`p_i` of order {lean}`d`, equal near the support of
$`\psi_i` to the symbol of the chart compression of {lean}`P` by $`\theta_i` and parameter-elliptic
on the parameters $`r \in R` with $`\|r\| < r_{0i}`, such that the resolvent parametrices
$`G_z : H^0(M) \to H^d(M)` of the expansions $`p_i + 0 + 0 + \cdots`
({name}`TauCeti.chartSobolevExpansionResolventParametrix` with $`b_{il} = 0`), which on smooth
functions are $`-z^{-1}` times the patched parametrix
({name}`TauCeti.patchedRightNormalizedResolventParametrix`) of the $`1 - z^{-1} p_i`
({name}`TauCeti.patchedExpansionRightNormalizedResolventParametrix_zero_right`), are right
parametrices of $`P - z`:

$`(P - z) G_z = 1 + V(z)`

with remainders $`V(z) : H^0(M) \to H^{N - d}(M)` bounded uniformly in the spectral parameters
$`z \ne 0` with $`z^{-1} \in R` and $`\|z^{-1}\| < r_{0i}` for all $`i`. -/
theorem exists_isParameterElliptic_chartSobolevExpansionResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hsymb : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖) (hd : 0 ≤ d) {N : ℕ}
    (hN : N ≠ 0) (hdN : d ≤ N) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n ℂ ℂ d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∃ (V : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ (N - d)) (C : ℝ),
        ∀ z : ℂ, z ≠ 0 →
          (∀ i, z⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)) →
          chartSobolevExtension he φ he φ P d 0 ∘L
              chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp (fun _ _ ↦ 0) N z -
            z • (chartSobolevInclusion he φ hd ∘L
              chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp (fun _ _ ↦ 0) N z) =
          1 + chartSobolevInclusion he φ (sub_nonneg.2 hdN) ∘L V z ∧ ‖V z‖ ≤ C := by
  obtain ⟨r₀, hr₀, p, hp, hpa, hest⟩ :=
    exists_isParameterElliptic_patchedRightNormalizedResolventParametrix_sub_smul_sub_le hP hsymb
      he hφ hφψ hψψ₁ hψ₁θ hc hR hN
  obtain ⟨C, hC⟩ := hest 0
  exact ⟨r₀, hr₀, p, hp, hpa, exists_chartSobolevExtension_comp_sub_smul_eq_add_of_norm_le he φ hP
    hφ hd (sub_nonneg.2 hdN) (patchedRightNormalizedResolventParametrix he φ ψ₁ θ hp N)
    (fun r hr u ↦ by have h := hC r hr u; rwa [zero_add] at h)
    fun _ hz u ↦ by
      rw [← patchedExpansionRightNormalizedResolventParametrix_zero_right]
      exact chartSobolevExpansionResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp _ N hφ hz u⟩

/-- *The resolvent parametrix of an expansion on the Sobolev scale of a compact manifold.* Let
{lean}`P` be a classical pseudodifferential operator of order $`d \ge 0`, $`\varphi_i` cutoffs in
charts $`e_i` whose readings on {lean}`M` add up to $`1`, and $`\psi_i`, $`\psi_{1i}`, $`\theta_i`
cutoffs in the same charts with $`\psi_i = 1` near the support of $`\varphi_i`, $`\psi_{1i} = 1`
near that of $`\psi_i` and $`\theta_i = 1` on that of $`\psi_{1i}`. Let $`a_i` be a symbol whose
quantization is the chart compression of {lean}`P` by $`\theta_i`, and suppose that over the support
of $`\psi_i`

$`a_i = p_i + b_{i0} + \cdots + b_i,K-2 + q_i`

with $`p_i` of order {lean}`d` parameter-elliptic on an open set $`R_i` of reciprocal parameters,
$`b_{il}` of order $`d - (l + 1)` and $`q_i` of order {lean}`d - min N K`, for some $`N, K \ge 1`.
Then the resolvent parametrices of the expansions $`G_z : H^0(M) \to H^d(M)`
({name}`TauCeti.chartSobolevExpansionResolventParametrix`) are right parametrices of $`P - z`:

$`(P - z) G_z = 1 + V(z)`

with remainders $`V(z) : H^0(M) \to H^{\min N K}(M)` bounded uniformly in all spectral parameters
$`z \ne 0` whose reciprocals lie in every $`R_i`. Unlike
{name}`TauCeti.exists_isParameterElliptic_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`,
no bound on $`z^{-1}` is required: when the $`R_i` contain the open negative real axis, this holds
for all spectral parameters $`z = -t`, $`t > 0`. -/
theorem exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (hd : 0 ≤ d) :
    ∃ (V : ℂ → chartSobolevSpace he φ 0 →L[ℂ] chartSobolevSpace he φ (min N K : ℕ)) (C : ℝ),
      ∀ z : ℂ, z ≠ 0 → (∀ i, z⁻¹ ∈ R i) →
        chartSobolevExtension he φ he φ P d 0 ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z -
          z • (chartSobolevInclusion he φ hd ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N z) =
        1 + chartSobolevInclusion he φ (Nat.cast_nonneg _) ∘L V z ∧ ‖V z‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    exists_norm_chartReading_patchedExpansionRightNormalizedResolventParametrix_sub_smul_sub_le hP
      he hφ hφψ hψψ₁ hψ₁θ ha hp b hN hK hpa 0
  exact exists_chartSobolevExtension_comp_sub_smul_eq_add_of_norm_le he φ hP hφ hd
    (Nat.cast_nonneg _) (patchedExpansionRightNormalizedResolventParametrix he φ ψ₁ θ hp b N)
    (fun r hr u ↦ by have h := hC r hr u; rwa [zero_add] at h)
    fun _ hz u ↦
      chartSobolevExpansionResolventParametrix_toChartSobolevSpace he φ ψ₁ θ hp b N hφ hz u

end Identity

/-! ### Negative powers -/

section NegativePower

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {φ ψ ψ₁ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) (hd : 0 ≤ d)

/-- *Negative powers of a positive elliptic operator from the weakly parametric parametrix.* Let
{lean}`P` be a classical pseudodifferential operator of order $`d \ge 0` on a compact manifold whose
principal symbol is positive at every nonzero covector, {lean}`μ` a finite measure with a smooth
positive density, and suppose that the realization $`A` of {lean}`P` in $`L^2(M, \mu)` with domain
$`H^d(M)` is self-adjoint, strictly positive and has compact resolvent. Let the charts and cutoffs
be as in
{name}`TauCeti.exists_isParameterElliptic_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`,
and {lean}`R` an open set of reciprocal parameters in a sector $`\operatorname{Re} r \le c \|r\|`,
$`c < 1`, containing the open negative real axis. Let $`0 < \sigma < 1`, $`s \ge 0` real, $`K \ge s`
natural and {lean}`N` with $`(s + 1) d < N`.

Then there are radii $`r_{0i} > 0`, symbols $`p_i` of order {lean}`d` agreeing near the supports of
the $`\psi_i` with the chart symbols of {lean}`P` and parameter-elliptic on {lean}`R` near $`0`, a
threshold $`T \ge 0` and a bounded operator $`S : L^2(M, \mu) \to H^{s d}(M)` such that, with $`G_z`
the resolvent parametrices on the Sobolev scale of the expansions $`p_i + 0 + 0 + \cdots`
({name}`TauCeti.chartSobolevExpansionResolventParametrix` with $`b_{il} = 0`) read in
$`L^2(M, \mu)`,

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \left(\int_{t > T} t^{-\sigma} G_{-t} \, dt + \sum_{k < K} c_k A^{-(k + 1)}\right) - S`,

$`c_k = (-1)^k T^{k + 1 - \sigma} / (k + 1 - \sigma)`. -/
theorem exists_negPow_eq_integral_Ioi_chartSobolevExpansionResolventParametrix_add_sum_sub
    (hsymb : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      0 < classicalPrincipalSymbol d P x ξ)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1)
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥)
    {c : ℝ} (hc : c < 1) {R : Opens ℂ} (hR : ∀ r ∈ R, r.re ≤ c * ‖r‖)
    (hRneg : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (s : ℝ≥0) {K : ℕ} (hsK : s ≤ K) {N : ℕ}
    (hN : (s + 1) * d < N) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ (r₀ : ι → ℝ) (_ : ∀ i, 0 < r₀ i) (p : ι → Symbol n ℂ ℂ d)
      (hp : ∀ i, (p i).IsParameterElliptic
        (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)),
      (∀ i, ∃ a : ClassicalSymbol n ℂ ℂ d,
        (∀ (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y = (e i).complexChartCompression (he i)
            (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ∀ ξ,
          (p i).coefficient (y, ξ) = a.toSymbol.coefficient (y, ξ)) ∧
      ∃ T : ℝ, 0 ≤ T ∧ ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * d),
        (chartSobolevRealization hμ he φ hφ P hd).negPow hA h σ =
          (Real.sin (Real.pi * σ) / Real.pi) • ((∫ t in Ioi T, t ^ (-(σ : ℝ)) •
            (chartSobolevToLp μ he φ hμ hφ hd ∘L
              chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp (fun _ _ ↦ 0) N (-t) ∘L
                ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) +
            ∑ k ∈ Finset.range K, ((-1) ^ k * T ^ ((k : ℝ) + 1 - σ) / ((k : ℝ) + 1 - σ)) •
              (chartSobolevRealization hμ he φ hφ P hd).negPow hA h (k + 1)) -
          chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hd) ∘L S := by
  have hPe : IsClassicalElliptic d P :=
    isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ (hsymb x ξ hξ).ne'
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  have hsd : d ≤ (s + 1) * d := le_mul_of_one_le_left hd (by linarith [s.coe_nonneg])
  have hdN : d ≤ N := (hsd.trans_lt hN).le
  have hN0 : N ≠ 0 := (Nat.cast_pos.1 (hd.trans_lt (hsd.trans_lt hN))).ne'
  obtain ⟨r₀, hr₀, p, hp, hpa, V, C, hV⟩ :=
    exists_isParameterElliptic_chartSobolevExpansionResolventParametrix_sub_smul_eq_add he φ ψ₁ θ hP
      hsymb hφ hφψ hψψ₁ hψ₁θ hc hR hd hN0 hdN
  refine ⟨r₀, hr₀, p, hp, hpa, ?_⟩
  -- Beyond `T = ∑ᵢ r₀ᵢ⁻¹` the spectral parameters `-t` have reciprocals `-t⁻¹` in every
  -- parameter set.
  set T : ℝ := ∑ i, (r₀ i)⁻¹
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hr₀ i)).le
  obtain ⟨S, hS⟩ := hPe.exists_negPow_eq_integral_Ioi_add_sum_sub_of_sub_smul_eq_add hA h hpos
    hker s hsK hσ hσ1 hT le_rfl (by linarith : d - 1 ≤ d) (by nlinarith)
    (Λ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ (R ⊓ ⟨Metric.ball 0 (r₀ i), Metric.isOpen_ball⟩ : Opens ℂ)})
    (fun t ht ↦ neg_ofReal_ne_zero_and_inv_mem_of_sum_inv_lt hr₀ hRneg ht)
    (G := chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp (fun _ _ ↦ 0) N) (V := V)
    (fun z hz ↦ (hV z hz.1 hz.2).1) (C := C) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp
      _ N hφ (by linarith : d - 1 < d))
  exact ⟨T, hT, S, hS⟩


/-- *Negative powers of a positive elliptic operator from the parametrix of an expansion.* Let
{lean}`P` be an elliptic classical pseudodifferential operator of order $`d \ge 0` on a compact
manifold, {lean}`μ` a finite measure with a smooth positive density, and suppose that the
realization $`A` of {lean}`P` in $`L^2(M, \mu)` with domain $`H^d(M)` is self-adjoint, strictly
positive and has compact resolvent. Let the charts, cutoffs and expansions
$`a_i = p_i + b_{i0} + \cdots + b_i,K-2 + q_i` of the chart symbols of {lean}`P` be as in
{name}`exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add`
in the namespace TauCeti, with each parameter set $`R_i` containing the open negative real axis.
Let $`0 < \sigma < 1` and $`s \ge 0` real with $`s d < \min(N, K)`.

Then there is a bounded operator $`S : L^2(M, \mu) \to H^{s d}(M)` such that, with $`G_z` the
resolvent parametrices of the expansions on the Sobolev scale
({name}`TauCeti.chartSobolevExpansionResolventParametrix`) read in $`L^2(M, \mu)`,

$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} G_{-t} \, dt - S`.

Unlike
{name}`TauCeti.exists_negPow_eq_integral_Ioi_chartSobolevExpansionResolventParametrix_add_sum_sub`
(for expansions without lower-order terms, parameter-elliptic only near $`r = 0`), the integral runs
over the whole half-line and no integer powers of $`A` appear. -/
theorem exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub
    (hPe : IsClassicalElliptic d P)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) {p : ι → Symbol n ℂ ℂ d}
    (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥)
    (s : ℝ≥0) (hsNK : s * d < ((min N K : ℕ) : ℝ)) {σ : ℝ≥0} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ S : Lp ℂ 2 μ →L[ℂ] chartSobolevSpace he φ (s * d),
      (chartSobolevRealization hμ he φ hφ P hd).negPow hA h σ =
        (Real.sin (Real.pi * σ) / Real.pi) • (∫ t in Ioi (0 : ℝ), t ^ (-(σ : ℝ)) •
          (chartSobolevToLp μ he φ hμ hφ hd ∘L
            chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N (-t) ∘L
              ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) -
          chartSobolevToLp μ he φ hμ hφ (mul_nonneg s.coe_nonneg hd) ∘L S := by
  have hP := hPe.mem_of_isProperlySupported (isProperlySupported_of_compactSpace P)
  obtain ⟨V, C, hV⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add he φ
      ψ₁ θ hP hφ hφψ hψψ₁ hψ₁θ ha hp b hN hK hpa hd
  exact hPe.exists_negPow_eq_integral_sub_of_sub_smul_eq_add hA h hpos hker s hσ hσ1 le_rfl
    (by linarith : d - 1 ≤ d) hsNK (Λ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i})
    (fun _ ↦ neg_ofReal_ne_zero_and_forall_inv_mem hRneg) (fun z hz ↦ (hV z hz.1 hz.2).1)
    (C := C) (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp
      b N hφ (by linarith : d - 1 < d))

/-- *The integrand of the negative powers is integrable.* Under the hypotheses of
{name}`TauCeti.exists_negPow_eq_integral_chartSobolevExpansionResolventParametrix_sub`, with
{lean}`P` only assumed classical of order {lean}`d` rather than elliptic, for $`0 < \sigma < 1` the
integrand $`t \mapsto t^{-\sigma} G_{-t}` of Balakrishnan's integral there, with $`G_z` the
resolvent parametrices of the expansions on the Sobolev scale read in $`L^2(M, \mu)`, is integrable
on $`(0, \infty)` in operator norm. So bounded operators may be moved through that integral. -/
theorem integrableOn_rpow_smul_chartSobolevExpansionResolventParametrix
    (hP : P ∈ classicalPseudodifferentialOperators d)
    (hφψ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (φ i)), ψ i y = 1)
    (hψψ₁ : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport (ψ i)), ψ₁ i y = 1)
    (hψ₁θ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), θ i y = 1) {a : ι → Symbol n ℂ ℂ d}
    (ha : ∀ i (u : 𝓢(CoordinateSpace n, ℂ)) (y : CoordinateSpace n),
      quantizeSchwartzValue (a i).coefficient u y = (e i).complexChartCompression (he i)
        (θ i) (θ i) P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) y)
    {R : ι → Opens ℂ} (hRneg : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) {p : ι → Symbol n ℂ ℂ d}
    (hp : ∀ i, (p i).IsParameterElliptic (R i))
    (b : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ))) {N K : ℕ} (hN : N ≠ 0)
    (hK : K ≠ 0) {q : ι → Symbol n ℂ ℂ (d - ((min N K : ℕ) : ℝ))}
    (hpa : ∀ i, ∀ y ∈ tsupport (ψ i), ∀ ξ, (p i).coefficient (y, ξ) +
      ∑ l ∈ Finset.range (K - 1), (b i l).coefficient (y, ξ) + (q i).coefficient (y, ξ) =
        (a i).coefficient (y, ξ))
    (hA : IsSelfAdjoint (chartSobolevRealization hμ he φ hφ P hd))
    (h : (chartSobolevRealization hμ he φ hφ P hd).HasCompactResolvent)
    (hpos : ∀ u : (chartSobolevRealization hμ he φ hφ P hd).domain,
      0 ≤ RCLike.re (inner ℂ (chartSobolevRealization hμ he φ hφ P hd u) (u : Lp ℂ 2 μ)))
    (hker : (chartSobolevRealization hμ he φ hφ P hd).ker = ⊥) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ) • (chartSobolevToLp μ he φ hμ hφ hd ∘L
      chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp b N (-t) ∘L
        ((chartSobolevSpaceZeroEquivLp μ he φ hμ hφ).symm : Lp ℂ 2 μ →L[ℂ] _))) (Ioi 0) := by
  obtain ⟨V, C, hV⟩ :=
    exists_chartSobolevExtension_comp_chartSobolevExpansionResolventParametrix_sub_smul_eq_add he φ
      ψ₁ θ hP hφ hφψ hψψ₁ hψ₁θ ha hp b hN hK hpa hd
  exact integrableOn_rpow_smul_of_sub_smul_eq_add hA h hpos hker hP hσ hσ1 le_rfl
    (by linarith : d - 1 ≤ d) (Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero hN)
      (Nat.pos_of_ne_zero hK))) (Λ := {z | z ≠ 0 ∧ ∀ i, z⁻¹ ∈ R i})
    (fun _ ↦ neg_ofReal_ne_zero_and_forall_inv_mem hRneg) (fun z hz ↦ (hV z hz.1 hz.2).1)
    (fun z hz ↦ (hV z hz.1 hz.2).2)
    (continuousOn_chartSobolevInclusion_comp_chartSobolevExpansionResolventParametrix he φ ψ₁ θ hp
      b N hφ (by linarith : d - 1 < d))

end NegativePower

end TauCeti
