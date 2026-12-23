/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.ChartQuantization.Balakrishnan
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.NegativePower
import scripts.DocRoles

set_option doc.verso true

/-!
# Balakrishnan integrals of chart quantizations of expansion parametrices are classical

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, read through finitely many charts $`e_i` of its
maximal atlas with cutoffs $`\varphi_i`, and with Sobolev spaces $`H^s(M)`
({name}`TauCeti.chartSobolevSpace`). Seeley's construction of the negative powers $`A^{-\sigma}`,
$`0 < \sigma < 1`, of a strictly positive elliptic operator $`A` of order $`d` on $`M` integrates
parametrices of the normalized resolvent $`(1 - r A)^{-1}`, $`r = 1 / \lambda`, along the negative
real axis by Balakrishnan's formula
$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} \, t (A + t)^{-1} \, dt`.
To invert $`1 - r A` on the whole axis, each chart symbol of $`A` is expanded as
$`p_i + a_{i0} + a_{i1} + \cdots` around a leading part $`p_i` that is parameter-elliptic on a set
$`R_i` of reciprocal parameters containing the open negative real axis, with $`p_i` homogeneous of
degree $`d` and $`a_{il}` homogeneous of degree $`d - (l + 1)` above a radius $`\rho_i`. The
parametrix is then the chart quantization
$`G(r) = \sum_i \theta_i \operatorname{Op}(\psi_i B_{N,i}(r)) \varphi'_i` of the symbols
$`\psi_i B_{N,i}(r)`, where $`B_{N,i}` is the truncation to $`N` terms of the formal right
parametrix of $`1 - r (p_i + a_{i0} + a_{i1} + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`) and $`\psi_i` a
cutoff in the chart.

This file shows that the Balakrishnan integral of these parametrices is, for every $`N`, the chart
quantization of classical symbols of order $`-d \sigma` that do not depend on $`N`, up to the chart
quantization of symbols of order $`-N - d \sigma`:

$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} P \, G(-t^{-1}) \, Q \, dt = P \left(\sum_i \theta_i \operatorname{Op}(c_i) \varphi'_i - \sum_i \theta_i \operatorname{Op}(g_{N,i}) \varphi'_i\right) Q`

as a Bochner integral of operators, for fixed bounded operators $`P` and $`Q` on both sides
({forward}`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`).
The classical symbols $`c_i` vanish at the positions outside the support of $`\psi_i` and, at
nonzero frequencies of norm at least $`\rho_i`, have principal symbol $`\psi_i(x)` times the
Balakrishnan integral of the normalized resolvent $`(1 - r p_i)^{-1}`, which is
$`p_i(x, \xi)^{-\sigma}` where $`p_i(x, \xi)` is strictly positive
({name}`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`). Since
the $`c_i` serve every $`N`, the integral differs from one fixed classical operator of order
$`-d \sigma` by operators gaining any prescribed number of orders, once $`N` is large. Since the
Balakrishnan integral of the parametrices describes $`A^{-\sigma}` up to remainders of the same
kind, this is the step that compares $`A^{-\sigma}` with one fixed classical pseudodifferential
operator of order $`-d \sigma`.

In each chart this is the classicality of the Balakrishnan integrals of the truncated parametrices
cut off in the position
({name (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight)}`exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight`
in the namespace {name}`TauCeti.WeakParameterSymbol`), moved through the chart quantization by
{name}`TauCeti.WeakParameterSymbol.comp_chartSobolevQuantization_balakrishnanIntegral_comp`, which
lets the parameter sets $`R_i` differ from chart to chart. It is the counterpart for the weakly
parametric calculus, suited to operators of any order $`d`, of the description of the negative
powers of operators of Laplace type by the strongly parametric calculus
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.ClassicalPower")}`TauCeti.exists_negPow_chartSobolevRealization_eq_chartSobolevQuantization_classicalSymbol_sub`).

## Main results

* {forward}`TauCeti.exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub`:
  the Balakrishnan integral of the chart quantizations of the truncated expansion parametrices is,
  for every $`N`, the chart quantization of fixed classical symbols of order $`-d \sigma` minus that
  of symbols of order $`-N - d \sigma`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §§10–11.
* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
-/

public section

noncomputable section

open Set TopologicalSpace OpenPartialHomeomorph MeasureTheory
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

open WeakParameterSymbol

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ θ φ' ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) {R : ι → Opens ℂ} {d σ : ℝ}
  (hR : ∀ i, ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R i) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : ι → Symbol n ℂ ℂ d} (hp : ∀ i, (p i).IsParameterElliptic (R i))
  (a : ι → (l : ℕ) → Symbol n ℂ ℂ (d - ((l + 1 : ℕ) : ℝ)))

/-- *Balakrishnan integrals of chart quantizations of expansion parametrices are classical.* Let
$`e_i` be finitely many charts with cutoffs $`\theta_i`, $`\varphi'_i` and $`\psi_i`, and cutoffs
$`\varphi_i` forming a partition of unity on {lean}`M`. In each chart let $`p_i` be a symbol of
order {lean}`d`, parameter-elliptic on a set $`R_i` of reciprocal parameters containing the open
negative real axis and homogeneous of degree {lean}`d` above a radius $`\rho_i`, and $`a_{il}`
symbols homogeneous of degree $`d - (l + 1)` above $`\rho_i`. Let $`0 < \sigma < 1`, and let
$`B_{N,i}` be the truncation to $`N` terms of the formal right parametrix of
$`1 - r (p_i + a_{i0} + a_{i1} + \cdots)`
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`).

Then there are classical symbols $`c_i` of order $`-d \sigma`, vanishing at the positions outside
the support of $`\psi_i`, whose principal symbol at nonzero frequencies of norm at least $`\rho_i`
is $`\psi_i(x)` times the Balakrishnan integral of the normalized resolvent of $`p_i`, such that for
every $`N` there are symbols $`g_{N,i}` of order $`-N - d \sigma`, vanishing at the positions
outside the support of $`\psi_i`, with the following property. For every $`m' > 0` with
$`-d \le m'`, every Sobolev order $`s` and all bounded operators $`P : H^{s - m'}(M) \to G` and
$`Q : G' \to H^s(M)`,

$`\frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma - 1} P \operatorname{Op}(\psi B_N(-t^{-1})) Q \, dt = P (\operatorname{Op}(c) - \operatorname{Op}(g_N)) Q`.

Here $`\operatorname{Op}` is the chart quantization through $`\theta_i` and $`\varphi'_i`
({name}`TauCeti.chartSobolevQuantization`):
$`\operatorname{Op}(\psi B_n(-t^{-1})) : H^s(M) \to H^{s - m'}(M)`, while
$`\operatorname{Op}(c) : H^s(M) \to H^{s + d \sigma}(M)` and
$`\operatorname{Op}(g_n) : H^s(M) \to H^{s + N + d \sigma}(M)` are followed by the inclusions into
$`H^{s - m'}(M)`. The integral is a Bochner integral of operators $`G' \to G`. -/
theorem exists_classicalSymbol_forall_integral_comp_chartSobolevQuantization_comp_eq_sub
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1) {ρ : ι → ℝ}
    (hpd : ∀ i, (p i).IsHomogeneousAbove d (ρ i))
    (had : ∀ i l, (a i l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) (ρ i)) :
    ∃ (c : ι → ClassicalSymbol n ℂ ℂ (0 - d * σ))
      (hc : ∀ i, (c i).toSymbol.HasCompactSpatialSupport),
      (∀ i x ξ, ρ i ≤ ‖ξ‖ → ξ ≠ 0 → (c i).principal.coefficient (x, ξ) = ψ i x •
        (balakrishnanIntegral (hR i) hσ0 hσ1
          (hasParameterDecay_normalizedResolvent (hp i))).coefficient (x, ξ)) ∧
      (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0) ∧
      ∀ N : ℕ, ∃ (g : ι → Symbol n ℂ ℂ (-N - d * σ)) (hg : ∀ i, (g i).HasCompactSpatialSupport),
        (∀ i, ∀ x ∉ tsupport (ψ i), ∀ ξ, (g i).coefficient (x, ξ) = 0) ∧
        ∀ {m' : ℝ} (hm' : 0 < m') (hmd : -d ≤ m') (s : ℝ)
          {G G' : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
          [NormedAddCommGroup G'] [NormedSpace ℂ G']
          (P : chartSobolevSpace he φ (s - m') →L[ℂ] G) (Q : G' →L[ℂ] chartSobolevSpace he φ s),
          (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) •
            (P ∘L chartSobolevQuantization he φ θ φ'
              (fun i ↦ Symbol.inclusion (by linarith : (0 + 0 : ℝ) ≤ m')
                (((ofSymbol (Symbol.ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ)
                  ((ψ i).contDiff.smul contDiff_const))).comp
                    (expansionRightNormalizedResolventParametrix (p i) (hp i) (a i) N)).eval
                      (-(t : ℂ)⁻¹)))
              (fun i ↦ (hasCompactSpatialSupport_eval_ofSymbol_ofSpatial_comp (ψ i).contDiff
                (ψ i).hasCompactSupport _ _).inclusion (by linarith)) s ∘L Q) =
          P ∘L (chartSobolevInclusion he φ (by nlinarith : s - m' ≤ s - (0 - d * σ)) ∘L
              chartSobolevQuantization he φ θ φ' (fun i ↦ (c i).toSymbol) hc s -
            chartSobolevInclusion he φ
                (by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)] : s - m' ≤ s - (-N - d * σ)) ∘L
              chartSobolevQuantization he φ θ φ' g hg s) ∘L Q := by
  -- In each chart, the classical symbol `cᵢ` of the Balakrishnan integral, independent of `N`.
  choose c hprin hc0 hcg using fun i ↦
    exists_classicalSymbol_forall_balakrishnanIntegral_ofSpatial_comp_eq_sub_expansionRight
      (hR i) hσ0 hσ1 (hp i) (a := a i) (hpd i) (had i) (ψ i).contDiff
  -- Symbols vanishing outside the support of `ψᵢ` have compact spatial support.
  have hK {k : ℝ} (i : ι) {b : Symbol n ℂ ℂ k}
      (hb : ∀ x ∉ tsupport (ψ i), ∀ ξ, b.coefficient (x, ξ) = 0) : b.HasCompactSpatialSupport :=
    Symbol.hasCompactSpatialSupport_iff.2 ⟨_, (ψ i).hasCompactSupport.isCompact, hb⟩
  have hc0' (i : ι) : ∀ x ∉ tsupport (ψ i), ∀ ξ, (c i).toSymbol.coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ hc0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨c, fun i ↦ hK i (hc0' i), hprin, hc0', fun N ↦ ?_⟩
  choose g hg0 hcoef using fun i ↦ hcg i N
  have hg0' (i : ι) : ∀ x ∉ tsupport (ψ i), ∀ ξ, (g i).coefficient (x, ξ) = 0 :=
    fun x hx ξ ↦ hg0 i x (image_eq_zero_of_notMem_tsupport hx) ξ
  refine ⟨g, fun i ↦ hK i (hg0' i), hg0', fun {m'} hm' hmd s G G' _ _ _ _ _ P Q ↦ ?_⟩
  have hcm : 0 - d * σ ≤ m' := by nlinarith
  have hgm : -N - d * σ ≤ m' := by nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  -- On the right, the quantizations of `cᵢ` and `gₙ,ᵢ` followed by the inclusions are those of
  -- the symbols viewed with order `m'`, and their difference is that of `cᵢ - gₙ,ᵢ`.
  have hcg' (i : ι) : (Symbol.inclusion hcm (c i).toSymbol -
      Symbol.inclusion hgm (g i)).HasCompactSpatialSupport :=
    ((hK i (hc0' i)).inclusion hcm).sub ((hK i (hg0' i)).inclusion hgm)
  rw [chartSobolevInclusion_comp_chartSobolevQuantization he θ φ' hφ hcm _ _
      fun i ↦ (hK i (hc0' i)).inclusion hcm,
    chartSobolevInclusion_comp_chartSobolevQuantization he θ φ' hφ hgm _ _
      fun i ↦ (hK i (hg0' i)).inclusion hgm,
    ← chartSobolevQuantization_sub he φ θ φ' _ _ _ _ hcg' s]
  -- The symbols `ψᵢ Bₙ,ᵢ` vanish outside the compact supports of the `ψᵢ`, and decay in the
  -- parameter.
  let K : ι → Compacts (CoordinateSpace n) := fun i ↦
    ⟨tsupport (ψ i), (ψ i).hasCompactSupport.isCompact⟩
  have hBK (i : ι) : ∀ x ∉ K i, ∀ ξ r, ((ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const))).comp
        (expansionRightNormalizedResolventParametrix (p i) (hp i) (a i) N)).coefficient
          (x, ξ) r = 0 := fun x hx ξ r ↦
    coefficient_ofSymbol_ofSpatial_comp_eq_zero_of_notMem_tsupport (ψ i).contDiff _ hx ξ r
  have hdecay (i : ι) := HasParameterDecay.comp_right (ofSymbol (Symbol.ofSpatial
      (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ ℂ) ((ψ i).contDiff.smul contDiff_const)))
    (hasParameterDecay_expansionRightNormalizedResolventParametrix (hp := hp i) (a := a i) N)
  have hm0 : (0 + 0 : ℝ) < m' := by linarith
  have hmd0 : (0 + 0 : ℝ) - d ≤ m' := by linarith
  -- Move the integral through the chart quantization.
  refine (comp_chartSobolevQuantization_balakrishnanIntegral_comp he φ θ φ' hR hσ0 hσ1 hdecay
    hm0 hmd0 K hBK s P Q).symm.trans ?_
  -- In each chart, the Balakrishnan integral of `ψᵢ Bₙ,ᵢ` is `cᵢ - gₙ,ᵢ`.
  congr 3
  exact funext fun i ↦ Symbol.ext (funext fun q ↦ by
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_sub, Pi.sub_apply, hcoef i])

end TauCeti
