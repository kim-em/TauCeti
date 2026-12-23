/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Limit
public import TauCeti.Analysis.PDE.SeibergWitten.ZeroSet.Defect.Limit
import TauCeti.MeasureTheory.Function.VagueCompactness
import TauCeti.Order.CompleteLattice.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero sets, framed charges, cutoff currents and defect measures along one subsequence

Consider solutions of the Seiberg–Witten equations at parameters $`r k \to \infty`, written in a
flat chart $`E` of dimension four with an additive Haar measure $`\mu`: a connection $`a = i b k`,
the section $`\alpha k` and the off-diagonal component $`\beta k` of the normalized spinor. Taubes's
passage from these solutions to pseudoholomorphic curves takes, along a single subsequence, the
limits of four objects attached to them:

* the zero sets $`(\alpha k)^{-1}(0)`, in the sense of Kuratowski
  ({name}`TauCeti.IsKuratowskiLimit`), with limit a closed set $`Z`;
* the cutoff currents $`\Theta k = i F_{b k} + d(\chi(|\alpha k|^2) \tau k)`
  ({name}`TauCeti.SeibergWitten.cutoffCurrent`), as distributions;
* the framed charges of discs, which then form a zero-charge limit with support $`Z`
  ({name}`TauCeti.IsZeroChargeLimit`);
* the defect measures $`(r k / 4) |1 - |\alpha k|^2 - |\beta k|^2| \mu`
  ({name}`TauCeti.SeibergWitten.defectMeasure`), vaguely, with limit $`\nu`, which has quadratic
  lower density at the points of $`Z`, so that $`Z` has locally finite two-dimensional Hausdorff
  measure.

This file extracts that subsequence
({forward}`TauCeti.SeibergWitten.exists_strictMono_isZeroChargeLimit_and_tendsto_integral_defectMeasure`).
Unlike {name}`TauCeti.SeibergWitten.exists_strictMono_isKuratowskiLimit_and_isZeroChargeLimit`,
which assumes that the currents converge along the whole sequence, it derives their convergence
along the subsequence from a bound on the integrals $`\int_K \|\Theta k\|` over compact sets $`K`,
independent of $`k`, by vague compactness
({name}`TauCeti.exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top`). For solutions of the
large-parameter equations such a bound is Taubes's $`r`-independent mass bound for the cutoff
current
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.CurrentMass")}`TauCeti.SeibergWitten.integral_norm_le_of_inner_ιMulti_eq`).
The other inputs are those of the two limit theorems combined here: Taubes's off-zero bound on the
vacuum defect, which puts the complement of $`Z` eventually in the vacuum region, and the mass
bounds, coarse bounds and monotonicity of the defect energy, which give the density of $`\nu`
(namespace TauCeti.SeibergWitten,
{name (full := TauCeti.SeibergWitten.exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall)}`exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall`).

## Main results

* {forward}`TauCeti.SeibergWitten.exists_strictMono_isZeroChargeLimit_and_tendsto_integral_defectMeasure`:
  along one subsequence the zero sets converge to $`Z`, the framing sections form a zero-charge
  limit with support $`Z`, the cutoff currents converge as distributions, and the defect measures
  converge vaguely to a locally finite measure with quadratic lower density on $`Z`.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Lemma 5.2, Proposition 5.6 and Lemma 6.2.
-/

public section

open Complex Filter Set MeasureTheory Metric Module
open scoped Topology ENNReal CompactlySupported

namespace TauCeti.SeibergWitten

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {χ : ℝ → ℝ}

/-- *The physical limits along one subsequence.* Let {lean}`E` be a flat chart of dimension four
with an additive Haar measure {lean}`μ`, and let $`(b k, \alpha k, \beta k)` be fields at parameters
$`r k \to \infty`, with $`\alpha k` of class $`C^2`, $`b k` of class $`C^1`, and cutoff currents
$`\Theta k` built with a $`C^1` cutoff {lean}`χ` vanishing near $`0` and equal to one above
$`\sigma < 1`. Suppose that:

* for $`h k \to 0^+`, Taubes's off-zero bound
  $`\max(1 - |\alpha k|^2, 0) \le (C / r k) \max(1 - |\alpha k|^2, 0) + C / r k + C \exp(-c R / h k)`
  eventually holds at every point where $`|\alpha k|^2 \le \sigma`, for every radius
  $`R \ge c_0 h k` of a ball about that point missing the zeros of $`\alpha k`;
* the integrals $`\int_K \|\Theta k\| \, d\mu` over each compact set $`K` are bounded independently
  of $`k`;
* the defect measures $`\mu_k = (r k / 4) |1 - |\alpha k|^2 - |\beta k|^2| \mu` of each compact set
  are bounded independently of $`k`;
* every point has a neighbourhood $`U` and constants $`C, C', C_1, K \ge 0`, $`c_0, \sigma_0 > 0`
  such that eventually, on $`U`, the coarse bounds $`|\alpha|^2 \le 1 + C / r`,
  $`|\beta|^2 \le (C / r) w_+ + C / r^2` and $`|\nabla_a \alpha|^2 \le C r w_+ + C` hold, with
  $`w_+ = \max(1 - |\alpha|^2, 0)`, and at every zero $`y \in U` of $`\alpha k` the defect energy
  $`E(\sigma) = \mu_k(\operatorname{closedBall}(y, \sigma))` satisfies Taubes's differential
  inequality
  $`E(\sigma) \le (\sigma / 2) (1 + C' \sigma) (1 + C_1 (r k)^{-1/2}) E'(\sigma) + K \sigma^4` at
  almost every $`\sigma \in (c_0 (r k)^{-1/2}, \sigma_0)`.

Then there are a subsequence $`\varphi`, a set $`Z` and a locally finite measure $`\nu` such that
along $`\varphi` the zero sets of $`\alpha k` converge to $`Z` in the sense of Kuratowski, the
framing sections $`\alpha k` form a zero-charge limit with support $`Z`, the integrals
$`\int g \cdot \Theta k \, d\mu` converge for every continuous compactly supported $`g`, and the
defect measures converge vaguely to $`\nu`; every point has a neighbourhood $`V` and constants
$`c, \rho_0 > 0` with $`\nu(\operatorname{closedBall}(y, \rho)) \ge c(\rho^2)` for $`y \in Z \cap V`
and $`0 < \rho \le \rho_0`; and $`Z` has locally finite two-dimensional Hausdorff measure. -/
theorem exists_strictMono_isZeroChargeLimit_and_tendsto_integral_defectMeasure
    (hE : finrank ℝ E = 4) {μ : Measure E} [μ.IsAddHaarMeasure] {α : ℕ → C(E, ℂ)}
    {b : ℕ → E → E [⋀^Fin 1]→L[ℝ] ℝ} {β : ℕ → E → F} {r h : ℕ → ℝ}
    (hα : ∀ k, ContDiff ℝ 2 (α k)) (hb : ∀ k, ContDiff ℝ 1 (b k)) (hχ : ContDiff ℝ 1 χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {σ : ℝ} (hσ : σ < 1) (hχσ : EqOn χ 1 (Ioi σ)) (C c c₀ : ℝ)
    (hc : 0 < c) (hr : Tendsto r atTop atTop) (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ᶠ k in atTop, 0 < h k)
    (hbound : ∀ᶠ k in atTop, ∀ x, normSq (α k x) ≤ σ → ∀ R, c₀ * h k ≤ R →
      (∀ z ∈ α k ⁻¹' {0}, R ≤ dist x z) → max (1 - normSq (α k x)) 0 ≤
        C / r k * max (1 - normSq (α k x)) 0 + C / r k + C * Real.exp (-(c * R / h k)))
    (hcurrent : ∀ K, IsCompact K → ⨆ k, ∫⁻ y in K, ‖cutoffCurrent χ (b k) (α k) y‖ₑ ∂μ ≠ ∞)
    (hmass : ∀ K, IsCompact K → ⨆ k, defectMeasure μ (r k) (α k) (β k) K ≠ ∞)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∃ C C' C₁ K c₀ σ₀ : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ 0 ≤ C₁ ∧ 0 ≤ K ∧
      0 < c₀ ∧ 0 < σ₀ ∧ ∀ᶠ k in atTop,
        (∀ y ∈ U, ‖α k y‖ ^ 2 ≤ 1 + C / r k ∧
          ‖β k y‖ ^ 2 ≤ C / r k * max (1 - ‖α k y‖ ^ 2) 0 + C / r k ^ 2 ∧
          ‖covariantDeriv (b k) (α k) y‖ ^ 2 ≤ C * r k * max (1 - ‖α k y‖ ^ 2) 0 + C) ∧
        ∀ y ∈ α k ⁻¹' {0} ∩ U, ∀ᵐ σ, σ ∈ Ioo (c₀ / √(r k)) σ₀ →
          (defectMeasure μ (r k) (α k) (β k) (closedBall y σ)).toReal ≤
            σ / 2 * (1 + C' * σ) * (1 + C₁ / √(r k)) *
              deriv (fun σ ↦ (defectMeasure μ (r k) (α k) (β k) (closedBall y σ)).toReal) σ +
                K * σ ^ 4) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Set E, ∃ ν : Measure E,
      IsKuratowskiLimit atTop (fun k ↦ α (φ k) ⁻¹' {0}) Z ∧ IsZeroChargeLimit atTop (α ∘ φ) Z ∧
      (∀ g : C_c(E, ℝ), ∃ Θ : E [⋀^Fin 2]→L[ℝ] ℝ,
        Tendsto (fun k ↦ ∫ y, g y • cutoffCurrent χ (b (φ k)) (α (φ k)) y ∂μ) atTop (𝓝 Θ)) ∧
      IsLocallyFiniteMeasure ν ∧
      (∀ g : C_c(E, ℝ),
        Tendsto (fun k ↦ ∫ y, g y ∂defectMeasure μ (r (φ k)) (α (φ k)) (β (φ k))) atTop
          (𝓝 (∫ y, g y ∂ν))) ∧
      (∀ x, ∃ V ∈ 𝓝 x, ∃ c > 0, ∃ ρ₀ > 0, ∀ y ∈ Z ∩ V, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        ENNReal.ofReal (c * ρ ^ 2) ≤ ν (closedBall y ρ)) ∧
      IsLocallyFiniteMeasure (μH[2].restrict Z) := by
  have hΘc (k : ℕ) : Continuous (cutoffCurrent χ (b k) (α k)) :=
    continuous_cutoffCurrent (hα k) (hb k) hχ hχ₀
  -- The zero sets converge along a subsequence `φ₁`.
  obtain ⟨φ₁, hφ₁, Z, hZ⟩ := exists_strictMono_isKuratowskiLimit fun k ↦ α k ⁻¹' {0}
  have hφ₁t := hφ₁.tendsto_atTop
  -- Along a further subsequence `φ₂`, the defect measures converge.
  obtain ⟨φ₂, hφ₂, ν, hν, hνlim, hνZ, hH⟩ :=
    exists_strictMono_tendsto_integral_defectMeasure_and_le_measure_closedBall hE (μ := μ)
      (α := fun k ↦ α (φ₁ k)) (b := b ∘ φ₁) (β := β ∘ φ₁) (r := r ∘ φ₁) (hr.comp hφ₁t) hZ
      (fun K hK ↦ iSup_comp_ne_top (hmass K hK) φ₁)
      fun x ↦ by
        obtain ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀, hev⟩ := hlocal x
        exact ⟨U, hU, C, C', C₁, K, c₀, σ₀, hC, hC', hC₁, hK, hc₀, hσ₀,
          (hφ₁t.eventually hev).mono fun k hk ↦ ⟨fun y hy ↦
            ⟨((hα (φ₁ k)).differentiable (by norm_num)).differentiableAt, hk.1 y hy⟩, hk.2⟩⟩
  -- Along a further subsequence `φ₃`, the cutoff currents converge.
  obtain ⟨φ₃, hφ₃, hΘ⟩ := exists_subseq_tendsto_integral_smul_of_iSup_lintegral_ne_top (μ := μ)
    (f := fun k ↦ cutoffCurrent χ (b (φ₁ (φ₂ k))) (α (φ₁ (φ₂ k))))
    (fun k ↦ (hΘc _).aestronglyMeasurable) fun K hK ↦ iSup_comp_ne_top (hcurrent K hK) (φ₁ ∘ φ₂)
  have hφ₂₃ := (hφ₂.comp hφ₃).tendsto_atTop
  have hφt := (hφ₁.comp (hφ₂.comp hφ₃)).tendsto_atTop
  refine ⟨φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), Z, ν, hZ.comp hφ₂₃, ?_, hΘ, hν,
    fun g ↦ (hνlim g).comp hφ₃.tendsto_atTop, hνZ, hH⟩
  -- The framed charges converge, since the currents converge along the subsequence.
  refine isZeroChargeLimit_of_isKuratowskiLimit (μ := μ) (b := b ∘ φ₁ ∘ φ₂ ∘ φ₃)
    (fun k ↦ hα _) (fun k ↦ hb _) hχ hχ₀ hσ hχσ C c c₀ hc (hr.comp hφt) (hh.comp hφt)
    (hφt.eventually hh₀) (hZ.comp hφ₂₃) (hφt.eventually hbound) fun ψ hψ hψc m ↦ ?_
  obtain ⟨Θ, hΘψ⟩ := hΘ ⟨⟨ψ, hψ.continuous⟩, hψc⟩
  refine ⟨Θ m, (((ContinuousAlternatingMap.apply ℝ E ℝ m).continuous.tendsto Θ).comp
    hΘψ).congr fun k ↦ ?_⟩
  -- Evaluation at `m` commutes with the integral.
  have hint : Integrable (fun y ↦ ψ y • cutoffCurrent χ (b (φ₁ (φ₂ (φ₃ k))))
      (α (φ₁ (φ₂ (φ₃ k)))) y) μ :=
    (hψ.continuous.smul (hΘc _)).integrable_of_hasCompactSupport hψc.smul_right
  have :=
    (ContinuousLinearMap.integral_comp_comm (ContinuousAlternatingMap.apply ℝ E ℝ m) hint).symm
  simp only [ContinuousAlternatingMap.apply_apply, _root_.smul_apply,
    smul_eq_mul] at this
  exact this

end TauCeti.SeibergWitten
