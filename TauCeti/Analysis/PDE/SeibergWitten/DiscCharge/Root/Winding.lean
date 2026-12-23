/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.DiscCharge.Root.Support
public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge.Winding
import scripts.DocRoles

set_option doc.verso true

/-!
# The charged cores of a slice along a pseudoholomorphic disc

Let $`(a, \alpha)` be an abelian Higgs pair on the trivial line over a finite-dimensional real space
$`E` with an almost complex structure $`J`, with $`a = i b` for a real one-form $`b`, and let
$`\sigma : \mathbb{C} \to E` be a $`J`-holomorphic disc on which $`\bar\partial_a \alpha`
({name}`TauCeti.SeibergWitten.covariantDBar`) is small. Then $`\alpha` winds positively along
$`\sigma` around every circle enclosing a zero of $`\alpha \circ \sigma` on which $`|\alpha|` is
bounded below (the lemma
{name (full := TauCeti.SeibergWitten.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le)}`exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`).
This file draws the consequence for the roots of the Newton polynomial of the slices of the cutoff
current.

*No charged core is a ghost.* Once the negative mass and the Newton variance of the normalized slice
of the cutoff current along a $`C^2` disc are small, a vacuum circle around which
$`\alpha \circ \sigma` winds positively has a root of the Newton polynomial within its radius plus
$`\varepsilon` of its centre
({name}`TauCeti.SeibergWitten.exists_forall_exists_mem_roots_dist_lt_of_windingNumber`). With the
positive winding above, a zero of $`\alpha` on a $`J`-holomorphic disc, enclosed by a vacuum circle
on which $`|\alpha|` is bounded below and with $`\bar\partial_a \alpha` small on a slightly larger
disc, therefore lies near a root of the Newton polynomial
({forward}`TauCeti.SeibergWitten.exists_forall_exists_mem_roots_dist_lt_of_norm_covariantDBar_mul_le`).
The tolerance on the slice is chosen before the field, the disc and the circle.

## Main results

* {forward}`TauCeti.SeibergWitten.exists_forall_exists_mem_roots_dist_lt_of_norm_covariantDBar_mul_le`:
  a zero of the field on a $`J`-holomorphic disc with small $`\bar\partial_a \alpha` lies near a
  root of the Newton polynomial of the slice.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Metric Set Filter MeasureTheory
open scoped Real

universe u

namespace TauCeti.SeibergWitten

/-- *A zero of the field inside a vacuum circle lies near a root of the Newton polynomial.* For
every $`\varepsilon > 0` there is $`\delta > 0` such that the following holds for every $`C^2` field
$`\alpha` with $`C^1` connection form $`b` on a finite-dimensional space $`E` with an almost complex
structure $`J`, every $`C^2` disc $`\sigma` and every $`C^1` cutoff $`\chi` vanishing near $`0`.
Suppose the normalized slice of the cutoff current along $`\sigma` on the disc of radius {lean}`R`
has mass {lean}`m`, negative mass at most $`\delta` and Newton variance at most $`\delta`. Let
$`\rho_1 < R_1` with the closed disc of radius $`\rho_1` about $`w_0` inside the disc of radius
{lean}`R`, such that on the disc $`|z - w_0| < R_1` the map $`\sigma` is $`J`-holomorphic with
$`\|b(\sigma(z))\| \, \|d\sigma\| \le B` and
$`\|\bar\partial_a \alpha(\sigma(z))\| \, \|d\sigma\| \le \eta`, and on the circle
$`|z - w_0| = \rho_1` the field is in the vacuum, $`\chi(|\alpha|^2) = 1`, with
$`|\alpha \circ \sigma| \ge \mu`. If $`8 R_1 \exp (8 R_1 B) \eta < \mu` and $`\alpha \circ \sigma`
vanishes inside the circle, then some root $`V` of the Newton polynomial has
$`|V - w_0| < \rho_1 + \varepsilon`. -/
theorem exists_forall_exists_mem_roots_dist_lt_of_norm_covariantDBar_mul_le (m : ℕ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (J : AlmostComplexStructure E) {χ : ℝ → ℝ} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ}
      {σ : ℂ → E},
      ContDiff ℝ 2 α → ContDiff ℝ 1 b → ContDiff ℝ 1 χ → χ =ᶠ[nhds 0] 0 → ContDiff ℝ 2 σ →
      (posSliceMeasure (sliceDensity χ b α σ) R).real univ -
        (negSliceMeasure (sliceDensity χ b α σ) R).real univ = m →
      (negSliceMeasure (sliceDensity χ b α σ) R).real univ ≤ δ →
      ∫ w, ‖(newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α σ) R -
        ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α σ) R) m).eval w‖ ^ 2
          ∂posSliceMeasure (sliceDensity χ b α σ) R ≤ δ →
      ∀ (w₀ : ℂ) {ρ₁ R₁ B η μ : ℝ}, ρ₁ < R₁ → closedBall w₀ ρ₁ ⊆ closedBall 0 R →
        (∀ θ, χ (normSq (α (σ (circleMap w₀ ρ₁ θ)))) = 1) →
        (∀ z ∈ ball w₀ R₁, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v)) →
        (∀ z ∈ ball w₀ R₁, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B) →
        (∀ z ∈ ball w₀ R₁, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ η) →
        (∀ z ∈ sphere w₀ ρ₁, μ ≤ ‖α (σ z)‖) → 8 * R₁ * Real.exp (8 * R₁ * B) * η < μ →
        ∀ z₀ ∈ ball w₀ ρ₁, α (σ z₀) = 0 →
        ∃ V ∈ (newtonPolynomial (fun k ↦ ∫ w, w ^ k ∂posSliceMeasure (sliceDensity χ b α σ) R -
          ∫ w, w ^ k ∂negSliceMeasure (sliceDensity χ b α σ) R) m).roots,
          dist V w₀ < ρ₁ + ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_exists_mem_roots_dist_lt_of_windingNumber m R hε
  refine ⟨δ, hδ, ?_⟩
  intro E _ _ _ J χ b α σ hα hb hχ hχ₀ hσ hmass hneg hvar w₀ ρ₁ R₁ B η μ hρR hsub hvac hJ hB hη
    hμ hsmall z₀ hz₀ hαz₀
  obtain ⟨n, hn, hwind⟩ :=
    exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le J hρR
      (hα.of_le (by norm_num)) hb hσ.contDiffOn hJ hB hη hμ hz₀ hαz₀ hsmall
  refine h hα hb hχ hχ₀ hσ hmass hneg hvar w₀ ρ₁ (dist_nonneg.trans (mem_ball.1 hz₀).le) hsub
    hvac ?_
  rw [hwind, natCast_re]
  exact_mod_cast hn

end TauCeti.SeibergWitten
