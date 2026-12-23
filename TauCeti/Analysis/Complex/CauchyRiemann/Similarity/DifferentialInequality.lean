/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
import TauCeti.MeasureTheory.Function.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The similarity principle for a weak Cauchy–Riemann inequality with an $`L^p` bound

Let $`E` be a finite-dimensional complex inner product space, $`\Omega \subseteq \mathbb{C}` open
and $`p > 2`. Let $`\xi : \mathbb{C} \to E` be continuous on $`\Omega` with weak conjugate Wirtinger
derivative $`G = \bar\partial \xi` on $`\Omega` satisfying the differential inequality

$`\|\bar\partial \xi\| \le g \|\xi\|` almost everywhere on $`\Omega`,

for a function $`g` which is only locally $`L^p`. Then $`\xi` solves
$`\partial_s \xi + i \partial_t \xi + C \xi = 0` with the rank-one coefficient
$`C = -2 (\bar\partial \xi) \xi^* / \|\xi\|^2` ({name}`TauCeti.rankOneDivNormSq`), and
$`\|C\| \le 2 g`, so $`C` is locally $`L^p` and the similarity principle for $`L^p` coefficients
({name}`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn`) applies: near every point
$`\xi = \Phi \sigma` with $`\Phi` continuous and invertible and $`\sigma` holomorphic
({forward}`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn_of_norm_le`). The zeros of
$`\xi` then behave as those of a holomorphic map: unique continuation, isolated zeros and positive
orders.

This is the form in which the similarity principle applies to the kernel of a real Cauchy–Riemann
operator whose zeroth-order term is only $`L^p`: in a holomorphic chart and a complex frame of a
line bundle the operator reads $`\bar\partial + Z` with $`Z \in L^p_{\mathrm{loc}}`, and a kernel
element $`f` satisfies $`\|\bar\partial f\| = \|Z f\| \le \|Z\| \|f\|`. For a scalar
$`f : \mathbb{C} \to \mathbb{C}` the factor $`\Phi` is multiplication by a complex number
({forward}`TauCeti.exists_eventually_eq_mul_of_hasWeakConjWirtingerDerivOn_of_norm_le`), so the
zeros of $`f` have positive local indices. This extends the classical statements
{name}`TauCeti.exists_similarity_of_norm_le` and
{name}`TauCeti.exists_eventually_eq_mul_of_norm_conjWirtingerDeriv_le`, for $`C^1` maps and locally
bounded $`g`, to weak solutions and $`L^p` bounds.

## Main results

* {forward}`TauCeti.exists_similarity_of_hasWeakConjWirtingerDerivOn_of_norm_le`: the local
  factorization.
* {forward}`TauCeti.eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_norm_le_of_eqOn_zero` and
  {forward}`TauCeti.eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_norm_le_of_forall_isBigO`: unique
  continuation.
* {forward}`TauCeti.setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivOn_of_norm_le`:
  isolated zeros.
* {forward}`TauCeti.exists_analyticOrderAt_eq_of_hasWeakConjWirtingerDerivOn_of_norm_le`: positive
  orders.
* {forward}`TauCeti.exists_eventually_eq_mul_of_hasWeakConjWirtingerDerivOn_of_norm_le`: the scalar
  factorization $`f = v \sigma` with $`v` continuous and nonzero.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Theorem 2.3.5 (the Carleman similarity principle) and the proof of Theorem C.1.10.
-/

public section

open Asymptotics Complex Filter Function MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {Ω : Opens ℂ} {p : ℝ≥0∞} {ξ G : ℂ → E} {g : ℂ → ℝ}

omit [FiniteDimensional ℂ E] in
/-- The rank-one coefficient $`C = -2 G \xi^* / \|\xi\|^2` turns the inequality
$`\|G\| \le g \|\xi\|` for the weak derivative $`G = \bar\partial \xi` into the equation
$`\bar\partial \xi = \frac{1}{2} (-C \xi)`, with $`C` locally $`L^p` along with {lean}`g`. -/
private theorem exists_coeff_of_norm_le (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω)
    (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) :
    ∃ C : ℂ → E →L[ℝ] E, MemLpLoc p Ω C ∧
      HasWeakConjWirtingerDerivOn volume Ω ξ (fun z ↦ (2 : ℂ)⁻¹ • -C z (ξ z)) := by
  set C : ℂ → E →L[ℝ] E :=
    fun z ↦ ((-2 : ℂ) • rankOneDivNormSq ℂ (G z) (ξ z)).restrictScalars ℝ with hC_def
  have hCm : AEStronglyMeasurable C (volume.restrict Ω) :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℂ).continuous.comp_aestronglyMeasurable
      (by
        simpa only [Pi.smul_def] using
          (hG.locallyIntegrableOn_deriv.aestronglyMeasurable.rankOneDivNormSq (𝕜 := ℂ)
            (hξ.aestronglyMeasurable Ω.isOpen.measurableSet)).const_smul (-2 : ℂ))
  refine ⟨C, (hg.const_smul 2).of_le hCm ?_, hG.congr_ae_deriv ?_⟩
  · -- `‖C z‖ = 2 ‖G z‖ / ‖ξ z‖ ≤ 2 |g z|`
    filter_upwards [hle] with z hz
    simp only [hC_def, ContinuousLinearMap.norm_restrictScalars, norm_smul, norm_rankOneDivNormSq,
      norm_neg, Complex.norm_two, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_two]
    gcongr
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
      (hz.trans (by gcongr; exact le_abs_self _))
  · -- `½ (-C ξ) = G`, also where `ξ = 0`, since there `G = 0`
    filter_upwards [hle] with z hz
    by_cases h0 : ξ z = 0
    · rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at hz
      simp [hz, h0]
    · simp [hC_def, rankOneDivNormSq_apply_self _ h0, smul_smul]

/-- *The similarity principle for a weak differential inequality.* Let {lean}`ξ` be continuous on an
open set $`\Omega \subseteq \mathbb{C}`, with values in a finite-dimensional complex inner product
space, and have a weak conjugate Wirtinger derivative $`G = \bar\partial \xi` on {lean}`Ω` with
$`\|G\| \le g \|\xi\|` almost everywhere on {lean}`Ω`, for a function {lean}`g` locally $`L^p` on
{lean}`Ω` with $`p > 2`. Then every point $`z_0 \in \Omega` is the centre of a disc in {lean}`Ω` on
which $`\xi = \Phi \sigma`, with $`\Phi` a continuous family of invertible complex-linear maps and
$`\sigma` holomorphic. -/
theorem exists_similarity_of_hasWeakConjWirtingerDerivOn_of_norm_le (hp : 2 < p)
    (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω) (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ r, 0 < r ∧ ball z₀ r ⊆ Ω ∧ ∃ (Φ : ℂ → E →L[ℂ] E) (σ : ℂ → E),
      ContinuousOn Φ (ball z₀ r) ∧ (∀ z ∈ ball z₀ r, IsUnit (Φ z)) ∧
      DifferentiableOn ℂ σ (ball z₀ r) ∧ EqOn ξ (fun z ↦ Φ z (σ z)) (ball z₀ r) := by
  obtain ⟨C, hC, heq⟩ := exists_coeff_of_norm_le hg hξ hG hle
  exact exists_similarity_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz₀

/-- Under a weak differential inequality $`\|\bar\partial \xi\| \le g \|\xi\|` with
$`g \in L^p_{\mathrm{loc}}`, $`p > 2`, a continuous map has a similarity factorization at every
point of {lean}`Ω`. -/
theorem hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn_of_norm_le (hp : 2 < p)
    (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω) (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    HasSimilarityFactorizationAt ξ z₀ := by
  obtain ⟨C, hC, heq⟩ := exists_coeff_of_norm_le hg hξ hG hle
  exact hasSimilarityFactorizationAt_of_hasWeakConjWirtingerDerivOn hp hC hξ heq hz₀

/-- *Unique continuation under a weak differential inequality.* On a connected open set {lean}`Ω`, a
continuous map with $`\|\bar\partial \xi\| \le g \|\xi\|` almost everywhere,
$`g \in L^p_{\mathrm{loc}}`, $`p > 2`, that vanishes on a nonempty open subset of {lean}`Ω` vanishes
on {lean}`Ω`. -/
theorem eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_norm_le_of_eqOn_zero (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω)
    (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) {U : Set ℂ} (hU : IsOpen U)
    (hUne : U.Nonempty) (hUΩ : U ⊆ Ω) (h₀ : EqOn ξ 0 U) : EqOn ξ 0 Ω := by
  obtain ⟨C, hC, heq⟩ := exists_coeff_of_norm_le hg hξ hG hle
  exact eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_eqOn_zero hp hΩc hC hξ heq hU hUne hUΩ h₀

/-- *Unique continuation from a zero of infinite order under a weak differential inequality.* On a
connected open set {lean}`Ω`, a continuous map with $`\|\bar\partial \xi\| \le g \|\xi\|` almost
everywhere, $`g \in L^p_{\mathrm{loc}}`, $`p > 2`, that vanishes to infinite order at one point of
{lean}`Ω` vanishes on {lean}`Ω`. -/
theorem eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_norm_le_of_forall_isBigO (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω)
    (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    (h₀ : ∀ n : ℕ, ξ =O[𝓝 z₀] fun z ↦ (z - z₀) ^ n) : EqOn ξ 0 Ω := by
  obtain ⟨C, hC, heq⟩ := exists_coeff_of_norm_le hg hξ hG hle
  exact eqOn_zero_of_hasWeakConjWirtingerDerivOn_of_forall_isBigO hp hΩc hC hξ heq hz₀ h₀

/-- *Isolated zeros under a weak differential inequality.* On a connected open set {lean}`Ω`, the
zeros of a continuous map with $`\|\bar\partial \xi\| \le g \|\xi\|` almost everywhere,
$`g \in L^p_{\mathrm{loc}}`, $`p > 2`, which is not identically zero on {lean}`Ω`, form a discrete
subset of {lean}`Ω`. -/
theorem setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivOn_of_norm_le (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω)
    (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) (hne : ∃ z ∈ Ω, ξ z ≠ 0) :
    {z | ξ z ≠ 0} ∈ codiscreteWithin (Ω : Set ℂ) := by
  obtain ⟨C, hC, heq⟩ := exists_coeff_of_norm_le hg hξ hG hle
  exact setOf_ne_zero_mem_codiscreteWithin_of_hasWeakConjWirtingerDerivOn hp hΩc hC hξ heq hne

/-- *Positive orders of zeros under a weak differential inequality.* On a connected open set
{lean}`Ω`, let {lean}`ξ` be continuous with $`\|\bar\partial \xi\| \le g \|\xi\|` almost everywhere,
$`g \in L^p_{\mathrm{loc}}`, $`p > 2`, and not identically zero. At a zero $`z_0 \in \Omega`, every
similarity factorization $`\xi = \Phi \sigma` has $`\sigma` of the same finite positive analytic
order $`m`, and $`\|\xi z\|` is comparable to $`\|z - z_0\|^m` near {lean}`z₀`. -/
theorem exists_analyticOrderAt_eq_of_hasWeakConjWirtingerDerivOn_of_norm_le (hp : 2 < p)
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hg : MemLpLoc p Ω g) (hξ : ContinuousOn ξ Ω)
    (hG : HasWeakConjWirtingerDerivOn volume Ω ξ G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖ξ z‖) (hne : ∃ z ∈ Ω, ξ z ≠ 0) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Ω) (hξ₀ : ξ z₀ = 0) :
    ∃ m : ℕ, 0 < m ∧ (ξ =Θ[𝓝 z₀] fun z ↦ (z - z₀) ^ m) ∧
      ∀ (Φ : ℂ → E →L[ℝ] E) (σ : ℂ → E), ContinuousAt Φ z₀ → IsUnit (Φ z₀) →
        AnalyticAt ℂ σ z₀ → (∀ᶠ z in 𝓝 z₀, ξ z = Φ z (σ z)) → analyticOrderAt σ z₀ = m := by
  obtain ⟨C, hC, heq⟩ := exists_coeff_of_norm_le hg hξ hG hle
  exact exists_analyticOrderAt_eq_of_hasWeakConjWirtingerDerivOn hp hΩc hC hξ heq hne hz₀ hξ₀

/-- *Scalar similarity factorization under a weak differential inequality.* A function
$`f : \mathbb{C} \to \mathbb{C}`, continuous on an open set {lean}`Ω`, with weak conjugate Wirtinger
derivative {lean}`G` on {lean}`Ω` satisfying $`\|G\| \le g \|f\|` almost everywhere for some
$`g \in L^p_{\mathrm{loc}}`, $`p > 2`, is near every point $`z_0 \in \Omega` the product
$`v \cdot \sigma` of a function $`v` continuous and nonzero at {lean}`z₀` and a function $`\sigma`
analytic at {lean}`z₀`. The factor $`v` is a complex number, so the zeros of {lean}`f` count
positively, as those of $`\sigma` do. -/
theorem exists_eventually_eq_mul_of_hasWeakConjWirtingerDerivOn_of_norm_le (hp : 2 < p)
    {f G : ℂ → ℂ} (hg : MemLpLoc p Ω g) (hf : ContinuousOn f Ω)
    (hG : HasWeakConjWirtingerDerivOn volume Ω f G)
    (hle : ∀ᵐ z ∂volume.restrict Ω, ‖G z‖ ≤ g z * ‖f z‖) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ v σ : ℂ → ℂ, ContinuousAt v z₀ ∧ v z₀ ≠ 0 ∧ AnalyticAt ℂ σ z₀ ∧
      ∀ᶠ z in 𝓝 z₀, f z = v z * σ z := by
  obtain ⟨r, hr, -, Φ, σ, hΦ, hΦu, hσ, hfσ⟩ :=
    exists_similarity_of_hasWeakConjWirtingerDerivOn_of_norm_le hp hg hf hG hle hz₀
  have hball : ball z₀ r ∈ 𝓝 z₀ := ball_mem_nhds z₀ hr
  exact exists_eventually_eq_mul_of_eventually_eq_clm_apply (hΦ.continuousAt hball)
    (hΦu z₀ (mem_ball_self hr)) (hσ.analyticAt hball) (eventually_of_mem hball hfσ)

end TauCeti
