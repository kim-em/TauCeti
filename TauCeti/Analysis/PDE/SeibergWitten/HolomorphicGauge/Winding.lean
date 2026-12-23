/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Similarity.Winding
public import TauCeti.Analysis.PDE.SeibergWitten.HolomorphicGauge
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Winding of the field along pseudoholomorphic discs

Let $`(a, \alpha)` be an abelian Higgs pair on the trivial line over a finite-dimensional real space
$`E` with an almost complex structure $`J`, with $`a = i b` for a real one-form $`b`, and let
$`\sigma : \mathbb{C} \to E` be a $`J`-holomorphic disc. In Taubes's analysis of the large-parameter
Seiberg–Witten equations near a pseudoholomorphic curve, $`\sigma` is a dilated normal disc of the
curve and $`\partial\operatorname{bar}_a \alpha` ({name}`TauCeti.SeibergWitten.covariantDBar`) is
small at the scale of the zeros of $`\alpha`. This file shows that $`\alpha` then winds positively
along $`\sigma` around every circle enclosing a zero of $`\alpha \circ \sigma` on which $`|\alpha|`
is bounded below.

*The scalar equation along the disc.* Along $`\sigma` the section $`f = \alpha \circ \sigma` solves
$`\partial\operatorname{bar}(f) = \partial\operatorname{bar}_a \alpha(\sigma') - c f`, where $`c` is
the $`(0,1)` part of the pulled-back connection form $`\sigma^* b`
({name}`TauCeti.SeibergWitten.conjWirtingerDeriv_comp_apply_eq_covariantDBar_sub`). So $`f` nearly
solves the scalar Cauchy–Riemann equation $`\partial\operatorname{bar}(f) = a(f)` with $`a = -c`:

$`\|\partial\operatorname{bar}(f) - a f\| \le \|\partial\operatorname{bar}_a \alpha\| \, \|d\sigma\|`,
$`\|a\| \le \|b\| \, \|d\sigma\|`

({name}`TauCeti.SeibergWitten.norm_connectionZeroOneForm_apply_le`).

*Positive winding.* If on the disc $`|z - c_0| < R` these products are bounded by $`\varepsilon` and
$`B`, and $`|\alpha \circ \sigma| \ge m` on the circle $`|z - c_0| = \rho`, $`\rho < R`, then once
$`4 R \exp (8 R B) \varepsilon < m` the winding number of $`\alpha \circ \sigma` along the circle is
a natural number
({forward}`TauCeti.SeibergWitten.exists_nat_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`),
and once $`8 R \exp (8 R B) \varepsilon < m` and $`\alpha \circ \sigma` vanishes inside the circle
it is positive (TauCeti.SeibergWitten.
{forward (full := TauCeti.SeibergWitten.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le)}`exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`).
These are the winding theorems for nearly holomorphic functions
({name}`TauCeti.exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`,
{name}`TauCeti.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le`)
applied to $`f`. Only the defect $`\varepsilon` has to be small: the connection enters through $`B`,
which is of size one at the scale of the zeros.

## Main results

* TauCeti.SeibergWitten.
  {forward (full := TauCeti.SeibergWitten.exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le)}`exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le`:
  a section with small $`\partial\operatorname{bar}_a \alpha` winds positively along a
  $`J`-holomorphic disc around its zeros.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* I. N. Vekua, _Generalized Analytic Functions_, Pergamon, 1962, Chapter III.
-/

public section

noncomputable section

open ContinuousAlternatingMap Complex Metric Set
open scoped Real

namespace TauCeti.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (J : AlmostComplexStructure E) {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ} {σ : ℂ → E}

/-- The inputs of the winding theorems for $`f = \alpha \circ \sigma` with coefficient $`a = -c`,
where {lean}`c` is the $`(0,1)` part of the pulled-back connection form: $`f` and $`a` are $`C^1` on
the disc, $`\|a\| \le B` and $`\|\partial\operatorname{bar}(f) - a f\| \le \varepsilon` there. -/
private lemma winding_inputs {c : ℂ} {R B ε : ℝ} (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hσ : ContDiffOn ℝ 2 σ (ball c R))
    (hJ : ∀ z ∈ ball c R, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v))
    (hB : ∀ z ∈ ball c R, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ ε) :
    let a := fun z ↦
      -connectionZeroOneForm (fun w ↦ (b (σ w)).compContinuousLinearMap (fderiv ℝ σ w)) z 1
    ContDiffOn ℝ 1 (α ∘ σ) (ball c R) ∧ ContDiffOn ℝ 1 a (ball c R) ∧
      (∀ z ∈ ball c R, ‖a z‖ ≤ B) ∧
      ∀ z ∈ ball c R, ‖conjWirtingerDeriv (α ∘ σ) z 1 - a z * (α ∘ σ) z‖ ≤ ε := by
  intro a
  have hσ₁ : ContDiffOn ℝ 1 σ (ball c R) := hσ.of_le (by norm_num)
  have hσd {z : ℂ} (hz : z ∈ ball c R) : DifferentiableAt ℝ σ z :=
    (hσ₁.differentiableOn one_ne_zero z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  -- The pulled-back connection form `σ^* b` is `C¹`.
  have hpull : ContDiffOn ℝ 1
      (fun w ↦ (b (σ w)).compContinuousLinearMap (fderiv ℝ σ w)) (ball c R) := fun z hz ↦
    ((hσ.contDiffAt (isOpen_ball.mem_nhds hz)).differentialForm_pullback
      hb.contDiffAt).contDiffWithinAt
  refine ⟨hα.comp_contDiffOn hσ₁, (contDiffOn_connectionZeroOneForm_apply hpull 1).neg,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · calc ‖a z‖ ≤ ‖(b (σ z)).compContinuousLinearMap (fderiv ℝ σ z)‖ * ‖(1 : ℂ)‖ := by
          rw [norm_neg]
          exact norm_connectionZeroOneForm_apply_le _ z 1
      _ ≤ ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ := by
          simpa using norm_compContinuousLinearMap_le (b (σ z)) (fderiv ℝ σ z)
      _ ≤ B := hB z hz
  · rw [conjWirtingerDeriv_comp_apply_eq_covariantDBar_sub J b (hα.differentiable one_ne_zero _)
      (hσd hz) (hJ z hz)]
    simp only [a, Function.comp_apply, neg_mul, sub_neg_eq_add, sub_add_cancel]
    calc ‖covariantDBar J b α (σ z) (fderiv ℝ σ z 1)‖
        ≤ ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z 1‖ := (covariantDBar J b α (σ z)).le_opNorm _
      _ ≤ ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ := by
          gcongr
          simpa using (fderiv ℝ σ z).le_opNorm 1
      _ ≤ ε := hε z hz

/-- *A section with small $`\partial\operatorname{bar}_a \alpha` winds nonnegatively along a
{lean}`J`-holomorphic disc.* Let {lean}`σ` be $`C^2` and {lean}`J`-holomorphic on the disc
$`|z - c| < R`, and suppose that there $`\|b(\sigma(z))\| \, \|d\sigma\| \le B` and
$`\|\partial\operatorname{bar}_a \alpha(\sigma(z))\| \, \|d\sigma\| \le \varepsilon`. If
$`|\alpha \circ \sigma| \ge m` on the circle $`|z - c| = \rho`, $`\rho < R`, and
$`4 R \exp (8 R B) \varepsilon < m`, then the winding number of $`\alpha \circ \sigma` along the
circle is a natural number. -/
theorem exists_nat_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le {c : ℂ}
    {ρ R B ε m : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hσ : ContDiffOn ℝ 2 σ (ball c R))
    (hJ : ∀ z ∈ ball c R, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v))
    (hB : ∀ z ∈ ball c R, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖α (σ z)‖) (hsmall : 4 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, Contour.windingNumber (α ∘ σ ∘ circleMap c ρ) (-π) π 0 = n := by
  obtain ⟨hf, ha, haB, hfε⟩ := winding_inputs J hα hb hσ hJ hB hε
  exact exists_nat_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le hρ hρR
    hf ha haB hfε hm hsmall

/-- *A section with small $`\partial\operatorname{bar}_a \alpha` winds positively along a
{lean}`J`-holomorphic disc around its zeros.* Let {lean}`σ` be $`C^2` and {lean}`J`-holomorphic on
the disc $`|z - c| < R`, and suppose that there $`\|b(\sigma(z))\| \, \|d\sigma\| \le B` and
$`\|\partial\operatorname{bar}_a \alpha(\sigma(z))\| \, \|d\sigma\| \le \varepsilon`. If
$`|\alpha \circ \sigma| \ge m` on the circle $`|z - c| = \rho`, $`\rho < R`, $`\alpha \circ \sigma`
vanishes at a point inside the circle, and $`8 R \exp (8 R B) \varepsilon < m`, then the winding
number of $`\alpha \circ \sigma` along the circle is a positive natural number. -/
theorem exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_covariantDBar_mul_le {c z₀ : ℂ}
    {ρ R B ε m : ℝ} (hρR : ρ < R) (hα : ContDiff ℝ 1 α) (hb : ContDiff ℝ 1 b)
    (hσ : ContDiffOn ℝ 2 σ (ball c R))
    (hJ : ∀ z ∈ ball c R, ∀ v, fderiv ℝ σ z (I • v) = J (fderiv ℝ σ z v))
    (hB : ∀ z ∈ ball c R, ‖b (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ B)
    (hε : ∀ z ∈ ball c R, ‖covariantDBar J b α (σ z)‖ * ‖fderiv ℝ σ z‖ ≤ ε)
    (hm : ∀ z ∈ sphere c ρ, m ≤ ‖α (σ z)‖) (hz₀ : z₀ ∈ ball c ρ) (hαz₀ : α (σ z₀) = 0)
    (hsmall : 8 * R * Real.exp (8 * R * B) * ε < m) :
    ∃ n : ℕ, 0 < n ∧ Contour.windingNumber (α ∘ σ ∘ circleMap c ρ) (-π) π 0 = n := by
  obtain ⟨hf, ha, haB, hfε⟩ := winding_inputs J hα hb hσ hJ hB hε
  exact exists_nat_pos_windingNumber_comp_circleMap_eq_of_norm_conjWirtingerDeriv_sub_mul_le hρR
    hf ha haB hfε hm hz₀ hαz₀ hsmall

end TauCeti.SeibergWitten
