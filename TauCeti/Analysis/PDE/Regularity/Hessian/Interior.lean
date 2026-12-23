/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Localization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.SpecificLimits.Absorption
import TauCeti.Analysis.Sobolev.Wkp.Interpolation
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# The interior Calderón–Zygmund estimate on balls

Let $`1 < p < \infty`. This file proves the interior $`W^{2,p}` estimate on a ball for strong
solutions of a non-divergence-form equation
$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` whose principal
coefficients have small oscillation and whose lower-order coefficients are bounded
({forward}`TauCeti.PDE.exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq`).
There are $`C` and $`\delta > 0`, depending only on $`n` and $`p`, with the following property. Let
$`A` be a matrix with $`\lambda \|\xi\|^2 \le \xi^T A \xi` and $`0 < \lambda`, write $`B_{\rho}` for
the ball $`B(x_0, \rho)`, and let $`B_R \subseteq \Omega`. If
$`|a_{ij} - A_{ij}| \le \delta \lambda`, $`|a_{ij}| \le \Lambda`, $`\|b\| \le \beta` and
$`|c| \le \gamma` almost everywhere on $`B_R`, then every $`u \in W^{2,p}(\Omega)` solving the
equation almost everywhere on $`B_R` satisfies, for $`r < R`,

$`(R - r)^2 \|D^2u\|_{L^p(B_r)} \le C \left((R^2 / \lambda) \|f\|_{L^p(B_R)} + (1 + (\Lambda + \beta R + \gamma R^2) / \lambda)^2 \|u\|_{L^p(B_R)}\right)`.

In contrast to the localized estimate
{name}`TauCeti.PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le`, the
right side involves only $`f` and $`u`, not the gradient of $`u`, even when $`b \ne 0`. The
lower-order coefficients enter only through the scale-invariant ratios $`\beta R / \lambda` and
$`\gamma R^2 / \lambda`. When the principal coefficients are continuous, every point of $`\Omega` is
the centre of a ball on which their oscillation is below $`\delta \lambda`, so this is the local
estimate behind the interior $`W^{2,p}` estimate for continuous coefficients.

## The argument

For $`0 < s < t \le R`, a cutoff between $`B_s` and $`B_t` whose first and second derivatives are
bounded by $`c / (t - s)` and $`c / (t - s)^2`
({name}`TauCeti.exists_forall_contDiff_cutoff_closedBall`) gives two inequalities:

* the localized estimate on $`B_t`, applied to the equation
  $`\sum_{ij} a_{ij} \partial_i \partial_j u = g` with $`g = f - \langle b, \nabla u \rangle - c u`,
  bounds $`\|D^2u\|_{B_s}` by $`\|g\|_{B_t}`, $`(t - s)^{-1} \|\nabla u\|_{B_t}` and
  $`(t - s)^{-2} \|u\|_{B_R}`. Moving the lower-order terms to the right side
  ({forward (full := TauCeti.PDE.ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq)}`ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq`)
  gives $`\|g\|_{B_t} \le \|f\|_{B_R} + \beta \|\nabla u\|_{B_t} + \gamma \|u\|_{B_R}`, and since
  $`t - s \le R`, the lower-order terms are absorbed into the last two terms: their coefficient
  grows by a constant multiple of $`(\beta R + \gamma R^2) / \lambda`, and the constant from the
  cutoff bounds grows by $`1` ({name}`TauCeti.le_add_mul_of_le_add_of_le_add_mul_add_mul`);
* the interpolation inequality between concentric balls
  ({name}`TauCeti.Wkp.exists_lpNorm_gradient_ball_le`) bounds $`\|\nabla u\|_{B_s}` by
  $`\varepsilon \|D^2u\|_{B_t}` plus lower-order terms, for every $`\varepsilon > 0`.

In terms of the weighted quantities $`\Phi_1 = \sup (R - \sigma) \|\nabla u\|_{B_{\sigma}}` and
$`\Phi_2 = \sup (R - \sigma)^2 \|D^2u\|_{B_{\sigma}}` over $`0 < \sigma < R`, which are finite
because $`u \in W^{2,p}(\Omega)`, applying both inequalities at $`\sigma` and at
$`(\sigma + R) / 2`, with $`\varepsilon` a small multiple of $`R - \sigma`, gives
$`\Phi_2 \le C (R^2 \|f\| / \lambda + K (\Phi_1 + \|u\|))` and
$`\Phi_1 \le \theta (\Phi_2 + \Phi_1) + C_{\theta} \|u\|` with $`\theta` as small as needed.
Absorbing $`\Phi_1` bounds $`\Phi_2`, and $`(R - r)^2 \|D^2u\|_{B_r} \le \Phi_2`; this real-variable
step is {name}`TauCeti.sq_mul_le_of_forall_le`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.11 and its proof (the weighted interior seminorms), and Theorem 7.28 (interpolation).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open MeasureTheory TopologicalSpace Metric Module
open scoped ENNReal NNReal InnerProductSpace Gradient ContDiff

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *The localized estimate between concentric balls.* For $`0 < s < t \le R`, applying the
localized Calderón–Zygmund estimate on $`B_t` to a cutoff between $`B_s` and $`B_t` bounds $`D^2u`
on $`B_s` by $`f` and $`\nabla u` on $`B_t` and by $`u` on $`B_R`, with the explicit dependence on
$`t - s` coming from the derivatives of the cutoff. -/
private theorem exists_lpNorm_iteratedGradient_ball_le_of_lt (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ},
      0 < lam → (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ},
        ball x₀ R ⊆ Omega →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {ε Λ : ℝ},
        AEStronglyMeasurable a (volume.restrict (ball x₀ R)) → ε ≤ δ * lam →
        (∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j - A i j| ≤ ε) → 0 ≤ Λ →
        (∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j| ≤ Λ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        {f : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp f p (volume.restrict (ball x₀ R)) →
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ = f x) →
      ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
        lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
          C / lam * lpNorm f p (volume.restrict (ball x₀ t)) +
            (C / lam * n ^ 2 * Λ + 1) * (c / (t - s) *
              lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
                (volume.restrict (ball x₀ t)) +
              c / (t - s) ^ 2 * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  obtain ⟨C, δ, hδ, hloc⟩ :=
    exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le hp hp_top
  obtain ⟨c, hc0, hcut⟩ := exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ (Fin n))
  refine ⟨C, δ, hδ, 4 * c, by positivity, fun {A lam} hlam hA {Omega x₀ R} hR {a ε Λ} ha hε
    haA hΛ haΛ u f hf heq s t hs hst htR => ?_⟩
  set m := (s + t) / 2 with hm
  obtain ⟨ζ, hζ, hζr, hζ1, hζts, hζg, hζh⟩ := hcut x₀ hs.le (show s < m by linarith)
  set U : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ t, isOpen_ball⟩
  have hUR : (U : Set (EuclideanSpace ℝ (Fin n))) ⊆ ball x₀ R := ball_subset_ball htR
  have hU : U ≤ Omega := fun x hx => hR (hUR hx)
  have hsU : ball x₀ s ⊆ U := ball_subset_ball hst.le
  set v := Wkp.restrictL hU 2 u with hv
  have hcpt : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ m).of_isClosed_subset (isClosed_tsupport ζ) hζts
  have hζU : tsupport ζ ⊆ U := hζts.trans (closedBall_subset_ball (by linarith))
  have hζabs : ∀ x, |ζ x| ≤ 1 := fun x =>
    abs_le.2 ⟨by linarith [(hζr ⟨x, rfl⟩).1], (hζr ⟨x, rfl⟩).2⟩
  have hft : MemLp f p (volume.restrict U) := hf.mono_measure (Measure.restrict_mono hUR le_rfl)
  -- The localized estimate for the restriction `v` of `u` to `B_t`.
  have hveq : ∀ᵐ x ∂(volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 v x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = hft.toLp f x := by
    filter_upwards [Wkp.iteratedGradient_restrictL_ae hU 1 u, hft.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hUR heq] with x h1 h2 h3
    rw [h1, h2, h3]
  have key := hloc hlam hA hζ hcpt hζU hζg hζh (ha.mono_measure (Measure.restrict_mono hUR le_rfl))
    hε (haA.mono fun x hx hxζ => hx (hUR (hζU hxζ))) hΛ
    (haΛ.mono fun x hx hxζ => hx (hUR (hζU hxζ))) v (hft.toLp f) hveq
  -- Compare each term of the localized estimate with the norms on balls.
  have hζH : MemLp (fun x => ζ x • Wkp.iteratedGradient 1 v x) p (volume.restrict U) :=
    (hζ.continuous.memLp_top_of_hasCompactSupport hcpt _).smul (Lp.memLp _)
  have hlow : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ s)) ≤
      lpNorm (fun x => ζ x • Wkp.iteratedGradient 1 v x) p (volume.restrict U) := by
    have hae : (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin n) → _) =ᵐ[volume.restrict
        (ball x₀ s)] fun x => ζ x • Wkp.iteratedGradient 1 v x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsU
        (Wkp.iteratedGradient_restrictL_ae hU 1 u), ae_restrict_mem measurableSet_ball]
        with x h1 hx
      rw [hζ1 (ball_subset_closedBall hx), h1, Pi.one_apply, one_smul]
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae]
    exact ENNReal.toReal_mono hζH.eLpNorm_ne_top
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsU le_rfl))
  have hfb : lpNorm (fun x => ζ x * hft.toLp f x) p (volume.restrict U) ≤
      lpNorm f p (volume.restrict (ball x₀ t)) := by
    refine ENNReal.toReal_mono hft.eLpNorm_ne_top (eLpNorm_mono_ae
      (hζ.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_)
    filter_upwards [hft.coeFn_toLp] with x hx
    rw [hx, norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hζabs x)
  have hng : ‖Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 v)‖ =
      lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p (volume.restrict (ball x₀ t)) := by
    rw [hv, Wkp.lowerOrder_restrictL]
    exact Lp.norm_eq_lpNorm_of_ae_eq (Wkp.iteratedGradient_restrictL_ae hU 0 (Wkp.lowerOrder 1 u))
  have hnv : ‖Wkp.value 2 v‖ ≤ lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) := by
    rw [Lp.norm_eq_lpNorm_of_ae_eq (Wkp.value_restrictL_ae hU 2 u)]
    exact lpNorm_mono_measure
      ((Lp.memLp (Wkp.value 2 u)).mono_measure (Measure.restrict_mono hR le_rfl))
      (Measure.restrict_mono hUR le_rfl)
  have hms : m - s = (t - s) / 2 := by rw [hm]; ring
  have hts : t - s ≠ 0 := sub_ne_zero.2 hst.ne'
  have hm1 : 2 * (c / (m - s)) = 4 * c / (t - s) := by
    rw [hms]
    field_simp
    ring
  have hm2 : c / (m - s) ^ 2 = 4 * c / (t - s) ^ 2 := by
    rw [hms]
    field_simp
    ring
  rw [hm1, hm2, hng] at key
  calc _ ≤ _ := hlow
    _ ≤ _ := key
    _ ≤ _ := by gcongr

/-- Where the coefficients are bounded, the right side of
$`\sum_{ij} a_{ij} \partial_i \partial_j u = f` lies in $`L^p`. -/
theorem memLp_of_ae_sum_mul_inner_eq {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hSm : MeasurableSet S) (hS : S ⊆ Omega)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {Λ : ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict S)) (haΛ : ∀ᵐ x, x ∈ S → ∀ i j, |a x i j| ≤ Λ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (heq : ∀ᵐ x ∂(volume.restrict S),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x) :
    MemLp f p (volume.restrict S) := by
  have hH : MemLp (Wkp.iteratedGradient 1 u) p (volume.restrict S) :=
    (Lp.memLp _).mono_measure (Measure.restrict_mono hS le_rfl)
  refine (Matrix.memLp_contraction_and_lpNorm_le ha ((ae_restrict_iff' hSm).2 haΛ) hH).1.ae_eq ?_
  filter_upwards [heq] with x hx
  rw [Matrix.contraction_apply, hx]

/-- *Moving the lower-order terms to the right side.* Let $`B_R \subseteq \Omega`, let {lean}`a` be
measurable with $`|a_{ij}| \le \Lambda`, and let {lean}`b`, {lean}`c` be measurable with
$`\|b\| \le \beta` and $`|c| \le \gamma`, almost everywhere on $`B_R`. If $`u \in W^{2,p}(\Omega)`
solves $`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` almost
everywhere on $`B_R`, then it solves $`\sum_{ij} a_{ij} \partial_i \partial_j u = g` there with
$`g = f - (\langle b, \nabla u \rangle + c u)`, this $`g` lies in $`L^p(B_R)`, and
$`\|g\|_{L^p(B_t)} \le \|f\|_{L^p(B_R)} + \beta \|\nabla u\|_{L^p(B_t)} + \gamma \|u\|_{L^p(B_R)}`
for $`t \le R`. -/
theorem ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : ball x₀ R ⊆ Omega) (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {Λ β γ : ℝ} (ha : AEStronglyMeasurable a (volume.restrict (ball x₀ R)))
    (haΛ : ∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j| ≤ Λ)
    (hb : AEStronglyMeasurable b (volume.restrict (ball x₀ R)))
    (hbβ : ∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β)
    (hc : AEStronglyMeasurable c (volume.restrict (ball x₀ R)))
    (hcγ : ∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (heq : ∀ᵐ x ∂(volume.restrict (ball x₀ R)),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
        c x * Wkp.value 2 u x = f x) :
    (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ =
        f x - (⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
          c x * Wkp.value 2 u x)) ∧
    MemLp (fun x => f x - (⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
      c x * Wkp.value 2 u x)) p (volume.restrict (ball x₀ R)) ∧
    ∀ {t : ℝ}, t ≤ R →
      lpNorm (fun x => f x - (⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
          c x * Wkp.value 2 u x)) p (volume.restrict (ball x₀ t)) ≤
        lpNorm f p (volume.restrict (ball x₀ R)) +
          β * lpNorm (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) p
            (volume.restrict (ball x₀ t)) +
          γ * lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R)) := by
  set G := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  set V := Wkp.value 2 u
  have hRΩ : volume.restrict (ball x₀ R) ≤ volume.restrict (Omega : Set _) :=
    Measure.restrict_mono hR le_rfl
  have hsub : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop}, (∀ᵐ x, x ∈ ball x₀ R → P x) →
      ∀ᵐ x ∂(volume.restrict (ball x₀ R)), P x := fun hP =>
    (ae_restrict_iff' measurableSet_ball).2 hP
  have heq' : ∀ᵐ x ∂(volume.restrict (ball x₀ R)),
      ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
        EuclideanSpace.single j 1⟫_ℝ = f x - (⟪b x, G x⟫_ℝ + c x * V x) := by
    filter_upwards [heq] with x hx
    linarith
  have hgm := memLp_of_ae_sum_mul_inner_eq measurableSet_ball hR u ha haΛ heq'
  obtain ⟨hLm, -⟩ := memLp_inner_add_mul_and_lpNorm_le Fact.out hb (hsub hbβ) hc (hsub hcγ)
    ((Lp.memLp G).mono_measure hRΩ) ((Lp.memLp V).mono_measure hRΩ)
  have hfm : MemLp f p (volume.restrict (ball x₀ R)) :=
    (hgm.add hLm).ae_eq (ae_of_all _ fun x => sub_add_cancel _ _)
  refine ⟨heq', hgm, fun {t} htR => ?_⟩
  rcases le_or_gt R 0 with hR0 | hR0
  · simp [ball_eq_empty.2 hR0, ball_eq_empty.2 (htR.trans hR0)]
  have hγ : 0 ≤ γ := nonneg_of_ae_restrict_abs_le (measure_ball_pos volume x₀ hR0).ne' (hsub hcγ)
  have hres : volume.restrict (ball x₀ t) ≤ volume.restrict (ball x₀ R) :=
    Measure.restrict_mono (ball_subset_ball htR) le_rfl
  obtain ⟨-, hLt⟩ := memLp_inner_add_mul_and_lpNorm_le Fact.out (hb.mono_measure hres)
    (ae_mono hres (hsub hbβ)) (hc.mono_measure hres) (ae_mono hres (hsub hcγ))
    ((Lp.memLp G).mono_measure (hres.trans hRΩ)) ((Lp.memLp V).mono_measure (hres.trans hRΩ))
  have h1 := lpNorm_sub_le (g := fun x => ⟪b x, G x⟫_ℝ + c x * V x)
    (hfm.mono_measure hres) (Fact.out : 1 ≤ p)
  have h2 := lpNorm_mono_measure hfm hres
  have h3 := mul_le_mul_of_nonneg_left
    (lpNorm_mono_measure ((Lp.memLp V).mono_measure hRΩ) hres) hγ
  exact h1.trans (by linarith)

/-- *The interior Calderón–Zygmund estimate on balls for coefficients of small oscillation.* Let
$`1 < p < \infty`. There are constants $`C` and $`\delta > 0`, depending only on {lean}`n` and
{lean}`p`, with the following property. Let $`A` be a matrix with
$`\lambda \|\xi\|^2 \le \xi^T A \xi` and $`0 < \lambda`, let $`\Omega` be open, and let $`B_{\rho}`
denote the ball $`B(x_0, \rho)`. Let $`r < R` with $`B_R \subseteq \Omega`, let $`a` be a measurable
matrix-valued coefficient with $`|a_{ij}(x) - A_{ij}| \le \varepsilon` and
$`|a_{ij}(x)| \le \Lambda` for almost every $`x \in B_R`, where $`\varepsilon \le \delta \lambda`,
and let $`b` and $`c` be measurable lower-order coefficients with $`\|b(x)\| \le \beta` and
$`|c(x)| \le \gamma` for almost every $`x \in B_R`. Then every $`u \in W^{2,p}(\Omega)` with
$`\sum_{ij} a_{ij} \partial_i \partial_j u + \langle b, \nabla u \rangle + c u = f` almost
everywhere on $`B_R` satisfies

$`(R - r)^2 \|D^2u\|_{L^p(B_r)} \le C \left((R^2 / \lambda) \|f\|_{L^p(B_R)} + (1 + (\Lambda + \beta R + \gamma R^2) / \lambda)^2 \|u\|_{L^p(B_R)}\right)`,

where $`D^2u` is the weak Hessian {name}`TauCeti.Wkp.iteratedGradient` at order $`1` applied to $`u`
and $`\nabla u` the weak gradient {name}`TauCeti.Wkp.iteratedGradient` at order $`0` applied to
{name}`TauCeti.Wkp.lowerOrder` at order $`1` of $`u`. No boundary condition on $`u` and no
regularity of the coefficients beyond the oscillation bound and the bounds on $`b` and $`c` are
assumed, and $`f` is not assumed to be in $`L^p`: the equation and the coefficient bounds force it.
Unlike {name}`TauCeti.PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le`,
the right side does not involve the gradient of $`u`, even when $`b \ne 0`. -/
theorem exists_mul_lpNorm_iteratedGradient_ball_le_of_sum_mul_inner_add_inner_add_mul_eq
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}, 0 < lam →
      (∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) →
      ∀ {Omega : Opens (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} {r R : ℝ},
        r < R → ball x₀ R ⊆ Omega →
      ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c : EuclideanSpace ℝ (Fin n) → ℝ} {ε Λ β γ : ℝ},
        AEStronglyMeasurable a (volume.restrict (ball x₀ R)) → ε ≤ δ * lam →
        (∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j - A i j| ≤ ε) →
        (∀ᵐ x, x ∈ ball x₀ R → ∀ i j, |a x i j| ≤ Λ) →
        AEStronglyMeasurable b (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → ‖b x‖ ≤ β) →
        AEStronglyMeasurable c (volume.restrict (ball x₀ R)) →
        (∀ᵐ x, x ∈ ball x₀ R → |c x| ≤ γ) →
      ∀ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega p 2)
        (f : EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ᵐ x ∂(volume.restrict (ball x₀ R)),
          ∑ i, ∑ j, a x i j * ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i 1),
            EuclideanSpace.single j 1⟫_ℝ +
            ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ +
            c x * Wkp.value 2 u x = f x) →
        (R - r) ^ 2 * lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) ≤
          C * (R ^ 2 / lam * lpNorm f p (volume.restrict (ball x₀ R)) +
            (1 + (Λ + β * R + γ * R ^ 2) / lam) ^ 2 *
              lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- In dimension zero the weak Hessian lives in a zero space, so the left side vanishes.
    refine ⟨0, 1, one_pos, fun {A lam} _ _ {Omega x₀ r R} _ _ {a b c ε Λ β γ} _ _ _ _ _ _ _ _
      u f _ => ?_⟩
    have hz : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) = 0 := by
      have h : lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ r)) =
          lpNorm (fun _ => (0 : IteratedGradient (EuclideanSpace ℝ (Fin 0)) 1)) p
            (volume.restrict (ball x₀ r)) :=
        congrArg (fun g => lpNorm g p (volume.restrict (ball x₀ r)))
          (funext fun x => Subsingleton.elim _ _)
      rw [h]
      simp [lpNorm]
    rw [hz, mul_zero, NNReal.coe_zero, zero_mul]
  obtain ⟨C, δ, hδ, cA, hcA, hstepA⟩ := exists_lpNorm_iteratedGradient_ball_le_of_lt hp hp_top
  obtain ⟨cB, hcB, hstepB⟩ :=
    Wkp.exists_lpNorm_gradient_ball_le (E := EuclideanSpace ℝ (Fin n)) (mu := volume) hp_top
  set D : ℝ := C * n ^ 2 + C + 1 with hD
  set C₂ : ℝ := 8 * (cA + 1) + 256 * (cA + 1) ^ 2 * n ^ 2 +
    16 * (cA + 1) * n ^ 2 * (4 * cB + 1)
  refine ⟨Real.toNNReal (2 * C + C₂ * D ^ 2), δ, hδ, fun {A lam} hlam hA
    {Omega x₀ r R} hrR hR {a b c ε Λ β γ} ha hε haA haΛ hb hbβ hc hcγ u f heq => ?_⟩
  set F := lpNorm f p (volume.restrict (ball x₀ R))
  set z := lpNorm (Wkp.value 2 u) p (volume.restrict (ball x₀ R))
  have hF0 : 0 ≤ F := lpNorm_nonneg
  have hz0 : 0 ≤ z := lpNorm_nonneg
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hCfin : ((2 * C + C₂ * D ^ 2).toNNReal : ℝ) = 2 * C + C₂ * D ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  rcases le_or_gt r 0 with hr | hr
  · rw [ball_eq_empty.2 hr, Measure.restrict_empty, lpNorm_measure_zero, mul_zero, hCfin]
    positivity
  have hR0 : 0 < R := hr.trans hrR
  -- The bounds on the coefficients hold almost everywhere on `B_R`, so `Λ`, `β` and `γ` are
  -- nonnegative.
  have hpos := (measure_ball_pos volume x₀ hR0).ne'
  have hsub : ∀ {P : EuclideanSpace ℝ (Fin n) → Prop}, (∀ᵐ x, x ∈ ball x₀ R → P x) →
      ∀ᵐ x ∂(volume.restrict (ball x₀ R)), P x := fun hP =>
    (ae_restrict_iff' measurableSet_ball).2 hP
  have hΛ : 0 ≤ Λ := nonneg_of_ae_restrict_abs_le hpos
    (hsub (haΛ.mono fun x hx hxB => hx hxB ⟨0, hn⟩ ⟨0, hn⟩))
  have hβ : 0 ≤ β := nonneg_of_ae_restrict_norm_le hpos (hsub hbβ)
  have hγ : 0 ≤ γ := nonneg_of_ae_restrict_abs_le hpos (hsub hcγ)
  -- Moving the lower-order terms `L = ⟪b, ∇u⟫ + c u` to the right gives an equation
  -- `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼu = g` with `g = f - L`; on `B_t`, `g` is bounded by `f`, `β ∇u` and `γ u`.
  set G := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
  set V := Wkp.value 2 u
  obtain ⟨heq', hgm, hgt⟩ :=
    ae_sum_mul_inner_eq_sub_and_memLp_and_lpNorm_le_of_sum_mul_inner_add_inner_add_mul_eq hR u
      ha haΛ hb hbβ hc hcγ heq
  -- The norms of `D²u`, `∇u` and `u` on the ball `B_σ`, nondecreasing in `σ ≤ R`.
  set k : ℝ → ℝ := fun σ => lpNorm (Wkp.iteratedGradient 1 u) p (volume.restrict (ball x₀ σ))
  set h : ℝ → ℝ := fun σ => lpNorm G p (volume.restrict (ball x₀ σ))
  set y : ℝ → ℝ := fun σ => lpNorm V p (volume.restrict (ball x₀ σ))
  -- The two steps between concentric balls, in this notation.
  set K := C / lam * n ^ 2 * Λ + 1 with hK
  set Q := C / lam * (β * R + γ * R ^ 2) with hQ
  have hK1 : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  have hQ0 : 0 ≤ Q := by positivity
  have hA' : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R →
      k s ≤ C / lam * F + (K + Q) * ((cA + 1) / (t - s) * h t + (cA + 1) / (t - s) ^ 2 * z) :=
    fun {s t} hs hst htR => le_add_mul_of_le_add_of_le_add_mul_add_mul (by positivity)
      (by linarith) hcA hβ hγ lpNorm_nonneg hz0 hs hst htR
      (hstepA hlam hA hR ha hε haA hΛ haΛ u hgm heq' hs hst htR) (hgt htR)
  have hB' : ∀ {s t : ℝ}, 0 < s → s < t → t ≤ R → ∀ {η : ℝ}, 0 < η →
      h s ≤ η * (k t + cB / (t - s) * h t + cB / (t - s) ^ 2 * y t) + n ^ 2 / η * y t :=
    fun {s t} hs hst htR {η} hη => by
      simpa only [finrank_euclideanSpace_fin] using
        hstepB u hs hst ((ball_subset_ball htR).trans hR) hη
  have hΦ := sq_mul_le_of_forall_le (k := k) (h := h) (y := y) hR0
    (by positivity : 0 ≤ C / lam * F) (by linarith : 1 ≤ K + Q) (by linarith : 0 ≤ cA + 1) hcB
    (by positivity : (0 : ℝ) ≤ n ^ 2) (fun _ => lpNorm_nonneg) (fun _ => lpNorm_nonneg)
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le))
    (fun σ hσ => lpNorm_restrict_mono_set (Lp.memLp _) hR (ball_subset_ball hσ.2.le)) hA' hB' hr
    hrR
  -- The constants: `K + Q ≤ D (1 + (Λ + β R + γ R²) / λ)`.
  have hKle : (K + Q) ^ 2 ≤ D ^ 2 * (1 + (Λ + β * R + γ * R ^ 2) / lam) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have hKQ : K + Q = C * n ^ 2 * (Λ / lam) + C * ((β * R + γ * R ^ 2) / lam) + 1 := by
      rw [hK, hQ]; ring
    have hsplit : (Λ + β * R + γ * R ^ 2) / lam = Λ / lam + (β * R + γ * R ^ 2) / lam := by
      ring
    have h1 : 0 ≤ Λ / lam := div_nonneg hΛ hlam.le
    have h2 : 0 ≤ (β * R + γ * R ^ 2) / lam := by positivity
    have hC0 : (0 : ℝ) ≤ C := C.val_nonneg
    have hn2 : (0 : ℝ) ≤ C * n ^ 2 := by positivity
    rw [hKQ, hsplit, hD]
    generalize Λ / lam = u₁ at h1 ⊢
    generalize (β * R + γ * R ^ 2) / lam = u₂ at h2 ⊢
    generalize (C : ℝ) * n ^ 2 = m at hn2 ⊢
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) h1,
      mul_nonneg (by linarith : 0 ≤ m + 1) h2]
  set X := R ^ 2 / lam * F with hX
  set Y := (1 + (Λ + β * R + γ * R ^ 2) / lam) ^ 2 * z with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  calc (R - r) ^ 2 * k r ≤ 2 * (R ^ 2 * (C / lam * F)) + C₂ * (K + Q) ^ 2 * z := hΦ
    _ ≤ 2 * C * X + C₂ * D ^ 2 * Y := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKle hz0) hC₂0
        rw [show R ^ 2 * (C / lam * F) = C * X by rw [hX]; ring, hY]
        linarith
    _ ≤ _ := by
        rw [hCfin, show (2 * C + C₂ * D ^ 2) * (X + Y) =
          2 * C * X + C₂ * D ^ 2 * Y + (2 * C * Y + C₂ * D ^ 2 * X) by ring]
        have : 0 ≤ 2 * C * Y + C₂ * D ^ 2 * X :=
          add_nonneg (mul_nonneg (mul_nonneg zero_le_two C.val_nonneg) hY0)
            (mul_nonneg (mul_nonneg hC₂0 (sq_nonneg _)) hX0)
        linarith

end PDE

end TauCeti
