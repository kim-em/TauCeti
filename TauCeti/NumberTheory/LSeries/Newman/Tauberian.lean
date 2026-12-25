/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Newman.Detour
public import TauCeti.NumberTheory.LSeries.Newman.Semicircle
import TauCeti.Analysis.Complex.ClosedHalfPlane
import scripts.DocRoles

set_option doc.verso true

/-!
# Newman's Tauberian theorem for bounded Laplace transforms

Let $`f : \mathbb{R} \to \mathbb{C}` be measurable and bounded by $`M` on $`[0, \infty)`, and let
$`G` be holomorphic on an open set $`\Omega` containing the closed half-plane $`0 \le re z`,
agreeing with the Laplace transform $`\int_{t \in [0, \infty)} f(t) \exp(-z t)\,dt` on
$`0 < \operatorname{re} z`. Newman's Tauberian theorem
({forward (full := TauCeti.LSeries.newmanLaplace_tendsto_integral)}`newmanLaplace_tendsto_integral`)
states that the improper integral $`\int_0^T f(t)\,dt` converges to $`G(0)` as $`T \to \infty`.

The proof assembles the contour estimates of the neighbouring files. Fix $`R > 0` and choose a
detour {forward_lean (ns := TauCeti.LSeries)}`newmanDetour R δ` through the left half-plane inside
$`\Omega`. With $`G_T(z) = \int_0^T f(t) \exp(-z t)\,dt` and Newman's kernel
$`k_T(z) = \exp(T z)\,(1 + z^2 / R^2) / z`:

* Cauchy's formula for $`(G - G_T) k_T` on the right semicircle closed by the detour, together with
  the deformation of the left semicircle into the detour for the entire function $`G_T`, gives
  {forward (full := TauCeti.LSeries.integral_right_semicircle_add_integral_newmanDetour_mul_kernel)}`integral_right_semicircle_add_integral_newmanDetour_mul_kernel`:
  the right semicircle integral of $`(G - G_T) k_T` plus the detour integral of $`G k_T` equals
  $`2\pi i \left(G(0) - \int_0^T f(t)\,dt\right)` plus the left semicircle integral of $`G_T k_T`;
* the two semicircle contributions are at most $`M / R` after division by $`2\pi i`, and the detour
  integral of $`G k_T` tends to $`0` as $`T \to \infty`, so eventually
  $`\left\| G(0) - \int_0^T f(t)\,dt \right\| \le 2 M / R + \varepsilon`
  ({forward (full := TauCeti.LSeries.eventually_norm_sub_intervalIntegral_le)}`eventually_norm_sub_intervalIntegral_le`);
* letting $`R \to \infty` gives the theorem.

No radius-independent continuation width is used: the detour depends on $`R`.

Since the Laplace transform is already holomorphic on $`0 < \operatorname{re} z`, the continuation
hypothesis only concerns the imaginary axis:
{forward (full := TauCeti.LSeries.newmanLaplace_tendsto_integral_of_analyticAt)}`newmanLaplace_tendsto_integral_of_analyticAt`
asks instead that $`G` be analytic at each point of $`\operatorname{re} z = 0`.

## References

* D. J. Newman, _Simple analytic proof of the prime number theorem_, Amer. Math. Monthly 87
  (1980), 693–696.
* D. Zagier, _Newman's short proof of the prime number theorem_, Amer. Math. Monthly 104
  (1997), 705–708.
-/

public section

open Filter MeasureTheory Set Complex
open scoped Topology Real Interval

namespace TauCeti.LSeries

variable {f : ℝ → ℂ} {G : ℂ → ℂ} {M T R δ : ℝ}

/-- For $`R, \delta > 0` and {lean}`w₁`, {lean}`w₂` continuous along the detour
{lean}`newmanDetour R δ`, the detour integral of $`w_1 - w_2` against Newman's kernel
$`\exp(T(z), 1 + z^2 / R^2) / z` is the difference of the detour integrals of {lean}`w₁` and of
{lean}`w₂`. -/
private theorem integral_newmanDetour_sub_mul_kernel {w₁ w₂ : ℂ → ℂ} (hR : 0 < R) (hδ : 0 < δ)
    (hw₁ : ContinuousOn (fun s ↦ w₁ (newmanDetour R δ s)) [[(-1 : ℝ), 1]])
    (hw₂ : ContinuousOn (fun s ↦ w₂ (newmanDetour R δ s)) [[(-1 : ℝ), 1]]) :
    ∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
        ((w₁ (newmanDetour R δ s) - w₂ (newmanDetour R δ s)) * cexp (T * newmanDetour R δ s) *
          (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s) =
      (∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
        (w₁ (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
          (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)) -
      ∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
        (w₂ (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
          (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_newmanDetour_mul_kernel hR hδ hw₁)
    (intervalIntegrable_newmanDetour_mul_kernel hR hδ hw₂)]
  exact intervalIntegral.integral_congr fun s _ ↦ by ring

/-- *Newman's contour identity.* Let {lean}`G` be holomorphic on an open convex set {lean}`U`
containing the right semicircle of radius $`R > 0` and the detour {lean}`newmanDetour R δ` with
$`\delta > 0`, and let $`G_T(z) = \int_0^T f(t) \exp(-z t)\,dt`. Against Newman's kernel
$`k_T(z) = \exp(T z)\,(1 + z^2 / R^2) / z`, the right semicircle integral of $`(G - G_T) k_T`
(counterclockwise from $`-R \cdot I` to $`R \cdot I`) plus the detour integral of $`G k_T` (from
$`R \cdot I` back to $`-R \cdot I`) equals $`2\pi i \left(G(0) - \int_0^T f(t)\,dt\right)` plus the
left semicircle integral of $`G_T k_T` (counterclockwise from $`R \cdot I` to $`-R \cdot I`). All
integrals include the velocity of their parametrization. -/
theorem integral_right_semicircle_add_integral_newmanDetour_mul_kernel {U : Set ℂ}
    (hR : 0 < R) (hδ : 0 < δ) (hU : IsOpen U)
    (hconv : Convex ℝ U) (hG : DifferentiableOn ℂ G U)
    (hcirc : ∀ θ ∈ Icc (-π / 2) (π / 2), circleMap 0 R θ ∈ U)
    (hdet : ∀ s ∈ Icc (-1 : ℝ) 1, newmanDetour R δ s ∈ U) :
    (∫ θ in (-π / 2)..(π / 2), circleMap 0 R θ * I *
        ((G (circleMap 0 R θ) - ∫ t in (0 : ℝ)..T, f t * cexp (-circleMap 0 R θ * t)) *
          cexp (T * circleMap 0 R θ) * (1 + circleMap 0 R θ ^ 2 / (R : ℂ) ^ 2) /
            circleMap 0 R θ)) +
      ∫ s in (-1 : ℝ)..1, deriv (newmanDetour R δ) s *
        (G (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
          (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s) =
      2 * π * I * (G 0 - ∫ t in (0 : ℝ)..T, f t) +
        ∫ θ in (π / 2)..(3 * π / 2), circleMap 0 R θ * I *
          ((∫ t in (0 : ℝ)..T, f t * cexp (-circleMap 0 R θ * t)) *
            cexp (T * circleMap 0 R θ) * (1 + circleMap 0 R θ ^ 2 / (R : ℂ) ^ 2) /
              circleMap 0 R θ) := by
  have hGT : Differentiable ℂ fun z : ℂ ↦ ∫ t in (0 : ℝ)..T, f t * cexp (-z * t) :=
    differentiable_intervalIntegral_mul_cexp_neg_mul
  -- Cauchy's formula for `(G - G_T) k_T` on the right semicircle closed by the detour.
  have hC := integral_right_semicircle_add_integral_newmanDetour
    (g := fun z ↦ (G z - ∫ t in (0 : ℝ)..T, f t * cexp (-z * t)) * cexp (T * z) *
      (1 + z ^ 2 / (R : ℂ) ^ 2))
    hR hδ hU hconv (((hG.sub hGT.differentiableOn).mul (by fun_prop)).mul (by fun_prop))
    hcirc hdet
  -- The detour replaces the left semicircle for the entire function `G_T k_T`.
  have hL := integral_left_semicircle_eq_integral_newmanDetour
    (g := fun z ↦ (∫ t in (0 : ℝ)..T, f t * cexp (-z * t)) * cexp (T * z) *
      (1 + z ^ 2 / (R : ℂ) ^ 2))
    hR hδ isOpen_univ convex_univ ((hGT.mul (by fun_prop)).mul (by fun_prop)).differentiableOn
    (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
  -- Split the detour integral of `(G - G_T) k_T`; both parts are continuous on `[-1, 1]`.
  have hI : [[(-1 : ℝ), 1]] = Icc (-1) 1 := uIcc_of_le (by norm_num)
  have hsplit := integral_newmanDetour_sub_mul_kernel (T := T)
    (w₂ := fun z ↦ ∫ t in (0 : ℝ)..T, f t * cexp (-z * t)) hR hδ
    (hG.continuousOn.comp (continuous_newmanDetour R δ).continuousOn fun s hs ↦ hdet s (hI ▸ hs))
    (hGT.continuous.comp_continuousOn (continuous_newmanDetour R δ).continuousOn)
  have h0 : (G 0 - ∫ t in (0 : ℝ)..T, f t * cexp (-0 * t)) * cexp (T * 0) *
      (1 + 0 ^ 2 / (R : ℂ) ^ 2) = G 0 - ∫ t in (0 : ℝ)..T, f t := by
    simp
  beta_reduce at hC hL
  rw [h0, hsplit, ← hL] at hC
  linear_combination hC

/-- Newman's estimate at a fixed radius and time: for $`T \ge 0`, {lean}`‖G 0 - ∫ t in 0..T, f t‖`
is at most {lean}`2 * M / R` plus the norm of the detour integral of $`G k_T` divided by $`2\pi i`.
The two semicircle contributions of the contour identity give the {lean}`2 * M / R`. -/
private theorem norm_sub_intervalIntegral_le_add_norm_integral_newmanDetour {U : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))
    (hR : 0 < R) (hδ : 0 < δ) (hT : 0 ≤ T) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hG : DifferentiableOn ℂ G U) (hcirc : ∀ θ ∈ Icc (-π / 2) (π / 2), circleMap 0 R θ ∈ U)
    (hdet : ∀ s ∈ Icc (-1 : ℝ) 1, newmanDetour R δ s ∈ U) :
    ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤ 2 * M / R + ‖(∫ s in (-1 : ℝ)..1,
      deriv (newmanDetour R δ) s * (G (newmanDetour R δ s) * cexp (T * newmanDetour R δ s) *
        (1 + newmanDetour R δ s ^ 2 / (R : ℂ) ^ 2) / newmanDetour R δ s)) / (2 * π * I)‖ := by
  have hid := integral_right_semicircle_add_integral_newmanDetour_mul_kernel (f := f) (T := T)
    hR hδ hU hconv hG hcirc hdet
  have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hR' := norm_integral_right_semicircle_mul_kernel_le hf hbound hLaplace hR hT
  have hL' := norm_integral_left_semicircle_mul_kernel_le (f := f) (fun t ht ↦ hbound t ht.1) hR hT
  -- Solve the contour identity for `G 0 - ∫ t in 0..T, f t` and bound the three terms.
  rw [← mul_div_cancel_left₀ (G 0 - ∫ t in (0 : ℝ)..T, f t) h2πI, eq_sub_of_add_eq hid.symm,
    sub_div, add_div]
  refine (norm_sub_le_of_le (norm_add_le _ _) le_rfl).trans ?_
  linarith [show 2 * M / R = M / R + M / R by ring]

/-- *Newman's estimate at a fixed radius.* Let {lean}`f` be measurable and bounded by {lean}`M` on
$`[0, \infty)`, and let {lean}`G` be holomorphic on an open set {lean}`Ω` containing the closed
half-plane $`0 \le re z` and equal to the Laplace transform of {lean}`f` on
{forward_lean}`0 < re z`. For every $`R > 0` and $`\varepsilon > 0`, eventually in $`T`,
$`\left\| G(0) - \int_0^T f(t)\,dt \right\| \le 2 M / R + \varepsilon`. -/
theorem eventually_norm_sub_intervalIntegral_le {Ω : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) (hΩ : IsOpen Ω) (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω)
    (hG : DifferentiableOn ℂ G Ω)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t))
    (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ‖G 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤ 2 * M / R + ε := by
  obtain ⟨δ, hδ, U, hUΩ, hU, hconv, hcirc, hdet⟩ :=
    exists_convex_newmanDetour_subset hΩ hcover hR.le
  have hD := (tendsto_integral_newmanDetour_mul_kernel hR hδ (hG.continuousOn.mono
    (by rintro _ ⟨s, hs, rfl⟩; exact hUΩ (hdet s hs)))).div_const (2 * π * I)
  rw [zero_div] at hD
  filter_upwards [eventually_ge_atTop 0, (hD.norm.eventually (ge_mem_nhds (by simpa using hε)))]
    with T hT hDT
  exact (norm_sub_intervalIntegral_le_add_norm_integral_newmanDetour hf hbound hLaplace hR hδ hT
    hU hconv (hG.mono hUΩ) hcirc hdet).trans (by gcongr)

/-- *Newman's Tauberian theorem.* Let $`f : \mathbb{R} \to \mathbb{C}` be measurable and bounded on
$`[0, \infty)`, and let {lean}`G` be holomorphic on an open set {lean}`Ω` containing the closed
half-plane $`0 \le re z`, agreeing with the Laplace transform
$`\int_{t \in [0, \infty)} f(t) \exp(-z t)\,dt` on the open half-plane {forward_lean}`0 < re z`.
Then $`\int_0^T f(t)\,dt` converges to {lean}`G 0` as $`T \to \infty`. -/
theorem newmanLaplace_tendsto_integral {Ω : Set ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) (hΩ : IsOpen Ω) (hcover : {z : ℂ | 0 ≤ z.re} ⊆ Ω)
    (hG : DifferentiableOn ℂ G Ω)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (G 0)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbound 0 (mem_Ici.mpr le_rfl))
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `R` with `2 M / R ≤ ε / 2`, then apply the fixed-radius estimate with `ε / 4`.
  have hR : 0 < 4 * (M + 1) / ε := by positivity
  filter_upwards [eventually_norm_sub_intervalIntegral_le hf hbound hΩ hcover hG hLaplace hR
    (by positivity : 0 < ε / 4)] with T hT
  rw [dist_eq_norm']
  refine hT.trans_lt ?_
  have : 2 * M / (4 * (M + 1) / ε) ≤ ε / 2 := by
    rw [div_le_iff₀ hR]
    field_simp
    nlinarith
  linarith

/-- *Newman's Tauberian theorem, with a pointwise continuation hypothesis.* Let
$`f : \mathbb{R} \to \mathbb{C}` be measurable and bounded on $`[0, \infty)`, and let {lean}`G`
agree with the Laplace transform $`\int_{t \in [0, \infty)} f(t) \exp(-z t)\,dt` on the open
half-plane {forward_lean}`0 < re z` and be analytic at every point of the imaginary axis
{forward_lean}`re z = 0`. Then $`\int_0^T f(t)\,dt` converges to {lean}`G 0` as $`T \to \infty`.

Since the Laplace transform is holomorphic on {forward_lean}`0 < re z`, this hypothesis on {lean}`G`
is equivalent to holomorphy on an open set containing the closed half-plane $`0 \le re z`, as in
{name}`newmanLaplace_tendsto_integral`. -/
theorem newmanLaplace_tendsto_integral_of_analyticAt
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    (hbound : ∀ t ∈ Ici (0 : ℝ), ‖f t‖ ≤ M) (hG : ∀ z : ℂ, z.re = 0 → AnalyticAt ℂ G z)
    (hLaplace : ∀ z : ℂ, 0 < z.re → G z = ∫ t in Ici (0 : ℝ), f t * cexp (-z * t)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (G 0)) := by
  obtain ⟨Ω, hΩ, hcover, hGΩ⟩ := (TauCeti.exists_isOpen_differentiableOn_iff_analyticAt
    ((differentiableOn_integral_mul_cexp_neg_mul hbound).congr hLaplace)).mpr hG
  exact newmanLaplace_tendsto_integral hf hbound hΩ hcover hGΩ hLaplace

end TauCeti.LSeries
