/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential
import scripts.DocRoles

set_option doc.verso true

/-!
# Nontangential approach to the real axis

A function $`u` on the upper half-plane has _nontangential limit_ $`L` at $`x \in \mathbb{R}`, for
the aperture $`\alpha`, when $`u z \to L` as $`z \to x` inside the cone
$`\Gamma^{\alpha}_{\infty}(x) = \{z : 0 < \operatorname{Im} z,\ |\operatorname{Re} z - x| < \alpha \operatorname{Im} z\}`.
The filter of this approach is
$`\operatorname{nontangentialFilter}(\alpha, x) = \mathcal{N}[\Gamma^{\alpha}_{\infty}(x)](x)`, so
the nontangential limit is
$`\operatorname{Tendsto}(u, \operatorname{nontangentialFilter}(\alpha, x), \mathcal{N}(L))`.

The truncated cones $`\Gamma^{\alpha}_h(x)`, $`0 < h`, form a basis of this filter
({forward}`TauCeti.nontangentialFilter_hasBasis`). The filter grows with the aperture, so a
nontangential limit for one aperture is one for every smaller aperture
({forward}`TauCeti.nontangentialFilter_mono`). For $`b > 0` the affine map $`z \mapsto a + b z`
carries nontangential approach to $`x` into nontangential approach, with the same aperture, to
$`a + b x` ({forward}`TauCeti.tendsto_add_mul_nontangentialFilter`). A ray $`(x + ct) + it`,
$`t \to 0^+`, with $`|c| < \alpha` is a nontangential approach
({forward}`TauCeti.tendsto_ray_nontangentialFilter`). In particular, for a positive aperture the
vertical approach $`x + it` is nontangential
({forward}`TauCeti.tendsto_vertical_nontangentialFilter`), so a nontangential limit is also a
vertical limit and the filter is nontrivial.

## Main definitions

* {forward}`TauCeti.nontangentialFilter`: the filter of nontangential approach to $`x` with aperture
  $`\alpha`.

## Main results

* {forward}`TauCeti.nontangentialFilter_hasBasis`: the cones $`\Gamma^{\alpha}_h(x)`, $`0 < h`, form
  a basis.
* {forward}`TauCeti.nontangentialFilter_mono`: the filter is monotone in the aperture.
* {forward}`TauCeti.tendsto_add_mul_nontangentialFilter`: affine maps $`z \mapsto a + b z`,
  $`b > 0`, preserve nontangential approach.
* {forward}`TauCeti.nontangentialFilter_le_nhds`, {forward}`TauCeti.tendsto_im_nontangentialFilter`:
  nontangential approach to $`x` is approach to $`x`, so $`\operatorname{Im} z \to 0`.
* {forward}`TauCeti.eventually_im_pos_nontangentialFilter`: along a nontangential approach,
  eventually $`\operatorname{Im} z > 0`.
* {forward}`TauCeti.tendsto_ray_nontangentialFilter`: straight-line approach inside the cone is
  nontangential; in particular so is vertical approach
  ({forward}`TauCeti.tendsto_vertical_nontangentialFilter`).

## References

* J. B. Garnett, _Bounded Analytic Functions_, revised 1st ed., Springer (2007), Chapter I, §4.
* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. *200*
  (2024), Section 2.
-/

public section

noncomputable section

namespace TauCeti

open Complex Filter Metric Set Topology

open scoped ENNReal

/-- The filter of *nontangential approach* to $`x \in \mathbb{R}` with aperture {lean}`α`: the
neighbourhood filter of {lean}`x` within the cone
$`\Gamma^{\alpha}_{\infty}(x) = \{z : 0 < \operatorname{Im} z,\ |\operatorname{Re} z - x| < \alpha \operatorname{Im} z\}`.
A function $`u` has nontangential limit $`L` at {lean}`x` when
$`\operatorname{Tendsto}(u, \operatorname{nontangentialFilter}(\alpha, x), \mathcal{N}(L))`. -/
def nontangentialFilter (α x : ℝ) : Filter ℂ :=
  𝓝[nontangentialCone α ⊤ x] (x : ℂ)

/-- The defining formula of {name}`TauCeti.nontangentialFilter`. -/
theorem nontangentialFilter_def (α x : ℝ) :
    nontangentialFilter α x = 𝓝[nontangentialCone α ⊤ x] (x : ℂ) :=
  (rfl)

/-- *The truncated cones form a basis of the nontangential filter.* -/
theorem nontangentialFilter_hasBasis (α x : ℝ) :
    (nontangentialFilter α x).HasBasis (fun h : ℝ≥0∞ => 0 < h)
      (fun h => nontangentialCone α h x) := by
  rw [nontangentialFilter_def]
  refine (nhdsWithin_hasBasis nhds_basis_ball _).to_hasBasis (fun ε hε => ?_) (fun h hh => ?_)
  · refine ⟨ENNReal.ofReal (ε / (|α| + 1)), ENNReal.ofReal_pos.2 (by positivity),
      fun z hz => ⟨?_, ?_⟩⟩
    · rw [mem_ball]
      refine (dist_lt_of_mem_nontangentialCone hz).trans_le ?_
      have hz' := mem_nontangentialCone.1 hz
      have him : z.im ≤ ε / (|α| + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz'.1.le).1 hz'.2.2 |>.le
      calc (|α| + 1) * z.im ≤ (|α| + 1) * (ε / (|α| + 1)) := by gcongr
        _ = ε := by field_simp
    · exact nontangentialCone_mono le_rfl le_top x hz
  · obtain ⟨r, -, hr0, hrh⟩ := ENNReal.lt_iff_exists_real_btwn.1 hh
    refine ⟨r, ENNReal.ofReal_pos.1 hr0, fun z ⟨hzb, hz⟩ => ?_⟩
    have hz' := mem_nontangentialCone.1 hz
    refine mem_nontangentialCone.2 ⟨hz'.1, hz'.2.1, ?_⟩
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hrh
    calc z.im = |(z - x).im| := by simp [abs_of_pos hz'.1]
      _ ≤ ‖z - x‖ := abs_im_le_norm _
      _ ≤ r := (mem_ball_iff_norm.1 hzb).le

/-- A truncated cone $`\Gamma^{\alpha}_h(x)` with positive height belongs to the nontangential
filter. -/
theorem nontangentialCone_mem_nontangentialFilter (α x : ℝ) {h : ℝ≥0∞} (hh : 0 < h) :
    nontangentialCone α h x ∈ nontangentialFilter α x :=
  (nontangentialFilter_hasBasis α x).mem_of_mem hh

/-- The nontangential filter at {lean}`x` is finer than the neighbourhood filter of {lean}`x`. -/
theorem nontangentialFilter_le_nhds (α x : ℝ) : nontangentialFilter α x ≤ 𝓝 (x : ℂ) :=
  nhdsWithin_le_nhds

/-- Along a nontangential approach to the real axis, $`\operatorname{Im} z \to 0`. -/
theorem tendsto_im_nontangentialFilter (α x : ℝ) :
    Tendsto Complex.im (nontangentialFilter α x) (𝓝 0) := by
  simpa using (continuous_im.tendsto (x : ℂ)).mono_left (nontangentialFilter_le_nhds α x)

/-- Along a nontangential approach to the real axis, eventually $`\operatorname{Im} z > 0`. -/
theorem eventually_im_pos_nontangentialFilter (α x : ℝ) :
    ∀ᶠ z in nontangentialFilter α x, 0 < z.im :=
  eventually_mem_nhdsWithin.mono fun _ hz ↦ (mem_nontangentialCone.1 hz).1

/-- Along a nontangential approach to {lean}`x`, eventually $`\operatorname{Im} z > 0` and
$`|\operatorname{Re} z - x| \le \delta / 2`. -/
theorem eventually_nontangentialFilter_abs_re_sub_le (α x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z in nontangentialFilter α x, 0 < z.im ∧ |z.re - x| ≤ δ / 2 := by
  have hη : 0 < δ / (2 * (|α| + 1)) := by positivity
  filter_upwards [nontangentialCone_mem_nontangentialFilter α x (ENNReal.ofReal_pos.2 hη)] with z hz
  obtain ⟨hz0, hzα, hzη⟩ := mem_nontangentialCone.1 hz
  have hzη' : z.im < δ / (2 * (|α| + 1)) := (ENNReal.ofReal_lt_ofReal_iff hη).1 hzη
  refine ⟨hz0, ?_⟩
  have h1 : α * z.im ≤ (|α| + 1) * z.im := by nlinarith [le_abs_self α]
  have h2 : (|α| + 1) * z.im ≤ (|α| + 1) * (δ / (2 * (|α| + 1))) := by gcongr
  have h3 : (|α| + 1) * (δ / (2 * (|α| + 1))) = δ / 2 := by field_simp
  linarith

/-- The nontangential filter grows with the aperture: a nontangential limit for cones of aperture
{lean}`β` is one for cones of every aperture $`\alpha \le \beta`. -/
theorem nontangentialFilter_mono {α β : ℝ} (hαβ : α ≤ β) (x : ℝ) :
    nontangentialFilter α x ≤ nontangentialFilter β x :=
  nhdsWithin_mono _ (nontangentialCone_mono hαβ le_rfl x)

/-- *Affine maps preserve nontangential approach.* For $`b > 0`, $`z \mapsto a + b z` maps
nontangential approach to {lean}`x` into nontangential approach, with the same aperture, to
$`a + b x`. -/
theorem tendsto_add_mul_nontangentialFilter (a : ℝ) {b : ℝ} (hb : 0 < b) (α x : ℝ) :
    Tendsto (fun z : ℂ ↦ (a : ℂ) + b * z) (nontangentialFilter α x)
      (nontangentialFilter α (a + b * x)) := by
  rw [nontangentialFilter_def, nontangentialFilter_def]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun z : ℂ ↦ (a : ℂ) + b * z := by fun_prop
    have := (hc.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := nontangentialCone α ⊤ x))
    simpa using this
  · filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨hz0, hzα, -⟩ := mem_nontangentialCone.1 hz
    have him : ((a : ℂ) + b * z).im = b * z.im := by simp
    have hre : ((a : ℂ) + b * z).re - (a + b * x) = b * (z.re - x) := by
      simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
      ring
    refine mem_nontangentialCone.2 ⟨?_, ?_, ENNReal.ofReal_lt_top⟩
    · rw [him]
      positivity
    · rw [him, hre, abs_mul, abs_of_pos hb]
      nlinarith

/-- *Straight-line approach inside the cone is nontangential.* For $`|c| < \alpha`, the ray
$`(x + ct) + it \to x` nontangentially as $`t \to 0^+`. -/
theorem tendsto_ray_nontangentialFilter {α c : ℝ} (hc : |c| < α) (x : ℝ) :
    Tendsto (fun t : ℝ => ((x + c * t : ℝ) : ℂ) + t * I) (𝓝[>] 0) (nontangentialFilter α x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun t : ℝ => ((x + c * t : ℝ) : ℂ) + t * I) (𝓝 0)
        (𝓝 (((x + c * 0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
      ((by fun_prop : Continuous fun t : ℝ => ((x + c * t : ℝ) : ℂ) + t * I).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine mem_nontangentialCone.2 ⟨by simpa using ht, ?_, by simp⟩
    simpa [abs_mul, abs_of_pos ht] using mul_lt_mul_of_pos_right hc ht

/-- *Vertical approach is nontangential.* For a positive aperture, $`x + it \to x` nontangentially
as $`t \to 0^+`. -/
theorem tendsto_vertical_nontangentialFilter {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (nontangentialFilter α x) := by
  simpa using tendsto_ray_nontangentialFilter (c := 0) (by simpa using hα) x

/-- For a positive aperture the nontangential filter is nontrivial. -/
theorem nontangentialFilter_neBot {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (nontangentialFilter α x).NeBot :=
  (tendsto_vertical_nontangentialFilter hα x).neBot

/-- *A nontangential limit is a vertical limit.* -/
theorem tendsto_vertical_of_tendsto_nontangentialFilter {E : Type*} [TopologicalSpace E]
    {α : ℝ} (hα : 0 < α) {x : ℝ} {u : ℂ → E} {L : E}
    (hu : Tendsto u (nontangentialFilter α x) (𝓝 L)) :
    Tendsto (fun t : ℝ => u ((x : ℂ) + t * I)) (𝓝[>] 0) (𝓝 L) :=
  hu.comp (tendsto_vertical_nontangentialFilter hα x)

/-- If {lean}`u` has nontangential limit {lean}`L` at {lean}`x` along cones of aperture {lean}`α`,
then $`M^{\alpha}_h u(x) \le \|L\|_e + 1` for some height $`h > 0`; in particular, the nontangential
maximal function of {lean}`u` over a short enough cone is finite at {lean}`x`. -/
theorem exists_nontangentialMaximalFunction_le_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    {α x : ℝ} {u : ℂ → E} {L : E} (hu : Tendsto u (nontangentialFilter α x) (𝓝 L)) :
    ∃ h : ℝ≥0∞, 0 < h ∧ nontangentialMaximalFunction α h u x ≤ ‖L‖ₑ + 1 := by
  have hball : ∀ᶠ z in nontangentialFilter α x, ‖u z‖ₑ ≤ ‖L‖ₑ + 1 := by
    filter_upwards [hu.eventually (ball_mem_nhds L one_pos)] with z hz
    rw [dist_eq_norm] at hz
    calc ‖u z‖ₑ = ‖L + (u z - L)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖L‖ₑ + ‖u z - L‖ₑ := eNorm_add_le _ _
      _ ≤ ‖L‖ₑ + 1 := by
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 hz.le
  obtain ⟨h, hh, hsub⟩ := (nontangentialFilter_hasBasis α x).eventually_iff.1 hball
  exact ⟨h, hh, nontangentialMaximalFunction_le_iff.2 hsub⟩

end TauCeti
