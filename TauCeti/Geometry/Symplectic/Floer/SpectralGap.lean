/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Estimate
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Rectangle
import scripts.DocRoles

set_option doc.verso true

/-!
# The stationary cylinder estimate on the whole cylinder

Let $`(V, \omega)` be a symplectic vector space, $`J_t` a continuous family of almost complex
structures and $`S_t` a continuous family of endomorphisms, with associated forms
$`g_t = \omega(\cdot, J_t \cdot)`. The stationary cylinder operator
$`D \xi = \partial s \xi + J_t (\partial t \xi - S_t \xi)` of
{name}`TauCeti.Floer.stationaryCylinderOperator` describes the linearized Floer equation on a
cylindrical end asymptotic to an orbit with linearized Hamiltonian vector field $`S_t`. The file
{module}`TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Estimate` bounds $`D` below in $`L^2`
on finite strips $`[a, b] \times [0, 1]`, for maps vanishing on the two boundary slices. This file
proves the estimate on the whole cylinder for maps decaying as $`|s| \to \infty`, and for the
weighted operators $`D - \delta` with $`\delta` close to $`0`.

*The spectral gap.* If the return map $`\Psi(1)` of $`\zeta' = S_t \zeta` satisfies
$`\det (1 - \Psi(1)) \ne 0` and every $`J_t` is $`\omega`-tame, there is a constant $`C` with

$`\int_0^1 g_t(\zeta, \zeta)\, dt \le C \int_0^1 g_t(A \zeta, A \zeta)\, dt`

for every $`C^1` loop $`\zeta` with $`\zeta 1 = \zeta 0`, where
$`A \zeta = J_t (\zeta' - S_t \zeta)` is the asymptotic operator
({name}`TauCeti.Floer.exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator`).
For compatible $`J_t` and infinitesimally symplectic $`S_t`, $`A` is symmetric for the pairing
$`\int_0^1 g_t` ({name}`TauCeti.Floer.integral_associatedBilinForm_asymptoticOperator_comm`), and
the estimate bounds $`A` away from $`0` in this norm: a loop with $`A \zeta = \lambda \zeta` and
$`C \lambda^2 < 1` has $`\int_0^1 g_t(\zeta, \zeta) = 0`.

*The stationary cylinder estimate.* Let every $`J_t` be $`\omega`-compatible and every $`S_t`
infinitesimally symplectic, and let $`\xi` be a $`C^2` map of the cylinder, of period one in $`t`,
which tends to zero together with $`\partial t \xi` as $`|s| \to \infty`, uniformly in $`t`, and
whose image $`D \xi` is square integrable on $`\mathbb{R} \times [0, 1]`. Letting the strip
$`[a, b] \times [0, 1]` exhaust the cylinder in the energy identity
{name}`TauCeti.Floer.setIntegral_associatedBilinForm_stationaryCylinderOperator`, whose boundary
terms vanish in the limit, gives

$`\int (g(\partial s \xi, \partial s \xi) + g(\partial t \xi - S \xi, \partial t \xi - S \xi)) \le \int g(D \xi, D \xi)`

with both sides finite
({forward}`TauCeti.Floer.integrableOn_and_setIntegral_le_setIntegral_stationaryCylinderOperator`).
If moreover $`\det (1 - \Psi(1)) \ne 0`, the spectral gap on each slice $`s = \operatorname{const}`
bounds $`\int_0^1 g(\xi, \xi)` by $`C \int_0^1 g(\partial t \xi - S \xi, \partial t \xi - S \xi)`,
and hence

$`\int g(\xi, \xi) \le C \int g(D \xi, D \xi)`

over the cylinder, with a constant $`C` independent of $`\xi`
({forward}`TauCeti.Floer.exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator`).
Together these control $`\xi`, $`\partial s \xi` and $`\partial t \xi - S \xi` in $`L^2` by
$`D \xi`. This is the a priori estimate which, on the Sobolev completion, makes $`D` injective with
closed range at a nondegenerate orbit.

*The weighted operator.* Conjugating $`D` by the weight $`e^{\delta s}` gives $`D - \delta`, the
stationary cylinder operator of $`S_t - \delta J_t`
({name}`TauCeti.Floer.stationaryCylinderOperator_exp_smul`). For compatible $`J_t` the family
$`S_t - \delta J_t` is again infinitesimally symplectic, and if $`\det (1 - \Psi(1)) \ne 0` its
return map stays nondegenerate for all small $`\delta`
({name}`TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero`). So the estimate
holds for $`D - \delta` for every weight $`\delta` close to $`0`
({forward (full := TauCeti.Floer.eventually_exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul)}`Floer.eventually_exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul`),
in particular at a nondegenerate orbit of a Hamiltonian (the theorem of the same name in
{name}`TauCeti.SymplecticForm`): this is the estimate for the linearized operator on the weighted
spaces of maps decaying like $`e^{-\delta s}`.

The Sobolev realizations of $`A` and $`D`, their surjectivity and the Fredholm theory of the
linearized operator on a punctured domain are not treated here.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operator $`\partial s + A` at a nondegenerate orbit.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. 45 (1992), 1303–1360.
* A. Floer, _The unregularized gradient flow of the symplectic action_, Comm. Pure Appl. Math. 41
  (1988), 775–813.
-/

public section

open Function Filter Set MeasureTheory Topology
open scoped Manifold NNReal

namespace TauCeti

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → AlmostComplexStructure V} {S : ℝ → V →L[ℝ] V}

section Cylinder

variable {ξ : ℝ × ℝ → V}

/-- *The energy estimate of the stationary cylinder operator.* Let each $`J_t` be
{lean}`ω`-compatible and depend continuously on $`t`, and let each $`S_t` be infinitesimally
symplectic. Let {lean}`ξ` be a $`C^2` map of period one in $`t` which tends to zero together with
$`\partial t \xi` as $`|s| \to \infty`, uniformly in $`t`, and such that $`g(D \xi, D \xi)` is
integrable on $`\mathbb{R} \times [0, 1]`, where $`g_t = \omega(\cdot, J_t \cdot)`. Then
$`g(\partial s \xi, \partial s \xi) + g(\partial t \xi - S \xi, \partial t \xi - S \xi)` is
integrable on $`\mathbb{R} \times [0, 1]`, with integral at most that of $`g(D \xi, D \xi)`. No
nondegeneracy is needed. -/
theorem integrableOn_and_setIntegral_le_setIntegral_stationaryCylinderOperator
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S) (hξ : ContDiff ℝ 2 ξ)
    (hper : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (hdecay : Tendsto (fun z ↦ (ξ z, fderiv ℝ ξ z stdComplexLineImag))
      (comap Prod.fst (cocompact ℝ)) (𝓝 0))
    (hD : IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2)
      (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z))
      (univ ×ˢ Icc 0 1)) :
    IntegrableOn (fun z ↦
        ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
            (fderiv ℝ ξ z stdComplexLineReal) +
          ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
            (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) (univ ×ˢ Icc 0 1) ∧
      ∫ z in univ ×ˢ Icc 0 1,
          (ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
              (fderiv ℝ ξ z stdComplexLineReal) +
            ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))
              (fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z))) ≤
        ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
          (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) := by
  have hg0 (t : ℝ) (v : V) := (hJ t).associatedBilinForm_self_nonneg v
  set Φ : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..1,
    ω (fderiv ℝ ξ (s, t) stdComplexLineImag - S t (ξ (s, t))) (ξ (s, t))
  have hΦ : Tendsto Φ (cocompact ℝ) (𝓝 0) := tendsto_integral_slicePairing hSc hdecay
  -- The boundary terms of the energy identity over `[-n, n] × [0, 1]` vanish as `n → ∞`.
  have he : Tendsto (fun n : ℕ ↦ Φ (-(n : ℝ)) - Φ n) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ ↦ Φ (-(n : ℝ))) atTop (𝓝 0) :=
      hΦ.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).mono_right
        atBot_le_cocompact)
    have h₂ : Tendsto (fun n : ℕ ↦ Φ n) atTop (𝓝 0) :=
      hΦ.comp (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)
    simpa using h₁.sub h₂
  have hEc := continuous_associatedBilinForm_add_apply_self (ω := ω) hJc hSc
    (hξ.of_le (by norm_num))
  refine integrableOn_univ_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le_add measurableSet_Icc
    (fun z _ ↦ add_nonneg (hg0 _ _) (hg0 _ _)) (fun z _ ↦ hg0 _ _)
    (fun n ↦ hEc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)) hD he
    fun n ↦ ?_
  have h := setIntegral_associatedBilinForm_stationaryCylinderOperator
    (fun t ↦ (hJ t).invariant) hJc hS hSc hξ hper
    (show -(n : ℝ) ≤ n by linarith [n.cast_nonneg (α := ℝ)])
  simp only [Φ] at h ⊢
  linarith

/-- *The estimate of the stationary cylinder operator at a nondegenerate orbit.* Let each $`J_t` be
{lean}`ω`-compatible and depend continuously on $`t`, let each $`S_t` be infinitesimally symplectic,
and suppose that $`\det (1 - \Psi(1)) \ne 0` for the return map $`\Psi(1)` of $`\zeta' = S_t \zeta`.
Then there is a constant $`C \ge 0` with the following property. For every $`C^2` map $`\xi` of
period one in $`t` which tends to zero together with $`\partial t \xi` as $`|s| \to \infty`,
uniformly in $`t`, and such that $`g(D \xi, D \xi)` is integrable on $`\mathbb{R} \times [0, 1]`,
where $`g_t = \omega(\cdot, J_t \cdot)`, the function $`g(\xi, \xi)` is integrable on
$`\mathbb{R} \times [0, 1]` and $`\int g(\xi, \xi) \le C \int g(D \xi, D \xi)`. -/
theorem exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous fun p : ℝ × V ↦ J p.1 p.2)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      Tendsto (fun z ↦ (ξ z, fderiv ℝ ξ z stdComplexLineImag))
        (comap Prod.fst (cocompact ℝ)) (𝓝 0) →
      IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2)
        (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z))
        (univ ×ˢ Icc 0 1) →
      IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) (univ ×ˢ Icc 0 1) ∧
        ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (ξ z) (ξ z) ≤
          C * ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (stationaryCylinderOperator J S ξ z) (stationaryCylinderOperator J S ξ z) := by
  obtain ⟨C, hC, hgap⟩ :=
    exists_forall_integral_associatedBilinForm_le_mul_integral_asymptoticOperator
      (fun t ↦ (hJ t).tames) hJc hSc hdet
  refine ⟨C, hC, fun ξ hξ hper hdecay hD ↦ ?_⟩
  have hg0 (t : ℝ) (v : V) := (hJ t).associatedBilinForm_self_nonneg v
  have hgc {p : ℝ × ℝ → V} (hp : Continuous p) :=
    continuous_associatedBilinForm_apply_self (ω := ω) hJc hp
  have hdξ : Continuous (fderiv ℝ ξ) := hξ.continuous_fderiv (by norm_num)
  set w : ℝ × ℝ → V := fun z ↦ fderiv ℝ ξ z stdComplexLineImag - S z.2 (ξ z)
  have hwc : Continuous w :=
    (hdξ.clm_apply continuous_const).sub ((hSc.comp continuous_snd).clm_apply hξ.continuous)
  set E : ℝ × ℝ → ℝ := fun z ↦
    ω.associatedBilinForm (J z.2) (fderiv ℝ ξ z stdComplexLineReal)
        (fderiv ℝ ξ z stdComplexLineReal) + ω.associatedBilinForm (J z.2) (w z) (w z)
  obtain ⟨hEi, hEle⟩ := integrableOn_and_setIntegral_le_setIntegral_stationaryCylinderOperator
    hJ hJc hS hSc hξ hper hdecay hD
  -- On each slice the spectral gap bounds `∫₀¹ g(ξ, ξ)` by `C ∫₀¹ g(w, w)`, `w = ∂t ξ - S ξ`.
  have hslice (s : ℝ) : ∫ t in Icc (0 : ℝ) 1, ω.associatedBilinForm (J t) (ξ (s, t)) (ξ (s, t)) ≤
      C * ∫ t in Icc (0 : ℝ) 1, ω.associatedBilinForm (J t) (w (s, t)) (w (s, t)) := by
    have hζ : ContDiff ℝ 1 fun t ↦ ξ (s, t) :=
      (hξ.comp (contDiff_prodMk_right s)).of_le (by norm_num)
    have hA (t : ℝ) : ω.associatedBilinForm (J t) (asymptoticOperator J S (fun t ↦ ξ (s, t)) t)
        (asymptoticOperator J S (fun t ↦ ξ (s, t)) t) =
          ω.associatedBilinForm (J t) (w (s, t)) (w (s, t)) := by
      have hd : deriv (fun t ↦ ξ (s, t)) t = fderiv ℝ ξ (s, t) stdComplexLineImag := by
        rw [stdComplexLineImag_eq]
        exact (hasDerivAt_slice_right (hξ.differentiable (by norm_num) _)).deriv
      rw [asymptoticOperator_def, hd]
      exact ω.associatedBilinForm_apply_apply_self_eq (J t) _
    have h := hgap hζ (by simpa using hper s 0)
    simp only [hA] at h
    rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  -- Integrating over the strips and letting them exhaust the cylinder.
  have hξi := integrableOn_univ_prod_and_setIntegral_le_of_setIntegral_Icc_prod_le_add (e := 0)
    measurableSet_Icc (fun z _ ↦ hg0 _ _) (fun z _ ↦ mul_nonneg hC (add_nonneg (hg0 _ _) (hg0 _ _)))
    (fun n ↦ (hgc hξ.continuous).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)) (hEi.const_mul C) tendsto_const_nhds fun n ↦ by
      rw [Pi.zero_apply, add_zero, integral_const_mul]
      have hwi : IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2) (w z) (w z))
          (Icc (-(n : ℝ)) n ×ˢ Icc 0 1) :=
        (hgc hwc).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      refine (setIntegral_rect_le_mul_of_forall_setIntegral_le
        ((hgc hξ.continuous).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)) hwi fun s _ ↦ hslice s).trans
        (mul_le_mul_of_nonneg_left (setIntegral_mono_on hwi ?_
          (measurableSet_Icc.prod measurableSet_Icc) fun z _ ↦ ?_) hC)
      · exact (continuous_associatedBilinForm_add_apply_self hJc hSc (hξ.of_le (by norm_num)))
          |>.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      · exact le_add_of_nonneg_left (hg0 _ _)
  refine ⟨hξi.1, hξi.2.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hEle hC

/-- *The weighted estimate on the whole cylinder.* Let each $`J_t` be {lean}`ω`-compatible and
depend continuously on $`t`, let each $`S_t` be infinitesimally symplectic, and suppose that
$`\det (1 - \Psi(1)) \ne 0` for the return map $`\Psi(1)` of $`\zeta' = S_t \zeta`. Then for every
weight $`\delta` close enough to $`0` there is a constant $`C \ge 0` such that every $`C^2` map
$`\xi` of period one in $`t`, which tends to zero together with $`\partial t \xi` as
$`|s| \to \infty` and for which $`g((D - \delta) \xi, (D - \delta) \xi)` is integrable on
$`\mathbb{R} \times [0, 1]`, satisfies
$`\int g(\xi, \xi) \le C \int g((D - \delta) \xi, (D - \delta) \xi)` there, for
$`g_t = \omega(\cdot, J_t \cdot)`. The weighted operator $`D - \delta` is the stationary cylinder
operator of $`S_t - \delta J_t` ({name}`stationaryCylinderOperator_sub_smul`), whose return map
stays nondegenerate for small $`\delta`
({name}`eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero`). -/
theorem eventually_exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul
    (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous J)
    (hS : ∀ t v w, ω (S t v) w + ω v (S t w) = 0) (hSc : Continuous S)
    (hdet : LinearMap.det ((1 - dysonSeriesLeft S 1 : V →L[ℝ] V) : V →ₗ[ℝ] V) ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      Tendsto (fun z ↦ (ξ z, fderiv ℝ ξ z stdComplexLineImag))
        (comap Prod.fst (cocompact ℝ)) (𝓝 0) →
      IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2)
        (stationaryCylinderOperator J S ξ z - δ • ξ z)
        (stationaryCylinderOperator J S ξ z - δ • ξ z)) (univ ×ˢ Icc 0 1) →
      IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) (univ ×ˢ Icc 0 1) ∧
        ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (ξ z) (ξ z) ≤
          C * ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (stationaryCylinderOperator J S ξ z - δ • ξ z)
            (stationaryCylinderOperator J S ξ z - δ • ξ z) := by
  have hJo : Continuous fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap :=
    AlmostComplexStructure.continuous_iff.1 hJc
  have hJc' : Continuous fun p : ℝ × V ↦ J p.1 p.2 := by
    simpa using (hJo.comp continuous_fst).clm_apply continuous_snd
  filter_upwards [eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero hSc hJc hdet]
    with δ hdetδ
  obtain ⟨C, hC, hest⟩ := exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator hJ hJc'
    (fun t ↦ sub_smul_apply_add_apply_eq_zero (hJ t).invariant (hS t) δ)
    (hSc.sub (hJo.const_smul δ)) hdetδ
  refine ⟨C, hC, fun ξ hξ hper hdecay hD ↦ ?_⟩
  simp only [← stationaryCylinderOperator_sub_smul] at hD ⊢
  exact hest ξ hξ hper hdecay hD

end Cylinder

end Floer

namespace SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

open Floer in
/-- *The weighted stationary cylinder estimate at a nondegenerate orbit.* Let {lean}`x` be an orbit
of a jointly $`C^2` time-dependent Hamiltonian {lean}`H` whose suspended vector field is globally
Lipschitz, with $`x(0)` a nondegenerate fixed point of the time-one map, let $`J_t` be a continuous
family of {lean}`ω`-compatible structures, and let $`D = \partial s + J_t (\partial t - S_t)` be the
stationary cylinder operator along {lean}`x`, with $`S_t = dX_{H_t}(x(t))`. Then for every weight
$`\delta` close enough to $`0` there is a constant $`C \ge 0` such that every $`C^2` map $`\xi` of
period one in $`t`, which tends to zero together with $`\partial t \xi` as $`|s| \to \infty` and for
which $`g((D - \delta) \xi, (D - \delta) \xi)` is integrable on $`\mathbb{R} \times [0, 1]`,
satisfies $`\int g(\xi, \xi) \le C \int g((D - \delta) \xi, (D - \delta) \xi)` there, for
$`g_t = \omega(\cdot, J_t \cdot)`. By {name}`TauCeti.Floer.stationaryCylinderOperator_exp_smul`,
$`D - \delta` is $`D` conjugated by the weight $`e^{\delta s}`. -/
theorem eventually_exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0))
    {J : ℝ → AlmostComplexStructure V} (hJ : ∀ t, ω.Compatible (J t)) (hJc : Continuous J) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∃ C, 0 ≤ C ∧ ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ →
      (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      Tendsto (fun z ↦ (ξ z, fderiv ℝ ξ z stdComplexLineImag))
        (comap Prod.fst (cocompact ℝ)) (𝓝 0) →
      IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2)
        (Floer.stationaryCylinderOperator J
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z - δ • ξ z)
        (Floer.stationaryCylinderOperator J
          (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z - δ • ξ z))
        (univ ×ˢ Icc 0 1) →
      IntegrableOn (fun z ↦ ω.associatedBilinForm (J z.2) (ξ z) (ξ z)) (univ ×ˢ Icc 0 1) ∧
        ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2) (ξ z) (ξ z) ≤
          C * ∫ z in univ ×ˢ Icc 0 1, ω.associatedBilinForm (J z.2)
            (Floer.stationaryCylinderOperator J
              (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z - δ • ξ z)
            (Floer.stationaryCylinderOperator J
              (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) ξ z - δ • ξ z) :=
  Floer.eventually_exists_setIntegral_le_mul_setIntegral_stationaryCylinderOperator_sub_smul
    (S := fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) hJ hJc
    (fun t ↦ ω.apply_fderiv_hamiltonianVectorField_add
      (hH.comp (contDiff_prodMk_right t)).contDiffAt)
    (ω.continuous_fderiv_hamiltonianVectorField_comp hH
      (continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt))
    (ω.det_one_sub_dysonSeriesLeft_ne_zero_of_isNondegenerateFixedPt hX hH hx hnd)

end SymplecticForm

end TauCeti
