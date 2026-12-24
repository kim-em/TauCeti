/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Rectangle
import TauCeti.Topology.Instances.Real.TSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`W^{1,2}` energy density of a section

For a map $`\xi : \mathbb{R} \times \mathbb{R} \to V` into a normed space, the $`W^{1,2}` energy
density $`\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2`
({forward}`TauCeti.Floer.sobolevDensity`) is the integrand of the squared $`W^{1,2}` norm of $`\xi`
in the coordinates $`(s, t)`, the derivatives being taken along the coordinate vectors
{name}`TauCeti.stdComplexLineReal` and {name}`TauCeti.stdComplexLineImag`. It is the energy that the
semi-Fredholm and other linear estimates of the linearized Floer operator control. The file also
records the derivatives of a section cut off by a function of $`s`.

## Main results

* {forward}`TauCeti.Floer.sobolevDensity_nonneg`,
  {forward}`TauCeti.Floer.norm_sq_le_sobolevDensity`: the density is nonnegative and bounds
  $`\|\xi\|^2`.
* {forward}`TauCeti.Floer.abs_det_mul_norm_sq_le_mul_sobolevDensity`: a pointwise bound
  $`\det d\varphi \, \|\eta \circ \varphi\|^2 \le (1 + N)^2 \|\xi\|^2` turns into a bound of
  $`|\det d\varphi| \, \|\eta \circ \varphi\|^2` by the density of $`\xi`.
* {forward}`TauCeti.Floer.continuous_sobolevDensity`,
  {forward}`TauCeti.Floer.continuousAt_sobolevDensity`: the density of a $`C^1` map is continuous,
  and that of a map $`C^1` at a point is continuous there.
* {forward}`TauCeti.Floer.sobolevDensity_congr_of_eventuallyEq`: the density at $`z` depends only on
  the germ of the map at $`z`.
* {forward}`TauCeti.Floer.integrableOn_sobolevDensity_of_eventuallyEq_zero`: a map with continuous
  density that vanishes beyond some $`N` in $`s` has integrable density over every half-cylinder
  $`(a, \infty) \times [0, 1]`.
* {forward}`TauCeti.Floer.fderiv_smul_fst_apply_stdComplexLineReal`,
  {forward}`TauCeti.Floer.fderiv_smul_fst_apply_stdComplexLineImag`: the derivatives of a section
  cut off by a function $`\beta(s)` are
  $`\partial_s (\beta \xi) = \beta \, \partial_s \xi + \beta' \xi` and
  $`\partial_t (\beta \xi) = \beta \, \partial_t \xi`.
* {forward}`TauCeti.Floer.sobolevDensity_add_le`: the density of $`\xi_1 + \xi_2` is at most twice
  the sum of the densities of $`\xi_1` and $`\xi_2`;
  {forward}`TauCeti.Floer.setIntegral_sobolevDensity_add_le` integrates this over a measurable set.
* {forward}`TauCeti.Floer.setLIntegral_le_ofReal_mul_setIntegral_sobolevDensity`: on a compact set
  where a conformal weight $`\rho` is at most $`B`, the weighted energy
  $`\int (\rho \|\xi\|^2 + \|\partial_s \xi\|^2 + \|\partial_t \xi\|^2)` is at most $`B + 1` times
  the $`W^{1,2}` energy.
* {forward}`TauCeti.Floer.setIntegral_norm_sq_le_setIntegral_sobolevDensity`: the density bounds
  $`\|\xi\|^2`, so on a compact set where a $`C^1` map $`g` equals $`\eta`, the energy of $`g`
  bounds the $`L^2` norm of $`\eta`.
* {forward}`TauCeti.Floer.setIntegral_sobolevDensity_le_of_eventuallyEq_one`: if $`\beta = 1` near
  every point of $`s` and $`s \subseteq t` with $`t` compact, the energy of $`\xi` on $`s` is at
  most that of $`\beta \xi` on $`t`.
* {forward}`TauCeti.Floer.setIntegral_sobolevDensity_eq_of_forall_notMem_Ioo`,
  {forward}`TauCeti.Floer.setIntegral_sobolevDensity_eq_setIntegral_comp_add`: the energy over a
  half-cylinder of a map vanishing outside a band is its energy over the band, or that of its
  translate over the translated band.
-/

public section

open MeasureTheory Set ContinuousLinearMap
open scoped Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The $`W^{1,2}` energy density $`\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2` of a
map $`\xi : \mathbb{R} \times \mathbb{R} \to V`. -/
noncomputable def sobolevDensity (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ :=
  ‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2

theorem sobolevDensity_apply (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    sobolevDensity ξ z =
      ‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
        ‖ξ z‖ ^ 2 :=
  (rfl)

theorem sobolevDensity_nonneg (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : 0 ≤ sobolevDensity ξ z := by
  rw [sobolevDensity_apply]
  positivity

/-- The energy density bounds the squared norm:
$`\|\xi(z)\|^2 \le \operatorname{sobolevDensity}(\xi, z)`. -/
theorem norm_sq_le_sobolevDensity (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    ‖ξ z‖ ^ 2 ≤ sobolevDensity ξ z := by
  rw [sobolevDensity_apply]
  nlinarith [sq_nonneg ‖fderiv ℝ ξ z stdComplexLineReal‖,
    sq_nonneg ‖fderiv ℝ ξ z stdComplexLineImag‖]

/-- If $`\det d\varphi \, \|\eta \circ \varphi\|^2 \le (1 + N)^2 \|\xi\|^2` at {lean}`ζ` with
$`\det d\varphi > 0` and $`0 \le N \le B`, then $`|\det d\varphi| \, \|\eta \circ \varphi\|^2` is at
most $`(1 + B)^2` times the energy density of {lean}`ξ` at {lean}`ζ`. This is the pointwise
comparison by which the energy of the pullback {lean}`ξ` of a form {lean}`η` to an end bounds the
$`L^2` norm of {lean}`η` on that end, after changing variables along a holomorphic end chart
{lean}`φ`. -/
theorem abs_det_mul_norm_sq_le_mul_sobolevDensity {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} {η : ℝ × ℝ → E} {ξ : ℝ × ℝ → V} {N B : ℝ}
    (hdet : 0 < (fderiv ℝ φ ζ).det)
    (h : (fderiv ℝ φ ζ).det * ‖η (φ ζ)‖ ^ 2 ≤ (1 + N) ^ 2 * ‖ξ ζ‖ ^ 2) (hN : 0 ≤ N)
    (hB : N ≤ B) :
    |(fderiv ℝ φ ζ).det| * ‖η (φ ζ)‖ ^ 2 ≤ (1 + B) ^ 2 * sobolevDensity ξ ζ := by
  rw [abs_of_pos hdet]
  exact h.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    (norm_sq_le_sobolevDensity ξ ζ) (sq_nonneg _) (sq_nonneg _))

/-- The zero map has zero energy density. -/
@[simp]
theorem sobolevDensity_zero (z : ℝ × ℝ) : sobolevDensity (0 : ℝ × ℝ → V) z = 0 := by
  simp [sobolevDensity_apply]

/-- The $`W^{1,2}` energy density of a map that is $`C^1` at {lean}`z` is continuous at {lean}`z`.
-/
theorem continuousAt_sobolevDensity {ξ : ℝ × ℝ → V} {z : ℝ × ℝ} (hξ : ContDiffAt ℝ 1 ξ z) :
    ContinuousAt (sobolevDensity ξ) z := by
  have := hξ.continuousAt_fderiv one_ne_zero
  have := hξ.continuousAt
  simp only [funext (sobolevDensity_apply ξ)]
  fun_prop

/-- The $`W^{1,2}` energy density of a $`C^1` map is continuous. -/
theorem continuous_sobolevDensity {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) :
    Continuous (sobolevDensity ξ) :=
  continuous_iff_continuousAt.2 fun _ ↦ continuousAt_sobolevDensity hξ.contDiffAt

/-- Two maps that agree near {lean}`z` have the same energy density at {lean}`z`. -/
theorem sobolevDensity_congr_of_eventuallyEq {ξ η : ℝ × ℝ → V} {z : ℝ × ℝ}
    (h : ξ =ᶠ[𝓝 z] η) :
    sobolevDensity ξ z = sobolevDensity η z := by
  rw [sobolevDensity_apply, sobolevDensity_apply, h.fderiv_eq, h.eq_of_nhds]

/-- A map with continuous $`W^{1,2}` energy density (for instance a $`C^1` map,
{name}`continuous_sobolevDensity`) that vanishes near every point beyond {lean}`N` in the
longitudinal coordinate has integrable density over every half-cylinder
$`(a, \infty) \times [0, 1]`. -/
theorem integrableOn_sobolevDensity_of_eventuallyEq_zero {g : ℝ × ℝ → V}
    (hg : Continuous (sobolevDensity g)) {N : ℝ} (hzero : ∀ ζ : ℝ × ℝ, N < ζ.1 → g =ᶠ[𝓝 ζ] 0)
    (a : ℝ) : IntegrableOn (sobolevDensity g) (Ioi a ×ˢ Icc 0 1) := by
  have hK : IsCompact (Icc a N ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  refine (hg.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod measurableSet_Icc) fun ζ hζ ↦ ?_
  have hζN : N < ζ.1 := by
    by_contra! h
    exact hζ.2 ⟨⟨le_of_lt hζ.1.1, h⟩, hζ.1.2⟩
  rw [sobolevDensity_congr_of_eventuallyEq (hzero ζ hζN), sobolevDensity_zero]

/-- The $`s`-derivative of a section cut off by a function $`\beta(s)`:
$`\partial_s (\beta \xi) = \beta \, \partial_s \xi + \beta' \xi`.
-/
theorem fderiv_smul_fst_apply_stdComplexLineReal {ξ : ℝ × ℝ → V} {β : ℝ → ℝ} {β' : ℝ}
    {z : ℝ × ℝ} (hβ : HasDerivAt β β' z.1) (hξ : DifferentiableAt ℝ ξ z) :
    fderiv ℝ (fun w ↦ β w.1 • ξ w) z stdComplexLineReal =
      β z.1 • fderiv ℝ ξ z stdComplexLineReal + β' • ξ z := by
  have hd : HasFDerivAt (fun w : ℝ × ℝ ↦ β w.1 • ξ w) _ z :=
    (hβ.hasFDerivAt.comp z hasFDerivAt_fst).smul hξ.hasFDerivAt
  rw [hd.fderiv]
  simp [stdComplexLineReal_eq, add_comm]

/-- The $`t`-derivative of a section cut off by a function $`\beta(s)`:
$`\partial_t (\beta \xi) = \beta \, \partial_t \xi`. -/
theorem fderiv_smul_fst_apply_stdComplexLineImag {ξ : ℝ × ℝ → V} {β : ℝ → ℝ} {z : ℝ × ℝ}
    (hβ : DifferentiableAt ℝ β z.1) :
    fderiv ℝ (fun w ↦ β w.1 • ξ w) z stdComplexLineImag =
      β z.1 • fderiv ℝ ξ z stdComplexLineImag := by
  by_cases hξ : DifferentiableAt ℝ ξ z
  · have hd : HasFDerivAt (fun w : ℝ × ℝ ↦ β w.1 • ξ w) _ z :=
      (hβ.hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst).smul hξ.hasFDerivAt
    rw [hd.fderiv]
    simp [stdComplexLineImag_eq]
  have hβ' : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ β w.1) z := hβ.comp z differentiableAt_fst
  by_cases hp : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ β w.1 • ξ w) z
  · by_cases hβ0 : β z.1 = 0
    · -- The cut-off section vanishes on the line `{z.1} × ℝ`, so it has no `t`-derivative.
      rw [hβ0, zero_smul]
      have hγ : HasDerivAt (fun t : ℝ ↦ (z.1, t)) ((0 : ℝ), (1 : ℝ)) z.2 :=
        (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
      have h := hp.hasFDerivAt.comp_hasDerivAt z.2 hγ
      have h0 : ((fun w : ℝ × ℝ ↦ β w.1 • ξ w) ∘ fun t : ℝ ↦ (z.1, t)) = fun _ ↦ 0 := by
        funext t
        simp [hβ0]
      rw [h0] at h
      rw [stdComplexLineImag_eq]
      exact ((hasDerivAt_const z.2 (0 : V)).unique h).symm
    · exact absurd (((hβ'.inv hβ0).smul hp).congr_of_eventuallyEq
        ((hβ'.continuousAt.eventually_ne hβ0).mono fun w hw ↦ by simp [hw])) hξ
  · rw [fderiv_zero_of_not_differentiableAt hp, fderiv_zero_of_not_differentiableAt hξ]
    simp

/-- The $`W^{1,2}` energy density of a section splits over a sum: the density of $`\xi_1 + \xi_2` is
at most twice the sum of the densities of {lean}`ξ₁` and {lean}`ξ₂`. Only {lean}`ξ₁` needs to be
differentiable at {lean}`z`: if {lean}`ξ₂` is not, neither is $`\xi_1 + \xi_2`, and the derivative
terms of both vanish. -/
theorem sobolevDensity_add_le {ξ₁ ξ₂ : ℝ × ℝ → V} {z : ℝ × ℝ} (h₁ : DifferentiableAt ℝ ξ₁ z) :
    sobolevDensity (ξ₁ + ξ₂) z ≤ 2 * sobolevDensity ξ₁ z + 2 * sobolevDensity ξ₂ z := by
  have hsq (x y : V) : ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans add_sq_le
  by_cases h₂ : DifferentiableAt ℝ ξ₂ z
  · simp only [sobolevDensity_apply]
    rw [fderiv_add h₁ h₂]
    simp only [add_apply, Pi.add_apply]
    linarith [hsq (fderiv ℝ ξ₁ z stdComplexLineReal) (fderiv ℝ ξ₂ z stdComplexLineReal),
      hsq (fderiv ℝ ξ₁ z stdComplexLineImag) (fderiv ℝ ξ₂ z stdComplexLineImag),
      hsq (ξ₁ z) (ξ₂ z)]
  · -- If `ξ₂` is not differentiable at `z`, then neither is `ξ₁ + ξ₂`: both derivatives vanish.
    have h : ¬DifferentiableAt ℝ (ξ₁ + ξ₂) z := by rwa [h₁.add_iff_right]
    simp only [sobolevDensity_apply, fderiv_zero_of_not_differentiableAt h,
      fderiv_zero_of_not_differentiableAt h₂, zero_apply, norm_zero, Pi.add_apply]
    nlinarith [hsq (ξ₁ z) (ξ₂ z), sq_nonneg ‖fderiv ℝ ξ₁ z stdComplexLineReal‖,
      sq_nonneg ‖fderiv ℝ ξ₁ z stdComplexLineImag‖]

/-- The $`W^{1,2}` energy of a sum over a measurable set {lean}`s` is at most twice the sum of the
energies: {name}`sobolevDensity_add_le`, integrated. Only {lean}`ξ₁` needs to be differentiable on
{lean}`s`. -/
theorem setIntegral_sobolevDensity_add_le {ξ₁ ξ₂ : ℝ × ℝ → V} {s : Set (ℝ × ℝ)}
    (hs : MeasurableSet s) (h₁ : ∀ z ∈ s, DifferentiableAt ℝ ξ₁ z)
    (hi₁ : IntegrableOn (sobolevDensity ξ₁) s)
    (hi₂ : IntegrableOn (sobolevDensity ξ₂) s) :
    ∫ z in s, sobolevDensity (ξ₁ + ξ₂) z ≤
      2 * (∫ z in s, sobolevDensity ξ₁ z) + 2 * ∫ z in s, sobolevDensity ξ₂ z :=
  setIntegral_le_mul_add_mul_of_le hs (fun _ _ ↦ sobolevDensity_nonneg _ _) hi₁ hi₂ fun z hz ↦
    sobolevDensity_add_le (h₁ z hz)

/-- If a $`C^1` map {lean}`g` agrees with {lean}`η` on a compact set {lean}`s`, the $`L^2` norm of
{lean}`η` on {lean}`s` is at most the $`W^{1,2}` energy of {lean}`g` there. -/
theorem setIntegral_norm_sq_le_setIntegral_sobolevDensity {η g : ℝ × ℝ → V} {s : Set (ℝ × ℝ)}
    (hs : IsCompact s) (hg : ContDiff ℝ 1 g) (hgη : EqOn g η s) :
    ∫ z in s, ‖η z‖ ^ 2 ≤ ∫ z in s, sobolevDensity g z :=
  setIntegral_mono_on
    (((hg.continuous.norm.pow 2).continuousOn.integrableOn_compact hs).congr_fun
      (fun z hz ↦ by simp only [Pi.pow_apply, hgη hz]) hs.measurableSet)
    ((continuous_sobolevDensity hg).continuousOn.integrableOn_compact hs)
    hs.measurableSet fun z hz ↦ by
      rw [sobolevDensity_apply, ← hgη hz]
      have := sq_nonneg ‖fderiv ℝ g z stdComplexLineReal‖
      have := sq_nonneg ‖fderiv ℝ g z stdComplexLineImag‖
      linarith

/-- *Comparing with a cut-off map.* If $`\beta = 1` near every point of a set {lean}`s`, and
{lean}`s` lies in a compact set {lean}`t`, then the $`W^{1,2}` energy of {lean}`ξ` on {lean}`s` is
at most the energy of the $`C^1` map $`\beta \xi` on {lean}`t`. -/
theorem setIntegral_sobolevDensity_le_of_eventuallyEq_one {ξ : ℝ × ℝ → V} {β : ℝ × ℝ → ℝ}
    {s t : Set (ℝ × ℝ)} (ht : IsCompact t) (hst : s ⊆ t)
    (hβ1 : ∀ z ∈ s, β =ᶠ[𝓝 z] 1) (hβξ : ContDiff ℝ 1 fun z ↦ β z • ξ z) :
    ∫ z in s, sobolevDensity ξ z ≤ ∫ z in t, sobolevDensity (fun z ↦ β z • ξ z) z := by
  -- The set `U` of points near which `β = 1` is open, hence measurable, and contains `s`.
  have hU : IsOpen {z | β =ᶠ[𝓝 z] 1} := isOpen_setOfPred_eventually_nhds
  have hae : ∀ᵐ z ∂(volume.restrict {z | β =ᶠ[𝓝 z] 1}),
      sobolevDensity ξ z = sobolevDensity (fun z ↦ β z • ξ z) z :=
    ae_restrict_of_forall_mem hU.measurableSet fun z hz ↦
      (sobolevDensity_congr_of_eventuallyEq (hz.mono fun z' h ↦ by simp [h])).symm
  exact le_of_eq_of_le
    (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (fun z hz ↦ hβ1 z hz) hae))
    (setIntegral_mono_set ((continuous_sobolevDensity hβξ).continuousOn.integrableOn_compact ht)
      (ae_of_all _ fun z ↦ sobolevDensity_nonneg _ z) (ae_of_all _ hst))

/-- *The weighted energy on a compact set.* On a compact set {lean}`K` where a weight {lean}`ρ` is
at most $`B \ge 0`, the weighted energy
$`\int_K (\rho \|\xi\|^2 + \|\partial_s \xi\|^2 + \|\partial_t \xi\|^2)` of a $`C^1` section is at
most $`B + 1` times its $`W^{1,2}` energy on {lean}`K`. -/
theorem setLIntegral_le_ofReal_mul_setIntegral_sobolevDensity {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {ρ : ℝ × ℝ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ z ∈ K, ρ z ≤ B)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) :
    ∫⁻ z in K, ENNReal.ofReal (ρ z * ‖ξ z‖ ^ 2 + ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ ξ z (0, 1)‖ ^ 2) ≤
      ENNReal.ofReal ((B + 1) * ∫ z in K, sobolevDensity ξ z) := by
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
    (((continuous_sobolevDensity hξ).continuousOn.integrableOn_compact hK).const_mul _)
    (ae_of_all _ fun z ↦ mul_nonneg (by positivity) (sobolevDensity_nonneg ξ z))]
  refine setLIntegral_mono' hK.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  rw [sobolevDensity_apply, stdComplexLineReal_eq, stdComplexLineImag_eq]
  nlinarith [mul_le_mul_of_nonneg_right (hB z hz) (sq_nonneg ‖ξ z‖),
    sq_nonneg ‖fderiv ℝ ξ z (1, 0)‖, sq_nonneg ‖fderiv ℝ ξ z (0, 1)‖, sq_nonneg ‖ξ z‖]

/-- The $`W^{1,2}` energy over a half-cylinder $`(R_1, \infty) \times [0, 1]` of a map vanishing
outside a band $`(R, b) \times \mathbb{R}` with $`R_1 < R` is its energy over
$`[R, b] \times [0, 1]`. -/
theorem setIntegral_sobolevDensity_eq_of_forall_notMem_Ioo {f : ℝ × ℝ → V} {R₁ R b : ℝ}
    (hR : R₁ < R) (hvan : ∀ s t, s ∉ Ioo R b → f (s, t) = 0) :
    ∫ ζ in Ioi R₁ ×ˢ Icc (0 : ℝ) 1, sobolevDensity f ζ =
      ∫ ζ in Icc R b ×ˢ Icc (0 : ℝ) 1, sobolevDensity f ζ := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Icc)
    (prod_mono (fun s hs ↦ hR.trans_le hs.1) subset_rfl) fun ζ hζ ↦ ?_
  rw [sobolevDensity_congr_of_eventuallyEq (eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc
    hvan fun h ↦ hζ.2 ⟨h, hζ.1.2⟩), sobolevDensity_zero]

/-- The $`W^{1,2}` energy over a half-cylinder $`(R_1, \infty) \times [0, 1]` of a map {lean}`f`
vanishing outside a band $`(a, b) \times \mathbb{R}` with $`R_1 < a` is the energy of its translate
$`f (\cdot + (L, 0))` over $`[a - L, b - L] \times [0, 1]`. -/
theorem setIntegral_sobolevDensity_eq_setIntegral_comp_add {f : ℝ × ℝ → V}
    {R₁ a b L : ℝ} (hR : R₁ < a) (hf : ∀ s t, s ∉ Ioo a b → f (s, t) = 0) :
    ∫ ζ in Ioi R₁ ×ˢ Icc (0 : ℝ) 1, sobolevDensity f ζ =
      ∫ z in Icc (a - L) (b - L) ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (fun z ↦ f (z + (L, 0))) z stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (fun z ↦ f (z + (L, 0))) z stdComplexLineImag‖ ^ 2 +
          ‖f (z + (L, 0))‖ ^ 2) := by
  have hshift := setIntegral_Icc_add_prod_eq (sobolevDensity f) (a - L) (b - L) L (Icc 0 1)
  rw [sub_add_cancel, sub_add_cancel] at hshift
  rw [setIntegral_sobolevDensity_eq_of_forall_notMem_Ioo hR hf, hshift]
  simp only [sobolevDensity_apply, fderiv_comp_add_right]

end TauCeti.Floer
