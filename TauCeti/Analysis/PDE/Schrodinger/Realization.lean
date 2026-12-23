/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Stationary
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Sobolev.BesselPotential.Operator
import scripts.DocRoles

set_option doc.verso true

/-!
# Realizations of the stationary Schrödinger operator on $`H^2` are isomorphisms

Let $`E` be a finite-dimensional real inner product space and $`P` an essentially bounded real
potential on $`E`. A map $`T : H^2(E) \to L^2(E; \mathbb{C})`, from the complex Bessel-potential
space $`H^2(E)` to the complex square-integrable functions, _realizes_ the Schrödinger operator
$`-\Delta + P` when

$`\int T(u)\,\varphi = \int u\,(-\Delta\varphi + P\varphi)`

for every $`u \in H^2(E)` and every smooth compactly supported real function $`\varphi`. Such a
realization is determined by its weak equation: $`T(u) = g` exactly when $`u` is a weak solution of
$`-\Delta u + P u = g`
({forward}`TauCeti.apply_eq_iff_forall_integral_mul_neg_laplacian_add_mul_eq`). This holds for every
potential, and needs no linearity or continuity of $`T`.

If moreover $`P` is almost everywhere nonnegative and almost everywhere at least $`a > 0` outside a
ball, then every such realization is a bijection
({forward}`TauCeti.bijective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul`). For a
bounded linear $`T` this makes it a continuous linear isomorphism
$`H^2(E) \simeq L^2(E; \mathbb{C})`, by {name}`ContinuousLinearEquiv.ofBijective`.

* It is injective, because the real and imaginary parts of a complex $`L^2` weak solution of
  $`-\Delta u + P u = 0` are real weak solutions, which vanish
  ({forward}`TauCeti.ae_eq_zero_of_integral_mul_neg_laplacian_add_mul_eq_zero`, from the uniqueness
  theorem {name}`TauCeti.ae_eq_of_integral_mul_neg_laplacian_add_mul_eq`).
* It is onto, because for $`g \in L^2(E; \mathbb{C})` the real equations with right-hand sides
  $`\operatorname{Re} g` and $`\operatorname{Im} g` have weak solutions in $`H^2(E)`
  ({name}`TauCeti.exists_mem_realSobolevFunctions_two_integral_mul_neg_laplacian_add_mul_eq`), and
  these combine into a complex weak solution in $`H^2(E)`.

The potential may vanish on a large set inside the ball, so the operator need not be bounded below
by a positive constant pointwise. The linearization $`v \mapsto -\Delta v + h e^{2w} v / 4` of
Taubes's reduced plane-vortex equation $`\Delta w = (h e^{2w} - 1) / 8 + g` at a real solution $`w`
has a potential of this kind whenever $`w` is bounded and tends to zero at infinity, since
$`h = |p|^2 / (1 + |p|^2)`, for the polynomial $`p` of the zeros, lies in $`[0, 1)` and tends to
$`1` at infinity. This invertibility is the input of the implicit function theorem for the
dependence of the reduced solution on the zeros. Since the statements only use the weak equation,
they apply to any construction of the realization, for instance through the distributional Laplacian
on Bessel-potential spaces.

## Main results

* {forward}`TauCeti.ae_eq_zero_of_integral_mul_neg_laplacian_add_mul_eq_zero`: a complex $`L^2` weak
  solution of $`-\Delta u + P u = 0` vanishes almost everywhere.
* {forward}`TauCeti.apply_eq_iff_forall_integral_mul_neg_laplacian_add_mul_eq`: a realization is
  characterized by its weak equation.
* {forward}`TauCeti.injective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul`,
  {forward}`TauCeti.surjective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul`,
  {forward}`TauCeti.bijective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul`: a
  realization is injective, onto and bijective.

## References

* D. Gilbarg and N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Chapter 8.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

open MeasureTheory TemperedDistribution BesselPotentialSpace
open scoped Laplacian ContDiff BesselPotentialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {P : E → ℝ}

namespace TauCeti

/-- *Complex weak solutions of the homogeneous Schrödinger equation vanish.* Let {lean}`P` be
essentially bounded, almost everywhere nonnegative, and almost everywhere at least $`a > 0` outside
the closed ball of radius {lean}`R`. If $`v \in L^2(E; \mathbb{C})` satisfies $`-\Delta v + P v = 0`
weakly, that is $`\int v\,(-\Delta\varphi + P\varphi) = 0` for every smooth compactly supported real
function $`\varphi`, then $`v = 0` almost everywhere. -/
theorem ae_eq_zero_of_integral_mul_neg_laplacian_add_mul_eq_zero [Nontrivial E]
    (hP : MemLp P ⊤ (volume : Measure E)) (hP₀ : ∀ᵐ z ∂volume, 0 ≤ P z) {a R : ℝ} (ha : 0 < a)
    (hPa : ∀ᵐ z ∂volume, R < ‖z‖ → a ≤ P z) {v : E → ℂ} (hv : MemLp v 2 volume)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, v z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ) = 0) :
    v =ᵐ[volume] 0 := by
  -- The integrand is integrable, so its real and imaginary parts integrate to zero.
  have hint (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      Integrable (fun z ↦ v z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ)) volume :=
    hv.integrable_mul (memLp_neg_laplacian_add_mul hP (hφ.of_le (by simp)) hc).ofReal
  have hre := ae_eq_of_integral_mul_neg_laplacian_add_mul_eq hP hP₀ ha hPa (g := 0) hv.re
    MemLp.zero (fun φ hφ hc ↦ by
      have h := integral_re (hint φ hφ hc)
      simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, hweak φ hφ hc, Complex.zero_re] at h
      simpa only [RCLike.re_to_complex, Pi.zero_apply, zero_mul, integral_zero] using h)
    (fun φ _ _ ↦ by simp)
  have him := ae_eq_of_integral_mul_neg_laplacian_add_mul_eq hP hP₀ ha hPa (g := 0) hv.im
    MemLp.zero (fun φ hφ hc ↦ by
      have h := integral_im (hint φ hφ hc)
      simp only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add, hweak φ hφ hc, Complex.zero_im] at h
      simpa only [RCLike.im_to_complex, Pi.zero_apply, zero_mul, integral_zero] using h)
    (fun φ _ _ ↦ by simp)
  filter_upwards [hre, him] with z h₁ h₂
  exact Complex.ext (by simpa using h₁) (by simpa using h₂)

variable (T : H^{2}(E) → Lp ℂ 2 (volume : Measure E))

/-- *A realization of the Schrödinger operator is determined by its weak equation.* Let
$`T : H^2(E) \to L^2(E; \mathbb{C})` satisfy
$`\int T(u)\,\varphi = \int u\,(-\Delta\varphi + P\varphi)` for every {lean}`u` and every smooth
compactly supported real $`\varphi`. Then {lean}`T u = g` exactly when
$`\int u\,(-\Delta\varphi + P\varphi) = \int g\,\varphi` for every such $`\varphi`, that is, when
{lean}`u` is a weak solution of $`-\Delta u + P u = g`. -/
theorem apply_eq_iff_forall_integral_mul_neg_laplacian_add_mul_eq
    (hT : ∀ (u : H^{2}(E)) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, T u z * (φ z : ℂ) =
        ∫ z, inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ))
    {u : H^{2}(E)} {g : Lp ℂ 2 (volume : Measure E)} :
    T u = g ↔ ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ) =
        ∫ z, g z * (φ z : ℂ) := by
  refine ⟨fun h φ hφ hc ↦ by rw [← hT u φ hφ hc, h], fun h ↦ sub_eq_zero.1 ?_⟩
  -- `T u - g` is orthogonal to every test function, so it vanishes.
  refine Lp.eq_zero_of_forall_integral_testFunction_smul_eq_zero fun φ ↦ ?_
  have hφ2 : MemLp (fun z ↦ (φ z : ℂ)) 2 volume :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).ofReal
  calc ∫ z, φ z • (T u - g) z = ∫ z, (T u z * (φ z : ℂ) - g z * (φ z : ℂ)) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (T u) g] with z hz
        rw [hz, Pi.sub_apply, Complex.real_smul]
        ring
    _ = 0 := by
        rw [integral_sub (f := fun z ↦ T u z * (φ z : ℂ)) (g := fun z ↦ g z * (φ z : ℂ))
          ((Lp.memLp _).integrable_mul hφ2) ((Lp.memLp _).integrable_mul hφ2),
          hT u φ φ.contDiff φ.hasCompactSupport, h φ φ.contDiff φ.hasCompactSupport, sub_self]

/-- *A realization of the Schrödinger operator is injective.* Let {lean}`P` be essentially bounded,
almost everywhere nonnegative, and almost everywhere at least $`a > 0` outside the closed ball of
radius {lean}`R`. Every $`T : H^2(E) \to L^2(E; \mathbb{C})` with
$`\int T(u)\,\varphi = \int u\,(-\Delta\varphi + P\varphi)` for all $`u` and all smooth compactly
supported real $`\varphi` is injective. -/
theorem injective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul [Nontrivial E]
    (hP : MemLp P ⊤ (volume : Measure E)) (hP₀ : ∀ᵐ z ∂volume, 0 ≤ P z) {a R : ℝ} (ha : 0 < a)
    (hPa : ∀ᵐ z ∂volume, R < ‖z‖ → a ≤ P z)
    (hT : ∀ (u : H^{2}(E)) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, T u z * (φ z : ℂ) =
        ∫ z, inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ)) :
    Function.Injective T := by
  intro u v huv
  -- `u` and `v` are weak solutions with the same right-hand side, so their difference is a weak
  -- solution of the homogeneous equation.
  refine inclusionLp_injective zero_le_two (sub_eq_zero.1 ?_)
  rw [← map_sub]
  refine Lp.ext ((ae_eq_zero_of_integral_mul_neg_laplacian_add_mul_eq_zero hP hP₀ ha hPa
    (Lp.memLp _) fun φ hφ hc ↦ ?_).trans (Lp.coeFn_zero ℂ 2 volume).symm)
  have hL := (memLp_neg_laplacian_add_mul hP (hφ.of_le (by simp)) hc).ofReal (K := ℂ)
  calc ∫ z, inclusionLp zero_le_two (u - v) z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ)
      = ∫ z, (inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ) -
          inclusionLp zero_le_two v z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ)) := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_inclusionLp_sub_ae_eq zero_le_two (u := u) (v := v)
          (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _)] with z hz
        rw [hz, sub_mul]
    _ = 0 := by
        rw [integral_sub
          (f := fun z ↦ inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ))
          (g := fun z ↦ inclusionLp zero_le_two v z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ))
          ((Lp.memLp _).integrable_mul hL) ((Lp.memLp _).integrable_mul hL),
          (apply_eq_iff_forall_integral_mul_neg_laplacian_add_mul_eq T hT).1 huv φ hφ hc,
          (apply_eq_iff_forall_integral_mul_neg_laplacian_add_mul_eq T hT).1 rfl φ hφ hc,
          sub_self]

/-- *A realization of the Schrödinger operator is onto.* Let {lean}`P` be essentially bounded,
almost everywhere nonnegative, and almost everywhere at least $`a > 0` outside the closed ball of
radius {lean}`R`. Every $`T : H^2(E) \to L^2(E; \mathbb{C})` with
$`\int T(u)\,\varphi = \int u\,(-\Delta\varphi + P\varphi)` for all $`u` and all smooth compactly
supported real $`\varphi` is onto: every $`g \in L^2(E; \mathbb{C})` is $`T(u)` for the weak
solution $`u \in H^2(E)` of $`-\Delta u + P u = g`. -/
theorem surjective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul [Nontrivial E]
    (hP : MemLp P ⊤ (volume : Measure E)) (hP₀ : ∀ᵐ z ∂volume, 0 ≤ P z) {a R : ℝ} (ha : 0 < a)
    (hPa : ∀ᵐ z ∂volume, R < ‖z‖ → a ≤ P z)
    (hT : ∀ (u : H^{2}(E)) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, T u z * (φ z : ℂ) =
        ∫ z, inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ)) :
    Function.Surjective T := by
  intro g
  have hg := Lp.memLp g
  -- Real weak solutions in `H²` for the real and imaginary parts of `g`.
  obtain ⟨h₁, hh₁, hw₁⟩ :=
    exists_mem_realSobolevFunctions_two_integral_mul_neg_laplacian_add_mul_eq hP hP₀ ha hPa
      hg.re
  obtain ⟨h₂, hh₂, hw₂⟩ :=
    exists_mem_realSobolevFunctions_two_integral_mul_neg_laplacian_add_mul_eq hP hP₀ ha hPa
      hg.im
  obtain ⟨u₁, hu₁⟩ := (mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq zero_le_two).1 hh₁
  obtain ⟨u₂, hu₂⟩ := (mem_realSobolevFunctions_iff_exists_inclusionLp_ae_eq zero_le_two).1 hh₂
  -- They combine into the complex weak solution `u₁ + i u₂`.
  have hu : ⇑(inclusionLp zero_le_two (u₁ + Complex.I • u₂)) =ᵐ[volume]
      fun z ↦ (h₁ z : ℂ) + h₂ z * Complex.I :=
    (coeFn_inclusionLp_add_ae_eq zero_le_two hu₁
      (coeFn_inclusionLp_smul_ae_eq zero_le_two Complex.I hu₂)).mono fun z hz ↦ by
        simp only [hz, smul_eq_mul, mul_comm]
  refine ⟨u₁ + Complex.I • u₂,
    (apply_eq_iff_forall_integral_mul_neg_laplacian_add_mul_eq T hT).2 fun φ hφ hc ↦ ?_⟩
  have h := (integrable_and_integral_mul_neg_laplacian_add_mul_eq_of_re_im hP hg
    (memLp_of_mem_realSobolevFunctions hh₁) (memLp_of_mem_realSobolevFunctions hh₂)
    (fun ψ hψ hψc ↦ by simpa using hw₁ ψ hψ hψc) (fun ψ hψ hψc ↦ by simpa using hw₂ ψ hψ hψc)
    (hφ.of_le (by simp)) hc).2
  rw [← h]
  exact integral_congr_ae (hu.mono fun z hz ↦ by simp only [hz])

/-- *A realization of the Schrödinger operator is bijective.* Let {lean}`P` be essentially bounded,
almost everywhere nonnegative, and almost everywhere at least $`a > 0` outside the closed ball of
radius {lean}`R`. Every map $`T : H^2(E) \to L^2(E; \mathbb{C})` with
$`\int T(u)\,\varphi = \int u\,(-\Delta\varphi + P\varphi)` for all $`u` and all smooth compactly
supported real $`\varphi` is bijective. When {lean}`T` is a bounded linear map, it is therefore a
continuous linear isomorphism $`H^2(E) \simeq L^2(E; \mathbb{C})`
({name}`ContinuousLinearEquiv.ofBijective`), by the open mapping theorem. -/
theorem bijective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul [Nontrivial E]
    (hP : MemLp P ⊤ (volume : Measure E)) (hP₀ : ∀ᵐ z ∂volume, 0 ≤ P z) {a R : ℝ} (ha : 0 < a)
    (hPa : ∀ᵐ z ∂volume, R < ‖z‖ → a ≤ P z)
    (hT : ∀ (u : H^{2}(E)) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ z, T u z * (φ z : ℂ) =
        ∫ z, inclusionLp zero_le_two u z * ((-Δ (φ : E → ℝ) z + P z * φ z : ℝ) : ℂ)) :
    Function.Bijective T :=
  ⟨injective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul T hP hP₀ ha hPa hT,
    surjective_of_integral_apply_mul_eq_integral_mul_neg_laplacian_add_mul T hP hP₀ ha hPa hT⟩

end TauCeti
