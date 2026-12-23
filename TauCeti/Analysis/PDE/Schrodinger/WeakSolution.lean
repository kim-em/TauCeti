/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Duhamel
public import TauCeti.Analysis.Semigroups.CauchyProblem.Unitary
import Mathlib.Analysis.Distribution.FourierMultiplier
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.HeatKernel.Core
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak solutions of the Schrödinger equation

On a finite-dimensional real inner product space $`E`, consider the inhomogeneous Schrödinger
equation $`i \partial_t u + \Delta u = G`, $`u(0) = f`, with $`f \in L^2(E, F)` and a forcing
$`G : \mathbb{R} \to L^2(E, F)` locally integrable on $`[0, \infty)`. Pairing the equation with a
test function $`\psi` and integrating in time gives its *weak formulation*: for every
$`\psi \in L^2` whose Laplacian $`\Delta \psi` lies in $`L^2` and every $`t \ge 0`,

$`\langle \psi, u(t) \rangle = \langle \psi, f \rangle + i \int_{(0,t]} (\langle \Delta \psi, u(s) \rangle - \langle \psi, G(s) \rangle) \, ds`,

which is the integrated form of
$`\frac{d}{dt} \langle \psi, u(t) \rangle = i \langle \Delta \psi, u(t) \rangle - i \langle \psi, G(t) \rangle`,
that is, of $`\partial_t u = i \Delta u - i G`. Here $`\Delta \psi \in L^2` is the $`\chi \in L^2`
with $`\mathcal{F} \chi = -4\pi^2 \|\xi\|^2 \mathcal{F} \psi`; the Schwartz functions are such test
functions, with $`\chi` their classical Laplacian.

The main theorem ({forward}`TauCeti.eqOn_schrodingerDuhamel_iff`) says that a function continuous on
$`[0, \infty)` with values in $`L^2` satisfies the weak formulation exactly when it is given by
Duhamel's formula $`u(t) = S(t) f - i \int_0^t S(t - s) G(s) ds`
({name}`TauCeti.schrodingerDuhamel`). So Duhamel's formula solves the equation in the weak sense, in
particular in the sense of distributions in space
({forward}`TauCeti.inner_toLp_schrodingerDuhamel`), and it is the only weak solution in
$`C([0, \infty); L^2)`: the Cauchy problem is uniquely solvable in the energy class.

Uniqueness needs only Schwartz test functions, and holds on every bounded interval: a function
continuous on $`[0, T]` with values in $`L^2` that solves the free equation with zero initial value
against Schwartz functions vanishes there
({forward}`TauCeti.eqOn_zero_of_forall_inner_toLp_eq_I_mul_setIntegral_inner_toLp_laplacian`). This
is the form used for solutions whose forcing does not take values in $`L^2`, which can only be
paired with Schwartz functions.

## The argument

The Schrödinger group $`S(t) = \exp(it\Delta)` is the unitary group $`\exp(it\omega(D))` of the
phase $`\omega(\xi) = -4\pi^2 \|\xi\|^2`, whose generator $`A` is $`i \omega(D)`: its domain
consists of the $`\psi \in L^2` with $`\omega \mathcal{F} \psi \in L^2`, and
$`\mathcal{F}(A \psi) = i \omega \mathcal{F} \psi`
({name}`TauCeti.complexGenerator_phaseGroup_apply_of_ae_eq`,
{name}`TauCeti.coeFn_fourier_complexGenerator_phaseGroup`). So the test functions above are exactly
the domain of $`A`, with $`A \psi = i \Delta \psi`. Duhamel's formula is the mild solution of
$`\partial_t u = A u - i G` ({name}`TauCeti.isForcedMildSolution_schrodingerDuhamel`), and the
unique one ({name}`TauCeti.Semigroups.IsForcedMildSolution.eq_schrodingerDuhamel`). For the
generator of a unitary group, mild solutions are exactly the weak solutions tested against the
domain of $`A`
({name}`TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.isForcedMildSolution_iff_forall_inner_eq`);
with $`A \psi = i \Delta \psi` that weak formulation is the one above, since
$`\langle i \Delta \psi, u \rangle = -i \langle \Delta \psi, u \rangle`.

For uniqueness against Schwartz functions on $`[0, T]`, the Schwartz functions are a core for the
Laplacian on $`L^2` ({name}`TauCeti.exists_tendsto_toLp_and_tendsto_toLp_laplacian`), so the weak
formulation passes to every $`\psi` with $`\Delta \psi \in L^2`, that is to the whole domain of the
generator. At each $`t \in [0, T]` this puts $`\int_{(0,t]} u` in the domain of the generator
({name}`TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.exists_mem_domain_complexGenerator_eq`),
so $`u` satisfies the integrated equation on $`[0, T]`. Duhamel's formula on a bounded interval
({name (full := TauCeti.Semigroups.StronglyContinuousSemigroup.eqOn_realOperator_sub_add_setIntegral_of_generator_setIntegral_eq)}`StronglyContinuousSemigroup.eqOn_realOperator_sub_add_setIntegral_of_generator_setIntegral_eq`)
then gives $`u(t) = S(t) u(0) = 0`.

## Main declarations

* {forward}`TauCeti.exists_complexGenerator_phaseGroup_laplacianSymbol_eq_I_smul`: if
  $`\mathcal{F} \chi = -4\pi^2 \|\xi\|^2 \mathcal{F} \psi`, then $`\psi` lies in the domain of the
  generator $`A` of the Schrödinger group and $`A \psi = i \chi`.
* {forward}`TauCeti.coeFn_fourier_neg_I_smul_complexGenerator_phaseGroup_laplacianSymbol`:
  conversely, every $`\psi` in the domain of $`A` has such a $`\chi`, namely $`-i A \psi`.
* {forward}`TauCeti.eqOn_schrodingerDuhamel_iff`: a continuous $`L^2`-valued function satisfies the
  weak formulation of the Schrödinger equation if and only if it is Duhamel's formula.
* {forward}`TauCeti.inner_schrodingerDuhamel`: Duhamel's formula satisfies the weak formulation.
* {forward}`TauCeti.inner_toLp_schrodingerDuhamel`: the weak formulation tested against Schwartz
  functions, the Schrödinger equation in the sense of distributions in space.
* {forward}`TauCeti.inner_toLp_schrodingerPropagator`: the same for the free evolution $`S(t) f`,
  the case of zero forcing.
* {forward}`TauCeti.toTemperedDistribution_schrodingerDuhamel_apply`: the same in the bilinear
  pairing $`w(\varphi) = \int \varphi w` of tempered distributions, which differs from the inner
  product of $`L^2` by the complex conjugation of the test function, commuting with the Laplacian.
* {forward}`TauCeti.eqOn_zero_of_forall_inner_toLp_eq_I_mul_setIntegral_inner_toLp_laplacian`: on a
  bounded interval $`[0, T]`, a continuous weak solution of the free equation with zero initial
  value, tested against Schwartz functions only, vanishes.
* {forward}`TauCeti.eqOn_of_forall_inner_toLp_sub_I_mul_setIntegral_inner_toLp_laplacian_eq`:
  two continuous curves on $`[0, T]` with the same weak formulation against Schwartz functions
  coincide.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* J. M. Ball, *Strongly continuous semigroups, weak solutions, and the variation of constants
  formula*, Proc. Amer. Math. Soc. 63 (1977), 370–373.
-/

public section

noncomputable section

open MeasureTheory Set Complex
open scoped FourierTransform InnerProductSpace Laplacian SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f : Lp F 2 (volume : Measure E)} {G : ℝ → Lp F 2 (volume : Measure E)}

/-- *The generator of the Schrödinger group is $`i \Delta`.* If $`\chi \in L^2` is the Laplacian of
$`\psi \in L^2` in the sense that $`\mathcal{F} \chi = -4\pi^2 \|\xi\|^2 \mathcal{F} \psi`, then
{lean}`ψ` lies in the domain of the generator $`A` of $`S(t) = \exp(it\Delta)`, and
$`A \psi = i \chi`. -/
theorem exists_complexGenerator_phaseGroup_laplacianSymbol_eq_I_smul
    {ψ χ : Lp F 2 (volume : Measure E)}
    (h : 𝓕 χ =ᵐ[volume] fun ξ ↦ (laplacianSymbol ξ : ℂ) • 𝓕 ψ ξ) :
    ∃ hψ : ψ ∈ ((phaseGroup E F laplacianSymbol).complexGenerator
        (isUnitary_phaseGroup laplacianSymbol)).domain,
      (phaseGroup E F laplacianSymbol).complexGenerator (isUnitary_phaseGroup laplacianSymbol)
        ⟨ψ, hψ⟩ = I • χ := by
  have hI : 𝓕 (I • χ) =ᵐ[volume] fun ξ ↦ (I * laplacianSymbol ξ) • 𝓕 ψ ξ := by
    rw [FourierTransform.fourier_smul]
    filter_upwards [Lp.coeFn_smul I (𝓕 χ), h] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_smul]
  exact ⟨_, complexGenerator_phaseGroup_apply_of_ae_eq laplacianSymbol hI⟩

/-- Every {lean}`ψ` in the domain of the generator $`A` of the Schrödinger group has its Laplacian
in $`L^2`: $`\chi = -i A \psi` satisfies $`\mathcal{F} \chi = -4\pi^2 \|\xi\|^2 \mathcal{F} \psi`.
-/
theorem coeFn_fourier_neg_I_smul_complexGenerator_phaseGroup_laplacianSymbol
    (ψ : ((phaseGroup E F laplacianSymbol).complexGenerator
      (isUnitary_phaseGroup laplacianSymbol)).domain) :
    𝓕 ((-I) • (phaseGroup E F laplacianSymbol).complexGenerator
        (isUnitary_phaseGroup laplacianSymbol) ψ) =ᵐ[volume]
      fun ξ ↦ (laplacianSymbol ξ : ℂ) • 𝓕 (ψ : Lp F 2 (volume : Measure E)) ξ := by
  rw [FourierTransform.fourier_smul]
  filter_upwards [Lp.coeFn_smul (-I) (𝓕 ((phaseGroup E F laplacianSymbol).complexGenerator
      (isUnitary_phaseGroup laplacianSymbol) ψ)),
    coeFn_fourier_complexGenerator_phaseGroup laplacianSymbol ψ] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply, h₂]
  simp [smul_smul, ← mul_assoc]

/-- A continuous function on $`[0, \infty)` is Duhamel's formula there exactly when it is the mild
solution of $`\partial_t u = A u - i G`, $`u(0) = f`, for the generator $`A` of the Schrödinger
group. -/
private theorem eqOn_schrodingerDuhamel_iff_isForcedMildSolution
    (hG : LocallyIntegrableOn G (Ici 0)) {u : ℝ → Lp F 2 (volume : Measure E)} :
    EqOn u (schrodingerDuhamel f G) (Ici 0) ↔
      Semigroups.IsForcedMildSolution (phaseGroup E F laplacianSymbol).toSemigroup.generator
        ((-I) • G) f u :=
  ⟨fun h ↦ (isForcedMildSolution_schrodingerDuhamel f hG).congr h.symm,
    fun h _ ht ↦ h.eq_schrodingerDuhamel ht⟩

omit [CompleteSpace F] in
/-- The weak formulation against a test vector {lean}`ψ` in the domain of the generator, with
$`A \psi = i \chi`, rewritten from the abstract form, where the generator and the forcing $`-i G`
appear, to the form where the Laplacian {lean}`χ` of {lean}`ψ` and {lean}`G` appear. -/
private theorem inner_eq_iff_of_eq_I_smul {u : ℝ → Lp F 2 (volume : Measure E)}
    {ψ χ : Lp F 2 (volume : Measure E)} (Aψ : Lp F 2 (volume : Measure E)) (hA : Aψ = I • χ)
    (t : ℝ) :
    ⟪ψ, u t⟫_ℂ = ⟪ψ, f⟫_ℂ - (∫ s in Ioc 0 t, ⟪Aψ, u s⟫_ℂ) + ∫ s in Ioc 0 t, ⟪ψ, ((-I) • G) s⟫_ℂ ↔
      ⟪ψ, u t⟫_ℂ = ⟪ψ, f⟫_ℂ + I * ((∫ s in Ioc 0 t, ⟪χ, u s⟫_ℂ) - ∫ s in Ioc 0 t, ⟪ψ, G s⟫_ℂ) := by
  have h₁ : ∫ s in Ioc 0 t, ⟪Aψ, u s⟫_ℂ = -I * ∫ s in Ioc 0 t, ⟪χ, u s⟫_ℂ := by
    simp only [hA, inner_smul_left, conj_I]
    exact integral_const_mul _ _
  have h₂ : ∫ s in Ioc 0 t, ⟪ψ, ((-I) • G) s⟫_ℂ = -I * ∫ s in Ioc 0 t, ⟪ψ, G s⟫_ℂ := by
    simp only [Pi.smul_apply, inner_smul_right]
    exact integral_const_mul _ _
  rw [h₁, h₂]
  constructor <;> intro h <;> rw [h] <;> ring

/-- *The weak formulation of the Schrödinger equation characterizes Duhamel's formula.* Let
{lean}`G` be locally integrable on $`[0, \infty)` and let {lean}`u` be continuous on $`[0, \infty)`
with values in $`L^2(E, F)`. Then {lean}`u` agrees on $`[0, \infty)` with Duhamel's formula
$`u(t) = S(t) f - i \int_0^t S(t - s) G(s) ds` if and only if {lean}`u` is a weak solution of
$`i \partial_t u + \Delta u = G`, $`u(0) = f`: for all $`\psi, \chi \in L^2` with
$`\mathcal{F} \chi = -4\pi^2 \|\xi\|^2 \mathcal{F} \psi`, that is $`\chi = \Delta \psi`, and all
$`t \ge 0`,

$`\langle \psi, u(t) \rangle = \langle \psi, f \rangle + i \left(\int_{(0,t]} \langle \chi, u(s) \rangle \, ds - \int_{(0,t]} \langle \psi, G(s) \rangle \, ds\right)`.

In particular the weak solution is unique in $`C([0, \infty); L^2)`. -/
theorem eqOn_schrodingerDuhamel_iff (hG : LocallyIntegrableOn G (Ici 0))
    {u : ℝ → Lp F 2 (volume : Measure E)} (hu : ContinuousOn u (Ici 0)) :
    EqOn u (schrodingerDuhamel f G) (Ici 0) ↔
      ∀ ψ χ : Lp F 2 (volume : Measure E),
        (𝓕 χ =ᵐ[volume] fun ξ ↦ (laplacianSymbol ξ : ℂ) • 𝓕 ψ ξ) → ∀ t : ℝ, 0 ≤ t →
          ⟪ψ, u t⟫_ℂ = ⟪ψ, f⟫_ℂ +
            I * ((∫ s in Ioc 0 t, ⟪χ, u s⟫_ℂ) - ∫ s in Ioc 0 t, ⟪ψ, G s⟫_ℂ) := by
  refine (eqOn_schrodingerDuhamel_iff_isForcedMildSolution hG).trans <|
    ((isUnitary_phaseGroup laplacianSymbol).isForcedMildSolution_iff_forall_inner_eq
      (hG.smul (-I)) hu).trans ⟨fun h ψ χ hχ t ht ↦ ?_, fun h ψ t ht ↦ ?_⟩
  · obtain ⟨hψ, hA⟩ := exists_complexGenerator_phaseGroup_laplacianSymbol_eq_I_smul hχ
    exact (inner_eq_iff_of_eq_I_smul _ hA t).1 (h ⟨ψ, hψ⟩ t ht)
  · refine (inner_eq_iff_of_eq_I_smul _
      (χ := (-I) • (phaseGroup E F laplacianSymbol).complexGenerator
        (isUnitary_phaseGroup laplacianSymbol) ψ) ?_ t).2
      (h ψ _ (coeFn_fourier_neg_I_smul_complexGenerator_phaseGroup_laplacianSymbol ψ) t ht)
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

/-- *Duhamel's formula is a weak solution* of the Schrödinger equation
$`i \partial_t u + \Delta u = G`, $`u(0) = f`: for all $`\psi, \chi \in L^2` with
$`\mathcal{F} \chi = -4\pi^2 \|\xi\|^2 \mathcal{F} \psi`, that is $`\chi = \Delta \psi`, and all
$`t \ge 0`,
$`\langle \psi, u(t) \rangle = \langle \psi, f \rangle + i \left(\int_{(0,t]} \langle \chi, u(s) \rangle \, ds - \int_{(0,t]} \langle \psi, G(s) \rangle \, ds\right)`.
-/
theorem inner_schrodingerDuhamel (hG : LocallyIntegrableOn G (Ici 0))
    {ψ χ : Lp F 2 (volume : Measure E)}
    (hχ : 𝓕 χ =ᵐ[volume] fun ξ ↦ (laplacianSymbol ξ : ℂ) • 𝓕 ψ ξ) {t : ℝ} (ht : 0 ≤ t) :
    ⟪ψ, schrodingerDuhamel f G t⟫_ℂ = ⟪ψ, f⟫_ℂ +
      I * ((∫ s in Ioc 0 t, ⟪χ, schrodingerDuhamel f G s⟫_ℂ) - ∫ s in Ioc 0 t, ⟪ψ, G s⟫_ℂ) :=
  (eqOn_schrodingerDuhamel_iff hG (continuousOn_schrodingerDuhamel f hG)).1 (fun _ _ ↦ rfl)
    ψ χ hχ t ht

/-- *The Schrödinger equation in the sense of distributions.* Duhamel's formula $`u` satisfies
$`i \partial_t u + \Delta u = G`, $`u(0) = f`, tested against every Schwartz function {lean}`φ` in
space:
$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + i \left(\int_{(0,t]} \langle \Delta \varphi, u(s) \rangle \, ds - \int_{(0,t]} \langle \varphi, G(s) \rangle \, ds\right)`
for $`t \ge 0`. -/
theorem inner_toLp_schrodingerDuhamel (hG : LocallyIntegrableOn G (Ici 0)) (φ : 𝓢(E, F))
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪φ.toLp 2, schrodingerDuhamel f G t⟫_ℂ = ⟪φ.toLp 2, f⟫_ℂ +
      I * ((∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, schrodingerDuhamel f G s⟫_ℂ) -
        ∫ s in Ioc 0 t, ⟪φ.toLp 2, G s⟫_ℂ) := by
  refine inner_schrodingerDuhamel hG ?_ ht
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq,
    SchwartzMap.laplacian_eq_fourierMultiplierCLM_laplacianSymbol,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
  filter_upwards [(𝓕 φ).coeFn_toLp two_ne_zero,
    (SchwartzMap.smulLeftCLM F (laplacianSymbol : E → ℝ) (𝓕 φ)).coeFn_toLp two_ne_zero]
    with ξ h₁ h₂
  rw [h₂, h₁, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_laplacianSymbol,
    Complex.coe_smul]

/-- *The free Schrödinger equation in the sense of distributions.* The free evolution $`S(t) f`
satisfies $`i \partial_t u + \Delta u = 0`, $`u(0) = f`, tested against every Schwartz function
{lean}`φ` in space:
$`\langle \varphi, S(t) f \rangle = \langle \varphi, f \rangle + i \int_{(0,t]} \langle \Delta \varphi, S(s) f \rangle \, ds`
for $`t \ge 0`. -/
theorem inner_toLp_schrodingerPropagator (f : Lp F 2 (volume : Measure E)) (φ : 𝓢(E, F))
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪φ.toLp 2, schrodingerPropagator F t f⟫_ℂ = ⟪φ.toLp 2, f⟫_ℂ +
      I * ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, schrodingerPropagator F s f⟫_ℂ := by
  have h := inner_toLp_schrodingerDuhamel (f := f) (G := 0) locallyIntegrableOn_zero φ ht
  simpa only [schrodingerDuhamel_zero_right, Pi.zero_apply, inner_zero_right, integral_zero,
    sub_zero] using h

/-- *Duhamel's formula solves the Schrödinger equation in the sense of distributions*, in the
bilinear pairing of tempered distributions: for {lean}`G` locally integrable on $`[0, \infty)`,
every Schwartz function {lean}`φ` and every $`t \ge 0`, the solution
$`u` given by {lean}`TauCeti.schrodingerDuhamel f G` satisfies

$`u(t)(\varphi) = f(\varphi) + i \int_{(0,t]} (u(s)(\Delta \varphi) - G(s)(\varphi)) \, ds`. -/
theorem toTemperedDistribution_schrodingerDuhamel_apply {f : Lp ℂ 2 (volume : Measure E)}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : LocallyIntegrableOn G (Ici 0)) (φ : 𝓢(E, ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    (schrodingerDuhamel f G t : 𝓢'(E, ℂ)) φ = (f : 𝓢'(E, ℂ)) φ +
      I • ∫ s in Ioc 0 t,
        ((schrodingerDuhamel f G s : 𝓢'(E, ℂ)) (Δ φ) - (G s : 𝓢'(E, ℂ)) φ) := by
  have hGt : IntegrableOn G (Ioc 0 t) :=
    (hG.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [Lp.toTemperedDistribution_apply_eq_inner, ← SchwartzMap.laplacian_conjCLM]
  rw [inner_toLp_schrodingerDuhamel hG _ ht,
    integral_sub ((integrableOn_schrodingerDuhamel f hGt).const_inner _) (hGt.const_inner _),
    smul_eq_mul]

/-- A weak solution of the free equation with zero initial value against Schwartz functions is one
against every {lean}`ψ` with $`\Delta \psi \in L^2`, since Schwartz functions are a core for the
Laplacian. -/
private theorem inner_eq_of_forall_inner_toLp_eq {T : ℝ} {u : ℝ → Lp F 2 (volume : Measure E)}
    (hu : ContinuousOn u (Icc 0 T))
    (h : ∀ φ : 𝓢(E, F), ∀ t ∈ Icc 0 T,
      ⟪φ.toLp 2, u t⟫_ℂ = I * ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, u s⟫_ℂ)
    {ψ χ : Lp F 2 (volume : Measure E)}
    (hχ : 𝓕 χ =ᵐ[volume] fun ξ ↦ (laplacianSymbol ξ : ℂ) • 𝓕 ψ ξ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ⟪ψ, u t⟫_ℂ = I * ∫ s in Ioc 0 t, ⟪χ, u s⟫_ℂ := by
  obtain ⟨φ, hφψ, hφχ⟩ := exists_tendsto_toLp_and_tendsto_toLp_laplacian hχ
  have hint : IntegrableOn u (Ioc 0 t) :=
    (hu.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_inner hint]
  refine tendsto_nhds_unique (hφψ.inner tendsto_const_nhds)
    (((hφχ.inner tendsto_const_nhds).const_mul I).congr fun n ↦ ?_)
  rw [h (φ n) t ht, integral_inner hint]

/-- *Uniqueness of weak solutions on a bounded interval, tested against Schwartz functions.* Let
{lean}`u` be continuous on $`[0, T]` with values in $`L^2(E, F)`, and suppose that {lean}`u` solves
the free Schrödinger equation $`i \partial_t u + \Delta u = 0` with $`u(0) = 0` weakly against
Schwartz functions: for every $`\varphi \in \mathcal{S}(E, F)` and every $`t \in [0, T]`,

$`\langle \varphi, u(t) \rangle = i \int_{(0,t]} \langle \Delta \varphi, u(s) \rangle \, ds`.

Then $`u = 0` on $`[0, T]`. So a solution of the inhomogeneous equation on $`[0, T]` that is
continuous with values in $`L^2` is determined by its data and its forcing, through its weak
formulation against Schwartz functions alone. -/
theorem eqOn_zero_of_forall_inner_toLp_eq_I_mul_setIntegral_inner_toLp_laplacian {T : ℝ}
    {u : ℝ → Lp F 2 (volume : Measure E)}
    (hu : ContinuousOn u (Icc 0 T))
    (h : ∀ φ : 𝓢(E, F), ∀ t ∈ Icc 0 T,
      ⟪φ.toLp 2, u t⟫_ℂ = I * ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, u s⟫_ℂ) :
    EqOn u 0 (Icc 0 T) := by
  intro t₀ ht₀
  set U := phaseGroup E F laplacianSymbol
  have hU : U.IsUnitary := isUnitary_phaseGroup laplacianSymbol
  -- At each `t ∈ [0, T]` the weak formulation, passed to the domain of the generator `A` of the
  -- Schrödinger group through the core, puts `∫_{(0,t]} u` in the domain of `A`.
  have key (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ hv : (∫ s in Ioc 0 t, u s) ∈ (U.complexGenerator hU).domain,
        U.complexGenerator hU ⟨_, hv⟩ = u t - 0 -
          ∫ s in Ioc 0 t, ((-I) • (0 : ℝ → Lp F 2 (volume : Measure E))) s := by
    refine hU.exists_mem_domain_complexGenerator_eq (by rw [smul_zero]; exact integrableOn_zero)
      ((hu.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      fun ψ ↦ (inner_eq_iff_of_eq_I_smul (f := 0) (G := 0) _
        (χ := (-I) • U.complexGenerator hU ψ) ?_ t).2 ?_
    · rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
    · simp only [inner_zero_right, Pi.zero_apply, integral_zero, sub_zero, zero_add]
      exact inner_eq_of_forall_inner_toLp_eq hu h
        (coeFn_fourier_neg_I_smul_complexGenerator_phaseGroup_laplacianSymbol ψ) ht
  -- At `t = 0` the time integrals vanish, so `u 0 = A 0 = 0`.
  have hu0 : u 0 = 0 := by
    obtain ⟨hv, hAv⟩ := key 0 ⟨le_rfl, ht₀.1.trans ht₀.2⟩
    have hzero : (⟨_, hv⟩ : (U.complexGenerator hU).domain) = 0 := Subtype.ext (by simp)
    rw [hzero, LinearPMap.map_zero] at hAv
    simpa [sub_eq_zero] using hAv.symm
  -- So `u` satisfies the integrated equation of `u' = A u` on `[0, T]`, and Duhamel's formula on a
  -- bounded interval gives `u t = S(t) (u 0) = 0`.
  have hmild (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∃ hv : (∫ s in Ioc 0 t, u s) ∈ U.toSemigroup.generator.domain,
        U.toSemigroup.generator ⟨_, hv⟩ =
          u t - u 0 - ∫ s in Ioc 0 t, (0 : ℝ → Lp F 2 (volume : Measure E)) s := by
    obtain ⟨hv, hAv⟩ := key t ht
    have hR : (U.complexGenerator hU).restrictScalars ℝ = U.toSemigroup.generator :=
      (U.complexGenerator_restrictScalars hU).trans U.generator_def
    rw [← hR]
    refine ⟨(LinearPMap.mem_restrictScalars_domain ℝ _).2 hv, ?_⟩
    rw [LinearPMap.restrictScalars_apply, hAv, hu0]
    simp
  rw [U.toSemigroup.eqOn_realOperator_sub_add_setIntegral_of_generator_setIntegral_eq
    integrableOn_zero hu hmild ht₀, hu0]
  simp

/-- *Weak solutions of the free equation with the same data coincide.* Let {lean}`u` and {lean}`v`
be continuous on $`[0, T]` with values in $`L^2(E, F)`, and suppose that for every
$`\varphi \in \mathcal{S}(E, F)` and every $`t \in [0, T]`,

$`\langle \varphi, u(t) \rangle - i \int_{(0,t]} \langle \Delta \varphi, u(s) \rangle \, ds = \langle \varphi, v(t) \rangle - i \int_{(0,t]} \langle \Delta \varphi, v(s) \rangle \, ds`.

Then $`u = v` on $`[0, T]`. This is the form of uniqueness used for solutions whose weak formulation
has a prescribed right-hand side, as for a free evolution, with or without forcing. -/
theorem eqOn_of_forall_inner_toLp_sub_I_mul_setIntegral_inner_toLp_laplacian_eq
    {T : ℝ} {u v : ℝ → Lp F 2 (volume : Measure E)}
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T))
    (h : ∀ φ : 𝓢(E, F), ∀ t ∈ Icc 0 T,
      ⟪φ.toLp 2, u t⟫_ℂ - I * ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, u s⟫_ℂ =
        ⟪φ.toLp 2, v t⟫_ℂ - I * ∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, v s⟫_ℂ) :
    EqOn u v (Icc 0 T) := by
  have hint (φ : 𝓢(E, F)) {t : ℝ} (ht : t ∈ Icc 0 T) {w : ℝ → Lp F 2 (volume : Measure E)}
      (hw : ContinuousOn w (Icc 0 T)) :
      IntegrableOn (fun s ↦ ⟪(Δ φ).toLp 2, w s⟫_ℂ) (Ioc 0 t) :=
    ((continuous_const.inner continuous_id).comp_continuousOn
      (hw.mono (Icc_subset_Icc_right ht.2))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h0 := eqOn_zero_of_forall_inner_toLp_eq_I_mul_setIntegral_inner_toLp_laplacian
    (hu.sub hv) fun φ t ht ↦ by
    simp only [Pi.sub_apply, inner_sub_right]
    rw [integral_sub (hint φ ht hu) (hint φ ht hv)]
    linear_combination h φ t ht
  exact fun t ht ↦ sub_eq_zero.1 (h0 ht)

end TauCeti
