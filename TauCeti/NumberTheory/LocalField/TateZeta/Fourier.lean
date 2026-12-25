/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AddChar.SelfDualMeasure
public import TauCeti.NumberTheory.LocalField.TateZeta.Normalized
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform of an eigendistribution

Let $`K` be a nonarchimedean local field with normalized absolute value $`|\cdot|`, $`\psi` a
nontrivial continuous additive character of $`K` and
$`\mathcal{F} f (y) = \int \psi(-(x y)) f(x) \, dx` the Fourier transform of
$`S(K) = C_c^{\infty}(K, \mathbb{C})` for the self-dual measure of $`\psi`
({name}`AddChar.fourierCompactlySupported`). The *Fourier transform of a distribution* $`T` is
$`\hat{T} = T \circ \mathcal{F}`, that is $`\hat{T} f = T(\mathcal{F} f)`; it is the dual map
({name}`LinearEquiv.dualMap`) of {name}`AddChar.fourierCompactlySupported` applied to $`T`.

Dilating a test function by $`a \in K^x` dilates its transform by $`a^{-1}` and multiplies it by
$`|a|`: $`\mathcal{F} (f (a^{-1} \cdot)) = |a| (\mathcal{F} f) (a \cdot)`
({name}`AddChar.fourierCompactlySupported_compactlySupportedRep`). Consequently, for a
quasi-character $`\omega` and $`\omega_1 = |\cdot|`, the transform of an $`\omega`-eigendistribution
is an $`\omega^{-1} \omega_1`-eigendistribution, and conversely
({forward}`TauCeti.TateZeta.dualMap_fourierCompactlySupported_mem_eigendistributions_iff`): the
Fourier transform is a linear isomorphism $`S'(\omega) \simeq S'(\omega^{-1} \omega_1)`
({forward}`TauCeti.TateZeta.fourierEigendistributions`). As $`\omega \mapsto \omega^{-1} \omega_1`
is an involution, applying it twice returns to $`S'(\omega)`, where Fourier inversion
$`\mathcal{F}(\mathcal{F} f) = f(-\cdot)`
({name}`AddChar.fourierCompactlySupported_fourierCompactlySupported`) makes the double transform the
scalar $`\omega(-1)`.

In particular the transform of Kudla's normalized zeta distribution $`z_0(1 - s, \omega^{-1})` lies
in $`S'(\omega \omega_s)`, the space containing $`z_0(s, \omega)`
({forward (full := TauCeti.TateZeta.dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions)}`dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions`
below). Where $`S'(\omega \omega_s)` is a line (local uniqueness), this makes
$`z_0(1 - s, \omega^{-1}) \circ \mathcal{F}` a multiple
$`\varepsilon(s, \omega, \psi) z_0(s, \omega)` of $`z_0(s, \omega)`, which is Kudla's definition of
the local epsilon factor. The transform of $`\delta_0` is the self-dual Haar measure $`\mu_{\psi}`,
an $`\omega_1`-eigendistribution, and Fourier inversion at $`0` gives
$`\int \mathcal{F} f \, d\mu_{\psi} = f(0)`.

## Main results

* {forward}`TauCeti.TateZeta.dualMap_fourierCompactlySupported_mem_eigendistributions_iff`:
  $`\hat{T} \in S'(\omega^{-1} \omega_1) \leftrightarrow T \in S'(\omega)`.
* {forward}`TauCeti.TateZeta.fourierEigendistributions`: the isomorphism
  $`S'(\omega) \simeq S'(\omega^{-1} \omega_1)`.
* {forward}`TauCeti.TateZeta.dualMap_fourierCompactlySupported_dualMap_of_mem_eigendistributions`:
  $`\hat{\hat{T}} = \omega(-1) T` for $`T \in S'(\omega)`.
* {forward (full := TauCeti.TateZeta.dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions)}`dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions`,
  in the namespace TauCeti.TateZeta:
  $`z_0(1 - s, \omega^{-1}) \circ \mathcal{F} \in S'(\omega \omega_s)`.
* {forward}`TauCeti.TateZeta.dualMap_fourierCompactlySupported_evalₗ_zero_apply`,
  {forward}`TauCeti.TateZeta.dualMap_fourierCompactlySupported_evalₗ_zero_mem_eigendistributions`:
  $`\hat{\delta}_0` is the self-dual Haar measure, an $`\omega_1`-eigendistribution; and, by Fourier
  inversion at $`0`, $`\int \mathcal{F} f \, d\mu_{\psi} = f(0)`
  ({name}`AddChar.integral_fourierCompactlySupported`).

## References

* S. S. Kudla, _Tate's thesis_, in J. Bernstein and S. Gelbart, eds., *An Introduction to the
  Langlands Program*, §3, the Fourier transform of eigendistributions leading to (3.23).
-/

public section

noncomputable section

open MeasureTheory LocallyConstant Representation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {ψ : AddChar K Circle}

namespace TauCeti.TateZeta

open AddChar

variable (hψ : Continuous ψ) (h1 : ψ ≠ 1)

/-- The transform of {lean}`T` on a translate:
$`\hat{T} (h (a^{-1} \cdot)) = |a| T ((\mathcal{F} h) (a \cdot))`. -/
private theorem dualMap_fourierCompactlySupported_compactlySupportedRep
    (T : Module.Dual ℂ (compactlySupported ℂ K ℂ)) (a : Kˣ) (h : compactlySupported ℂ K ℂ) :
    (fourierCompactlySupported ψ hψ h1).dualMap T (compactlySupportedRep ℂ Kˣ K ℂ a h) =
      (normalizedAbsCpowCharacter K 1 a : ℂ) *
        T (compactlySupportedRep ℂ Kˣ K ℂ a⁻¹ (fourierCompactlySupported ψ hψ h1 h)) := by
  rw [LinearEquiv.dualMap_apply, fourierCompactlySupported_compactlySupportedRep, map_smul,
    smul_eq_mul, coe_normalizedAbsCpowCharacter_one_apply]

/-- *The Fourier transform of an eigendistribution.* For a quasi-character {lean}`ω` and
$`\omega_1 = |\cdot|`, the Fourier transform $`\hat{T} = T \circ \mathcal{F}` of a distribution
{lean}`T` on $`S(K)` is an $`\omega^{-1} \omega_1`-eigendistribution exactly when {lean}`T` is an
{lean}`ω`-eigendistribution. -/
theorem dualMap_fourierCompactlySupported_mem_eigendistributions_iff {ω : Kˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)} :
    (fourierCompactlySupported ψ hψ h1).dualMap T ∈
        eigendistributions (ω⁻¹ * (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ)) ↔
      T ∈ eigendistributions ω := by
  simp only [mem_eigendistributions_iff]
  simp only [dualMap_fourierCompactlySupported_compactlySupportedRep]
  simp only [LinearEquiv.dualMap_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.coe_ofClass, Units.val_mul, Units.val_inv_eq_inv_val]
  refine ⟨fun hT a g ↦ ?_, fun hT a h ↦ ?_⟩
  · -- Write `g = 𝓕 h` and use the eigenproperty of `T̂` at `a⁻¹`.
    obtain ⟨h, rfl⟩ := (fourierCompactlySupported ψ hψ h1).surjective g
    have := hT a⁻¹ h
    simp only [inv_inv, map_inv, Units.val_inv_eq_inv_val] at this
    rw [mul_comm (ω a : ℂ), mul_assoc] at this
    exact mul_left_cancel₀ (inv_ne_zero (normalizedAbsCpowCharacter K 1 a).ne_zero) this
  · rw [hT, map_inv, Units.val_inv_eq_inv_val]
    ring

/-- *The Fourier transform $`S'(\omega) \simeq S'(\omega^{-1} \omega_1)`*,
$`T \mapsto T \circ \mathcal{F}`, for a quasi-character {lean}`ω` and $`\omega_1 = |\cdot|`. -/
def fourierEigendistributions (ω : Kˣ →* ℂˣ) :
    eigendistributions ω ≃ₗ[ℂ]
      eigendistributions (ω⁻¹ * (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ)) :=
  (fourierCompactlySupported ψ hψ h1).dualMap.ofSubmodules _ _ <| by
    ext T
    refine ⟨?_, fun hT ↦ ⟨(fourierCompactlySupported ψ hψ h1).dualMap.symm T, ?_,
      LinearEquiv.apply_symm_apply _ _⟩⟩
    · rintro ⟨T, hT, rfl⟩
      exact (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).2 hT
    · exact (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).1
        (by rwa [LinearEquiv.apply_symm_apply])

/-- {name}`TauCeti.TateZeta.fourierEigendistributions` sends {lean}`T` to $`T \circ \mathcal{F}`. -/
@[simp]
theorem coe_fourierEigendistributions_apply (ω : Kˣ →* ℂˣ) (T : eigendistributions ω) :
    (fourierEigendistributions hψ h1 ω T : Module.Dual ℂ (compactlySupported ℂ K ℂ)) =
      (fourierCompactlySupported ψ hψ h1).dualMap T :=
  (rfl)

/-- The inverse of {name}`TauCeti.TateZeta.fourierEigendistributions` sends {lean}`T` to
$`T \circ \mathcal{F}^{-1}`. -/
@[simp]
theorem coe_fourierEigendistributions_symm_apply (ω : Kˣ →* ℂˣ)
    (T : eigendistributions (ω⁻¹ * (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ))) :
    ((fourierEigendistributions hψ h1 ω).symm T : Module.Dual ℂ (compactlySupported ℂ K ℂ)) =
      (fourierCompactlySupported ψ hψ h1).dualMap.symm T :=
  (rfl)

/-- *The double transform of an eigendistribution.* For $`T \in S'(\omega)`, Fourier inversion
$`\mathcal{F}(\mathcal{F} f) = f(-\cdot)` gives $`\hat{\hat{T}} = \omega(-1) T`. -/
theorem dualMap_fourierCompactlySupported_dualMap_of_mem_eigendistributions {ω : Kˣ →* ℂˣ}
    {T : Module.Dual ℂ (compactlySupported ℂ K ℂ)} (hT : T ∈ eigendistributions ω) :
    (fourierCompactlySupported ψ hψ h1).dualMap ((fourierCompactlySupported ψ hψ h1).dualMap T) =
      (ω (-1) : ℂ) • T := by
  ext f
  rw [LinearEquiv.dualMap_apply, LinearEquiv.dualMap_apply,
    fourierCompactlySupported_fourierCompactlySupported, mem_eigendistributions_iff.1 hT,
    LinearMap.smul_apply, smul_eq_mul]

/-- *The transform of $`z_0(1 - s, \omega^{-1})`.* The Fourier transform of Kudla's normalized zeta
distribution $`z_0(1 - s, \omega^{-1})` is an $`\omega \omega_s`-eigendistribution, as is
$`z_0(s, \omega)`. -/
theorem dualMap_fourierCompactlySupported_normalizedZetaFunctional_mem_eigendistributions
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (ω : Kˣ →ₜ* ℂˣ) (s : ℂ) :
    (fourierCompactlySupported ψ hψ h1).dualMap (normalizedZetaFunctional ν ω⁻¹ (1 - s)) ∈
      eigendistributions ((ω * normalizedAbsCpowCharacter K s : Kˣ →ₜ* ℂˣ) : Kˣ →* ℂˣ) := by
  have h := (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).2
    (normalizedZetaFunctional_mem_eigendistributions ν (1 - s) ω⁻¹)
  -- `ω₁ = ω_{1 - s} ω_s`, so `(ω⁻¹ ω_{1 - s})⁻¹ ω₁ = ω ω_s`.
  have hω₁ : normalizedAbsCpowCharacter K 1 =
      normalizedAbsCpowCharacter K (1 - s) * normalizedAbsCpowCharacter K s := by
    rw [← normalizedAbsCpowCharacter_add, sub_add_cancel]
  rw [hω₁] at h
  convert h using 2
  ext x
  simp only [MonoidHom.coe_ofClass, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_apply,
    _root_.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
  rw [mul_assoc, inv_mul_cancel_left₀ (Units.ne_zero _)]

/-- *The transform of $`\delta_0` is the self-dual Haar measure*:
$`\hat{\delta}_0 f = \mathcal{F} f (0) = \int f \, d\mu_{\psi}`. -/
theorem dualMap_fourierCompactlySupported_evalₗ_zero_apply (f : compactlySupported ℂ K ℂ) :
    (fourierCompactlySupported ψ hψ h1).dualMap (compactlySupported.evalₗ ℂ ℂ (0 : K)) f =
      ∫ x, (f : LocallyConstant K ℂ) x ∂ψ.selfDualMeasure := by
  simp [Fourier.fourierIntegral_def]

/-- *The transform of $`\delta_0` is an $`\omega_1`-eigendistribution*, $`\omega_1 = |\cdot|`: the
self-dual Haar measure scales by $`|a|` under $`x \mapsto a x`. -/
theorem dualMap_fourierCompactlySupported_evalₗ_zero_mem_eigendistributions :
    (fourierCompactlySupported ψ hψ h1).dualMap (compactlySupported.evalₗ ℂ ℂ (0 : K)) ∈
      eigendistributions (normalizedAbsCpowCharacter K 1 : Kˣ →* ℂˣ) := by
  convert (dualMap_fourierCompactlySupported_mem_eigendistributions_iff hψ h1).2
    (evalₗ_zero_mem_eigendistributions_one (G₀ := K)) using 2
  exact MonoidHom.ext fun x ↦ by simp

end TauCeti.TateZeta
