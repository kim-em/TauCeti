/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.LieDeriv
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Normed.Module.Alternating.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Time derivatives of differential forms pulled back along a flow

Let $`X : \mathbb{k} \to E \to E` be a time-dependent vector field on a normed space and
$`\psi : \mathbb{k} \to E \to E` a family of maps moving along it:
$`\partial_t \psi_t(x) = X_t(\psi_t(x))`, and the derivative $`D\psi_t(x)` solves the variational
equation $`\partial_t D\psi_t(x) = DX_t(\psi_t(x)) \circ D\psi_t(x)`. The time-dependent flow of a
$`C^1` field has both properties. For a time-dependent differential form $`\omega`, sending a time
in $`\mathbb{k}` and a point of $`E` to a continuous alternating $`\mathbb{k}`-multilinear map from
$`E^k` (indexed by $`\operatorname{Fin}(k)`) to $`F`, the pullback $`\psi_t^* \omega_t` at $`x` is
$`\omega_t(\psi_t(x))` composed with $`D\psi_t(x)` in each argument
({name}`ContinuousAlternatingMap.compContinuousLinearMap`), and

$`\partial_t (\psi_t^* \omega_t) = \psi_t^* (\partial_t \omega_t + L_{X_t} \omega_t)`,

where $`L` is the Lie derivative {name}`TauCeti.lieDerivForm`. Consequently $`\psi_t^* \omega_t`
does not depend on $`t` when $`\partial_t \omega_t + L_{X_t} \omega_t` vanishes along the orbit of
$`x`. This is the identity behind Moser's deformation argument; for an autonomous field and a
time-independent form it is the flow characterization of the Lie derivative.

The statements are pointwise in $`x`: only the orbit of $`x` and the derivative of $`\psi_t` at $`x`
enter, so no global flow or global regularity is required.

## Main declarations

* {forward}`TauCeti.hasDerivAt_compContinuousLinearMap_fderiv`: the derivative formula above.
* {forward}`TauCeti.compContinuousLinearMap_fderiv_eq_of_deriv_add_lieDerivForm_eq_zero`: the
  pullbacks at the two ends of an interval agree when $`\partial_t \omega_t + L_{X_t} \omega_t`
  vanishes along the orbit.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Theorem 12.37 (Lie derivatives along
  flows) and Chapter 22 (the time-dependent formula in the proof of Darboux's theorem).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2.
-/

public section

open Set ContinuousAlternatingMap

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {k : ℕ}

/-- *The time derivative of a pulled-back form.* If $`\psi_t` moves along the time-dependent field
$`X_t` and its derivative at {lean}`x` solves the variational equation, then the pullback
$`\psi_t^* \omega_t`, that is, $`\omega_t(\psi_t(x))` composed with $`D\psi_t(x)` in each argument
({name}`ContinuousAlternatingMap.compContinuousLinearMap`), has time derivative
$`\psi_t^* (\partial_t \omega_t + L_{X_t} \omega_t)`. -/
theorem hasDerivAt_compContinuousLinearMap_fderiv {ω : 𝕜 → E → E [⋀^Fin k]→L[𝕜] F}
    {ψ X : 𝕜 → E → E} {x : E} {t : 𝕜}
    (hω : DifferentiableAt 𝕜 (fun p : 𝕜 × E ↦ ω p.1 p.2) (t, ψ t x))
    (hψ : HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t)
    (hDψ : HasDerivAt (fun s ↦ fderiv 𝕜 (ψ s) x)
      (fderiv 𝕜 (X t) (ψ t x) ∘L fderiv 𝕜 (ψ t) x) t) :
    HasDerivAt (fun s ↦ (ω s (ψ s x)).compContinuousLinearMap (fderiv 𝕜 (ψ s) x))
      ((deriv (fun s ↦ ω s (ψ t x)) t + lieDerivForm (X t) (ω t) (ψ t x)).compContinuousLinearMap
        (fderiv 𝕜 (ψ t) x)) t := by
  -- The derivative of `s ↦ ωₛ (ψₛ x)` splits into the time and the space derivative of `ω`.
  have hf := hasDerivAt_comp_prodMk hω hψ
  rw [← (hasDerivAt_parameterCurve hω).deriv, ← fderiv_timeSlice hω] at hf
  replace hf := hf.hasFDerivAt
  have h := hf.continuousAlternatingMapCompContinuousLinearMap hDψ.hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h using 1
  ext1
  ext v
  simp [lieDerivForm_def, fderivCompContinuousLinearMap_comp, add_assoc]

/-- *Invariance of pulled-back forms.* If $`\psi_t` moves along $`X_t`, its derivative at {lean}`x`
solves the variational equation, and $`\partial_t \omega_t + L_{X_t} \omega_t` vanishes along the
orbit of {lean}`x` for $`t \in [a, b]`, then the pullbacks $`\psi_a^* \omega_a` and
$`\psi_b^* \omega_b` at {lean}`x` agree. -/
theorem compContinuousLinearMap_fderiv_eq_of_deriv_add_lieDerivForm_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ω : ℝ → E → E [⋀^Fin k]→L[ℝ] F} {ψ X : ℝ → E → E} {x : E} {a b : ℝ}
    (hab : a ≤ b)
    (hω : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun p : ℝ × E ↦ ω p.1 p.2) (t, ψ t x))
    (hψ : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t)
    (hDψ : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ fderiv ℝ (ψ s) x)
      (fderiv ℝ (X t) (ψ t x) ∘L fderiv ℝ (ψ t) x) t)
    (hzero : ∀ t ∈ Icc a b,
      deriv (fun s ↦ ω s (ψ t x)) t + lieDerivForm (X t) (ω t) (ψ t x) = 0) :
    (ω b (ψ b x)).compContinuousLinearMap (fderiv ℝ (ψ b) x) =
      (ω a (ψ a x)).compContinuousLinearMap (fderiv ℝ (ψ a) x) := by
  have hderiv : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (ω s (ψ s x)).compContinuousLinearMap (fderiv ℝ (ψ s) x)) 0 t := by
    intro t ht
    have h := hasDerivAt_compContinuousLinearMap_fderiv (hω t ht) (hψ t ht) (hDψ t ht)
    rwa [hzero t ht, ← compContinuousLinearMapCLM_apply, _root_.map_zero] at h
  refine constant_of_has_deriv_right_zero (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

end TauCeti
