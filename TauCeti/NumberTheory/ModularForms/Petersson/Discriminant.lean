/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.Petersson
import scripts.DocRoles

set_option doc.verso true

/-!
# The Petersson metric of the modular discriminant

For $`\tau` in the upper half-plane, the *Petersson metric of the modular discriminant* is

```
φ(τ) = ‖Δ(τ)‖ (Im τ)⁶,
```

where $`\Delta = \eta^{24} = q \prod (1 - q^n)^{24}` is Mathlib's normalized discriminant
{name}`ModularForm.discriminant` ({forward}`UpperHalfPlane.discriminantPeterssonMetric`). Its square
is the norm of the pointwise Petersson product
$`\overline{\Delta(\tau)} \Delta(\tau) (\operatorname{Im} \tau)^{12}` of $`\Delta` with itself
({forward}`UpperHalfPlane.sq_discriminantPeterssonMetric`). Since $`\Delta` has weight $`12` for
$`\operatorname{SL}(2, \mathbb{Z})`, the function $`\varphi` is
$`\operatorname{SL}(2, \mathbb{Z})`-invariant
({forward}`UpperHalfPlane.discriminantPeterssonMetric_smul`), and it is positive because $`\Delta`
does not vanish on the upper half-plane ({forward}`UpperHalfPlane.discriminantPeterssonMetric_pos`).

The function $`\varphi` is the archimedean term in the formula for the Faltings height of an
elliptic curve: if $`E(\mathbb{C}) \cong \mathbb{C} / (\mathbb{Z} \tau + \mathbb{Z})` and $`\omega`
is an invariant differential of a Weierstrass equation of $`E` with discriminant $`\Delta_{\omega}`
and period lattice $`\Lambda_{\omega}`, then
$`\|\Delta_{\omega}\| \operatorname{covol}(\Lambda_{\omega})^6 = (2 \pi)^{12} \varphi(\tau)`, the
Faltings norm $`\|\omega\|^2` being the covolume of $`\Lambda_{\omega}`. The invariance of
$`\varphi` says that this does not depend on the choice of $`\tau`.

## Main definitions

* {forward}`UpperHalfPlane.discriminantPeterssonMetric`:
  $`\varphi(\tau) = \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`.

## Main results

* {forward}`UpperHalfPlane.discriminantPeterssonMetric_pos`: $`0 < \varphi(\tau)`.
* {forward}`UpperHalfPlane.sq_discriminantPeterssonMetric`: $`\varphi(\tau)^2` is the norm of the
  Petersson product of $`\Delta` with itself at $`\tau`.
* {forward}`UpperHalfPlane.discriminantPeterssonMetric_smul`:
  $`\varphi(\gamma \tau) = \varphi(\tau)` for $`\gamma \in \operatorname{SL}(2, \mathbb{Z})`.

## References

* P. Deligne, _Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)_,
  Séminaire Bourbaki 616 (1983/84), Exemple 1.4.
* É. Gaudron, G. Rémond, _Périodes abéliennes et hauteur de Faltings_, §7.6, proof of Lemme 7.9.
-/

public section

open ModularForm

open scoped MatrixGroups

namespace UpperHalfPlane

/-- The *Petersson metric of the modular discriminant* at {lean}`τ`:
$`\varphi(\tau) = \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`, for Mathlib's normalized
discriminant $`\Delta = \eta^{24}`. This is a function of {lean}`τ`, the pointwise length of
$`\Delta` for the Petersson metric, not the integrated Petersson norm of $`\Delta`. It is invariant
under $`\operatorname{SL}(2, \mathbb{Z})`
({forward}`UpperHalfPlane.discriminantPeterssonMetric_smul`). -/
noncomputable def discriminantPeterssonMetric (τ : ℍ) : ℝ :=
  ‖discriminant τ‖ * τ.im ^ 6

/-- The defining formula $`\varphi(\tau) = \|\Delta(\tau)\| (\operatorname{Im} \tau)^6`. -/
theorem discriminantPeterssonMetric_def (τ : ℍ) :
    τ.discriminantPeterssonMetric = ‖discriminant τ‖ * τ.im ^ 6 :=
  (rfl)

/-- *The Petersson metric of $`\Delta` is positive*, because $`\Delta` does not vanish on the upper
half-plane. -/
theorem discriminantPeterssonMetric_pos (τ : ℍ) : 0 < τ.discriminantPeterssonMetric :=
  mul_pos (norm_pos_iff.mpr (discriminant_ne_zero τ)) (pow_pos τ.im_pos 6)

/-- The square of $`\varphi(\tau)` is the norm of the pointwise Petersson product
$`\overline{\Delta(\tau)} \Delta(\tau) (\operatorname{Im} \tau)^{12}` of $`\Delta` with itself. -/
theorem sq_discriminantPeterssonMetric (τ : ℍ) :
    τ.discriminantPeterssonMetric ^ 2 = ‖petersson 12 discriminant discriminant τ‖ := by
  rw [discriminantPeterssonMetric_def, petersson]
  simp only [zpow_ofNat, Complex.norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos τ.im_pos]
  ring

/-- *The Petersson metric of $`\Delta` is $`\operatorname{SL}(2, \mathbb{Z})`-invariant*:
$`\varphi(\gamma \tau) = \varphi(\tau)`. -/
theorem discriminantPeterssonMetric_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (γ • τ).discriminantPeterssonMetric = τ.discriminantPeterssonMetric := by
  have h : petersson 12 discriminant discriminant (γ • τ) =
      petersson 12 discriminant discriminant τ := by
    -- Mathlib's invariance is stated for the cusp form `CuspForm.discriminant` and the action of
    -- `mapGL ℝ γ ∈ 𝒮ℒ` on `ℍ`. `CuspForm.coe_discriminant` turns the cusp form back into
    -- `ModularForm.discriminant`. The action of `γ : SL(2, ℤ)` is by definition the action of its
    -- image `mapGL ℝ γ` (`ModularGroup.sl_moeb` is `rfl`), so the final `exact` uses that defeq.
    have h' := SlashInvariantFormClass.petersson_smul (k := 12) (τ := τ)
      (f := CuspForm.discriminant) (f' := CuspForm.discriminant)
      (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
    rw [CuspForm.coe_discriminant] at h'
    exact h'
  refine (pow_left_inj₀ (discriminantPeterssonMetric_pos _).le
    (discriminantPeterssonMetric_pos τ).le two_ne_zero).mp ?_
  rw [sq_discriminantPeterssonMetric, sq_discriminantPeterssonMetric, h]

end UpperHalfPlane
