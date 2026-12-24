/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Value
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.HalfPeriod
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Addition
import scripts.DocRoles

set_option doc.verso true

/-!
# Klein forms of complex lattices

Let $`\Lambda` be a lattice of covolume $`A` with Weierstrass sigma function $`\sigma_W`,
quasi-period map $`\eta : \Lambda \to \mathbb{C}` and sigma correction $`s_2`, so that
$`\eta(l) = s_2 l + (\pi / A) \overline{l}` for $`l \in \Lambda`. The right side defines an
$`\mathbb{R}`-linear map $`\eta_{\mathbb{R}} : \mathbb{C} \to \mathbb{C}` extending $`\eta`
({forward}`PeriodPair.quasiPeriodExtension`), and the *Klein form* of $`\Lambda` is
$`\mathfrak{k}(u; \Lambda) = \exp(-\eta_{\mathbb{R}}(u) u / 2) \sigma_W(u)`
({forward}`PeriodPair.kleinForm`).

Since $`\eta_{\mathbb{R}}(u) u = s_2 u^2 + (\pi / A) |u|^2`, the Klein form is the torsion value of
the reduced sigma function $`\sigma_{\Lambda}(u) = \exp(-s_2 u^2 / 2) \sigma_W(u)` in degree one,
$`\exp(-\pi |u|^2 / (2 A)) \sigma_{\Lambda}(u)`, that is, the value at $`0` of the twisted translate
of $`\sigma_{\Lambda}` by $`u`. At a point $`u` of order two this gives
$`\mathfrak{k}(u; \Lambda)^4 = 2 / \wp''(u)`, and so the scale-invariant number
$`s_{\Lambda}(u) = 288 \mathcal{P}(u)^2 / \mathcal{P}''(u) - 64` is
$`\mathfrak{k}(u; \Lambda)^{12} \Delta(\Lambda)`. The three numbers $`s_{\Lambda}(u_i)` are the
roots of Weber's cubic $`(X + 16)^3 - j(\Lambda) X` ({name}`PeriodPair.prod_X_sub_C_scaledDiscr`).

## Main definitions

* {forward}`PeriodPair.quasiPeriodExtension`: the $`\mathbb{R}`-linear map
  $`u \mapsto s_2 u + (\pi / A) \overline{u}`.
* {forward}`PeriodPair.kleinForm`: the Klein form
  $`\mathfrak{k}(u; \Lambda) = \exp(-\eta_{\mathbb{R}}(u) u / 2) \sigma_W(u)`.

## Main results

* {forward}`PeriodPair.quasiPeriodExtension_coe`: $`\eta_{\mathbb{R}}` restricts to the quasi-period
  map on $`\Lambda`.
* {forward}`PeriodPair.kleinForm_eq_torsionValue_reducedSigma`: the Klein form at $`u` is the
  torsion value of the reduced sigma function at $`u`.
* {forward}`PeriodPair.kleinForm_smul`:
  $`\mathfrak{k}(c u; c \Lambda) = c \, \mathfrak{k}(u; \Lambda)` for $`c \in \mathbb{C}^x`.
* {forward}`PeriodPair.kleinForm_eq_zero_iff`: $`\mathfrak{k}(u; \Lambda) = 0` exactly when
  $`u \in \Lambda`; in particular {forward}`PeriodPair.kleinForm_coe`:
  $`\mathfrak{k}(l; \Lambda) = 0` for $`l \in \Lambda`.
* {forward}`PeriodPair.torsionValue_translatedTheta`: the torsion value of the translated theta
  function $`\theta_t` (translated by $`t`) of $`L` at $`u` is
  $`\mathfrak{k}(t; \Lambda)^{-1} \exp(-\pi i \operatorname{Im}(u \overline{t}) / A) \mathfrak{k}(u + t; \Lambda)`.
* {forward}`PeriodPair.kleinForm_pow_four_mul_deriv_derivWeierstrassP`:
  $`\mathfrak{k}(u; \Lambda)^4 \wp''(u) = 2` at a point $`u` of order two.
* {forward}`PeriodPair.scaledDiscr_eq_kleinForm_pow_twelve_mul_Δ`:
  $`s_{\Lambda}(u) = \mathfrak{k}(u; \Lambda)^{12} \Delta(\Lambda)` at a point $`u` of order two.

## References

* D. S. Kubert and S. Lang, _Modular Units_, Grundlehren der mathematischen Wissenschaften 244,
  Springer, 1981.
-/

public noncomputable section

open Complex TauCeti
open scoped ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- The $`\mathbb{R}`-linear extension $`\eta_{\mathbb{R}}(u) = s_2 u + (\pi / A) \overline{u}` of
the quasi-period map of a lattice, where $`s_2` is {name}`PeriodPair.sigmaCorrection` and $`A` the
covolume. It agrees with the quasi-period map on the lattice
({forward}`PeriodPair.quasiPeriodExtension_coe`). -/
def quasiPeriodExtension : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ L.sigmaCorrection +
    (LinearMap.mulLeft ℝ ((Real.pi / ZLattice.covolume L.lattice : ℝ) : ℂ)).comp
      conjAe.toLinearMap

/-- Unfolding lemma for {name}`PeriodPair.quasiPeriodExtension`. -/
theorem quasiPeriodExtension_apply (u : ℂ) :
    L.quasiPeriodExtension u =
      L.sigmaCorrection * u + (Real.pi / ZLattice.covolume L.lattice : ℝ) * conj u :=
  (rfl)

/-- On the lattice, $`\eta_{\mathbb{R}}` is the quasi-period map: $`\eta_{\mathbb{R}}(l) = \eta(l)`
for $`l \in \Lambda`. -/
@[simp]
theorem quasiPeriodExtension_coe (l : L.lattice) :
    L.quasiPeriodExtension l = L.quasiPeriod l := by
  rw [quasiPeriodExtension_apply, ← L.quasiPeriod_sub_sigmaCorrection_mul l]
  ring

/-- The *Klein form* $`\mathfrak{k}(u; \Lambda) = \exp(-\eta_{\mathbb{R}}(u) u / 2) \sigma_W(u)` of
a lattice, where $`\eta_{\mathbb{R}}` is the $`\mathbb{R}`-linear extension of the quasi-period map
({name}`PeriodPair.quasiPeriodExtension`) and $`\sigma_W` the Weierstrass sigma function. -/
def kleinForm (u : ℂ) : ℂ :=
  exp (-(L.quasiPeriodExtension u * u / 2)) * L.weierstrassSigma u

/-- Unfolding lemma for {name}`PeriodPair.kleinForm`. -/
theorem kleinForm_def (u : ℂ) :
    L.kleinForm u = exp (-(L.quasiPeriodExtension u * u / 2)) * L.weierstrassSigma u :=
  (rfl)

/-- The Klein form vanishes at $`0`. -/
@[simp]
theorem kleinForm_zero : L.kleinForm 0 = 0 := by
  simp [kleinForm_def]

/-- The Klein form is odd. -/
@[simp]
theorem kleinForm_neg (u : ℂ) : L.kleinForm (-u) = -L.kleinForm u := by
  simp [kleinForm_def, weierstrassSigma_neg]

/-- *The Klein form is the torsion value of the reduced sigma function*: $`\mathfrak{k}(u; \Lambda)`
is the torsion value of $`\sigma_{\Lambda}` at {lean}`u` in degree one, that is, the value at $`0`
of its twisted translate by {lean}`u`, which is $`\exp(-\pi |u|^2 / (2 A)) \sigma_{\Lambda}(u)`
({name}`TauCeti.AppellHumbertData.torsionValue_eq`). -/
theorem kleinForm_eq_torsionValue_reducedSigma (u : ℂ) :
    L.kleinForm u = (ZLattice.sigmaSignData L.lattice).torsionValue L.reducedSigma u := by
  rw [AppellHumbertData.torsionValue_eq, reducedSigma_def, kleinForm_def, ← mul_assoc, ← exp_add,
    quasiPeriodExtension_apply, ZLattice.form_sigmaSignData_apply]
  -- the exponents agree: `η_ℝ(u) u / 2 = π |u|² / (2 A) + s₂ u² / 2`
  congr 2
  push_cast
  ring

/-- *Homogeneity of the Klein form*: $`\mathfrak{k}(c u; c \Lambda) = c \, \mathfrak{k}(u; \Lambda)`
for $`c \in \mathbb{C}^x`. -/
@[simp]
theorem kleinForm_smul (c : ℂˣ) (u : ℂ) :
    (c • L).kleinForm (c * u) = c * L.kleinForm u := by
  rw [kleinForm_eq_torsionValue_reducedSigma, kleinForm_eq_torsionValue_reducedSigma,
    AppellHumbertData.torsionValue_def, AppellHumbertData.torsionValue_def]
  simpa only [mul_zero] using L.twistedTranslate_reducedSigma_smul c u 0

/-- The Klein form vanishes exactly on the lattice. -/
@[simp]
theorem kleinForm_eq_zero_iff {u : ℂ} : L.kleinForm u = 0 ↔ u ∈ L.lattice := by
  simp [kleinForm_def, weierstrassSigma_eq_zero_iff]

/-- The Klein form vanishes at the points of the lattice. -/
@[simp]
theorem kleinForm_coe (l : L.lattice) : L.kleinForm l = 0 :=
  L.kleinForm_eq_zero_iff.mpr l.property

/-- *Torsion values of the translated theta function through Klein forms.* For
$`t, u \in \mathbb{C}`, the torsion value of $`\theta` = {lean}`L.translatedTheta t` at {lean}`u` is
$`\theta[u] = \mathfrak{k}(t; \Lambda)^{-1} \exp(-\pi i \operatorname{Im}(u \overline{t}) / A) \mathfrak{k}(u + t; \Lambda)`,
where $`A` is the covolume of $`\Lambda`. For $`t \in \Lambda` both sides vanish, as $`\theta = 0`
and $`\mathfrak{k}(t; \Lambda) = 0`. -/
theorem torsionValue_translatedTheta (t u : ℂ) :
    (ZLattice.sigmaSignData L.lattice).torsionValue (L.translatedTheta t) u =
      (L.kleinForm t)⁻¹ *
        exp (-(Real.pi * I * ((u * conj t).im / ZLattice.covolume L.lattice : ℝ))) *
          L.kleinForm (u + t) := by
  by_cases ht : t ∈ L.lattice
  · simp [AppellHumbertData.torsionValue_eq, ht]
  set D := ZLattice.sigmaSignData L.lattice
  -- `T_t σ = 𝔨(t; Λ) θ`, and twisting by `t` moves the torsion value from `u` to `u + t`
  have hθ : D.twistedTranslate t L.reducedSigma = L.kleinForm t • L.translatedTheta t := by
    rw [kleinForm_eq_torsionValue_reducedSigma, AppellHumbertData.torsionValue_def]
    exact L.twistedTranslate_reducedSigma_eq_smul_translatedTheta ht
  have h := D.torsionValue_twistedTranslate L.reducedSigma u t
  rw [hθ, ← kleinForm_eq_torsionValue_reducedSigma, ZLattice.riemannForm_sigmaSignData_apply,
    AppellHumbertData.torsionValue_eq, Pi.smul_apply, smul_eq_mul] at h
  rw [AppellHumbertData.torsionValue_eq, mul_assoc,
    eq_inv_mul_iff_mul_eq₀ (L.kleinForm_eq_zero_iff.not.mpr ht), ← h]
  ring

variable {L} {u : ℂ}

/-- *The fourth power of the Klein form at a point of order two*: if $`u \notin \Lambda` and
$`2 u \in \Lambda`, then $`\mathfrak{k}(u; \Lambda)^4 \wp''(u) = 2`, that is,
$`\mathfrak{k}(u; \Lambda)^4 = 2 / \wp''(u)` ({name}`PeriodPair.deriv_derivWeierstrassP_ne_zero`).
-/
theorem kleinForm_pow_four_mul_deriv_derivWeierstrassP (hu : u ∉ L.lattice)
    (h2u : 2 * u ∈ L.lattice) : L.kleinForm u ^ 4 * deriv ℘'[L] u = 2 := by
  have h := L.twistedTranslate_reducedSigma_zero_pow_four_mul_eq_one hu h2u
  rw [← AppellHumbertData.torsionValue_def, ← kleinForm_eq_torsionValue_reducedSigma] at h
  rw [L.deriv_derivWeierstrassP hu]
  linear_combination 2 * h

/-- *The scaled discriminant through the Klein form*: at a point {lean}`u` of order two
($`u \notin \Lambda`, $`2 u \in \Lambda`),
$`s_{\Lambda}(u) = \mathfrak{k}(u; \Lambda)^{12} \Delta(\Lambda)`, where
$`\Delta(\Lambda) = g_2^3 - 27 g_3^2`. -/
theorem scaledDiscr_eq_kleinForm_pow_twelve_mul_Δ (hu : u ∉ L.lattice)
    (h2u : 2 * u ∈ L.lattice) :
    L.scaledDiscr u = L.kleinForm u ^ 12 * L.weierstrassCurve.Δ := by
  -- `𝔨¹² ℘''³ = (𝔨⁴ ℘'')³ = 8 = s_Λ(u) ℘''³ / Δ`
  have h : L.kleinForm u ^ 12 * deriv ℘'[L] u ^ 3 = 8 := by
    rw [show 12 = 4 * 3 by rfl, pow_mul, ← mul_pow,
      kleinForm_pow_four_mul_deriv_derivWeierstrassP hu h2u]
    norm_num
  apply mul_right_cancel₀ (pow_ne_zero 3 (L.deriv_derivWeierstrassP_ne_zero hu h2u))
  rw [L.scaledDiscr_mul_pow_three_eq_eight_mul_Δ hu h2u]
  linear_combination -L.weierstrassCurve.Δ * h

end PeriodPair
