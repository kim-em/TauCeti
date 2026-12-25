/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Sigma
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.KleinForm
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Basic
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.TorsionNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Siegel functions as Klein forms, and their values at CM lattices

For $`r = (r_1, r_2) \in \mathbb{R}^2` and $`\tau` in the upper half-plane, the Siegel function
$`g_r(\tau)` is the Klein form $`\mathfrak{k}(u; L)` of the lattice
$`L = \mathbb{Z} \tau + \mathbb{Z}` at $`u = r_1 \tau + r_2` ({name}`PeriodPair.kleinForm`), up to
the factor $`2\pi i \eta_D(\tau)^2`, where $`\eta_D` is the Dedekind eta function:

  $`g_r(\tau) = 2\pi i \eta_D(\tau)^2 \mathfrak{k}(r_1 \tau + r_2; \mathbb{Z} \tau + \mathbb{Z})`.

Since $`(2\pi i)^{12} \eta_D(\tau)^{24} = (2\pi)^{12} \Delta(\tau)` is the discriminant
$`g_2^3 - 27 g_3^2` of $`\mathbb{Z} \tau + \mathbb{Z}`, and the Klein form and the discriminant are
homogeneous of degrees $`1` and $`-12` in the lattice, the twelfth power of a Siegel value is the
twelfth power of a Klein-form value times the discriminant of any lattice
$`c (\mathbb{Z} \tau + \mathbb{Z})`, $`c \in \mathbb{C}^x`:

  $`g_r(\tau)^{12} = \mathfrak{k}(c (r_1 \tau + r_2); c (\mathbb{Z} \tau + \mathbb{Z}))^{12} \Delta(c (\mathbb{Z} \tau + \mathbb{Z}))`.

Recall that the Klein form at $`u` is the torsion value $`\sigma[u]` of the reduced sigma function
({name}`PeriodPair.kleinForm_eq_torsionValue_reducedSigma`). For a normalised pointed lattice
$`(\Lambda, t, a_1)` ({name}`PeriodPair.IsNormalizedPointed`) with
$`\Lambda = c (\mathbb{Z} \tau + \mathbb{Z})` and $`t = c (r^\circ_1 \tau + r^\circ_2)` this gives
$`a_1^4 - 64 = g_{r^\circ}(\tau)^{12}`. If $`(\Lambda, t, a_1)` is a CM lattice for a squarefree
$`d \equiv 7 \bmod 8`, then $`\Delta(\Lambda) = a_1^4 - 64` is a unit at every prime:
$`\|\iota \Delta(\Lambda)\| = 1` for every ring homomorphism $`\iota` from $`\mathbb{C}` into an
ultrametric seminormed ring with multiplicative norm and $`\|1\| = 1`
({name}`PeriodPair.IsCMLattice.norm_map_weierstrassCurve_Δ_eq_one`). Hence, for every ring
homomorphism $`\iota` from $`\mathbb{C}` into an ultrametric seminormed ring with multiplicative
norm (such as $`\mathbb{C}_p`; here $`\|1\| = 1` is not needed, as for $`\|1\| = 0` every norm
vanishes) and for $`u = c (r_1 \tau + r_2)`, the torsion values $`\sigma[u]` of the reduced sigma
function and $`\theta[u]` of the translated theta function $`\theta`, given by
{name}`PeriodPair.translatedTheta` of $`\Lambda` at $`t`, satisfy
$`\|\iota \sigma[u]\| = \|\iota g_r(\tau)\|`
({forward}`PeriodPair.IsCMLattice.norm_map_torsionValue_reducedSigma_eq_norm_map_siegelFunction`),
and $`\|\iota \theta[u]\| = \|\iota g_{r + r^\circ}(\tau)\|` when $`u` is a torsion point
({forward}`PeriodPair.IsCMLattice.norm_map_torsionValue_translatedTheta_eq_norm_map_siegelFunction`).

## Main results

* {forward}`TauCeti.ModularForm.siegelFunction_eq_kleinForm`:
  $`g_r(\tau) = 2\pi i \eta_D(\tau)^2 \mathfrak{k}(r_1 \tau + r_2; \mathbb{Z} \tau + \mathbb{Z})`.
* {forward}`TauCeti.ModularForm.siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ`:
  $`g_r(\tau)^{12} = \mathfrak{k}(u; L)^{12} \Delta(L)` for $`L = c (\mathbb{Z} \tau + \mathbb{Z})`
  and $`u = c (r_1 \tau + r_2)`.
* {forward}`TauCeti.ModularForm.norm_map_kleinForm_eq_norm_map_siegelFunction`: if
  $`\|\iota \Delta(L)\| = 1`, then $`\|\iota \mathfrak{k}(u; L)\| = \|\iota g_r(\tau)\|`.
* {forward}`PeriodPair.IsNormalizedPointed.pow_four_sub_sixty_four_eq_siegelFunction_pow_twelve`:
  $`a_1^4 - 64 = g_{r^\circ}(\tau)^{12}` for a normalised pointed lattice
  $`(c (\mathbb{Z} \tau + \mathbb{Z}), c (r^\circ_1 \tau + r^\circ_2), a_1)`.
* {forward}`PeriodPair.IsCMLattice.norm_map_torsionValue_reducedSigma_eq_norm_map_siegelFunction`
  and
  {forward}`PeriodPair.IsCMLattice.norm_map_torsionValue_translatedTheta_eq_norm_map_siegelFunction`:
  for a CM lattice with squarefree $`d \equiv 7 \bmod 8` and $`\iota` into an ultrametric seminormed
  ring with multiplicative norm, $`\|\iota \sigma[u]\| = \|\iota g_r(\tau)\|` and, at torsion
  points, $`\|\iota \theta[u]\| = \|\iota g_{r + r^\circ}(\tau)\|`.

## References

* D. S. Kubert and S. Lang, _Modular Units_, Grundlehren der mathematischen Wissenschaften 244,
  Springer, 1981.
-/

public section

open Complex
open scoped Real UpperHalfPlane ModularForm

namespace TauCeti.ModularForm

/-- *The Siegel function as a Klein form.* For $`r = (r_1, r_2) \in \mathbb{R}^2` and {lean}`τ` in
the upper half-plane,
$`g_r(\tau) = 2\pi i \eta_D(\tau)^2 \mathfrak{k}(r_1 \tau + r_2; \mathbb{Z} \tau + \mathbb{Z})`,
where $`\eta_D` is the Dedekind eta function and $`\mathfrak{k}` the Klein form
({name}`PeriodPair.kleinForm`). -/
theorem siegelFunction_eq_kleinForm (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r τ = 2 * π * I * η τ ^ 2 * τ.periodPair.kleinForm (r 0 * τ + r 1) := by
  -- `η_ℝ(r₁ τ + r₂) = r₁ η(τ) + r₂ η(1)`, as `η_ℝ` is `ℝ`-linear and extends `η`
  have hη : τ.periodPair.quasiPeriodExtension (r 0 * τ + r 1) =
      r 0 * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₁_mem_lattice⟩ +
        r 1 * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩ := by
    rw [← PeriodPair.quasiPeriodExtension_coe, ← PeriodPair.quasiPeriodExtension_coe]
    simp only [PeriodPair.quasiPeriodExtension_apply, map_add, map_mul, conj_ofReal, map_one,
      UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
    ring
  rw [siegelFunction_eq_weierstrassSigma, PeriodPair.kleinForm_def, hη]
  ring

/-- *The twelfth power of a Siegel value.* For $`r = (r_1, r_2) \in \mathbb{R}^2`, {lean}`τ` in the
upper half-plane and $`c \in \mathbb{C}^x`, let $`L = c (\mathbb{Z} \tau + \mathbb{Z})` and
$`u = c (r_1 \tau + r_2)`. Then $`g_r(\tau)^{12} = \mathfrak{k}(u; L)^{12} \Delta(L)`, where
$`\Delta(L) = g_2^3 - 27 g_3^2` is the discriminant of $`L`. -/
theorem siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ (r : Fin 2 → ℝ) (τ : ℍ)
    (c : ℂˣ) :
    siegelFunction r τ ^ 12 =
      (c • τ.periodPair).kleinForm (c * (r 0 * τ + r 1)) ^ 12 *
        (c • τ.periodPair).weierstrassCurve.Δ := by
  rw [PeriodPair.kleinForm_smul, PeriodPair.weierstrassCurve_smul,
    WeierstrassCurve.variableChange_Δ, UpperHalfPlane.weierstrassCurve_Δ_periodPair,
    siegelFunction_eq_kleinForm]
  -- `(2π i)¹² η_D(τ)²⁴ = (2π)¹² Δ(τ)` and `c¹² c⁻¹² = 1`
  have hc : (c : ℂ) ^ 12 * (c : ℂ)⁻¹ ^ 12 = 1 := by simp
  have hI : I ^ 12 = 1 := by
    rw [I_pow_eq_pow_mod]
    norm_num
  simp only [_root_.ModularForm.discriminant, Units.val_inv_eq_inv_val]
  linear_combination (2 * π) ^ 12 * η τ ^ 24 * τ.periodPair.kleinForm (r 0 * τ + r 1) ^ 12 *
    (hI - hc)

variable {R : Type*} [SeminormedRing R] [NormMulClass R]

/-- *Absolute values of Klein forms and Siegel values.* Let $`L = c (\mathbb{Z} \tau + \mathbb{Z})`
with $`c \in \mathbb{C}^x`, $`u = c (r_1 \tau + r_2)` with $`r \in \mathbb{R}^2`, and {lean}`ι` a
ring homomorphism from $`\mathbb{C}` into a seminormed ring with multiplicative norm. If
$`\|\iota \Delta(L)\| = 1`, then $`\|\iota \mathfrak{k}(u; L)\| = \|\iota g_r(\tau)\|`. -/
theorem norm_map_kleinForm_eq_norm_map_siegelFunction (ι : ℂ →+* R) (r : Fin 2 → ℝ) (τ : ℍ)
    (c : ℂˣ) (hΔ : ‖ι (c • τ.periodPair).weierstrassCurve.Δ‖ = 1) :
    ‖ι ((c • τ.periodPair).kleinForm (c * (r 0 * τ + r 1)))‖ = ‖ι (siegelFunction r τ)‖ := by
  -- `‖ι Δ‖ = ‖ι Δ‖ ‖1‖` gives `‖1‖ = 1`
  have h1 := norm_mul (ι (c • τ.periodPair).weierstrassCurve.Δ) 1
  rw [mul_one, hΔ, one_mul] at h1
  have : NormOneClass R := ⟨h1.symm⟩
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 12 ≠ 0)).mp ?_
  rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow,
    siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ r τ c, map_mul, norm_mul, hΔ, mul_one]

end TauCeti.ModularForm

namespace PeriodPair

open TauCeti TauCeti.ModularForm

variable {d : ℕ} {τ : ℍ} {c : ℂˣ} {t a₁ : ℂ}

/-- *The discriminant of a normalised pointed lattice as a Siegel value.* If
$`(c (\mathbb{Z} \tau + \mathbb{Z}), c (r^\circ_1 \tau + r^\circ_2), a_1)` is a normalised pointed
lattice, then $`a_1^4 - 64 = g_{r^\circ}(\tau)^{12}`. -/
theorem IsNormalizedPointed.pow_four_sub_sixty_four_eq_siegelFunction_pow_twelve
    {r : Fin 2 → ℝ} (h : (c • τ.periodPair).IsNormalizedPointed (c * (r 0 * τ + r 1)) a₁) :
    a₁ ^ 4 - 64 = siegelFunction r τ ^ 12 := by
  rw [← h.scaledDiscr_eq, scaledDiscr_eq_kleinForm_pow_twelve_mul_Δ h.notMem h.two_mul_mem,
    siegelFunction_pow_twelve_eq_kleinForm_pow_twelve_mul_Δ r τ c]

variable {R : Type*} [SeminormedRing R] [NormMulClass R] [IsUltrametricDist R]

/-- *Absolute values of torsion values of $`\sigma` at a CM lattice through Siegel values.* Let
$`d \equiv 7 \bmod 8` be squarefree, $`(c (\mathbb{Z} \tau + \mathbb{Z}), t, a_1)` a CM lattice,
$`\sigma` its reduced sigma function, and {lean}`ι` a ring homomorphism from $`\mathbb{C}` into an
ultrametric seminormed ring with multiplicative norm (such as $`\mathbb{C}_p`). For
$`r \in \mathbb{R}^2` and $`u = c (r_1 \tau + r_2)`, $`\|\iota \sigma[u]\| = \|\iota g_r(\tau)\|`.
-/
theorem IsCMLattice.norm_map_torsionValue_reducedSigma_eq_norm_map_siegelFunction
    (hd : d % 8 = 7) (hsq : Squarefree d) (h : (c • τ.periodPair).IsCMLattice d t a₁)
    (ι : ℂ →+* R) (r : Fin 2 → ℝ) :
    ‖ι ((ZLattice.sigmaSignData (c • τ.periodPair).lattice).torsionValue
        (c • τ.periodPair).reducedSigma (c * (r 0 * τ + r 1)))‖ = ‖ι (siegelFunction r τ)‖ := by
  -- if `‖1‖ = 0`, every norm vanishes; otherwise `‖1‖ = 1`
  refine norm_eq_norm_of_normOneClass fun _ ↦ ?_
  rw [← kleinForm_eq_torsionValue_reducedSigma]
  exact norm_map_kleinForm_eq_norm_map_siegelFunction ι r τ c
    (h.norm_map_weierstrassCurve_Δ_eq_one hd hsq ι)

/-- *Absolute values of torsion values of $`\theta` at a CM lattice through Siegel values.* Let
$`d \equiv 7 \bmod 8` be squarefree, $`(c (\mathbb{Z} \tau + \mathbb{Z}), t, a_1)` a CM lattice with
$`t = c (r^\circ_1 \tau + r^\circ_2)`, $`\theta` its translated theta function, and {lean}`ι` a ring
homomorphism from $`\mathbb{C}` into an ultrametric seminormed ring with multiplicative norm (such
as $`\mathbb{C}_p`). If $`u = c (r_1 \tau + r_2)` is a torsion point ($`n u \in \Lambda` with
$`n \ne 0`, that is, $`r \in \mathbb{Q}^2`), then
$`\|\iota \theta[u]\| = \|\iota g_{r + r^\circ}(\tau)\|`. -/
theorem IsCMLattice.norm_map_torsionValue_translatedTheta_eq_norm_map_siegelFunction
    (hd : d % 8 = 7) (hsq : Squarefree d) {r₀ : Fin 2 → ℝ}
    (h : (c • τ.periodPair).IsCMLattice d (c * (r₀ 0 * τ + r₀ 1)) a₁) (ι : ℂ →+* R)
    {r : Fin 2 → ℝ} {n : ℕ} (hn : n ≠ 0)
    (hnu : (n : ℂ) * (c * (r 0 * τ + r 1)) ∈ (c • τ.periodPair).lattice) :
    ‖ι ((ZLattice.sigmaSignData (c • τ.periodPair).lattice).torsionValue
        ((c • τ.periodPair).translatedTheta (c * (r₀ 0 * τ + r₀ 1))) (c * (r 0 * τ + r 1)))‖ =
      ‖ι (siegelFunction (r + r₀) τ)‖ := by
  -- if `‖1‖ = 0`, every norm vanishes; otherwise `‖1‖ = 1`
  refine norm_eq_norm_of_normOneClass fun _ ↦ ?_
  have hut : (c : ℂ) * (r 0 * τ + r 1) + c * (r₀ 0 * τ + r₀ 1) =
      c * ((r + r₀) 0 * τ + (r + r₀) 1) := by
    simp only [Pi.add_apply, ofReal_add]
    ring
  rw [h.isNormalizedPointed.norm_map_torsionValue_translatedTheta ι hn hnu, hut]
  exact norm_map_kleinForm_eq_norm_map_siegelFunction ι (r + r₀) τ c
    (h.norm_map_weierstrassCurve_Δ_eq_one hd hsq ι)

end PeriodPair
