/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.FiniteFourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import scripts.DocRoles

set_option doc.verso true

/-!
# The inversion law of theta series

Let $`L` be a full lattice in a real inner product space $`E` of even dimension $`n = 2k`, with dual
lattice $`L^\vee`. Poisson summation over $`L`, applied to the Gaussian
$`x \mapsto \exp(\pi i (-1/\tau) \|x\|^2)`, whose Fourier transform is
$`(-i)^k \tau^k \exp(\pi i \tau \|y\|^2)`, gives the behaviour of theta series under the inversion
$`S : \tau \mapsto -1/\tau`:

* at a general translate $`v : E`,
  $`\theta_{v+L}(-1/\tau) = (\operatorname{covol}(L))^{-1} (-i)^k \tau^k \sum_{m \in L^\vee} e(\langle v, m\rangle) \exp(\pi i \|m\|^2 \tau)`,
  with $`e(x) = \exp(2 \pi i x)`;
* at $`v = 0`,
  $`\Theta_L(-1/\tau) = (\operatorname{covol}(L))^{-1} (-i)^k \tau^k \Theta_{L^\vee}(\tau)`, that is
  $`\Theta_L \mid[k] S = (-i)^k (\operatorname{covol}(L))^{-1} \Theta_{L^\vee}` in weight $`k`;
* for integral $`L` and $`\gamma \in L^\vee`, splitting the dual sum into the cosets of $`L` gives
  the vector-valued law
  $`\theta_\gamma(-1/\tau) = (\operatorname{covol}(L))^{-1} (-i)^k \tau^k \sum_{\delta \in L^\vee/L} e(b_L(\gamma, \delta)) \theta_\delta(\tau)`.

Read for $`L^\vee` through $`(L^\vee)^\vee = L` and
$`\operatorname{covol}(L^\vee) = (\operatorname{covol}(L))^{-1}`, the scalar law becomes
$`\Theta_{L^\vee} \mid[k] S = (-i)^k \operatorname{covol}(L) \Theta_L`. Composing the two laws gives
$`\Theta_L \mid[k] (S S) = (-1)^k \Theta_L`, the scalar by which $`S S = -I` acts in weight $`k`
({name}`ModularForm.slash_neg_one`); this checks the constant
$`(-i)^k (\operatorname{covol}(L))^{-1}` of the law.

No integrality is needed for the first two statements. The phase $`e(+\langle v, m\rangle)` is the
one produced by Poisson summation with Mathlib's Fourier transform; since
$`\theta_{\delta} = \theta_{-\delta}`, the vector-valued law also holds with the opposite phase
({name}`ZLattice.IsIntegral.sum_discriminantPairingChar_neg`).

## Main statements

* {forward}`ZLattice.thetaCoset_S_smul`: the inversion law at a general translate.
* {forward}`ZLattice.thetaSeries_S_smul`, {forward}`ZLattice.thetaSeries_slash_S`: the scalar
  inversion law.
* {forward}`ZLattice.thetaSeries_dual_slash_S`: the scalar inversion law of the dual lattice.
* {forward}`ZLattice.thetaSeries_slash_S_mul_S`: inverting twice multiplies $`\Theta_L` by
  $`(-1)^k`.
* {forward}`ZLattice.IsUnimodular.thetaSeries_slash_S`: the scalar inversion law of a unimodular
  lattice.
* {forward}`ZLattice.IsIntegral.thetaCoset_S_smul`,
  {forward}`ZLattice.IsIntegral.thetaCoset_slash_S`: the vector-valued inversion law, pointwise and
  in slash form.

## References

* J.-P. Serre, _A Course in Arithmetic_, Ch. VII §6.
* W. Ebeling, _Lattices and Codes_, §3.2.
-/

public section

open Complex Module
open UpperHalfPlane (modular_S_smul)
open scoped Real RealInnerProductSpace FourierTransform ModularForm UpperHalfPlane

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {k : ℕ}

/-- *The inversion law of theta series at a general translate*: if $`\dim E = 2k`, then for every
$`v : E` and $`\tau \in \mathbb{H}`,
$`\theta_{v+L}(-1/\tau) = (\operatorname{covol}(L))^{-1} (-i)^k \tau^k \sum_{m \in L^\vee} e(\langle v, m\rangle) \exp(\pi i \|m\|^2 \tau)`.
-/
theorem thetaCoset_S_smul (hk : finrank ℝ E = 2 * k) (v : E) (τ : ℍ) :
    thetaCoset L v (ModularGroup.S • τ) = (covolume L : ℂ)⁻¹ * ((-I) ^ k * (τ : ℂ) ^ k) *
      ∑' m : dual L, cexp (2 * π * I * ⟪v, (m : E)⟫) *
        cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ) := by
  generalize hσ : ModularGroup.S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [← hσ, modular_S_smul]
    simp [inv_neg]
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  -- The theta series at `σ` is the periodization of the Schwartz Gaussian `exp (π i σ ‖x‖²)`.
  have hg : (SchwartzMap.gaussian hb : E → ℂ) =
      fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * σ) := by
    ext x
    rw [SchwartzMap.gaussian_apply]
    push_cast
    ring_nf
  -- Its Fourier transform is `(-i)^k τ^k exp (π i τ ‖y‖²)`, since `-1/σ = τ`.
  have hF (m : E) : 𝓕 (SchwartzMap.gaussian hb : E → ℂ) m =
      ((-I) ^ k * (τ : ℂ) ^ k) * cexp (π * I * (‖m‖ ^ 2 : ℝ) * τ) := by
    have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
    rw [hg, TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq hk σ.im_pos, hστ]
    congr 1
    · rw [← mul_pow, ← mul_pow, ← inv_pow]
      congr 1
      field_simp
      ring_nf
      simp [I_sq]
    · congr 1
      field_simp
  calc thetaCoset L v σ = ∑' ℓ : L, (SchwartzMap.gaussian hb : E → ℂ) (v + ℓ) := by
        rw [thetaCoset_apply, hg]
    _ = (covolume L : ℂ)⁻¹ * ∑' m : dual L, ((-I) ^ k * (τ : ℂ) ^ k) *
          (cexp (2 * π * I * ⟪v, (m : E)⟫) * cexp (π * I * (‖(m : E)‖ ^ 2 : ℝ) * τ)) := by
        rw [SchwartzMap.tsum_eq_tsum_dual_fourier]
        congr 1
        exact tsum_congr fun m ↦ by rw [hF]; ring
    _ = _ := by rw [tsum_mul_left, ← mul_assoc]

/-- *The inversion law of theta series*: if $`\dim E = 2k`, then for $`\tau \in \mathbb{H}`,
$`\Theta_L(-1/\tau) = (\operatorname{covol}(L))^{-1} (-i)^k \tau^k \Theta_{L^\vee}(\tau)`. -/
theorem thetaSeries_S_smul (hk : finrank ℝ E = 2 * k) (τ : ℍ) :
    thetaSeries L (ModularGroup.S • τ) =
      (covolume L : ℂ)⁻¹ * ((-I) ^ k * (τ : ℂ) ^ k) * thetaSeries (dual L) τ := by
  rw [← thetaCoset_zero, thetaCoset_S_smul L hk, thetaSeries_apply]
  simp

/-- *The inversion law of theta series in slash form*: if $`\dim E = 2k`, then in weight {lean}`k`,
$`\Theta_L \mid[k] S = (-i)^k (\operatorname{covol}(L))^{-1} \Theta_{L^\vee}`. -/
theorem thetaSeries_slash_S (hk : finrank ℝ E = 2 * k) :
    thetaSeries L ∣[(k : ℤ)] ModularGroup.S =
      ((-I) ^ k * (covolume L : ℂ)⁻¹) • thetaSeries (dual L) := by
  ext τ
  rw [ModularForm.SL_slash_apply, thetaSeries_S_smul L hk, ModularGroup.denom_S, Pi.smul_apply,
    smul_eq_mul, zpow_neg, zpow_natCast]
  field_simp

/-- *The inversion law of the dual lattice in slash form*: if $`\dim E = 2k`, then in weight
{lean}`k`, $`\Theta_{L^\vee} \mid[k] S = (-i)^k \operatorname{covol}(L) \Theta_L`. This is the
inversion law of {lean}`L^∨`, read through {lean}`(L^∨)^∨ = L` and
$`\operatorname{covol}(L^\vee) = (\operatorname{covol}(L))^{-1}`. -/
theorem thetaSeries_dual_slash_S (hk : finrank ℝ E = 2 * k) :
    thetaSeries (dual L) ∣[(k : ℤ)] ModularGroup.S =
      ((-I) ^ k * (covolume L : ℂ)) • thetaSeries L := by
  rw [thetaSeries_slash_S (dual L) hk, covolume_dual, dual_dual, ofReal_inv, inv_inv]

omit [MeasurableSpace E] [BorelSpace E] in
/-- *Inverting twice*: if $`\dim E = 2k`, then in weight {lean}`k`,
$`\Theta_L \mid[k] (S S) = (-1)^k \Theta_L`. The two inversion laws
$`\Theta_L \mid[k] S = (-i)^k (\operatorname{covol}(L))^{-1} \Theta_{L^\vee}` and
$`\Theta_{L^\vee} \mid[k] S = (-i)^k \operatorname{covol}(L) \Theta_L` compose to this scalar, which
agrees with the action {name}`ModularForm.slash_neg_one` of $`S S = -I` in weight {lean}`k`. In odd
weight it is $`-1`, not $`1`. -/
theorem thetaSeries_slash_S_mul_S (hk : finrank ℝ E = 2 * k) :
    thetaSeries L ∣[(k : ℤ)] (ModularGroup.S * ModularGroup.S) =
      (-1 : ℂ) ^ k • thetaSeries L := by
  -- The statement involves no measure; the inversion laws use the Borel volume.
  borelize E
  have hc : (covolume L : ℂ) ≠ 0 := ofReal_ne_zero.mpr (covolume_ne_zero L MeasureTheory.volume)
  rw [SlashAction.slash_mul, thetaSeries_slash_S L hk, ModularForm.SL_smul_slash,
    thetaSeries_dual_slash_S L hk, smul_smul]
  congr 1
  rw [mul_mul_mul_comm, ← mul_pow, inv_mul_cancel₀ hc, mul_one]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
variable {L} in
/-- *The inversion law of a unimodular lattice*: if {lean}`L = L^∨` and $`\dim E = 2k`, then in
weight {lean}`k`, $`\Theta_L \mid[k] S = (-i)^k \Theta_L`. -/
theorem IsUnimodular.thetaSeries_slash_S (hU : IsUnimodular L) (hk : finrank ℝ E = 2 * k) :
    thetaSeries L ∣[(k : ℤ)] ModularGroup.S = (-I) ^ k • thetaSeries L := by
  -- The statement involves no measure; the inversion law uses the Borel volume.
  borelize E
  rw [ZLattice.thetaSeries_slash_S L hk, hU.dual_eq, hU.covolume_eq_one]
  simp

namespace IsIntegral

variable {L}

/-- *The vector-valued inversion law of coset theta series*: if {lean}`L` is integral and
$`\dim E = 2k`, then for $`\gamma \in L^\vee` and $`\tau \in \mathbb{H}`,
$`\theta_{\gamma+L}(-1/\tau) = (\operatorname{covol}(L))^{-1} (-i)^k \tau^k \sum_{\delta \in L^\vee/L} e(b_L(\gamma, \delta)) \theta_{\delta+L}(\tau)`,
a finite sum over the discriminant group. -/
theorem thetaCoset_S_smul (hL : IsIntegral L) [Fintype (DiscriminantGroup L)]
    (hk : finrank ℝ E = 2 * k) (γ : dual L) (τ : ℍ) :
    thetaCoset L γ (ModularGroup.S • τ) = (covolume L : ℂ)⁻¹ * ((-I) ^ k * (τ : ℂ) ^ k) *
      ∑ δ : DiscriminantGroup L,
        hL.discriminantPairingChar (Submodule.Quotient.mk γ) δ * thetaCosetClass L δ τ := by
  rw [ZLattice.thetaCoset_S_smul L hk, ← hL.tsum_exp_inner_mul_thetaTerm γ τ]

/-- In weight {lean}`k`, inversion sends a coset theta series to a finite linear combination of
coset theta series, with coefficients given by the discriminant pairing characters. -/
theorem thetaCoset_slash_S (hL : IsIntegral L) [Fintype (DiscriminantGroup L)]
    (hk : finrank ℝ E = 2 * k) (γ : dual L) :
    thetaCoset L γ ∣[(k : ℤ)] ModularGroup.S =
      ((-I) ^ k * (covolume L : ℂ)⁻¹) •
        ∑ δ : DiscriminantGroup L,
          hL.discriminantPairingChar (Submodule.Quotient.mk γ) δ • thetaCosetClass L δ := by
  ext τ
  rw [ModularForm.SL_slash_apply, hL.thetaCoset_S_smul hk, ModularGroup.denom_S,
    zpow_neg, zpow_natCast]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  field_simp

end IsIntegral

end ZLattice
