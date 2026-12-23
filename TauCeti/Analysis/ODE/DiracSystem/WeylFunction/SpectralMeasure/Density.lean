/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.DiracSystem.WeylFunction.SpectralMeasure
public import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Fatou.Measure
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import scripts.DocRoles

set_option doc.verso true

/-!
# The densities of the spectral measures of a Dirac system

Write $`\mu_q = w dx + \mu_s` and $`\tilde{\mu}_q = \tilde{w} dx + \tilde{\mu}_s` for the Lebesgue
decompositions of the Neumann and Dirichlet spectral measures, so that $`w` and $`\tilde{w}` are the
Radon–Nikodym derivatives of $`\mu_q` and $`\tilde{\mu}_q` with respect to Lebesgue measure. Since
$`\operatorname{Im} m = \beta \operatorname{Im} + P[\mu_q]` on the upper half-plane, Fatou's theorem
for such functions
({name}`TauCeti.ae_tendsto_nontangentialFilter_of_eq_mul_im_add_upperHalfPlanePoissonIntegral`)
gives $`\operatorname{Im} m(z) \to w(x)` nontangentially at almost every $`x`, and likewise
$`\operatorname{Im}(-1 / m(z)) \to \tilde{w}(x)`.

Consequently $`w(x) = \operatorname{Im} m(x + i_0)` and
$`\tilde{w}(x) = \operatorname{Im}(-1 / m)(x + i0) = w(x) / |m(x + i0)|^2` at almost every $`x`
where the nontangential limit $`m(x + i_0)` exists and is finite (and nonzero, for the second
formula). Since
$`\operatorname{Im} m \cdot \operatorname{Im}(-1 / m) = (\operatorname{Im} m)^2 / |m|^2 \le 1` on
the upper half-plane, the limit gives $`w \tilde{w} \le 1` almost everywhere.

## Main results

* {forward}`TauCeti.ae_tendsto_nontangentialFilter_im_diracWeylFunction`:
  $`\operatorname{Im} m \to w` nontangentially, almost everywhere.
* {forward}`TauCeti.ae_tendsto_nontangentialFilter_im_neg_inv_diracWeylFunction`:
  $`\operatorname{Im}(-1 / m) \to \tilde{w}` nontangentially, almost everywhere.
* {forward}`TauCeti.ae_rnDeriv_diracSpectralMeasure_eq_im`: $`w(x) = \operatorname{Im} m(x + i_0)`.
* {forward}`TauCeti.ae_rnDeriv_diracDirichletSpectralMeasure_eq_div`:
  $`\tilde{w}(x) = w(x) / |m(x + i0)|^2`.
* {forward}`TauCeti.ae_rnDeriv_diracSpectralMeasure_mul_rnDeriv_diracDirichletSpectralMeasure_le_one`:
  $`w \tilde{w} \le 1` almost everywhere.
* {forward (full := TauCeti.ae_rnDeriv_diracSpectralMeasure_zero_mul_rnDeriv_diracDirichletSpectralMeasure_zero_eq_one)}`ae_rnDeriv_diracSpectralMeasure_zero_mul_rnDeriv_diracDirichletSpectralMeasure_zero_eq_one`:
  equality $`w \tilde{w} = 1` for the zero potential.

## References

* A. Poltoratski, _Pointwise convergence of the non-linear Fourier transform_, Ann. of Math. (2)
  199 (2024), 741–793, §2.
* L. Mauth, _On pointwise convergence of the non-linear Fourier transform_, arXiv:2210.12286
  (2022).
-/

public section

open Complex Filter MeasureTheory Set Topology

namespace TauCeti

variable {q : ℝ → ℂ}

/-- *$`\operatorname{Im} m` tends to the density of $`\mu_q`.* At almost every $`x`,
$`\operatorname{Im} m(z) \to w(x)` as $`z \to x` nontangentially, for every aperture, where $`w` is
the Radon–Nikodym derivative of the Neumann spectral measure with respect to Lebesgue measure. -/
theorem ae_tendsto_nontangentialFilter_im_diracWeylFunction (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (fun z ↦ (diracWeylFunction q z).im) (nontangentialFilter α x)
      (𝓝 ((diracSpectralMeasure q).rnDeriv volume x).toReal) := by
  obtain ⟨β, -, h⟩ := exists_im_diracWeylFunction_eq hq
  exact ae_tendsto_nontangentialFilter_of_eq_mul_im_add_upperHalfPlanePoissonIntegral
    (isPoissonFinite_diracSpectralMeasure hq) h

/-- *$`\operatorname{Im}(-1 / m)` tends to the density of $`\tilde{\mu}_q`.* At almost every $`x`,
$`\operatorname{Im}(-1 / m(z)) \to \tilde{w}(x)` as $`z \to x` nontangentially, for every aperture,
where $`\tilde{w}` is the Radon–Nikodym derivative of the Dirichlet spectral measure with respect to
Lebesgue measure. -/
theorem ae_tendsto_nontangentialFilter_im_neg_inv_diracWeylFunction
    (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ α : ℝ, Tendsto (fun z ↦ (-(diracWeylFunction q z)⁻¹).im) (nontangentialFilter α x)
      (𝓝 ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal) := by
  obtain ⟨β, -, h⟩ := exists_im_neg_inv_diracWeylFunction_eq hq
  exact ae_tendsto_nontangentialFilter_of_eq_mul_im_add_upperHalfPlanePoissonIntegral
    (isPoissonFinite_diracDirichletSpectralMeasure hq) h

/-- *$`w(x) = \operatorname{Im} m(x + i_0)`.* At almost every $`x`, wherever the Weyl function has a
finite nontangential limit $`L` for some positive aperture, the density of the Neumann spectral
measure is $`\operatorname{Im} L`. -/
theorem ae_rnDeriv_diracSpectralMeasure_eq_im (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ α : ℝ, 0 < α → ∀ L : ℂ,
      Tendsto (diracWeylFunction q) (nontangentialFilter α x) (𝓝 L) →
        ((diracSpectralMeasure q).rnDeriv volume x).toReal = L.im := by
  filter_upwards [ae_tendsto_nontangentialFilter_im_diracWeylFunction hq] with x hx α hα L hL
  have := nontangentialFilter_neBot hα x
  exact tendsto_nhds_unique (hx α) ((continuous_im.tendsto L).comp hL)

/-- *$`\tilde{w}(x) = w(x) / |m(x + i0)|^2`.* At almost every $`x`, wherever the Weyl function has a
finite nonzero nontangential limit $`L` for some positive aperture, the density of the Dirichlet
spectral measure is $`\operatorname{Im}(-1 / L) = \operatorname{Im} L / |L|^2`, which is the density
of the Neumann spectral measure divided by $`|L|^2`. -/
theorem ae_rnDeriv_diracDirichletSpectralMeasure_eq_div (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ∀ α : ℝ, 0 < α → ∀ L : ℂ, L ≠ 0 →
      Tendsto (diracWeylFunction q) (nontangentialFilter α x) (𝓝 L) →
        ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal =
          ((diracSpectralMeasure q).rnDeriv volume x).toReal / ‖L‖ ^ 2 := by
  filter_upwards [ae_tendsto_nontangentialFilter_im_neg_inv_diracWeylFunction hq,
    ae_rnDeriv_diracSpectralMeasure_eq_im hq] with x hx hw α hα L hL0 hL
  have := nontangentialFilter_neBot hα x
  have hlim : Tendsto (fun z ↦ (-(diracWeylFunction q z)⁻¹).im) (nontangentialFilter α x)
      (𝓝 (-L⁻¹).im) :=
    (continuous_im.tendsto _).comp (((tendsto_inv₀ hL0).comp hL).neg)
  rw [tendsto_nhds_unique (hx α) hlim, hw α hα L hL, im_neg_inv, normSq_eq_norm_sq]

/-- *$`w \tilde{w} \le 1` almost everywhere*: the product of the densities of the Neumann and
Dirichlet spectral measures is at most $`1` at almost every point. -/
theorem ae_rnDeriv_diracSpectralMeasure_mul_rnDeriv_diracDirichletSpectralMeasure_le_one
    (hq : LocallyIntegrableOn q (Ici 0)) :
    ∀ᵐ x, ((diracSpectralMeasure q).rnDeriv volume x).toReal *
      ((diracDirichletSpectralMeasure q).rnDeriv volume x).toReal ≤ 1 := by
  filter_upwards [ae_tendsto_nontangentialFilter_im_diracWeylFunction hq,
    ae_tendsto_nontangentialFilter_im_neg_inv_diracWeylFunction hq] with x hw hw'
  have := nontangentialFilter_neBot one_pos x
  exact le_of_tendsto ((hw 1).mul (hw' 1))
    (Eventually.of_forall fun z ↦ im_mul_im_neg_inv_le_one (diracWeylFunction q z))

/-- *The bound $`w \tilde{w} \le 1` is attained in the free case*: for the zero potential both
spectral measures are Lebesgue measure, so $`w = \tilde{w} = 1` and $`w \tilde{w} = 1` almost
everywhere. -/
theorem ae_rnDeriv_diracSpectralMeasure_zero_mul_rnDeriv_diracDirichletSpectralMeasure_zero_eq_one :
    ∀ᵐ x, ((diracSpectralMeasure 0).rnDeriv volume x).toReal *
      ((diracDirichletSpectralMeasure 0).rnDeriv volume x).toReal = 1 := by
  rw [diracSpectralMeasure_zero_potential, diracDirichletSpectralMeasure_zero_potential]
  filter_upwards [Measure.rnDeriv_self (volume : Measure ℝ)] with x hx
  simp [hx]

end TauCeti
