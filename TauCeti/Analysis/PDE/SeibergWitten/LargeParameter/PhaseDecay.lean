/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.FlatLimit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.DerivativeDecay.Interior
import TauCeti.Analysis.PDE.SeibergWitten.LogModulusRatio
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential decay of the covariant derivative and the phase form of flat limits

Let $`V = \mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` be flat four-space with a
constant orthogonal complex structure $`J` and Kähler form $`\omega`, and let $`(b, \alpha u_0)`
solve the flat large-parameter Seiberg–Witten equations of
{module}`TauCeti.Analysis.PDE.SeibergWitten.FlatLimit` at a parameter $`r \ge 0`, with $`u_0` a
constant unit spinor on the canonical line:

$`\sum_k c(e_k) \nabla_{e_k}(\alpha u_0) = 0`,
$`F + \star F = (r / 4) \omega - q(\sqrt{r} \alpha u_0)`.

Away from the zeros of $`\alpha` the connection $`a = i b` is compared with the canonical connection
$`a_{\alpha}` of $`\alpha`, the one for which $`\alpha / |\alpha|` is parallel,
$`a_{\alpha} = -i \operatorname{Im}(\alpha^{-1} d\alpha)`. Their difference
$`a - a_{\alpha} = i \tau` is the phase form $`\tau = \operatorname{Im}(\alpha^{-1} d\alpha) + b`
({name}`TauCeti.SeibergWitten.covariantPhaseForm`). This file proves that $`\tau` and the covariant
derivative $`\nabla_a \alpha` are exponentially small deep inside a ball on which $`|\alpha|^2`
stays above $`\theta > 0`: if $`\|\nabla_a \alpha\| \le M` on the ball of radius $`R` about $`z`,
then for every rate $`0 \le k < c` with $`c^2 \le r \theta / 2`, at the centre

$`\|\tau(z)\| \le (2 M / \sqrt{\theta}) E`,
$`\|\nabla_a \alpha(z)\| \le (4 M / \sqrt{\theta}) |\alpha(z)| E`,
$`E = \exp (-k (R - 4 c / (c^2 - k^2)))`

({forward}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`,
{forward}`TauCeti.SeibergWitten.norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq`). The rate $`c`
is of order $`\sqrt{r}`, so these are bounds by $`\exp(-c'(\sqrt{r}, R))`: the decay of
$`\nabla_a \alpha` and of $`a - a_{\alpha}` away from $`\alpha^{-1}(0)` in Taubes, _SW ⇒ Gr_,
Proposition 4.4.

*The logarithmic modulus.* Where $`\alpha \ne 0` and $`\bar\partial_a \alpha = 0`, everything is
read off $`\ell = \log |\alpha|^2`:

* the phase form is the twisted differential $`\tau = d^c_J \ell = -(1 / 2)\, d\ell \circ J`
  ({name}`TauCeti.SeibergWitten.covariantPhaseForm_eq_twistedDifferential_log`), so
  $`\|\tau\| \le \|d\ell\| / 2`
  ({forward}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_norm_fderiv_log_norm_sq_div_two`);
* $`\overline{\alpha} \nabla_a \alpha = |\alpha|^2 (d\ell / 2 + i \tau)`, since
  $`d |\alpha|^2 = 2 \operatorname{Re}(\overline{\alpha} \nabla_a \alpha)` and
  $`\tau = \operatorname{Im}(\overline{\alpha} \nabla_a \alpha) / |\alpha|^2`, so
  $`\|\nabla_a \alpha\| \le |\alpha| \|d\ell\|`
  ({forward}`TauCeti.SeibergWitten.norm_covariantDeriv_le_norm_mul_norm_fderiv_log_norm_sq`);
* conversely $`\|d\ell\| \le 2 \|\nabla_a \alpha\| / |\alpha|` for any connection
  ({forward}`TauCeti.SeibergWitten.norm_fderiv_log_norm_sq_le_two_mul_norm_covariantDeriv_div`).

*The decay.* For the flat vortex equations $`\bar\partial_a \alpha = 0`,
$`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)`, the function $`\mathcal{l}` solves
$`\Delta \ell = \kappa (\exp \ell - 1)` where $`\alpha \ne 0`
({name}`TauCeti.SeibergWitten.laplacian_log_norm_sq_eq_sum_extDeriv`), with
$`\kappa \exp \ell = \kappa |\alpha|^2 \ge \kappa \theta` on the ball. The interior gradient
estimate for this equation
({name}`TauCeti.norm_fderiv_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one`) bounds $`d\ell(z)`
({forward}`TauCeti.SeibergWitten.norm_fderiv_log_norm_sq_le_two_mul_mul_exp`), and the pointwise
relations transfer the bound to $`\tau` and $`\nabla_a \alpha`. A flat limit solves the flat vortex
equations with $`\kappa = r / 2`
({name}`TauCeti.SeibergWitten.sum_covariantDeriv_smul_ι_apply_eq_zero_iff`,
{name}`TauCeti.SeibergWitten.sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm`).

No bound $`|\alpha| \le 1` is needed. The lower bound $`\theta \le |\alpha|^2` and the gradient
bound $`\|\nabla_a \alpha\| \le M` on the ball are hypotheses; for blown-up limits of Taubes's
large-parameter solutions the gradient bound comes from the coarse bounds, and the lower bound holds
at a fixed multiple of $`r^{-1/2}` from $`\alpha^{-1}(0)`.

## Main results

* {forward}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_norm_fderiv_log_norm_sq_div_two`,
  {forward}`TauCeti.SeibergWitten.norm_covariantDeriv_le_norm_mul_norm_fderiv_log_norm_sq`: the
  phase form and the covariant derivative of a holomorphic section through its logarithmic modulus.
* {forward}`TauCeti.SeibergWitten.norm_fderiv_log_norm_sq_le_two_mul_mul_exp`: interior decay of the
  gradient of $`\log |\alpha|^2` for the flat vortex equations.
* {forward}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp`,
  {forward}`TauCeti.SeibergWitten.norm_covariantDeriv_le_mul_exp`: interior decay of the phase form
  and the covariant derivative for the flat vortex equations.
* {forward}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`,
  {forward}`TauCeti.SeibergWitten.norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq`: the same for
  flat limits of the large-parameter equations.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 4 (Proposition 4.4).
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III (exponential decay of vortices through $`\log |\alpha|^2`).
-/

public section

open CliffordAlgebra Module Complex Filter Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace InnerProductSpace Topology ComplexConjugate

namespace TauCeti.SeibergWitten

/-! ### The phase form and the covariant derivative through the logarithmic modulus -/

section Modulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E → E [⋀^Fin 1]→L[ℝ] ℝ}
  {α : E → ℂ} {x : E}

/-- *The gradient of $`\log |\alpha|^2`* is at most $`2 |\nabla_a \alpha| / |\alpha|`, for every
connection form, where {lean}`α` does not vanish. -/
theorem norm_fderiv_log_norm_sq_le_two_mul_norm_covariantDeriv_div
    (hα : DifferentiableAt ℝ α x) (h₀ : α x ≠ 0) :
    ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) x‖ ≤ 2 * ‖covariantDeriv b α x‖ / ‖α x‖ := by
  rw [fderiv.log (hα.norm_sq ℝ) (by positivity), norm_smul, norm_inv, norm_pow, norm_norm]
  calc (‖α x‖ ^ 2)⁻¹ * ‖fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) x‖
      ≤ (‖α x‖ ^ 2)⁻¹ * (2 * ‖α x‖ * ‖covariantDeriv b α x‖) := by
        gcongr
        exact norm_fderiv_norm_sq_le_mul_norm_covariantDeriv hα
    _ = 2 * ‖covariantDeriv b α x‖ / ‖α x‖ := by
        field_simp

/-- The gradient bound $`\|d \log |\alpha|^2\| \le 2 M / \sqrt{\theta}` where
$`\theta \le |\alpha|^2` and $`\|\nabla_a \alpha\| \le M`. -/
private theorem norm_fderiv_log_norm_sq_le_of_norm_covariantDeriv_le {θ M : ℝ} {y : E}
    (hθ : 0 < θ) (hα : DifferentiableAt ℝ α y) (hθα : θ ≤ ‖α y‖ ^ 2)
    (hM : ‖covariantDeriv b α y‖ ≤ M) :
    ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) y‖ ≤ 2 * M / √θ := by
  have hsq : √θ ≤ ‖α y‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, hθα⟩
  have hsθ : 0 < √θ := Real.sqrt_pos.2 hθ
  have hne : α y ≠ 0 := norm_pos_iff.1 (hsθ.trans_le hsq)
  calc ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) y‖ ≤ 2 * ‖covariantDeriv b α y‖ / ‖α y‖ :=
        norm_fderiv_log_norm_sq_le_two_mul_norm_covariantDeriv_div hα hne
    _ ≤ 2 * M / ‖α y‖ := by gcongr
    _ ≤ 2 * M / √θ := by
        gcongr
        exact (mul_nonneg zero_le_two (norm_nonneg _)).trans (by gcongr)

variable [FiniteDimensional ℝ E] {J : AlmostComplexStructure E}

/-- *The phase form of a holomorphic section through its logarithmic modulus.* For a norm-preserving
{lean}`J`, at a point where $`\alpha \ne 0` and $`\bar\partial_a \alpha = 0`, the phase form
$`\tau = \operatorname{Im}(\alpha^{-1} d\alpha) + b` is at most half the gradient of
$`\log |\alpha|^2`: $`\|\tau\| \le \|d \log |\alpha|^2\| / 2`, since
$`\tau = d^c_J \log |\alpha|^2`. -/
theorem norm_covariantPhaseForm_le_norm_fderiv_log_norm_sq_div_two (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (hα : DifferentiableAt ℝ α x) (h₀ : α x ≠ 0) (hdbar : covariantDBar J b α x = 0) :
    ‖covariantPhaseForm b α x‖ ≤ ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) x‖ / 2 := by
  rw [covariantPhaseForm_eq_twistedDifferential_log J hα h₀ hdbar]
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [AlmostComplexStructure.twistedDifferential_apply, Fin.prod_univ_one, norm_mul, norm_neg,
    norm_inv, Real.norm_ofNat]
  calc 2⁻¹ * ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) x (J (v 0))‖
      ≤ 2⁻¹ * (‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) x‖ * ‖J (v 0)‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hJ]; ring

/-- *The covariant derivative of a holomorphic section through its logarithmic modulus.* For a
norm-preserving {lean}`J`, at a point where $`\alpha \ne 0` and $`\bar\partial_a \alpha = 0`,
$`\|\nabla_a \alpha\| \le |\alpha| \|d \log |\alpha|^2\|`. Indeed
$`\overline{\alpha} \nabla_a \alpha = |\alpha|^2 (d \log |\alpha|^2 / 2 + i \tau)` with the phase
form $`\tau`, and $`\|\tau\| \le \|d \log |\alpha|^2\| / 2`. -/
theorem norm_covariantDeriv_le_norm_mul_norm_fderiv_log_norm_sq (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (hα : DifferentiableAt ℝ α x) (h₀ : α x ≠ 0) (hdbar : covariantDBar J b α x = 0) :
    ‖covariantDeriv b α x‖ ≤ ‖α x‖ * ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) x‖ := by
  set D := fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) x
  have hpos : 0 < ‖α x‖ := norm_pos_iff.2 h₀
  have hτ := norm_covariantPhaseForm_le_norm_fderiv_log_norm_sq_div_two hJ hα h₀ hdbar
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w := conj (α x) * covariantDeriv b α x v
  -- The real part of `w` is `|α|² dℓ(v) / 2`, its imaginary part `|α|² τ(v)`.
  have hre : w.re = ‖α x‖ ^ 2 * D v / 2 := by
    have h : fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) x v = 2 * w.re :=
      fderiv_norm_sq_apply_eq_re_conj_mul_covariantDeriv hα v
    have hD : D v = (‖α x‖ ^ 2)⁻¹ * fderiv ℝ (fun y ↦ ‖α y‖ ^ 2) x v := by
      simp only [D, fderiv.log (hα.norm_sq ℝ) (by positivity), _root_.smul_apply, smul_eq_mul]
    rw [hD, h]
    field_simp
  have him : w.im = ‖α x‖ ^ 2 * covariantPhaseForm b α x (fun _ ↦ v) := by
    rw [covariantPhaseForm_apply_eq_div h₀, normSq_eq_norm_sq, mul_div_cancel₀ _ (by positivity)]
  have hDv : |D v| ≤ ‖D‖ * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact D.le_opNorm v
  have hτv : |covariantPhaseForm b α x (fun _ ↦ v)| ≤ ‖D‖ / 2 * ‖v‖ := by
    rw [← Real.norm_eq_abs]
    calc ‖covariantPhaseForm b α x (fun _ ↦ v)‖
        ≤ ‖covariantPhaseForm b α x‖ * ∏ _ : Fin 1, ‖v‖ :=
          (covariantPhaseForm b α x).le_opNorm _
      _ ≤ ‖D‖ / 2 * ‖v‖ := by
          rw [Fin.prod_univ_one]
          gcongr
  have hw : ‖α x‖ * ‖covariantDeriv b α x v‖ ≤ ‖α x‖ * (‖α x‖ * ‖D‖ * ‖v‖) := by
    calc ‖α x‖ * ‖covariantDeriv b α x v‖ = ‖w‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ |w.re| + |w.im| := norm_le_abs_re_add_abs_im w
      _ = ‖α x‖ ^ 2 * (|D v| / 2 + |covariantPhaseForm b α x (fun _ ↦ v)|) := by
          simp only [hre, him, abs_mul, abs_div, abs_two,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖α x‖ ^ 2)]
          ring
      _ ≤ ‖α x‖ ^ 2 * (‖D‖ * ‖v‖ / 2 + ‖D‖ / 2 * ‖v‖) := by gcongr
      _ = ‖α x‖ * (‖α x‖ * ‖D‖ * ‖v‖) := by ring
  exact le_of_mul_le_mul_left hw hpos

end Modulus

/-! ### Decay for the flat vortex equations -/

section FlatVortex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {J : AlmostComplexStructure E} {b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {α : E → ℂ}
  {ι : Type*} [Fintype ι]

/-- *Interior decay of the gradient of the logarithmic modulus for the flat vortex equations.* Let
{lean}`J` be orthogonal, $`(e_i)` an orthonormal basis, and let $`(b, \alpha)` solve the flat vortex
equations $`\bar\partial_a \alpha = 0`, $`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)` on the
ball of radius $`R > 0` about {lean}`z`, with {lean}`α` of class $`C^2` there. If
$`\theta \le |\alpha|^2` and $`\|d \log |\alpha|^2\| \le L` on the ball, with $`\theta > 0`, then
for all $`0 \le k < c` with $`c^2 \le \kappa \theta`, at the centre

$`\|d \log |\alpha|^2(z)\| \le 2 L \exp(-k (R - n c / (c^2 - k^2)))`,  $`n = \dim E`. -/
theorem norm_fderiv_log_norm_sq_le_two_mul_mul_exp (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ θ c k R L : ℝ} {z : E} (hR : 0 < R) (hθ : 0 < θ)
    (hk : 0 ≤ k) (hkc : k < c) (hcθ : c ^ 2 ≤ κ * θ) (hα : ∀ y ∈ ball z R, ContDiffAt ℝ 2 α y)
    (hdbar : ∀ y ∈ ball z R, covariantDBar J b α y = 0)
    (hF : ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hθα : ∀ y ∈ ball z R, θ ≤ ‖α y‖ ^ 2)
    (hL : ∀ y ∈ ball z R, ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) y‖ ≤ L) :
    ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) z‖ ≤
      2 * L * Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((sq_nonneg c).trans hcθ) hθ
  have hpos : ∀ y ∈ ball z R, 0 < ‖α y‖ ^ 2 := fun y hy ↦ hθ.trans_le (hθα y hy)
  have hne : ∀ y ∈ ball z R, α y ≠ 0 := fun y hy h ↦ by simpa [h] using hpos y hy
  refine norm_fderiv_le_two_mul_mul_exp_of_laplacian_eq_exp_sub_one (κ := κ) hR hk hkc
    (fun y hy ↦ ((hα y hy).norm_sq ℝ).log (hpos y hy).ne') (fun y hy ↦ ?_) (fun y hy ↦ ?_) hL
  · -- `Δ log |α|² = ∑ᵢ db(eᵢ, J eᵢ) = κ (|α|² - 1)`.
    rw [laplacian_log_norm_sq_eq_sum_extDeriv hJ (hα y hy) (hne y hy)
      (eventually_of_mem (isOpen_ball.mem_nhds hy) hdbar) e, hF y hy,
      Real.exp_log (hpos y hy)]
  · rw [Real.exp_log (hpos y hy)]
    exact hcθ.trans (mul_le_mul_of_nonneg_left (hθα y hy) hκ)

/-- The common step of {forward}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp` and
{forward}`TauCeti.SeibergWitten.norm_covariantDeriv_le_mul_exp`: {lean}`α` is differentiable and
nonzero at the centre, and
$`\|d \log |\alpha|^2(z)\| \le 2 (2 M / \sqrt{\theta}) \exp(-k (R - n c / (c^2 - k^2)))`. -/
private theorem norm_fderiv_log_norm_sq_le_mul_exp_of_norm_covariantDeriv_le
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ θ c k R M : ℝ} {z : E} (hR : 0 < R) (hθ : 0 < θ)
    (hk : 0 ≤ k) (hkc : k < c) (hcθ : c ^ 2 ≤ κ * θ) (hα : ∀ y ∈ ball z R, ContDiffAt ℝ 2 α y)
    (hdbar : ∀ y ∈ ball z R, covariantDBar J b α y = 0)
    (hF : ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hθα : ∀ y ∈ ball z R, θ ≤ ‖α y‖ ^ 2) (hM : ∀ y ∈ ball z R, ‖covariantDeriv b α y‖ ≤ M) :
    DifferentiableAt ℝ α z ∧ α z ≠ 0 ∧ ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) z‖ ≤
      2 * (2 * M / √θ) * Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  have hz := mem_ball_self (x := z) hR
  have hd : ∀ y ∈ ball z R, DifferentiableAt ℝ α y := fun y hy ↦
    (hα y hy).differentiableAt (by norm_num)
  exact ⟨hd z hz, fun h ↦ by simpa [h] using hθ.trans_le (hθα z hz),
    norm_fderiv_log_norm_sq_le_two_mul_mul_exp hJ e hR hθ hk hkc hcθ hα hdbar hF hθα
      fun y hy ↦ norm_fderiv_log_norm_sq_le_of_norm_covariantDeriv_le hθ (hd y hy) (hθα y hy)
        (hM y hy)⟩

/-- *Interior decay of the phase form for the flat vortex equations.* Let {lean}`J` be orthogonal,
$`(e_i)` an orthonormal basis, and let $`(b, \alpha)` solve the flat vortex equations
$`\bar\partial_a \alpha = 0`, $`\sum_i db(e_i, J e_i) = \kappa (|\alpha|^2 - 1)` on the ball of
radius $`R > 0` about {lean}`z`, with {lean}`α` of class $`C^2` there. If $`\theta \le |\alpha|^2`
and $`\|\nabla_a \alpha\| \le M` on the ball, with $`\theta > 0`, then for all $`0 \le k < c` with
$`c^2 \le \kappa \theta`, the phase form $`\tau = \operatorname{Im}(\alpha^{-1} d\alpha) + b`, the
difference of the connection and the canonical connection of {lean}`α`, satisfies at the centre

$`\|\tau(z)\| \le (2 M / \sqrt{\theta}) \exp (-k (R - n c / (c^2 - k^2)))`,  $`n = \dim E`. -/
theorem norm_covariantPhaseForm_le_mul_exp (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ θ c k R M : ℝ} {z : E} (hR : 0 < R) (hθ : 0 < θ)
    (hk : 0 ≤ k) (hkc : k < c) (hcθ : c ^ 2 ≤ κ * θ) (hα : ∀ y ∈ ball z R, ContDiffAt ℝ 2 α y)
    (hdbar : ∀ y ∈ ball z R, covariantDBar J b α y = 0)
    (hF : ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hθα : ∀ y ∈ ball z R, θ ≤ ‖α y‖ ^ 2) (hM : ∀ y ∈ ball z R, ‖covariantDeriv b α y‖ ≤ M) :
    ‖covariantPhaseForm b α z‖ ≤
      2 * M / √θ * Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  obtain ⟨hd, hne, h⟩ := norm_fderiv_log_norm_sq_le_mul_exp_of_norm_covariantDeriv_le hJ e hR hθ
    hk hkc hcθ hα hdbar hF hθα hM
  calc ‖covariantPhaseForm b α z‖ ≤ ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) z‖ / 2 :=
        norm_covariantPhaseForm_le_norm_fderiv_log_norm_sq_div_two
          (AlmostComplexStructure.norm_apply hJ) hd hne (hdbar z (mem_ball_self hR))
    _ ≤ _ := by linarith

/-- *Interior decay of the covariant derivative for the flat vortex equations.* Under the
hypotheses of {name}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp`, at the centre

$`\|\nabla_a \alpha(z)\| \le (4 M / \sqrt{\theta}) |\alpha(z)| \exp(-k (R - n c / (c^2 - k^2)))`,
$`n = \dim E`. -/
theorem norm_covariantDeriv_le_mul_exp (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    (e : OrthonormalBasis ι ℝ E) {κ θ c k R M : ℝ} {z : E} (hR : 0 < R) (hθ : 0 < θ)
    (hk : 0 ≤ k) (hkc : k < c) (hcθ : c ^ 2 ≤ κ * θ) (hα : ∀ y ∈ ball z R, ContDiffAt ℝ 2 α y)
    (hdbar : ∀ y ∈ ball z R, covariantDBar J b α y = 0)
    (hF : ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = κ * (‖α y‖ ^ 2 - 1))
    (hθα : ∀ y ∈ ball z R, θ ≤ ‖α y‖ ^ 2) (hM : ∀ y ∈ ball z R, ‖covariantDeriv b α y‖ ≤ M) :
    ‖covariantDeriv b α z‖ ≤
      4 * M / √θ * ‖α z‖ * Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2)))) := by
  obtain ⟨hd, hne, h⟩ := norm_fderiv_log_norm_sq_le_mul_exp_of_norm_covariantDeriv_le hJ e hR hθ
    hk hkc hcθ hα hdbar hF hθα hM
  calc ‖covariantDeriv b α z‖ ≤ ‖α z‖ * ‖fderiv ℝ (fun y ↦ Real.log (‖α y‖ ^ 2)) z‖ :=
        norm_covariantDeriv_le_norm_mul_norm_fderiv_log_norm_sq
          (AlmostComplexStructure.norm_apply hJ) hd hne (hdbar z (mem_ball_self hR))
    _ ≤ ‖α z‖ * (2 * (2 * M / √θ) *
          Real.exp (-(k * (R - finrank ℝ E * c / (c ^ 2 - k ^ 2))))) := by gcongr
    _ = _ := by ring

end FlatVortex

/-! ### Flat limits of the large-parameter equations -/

section FourDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V) (he : e.toBasis.orientation = o)
  (h₀ : J (e 0) = e 1) (h₂₃ : J (e 2) = e 3) (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
  (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) (hu₀₁ : ‖u₀‖ = 1)
  {b : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {r : ℝ}

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- A flat limit solves the flat vortex equations with coupling $`r / 2`, for the orthogonal
{lean}`J`, on every ball inside the open set {lean}`U` where it is defined. -/
private theorem flatVortex_on_ball_of_add_hodgeStar_eq (hr : 0 ≤ r) {U : Set V} (hU : IsOpen U)
    (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {z : V} {R : ℝ} (hzU : ball z R ⊆ U) :
    (∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫) ∧ (∀ y ∈ ball z R, ContDiffAt ℝ 2 α y) ∧
      (∀ y ∈ ball z R, covariantDBar J b α y = 0) ∧
      ∀ y ∈ ball z R, ∑ i, extDeriv b y ![e i, J (e i)] = r / 2 * (‖α y‖ ^ 2 - 1) := by
  have hJ := AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂₃
  have hu₀' : (u₀ : W) ≠ 0 := by
    have hu : u₀ ≠ 0 := by
      rintro rfl
      simp at hu₀₁
    simpa using hu
  exact ⟨hJ, fun y hy ↦ hα.contDiffAt (hU.mem_nhds (hzU hy)),
    fun y hy ↦ (sum_covariantDeriv_smul_ι_apply_eq_zero_iff hQ hJ hu₀ hu₀' b α y).1 (hD y (hzU hy)),
    fun y hy ↦ sum_extDeriv_apply_eq_of_add_hodgeStar_eq_sub_quadraticTwoForm hkl he h₀ h₂₃ hQ
      h₂ hρ hu₀ hu₀₁ e hr (hF y (hzU hy))⟩

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- *Exponential decay of the phase form of a flat limit.* Let $`0 \le r` and let $`(b, \alpha u_0)`
solve the flat large-parameter Dirac and curvature equations on an open set {lean}`U`, for a unit
spinor {lean}`u₀` of the canonical line, with {lean}`α` of class $`C^2` on {lean}`U`. Let the ball
of radius $`R > 0` about {lean}`z` lie in {lean}`U`, with $`\theta \le |\alpha|^2` and
$`\|\nabla_a \alpha\| \le M` on it, $`\theta > 0`. Then for all $`0 \le k < c` with
$`c^2 \le r \theta / 2`, the phase form $`\tau = \operatorname{Im}(\alpha^{-1} d\alpha) + b`, the
difference of the connection and the canonical connection of {lean}`α`, satisfies at the centre

$`\|\tau(z)\| \le (2 M / \sqrt{\theta}) \exp (-k (R - 4 c / (c^2 - k^2)))`. -/
theorem norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq (hr : 0 ≤ r) {U : Set V}
    (hU : IsOpen U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {z : V} {R θ c k M : ℝ} (hR : 0 < R) (hzU : ball z R ⊆ U) (hθ : 0 < θ) (hk : 0 ≤ k)
    (hkc : k < c) (hcθ : c ^ 2 ≤ r / 2 * θ) (hθα : ∀ y ∈ ball z R, θ ≤ ‖α y‖ ^ 2)
    (hM : ∀ y ∈ ball z R, ‖covariantDeriv b α y‖ ≤ M) :
    ‖covariantPhaseForm b α z‖ ≤
      2 * M / √θ * Real.exp (-(k * (R - 4 * c / (c ^ 2 - k ^ 2)))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  obtain ⟨hJ, hα', hdbar, hF'⟩ := flatVortex_on_ball_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂
    hρ hu₀ hu₀₁ hr hU hα hD hF hzU
  have h := norm_covariantPhaseForm_le_mul_exp hJ e hR hθ hk hkc hcθ hα' hdbar hF' hθα hM
  rw [Fact.out (p := finrank ℝ V = 4)] at h
  exact_mod_cast h

include hQ hkl he h₀ h₂₃ h₂ hρ hu₀ hu₀₁ in
/-- *Exponential decay of the covariant derivative of a flat limit.* Under the hypotheses of
{name}`TauCeti.SeibergWitten.norm_covariantPhaseForm_le_mul_exp_of_add_hodgeStar_eq`, at the centre

$`\|\nabla_a \alpha(z)\| \le (4 M / \sqrt{\theta}) |\alpha(z)| \exp(-k (R - 4 c / (c^2 - k^2)))`. -/
theorem norm_covariantDeriv_le_mul_exp_of_add_hodgeStar_eq (hr : 0 ≤ r) {U : Set V}
    (hU : IsOpen U) (hα : ContDiffOn ℝ 2 α U)
    (hD : ∀ y ∈ U, ∑ k, covariantDeriv b α y (e k) • ρ (ι Q (e k)) u₀ = 0)
    (hF : ∀ y ∈ U, (alternatingFormEquiv V 2).symm (-extDeriv b y) +
        o.hodgeStar hkl ((alternatingFormEquiv V 2).symm (-extDeriv b y)) =
      (r / 4) • J.kahlerForm -
        (quadraticTwoForm o ρ hkl (((√r : ℝ) : ℂ) • (α y • u₀)) : ⋀[ℝ]^2 V))
    {z : V} {R θ c k M : ℝ} (hR : 0 < R) (hzU : ball z R ⊆ U) (hθ : 0 < θ) (hk : 0 ≤ k)
    (hkc : k < c) (hcθ : c ^ 2 ≤ r / 2 * θ) (hθα : ∀ y ∈ ball z R, θ ≤ ‖α y‖ ^ 2)
    (hM : ∀ y ∈ ball z R, ‖covariantDeriv b α y‖ ≤ M) :
    ‖covariantDeriv b α z‖ ≤
      4 * M / √θ * ‖α z‖ * Real.exp (-(k * (R - 4 * c / (c ^ 2 - k ^ 2)))) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ (Fact.out : finrank ℝ V = 4)
  obtain ⟨hJ, hα', hdbar, hF'⟩ := flatVortex_on_ball_of_add_hodgeStar_eq hQ hkl he h₀ h₂₃ h₂
    hρ hu₀ hu₀₁ hr hU hα hD hF hzU
  have h := norm_covariantDeriv_le_mul_exp hJ e hR hθ hk hkc hcθ hα' hdbar hF' hθα hM
  rw [Fact.out (p := finrank ℝ V = 4)] at h
  exact_mod_cast h

end FourDimensional

end TauCeti.SeibergWitten
