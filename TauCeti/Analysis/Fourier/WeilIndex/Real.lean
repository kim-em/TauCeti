/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weil index over $`\mathbb{R}`

Let $`Q` be a quadratic form on $`\mathbb{R}^{\iota}`, $`B_Q (x, y) = Q (x + y) - Q x - Q y` its
full polar form, $`A` the Gram matrix of $`B_Q`, and $`\mathbf{e}(t) = \exp(2\pi i t)` the standard
character of $`\mathbb{R}`, for which Lebesgue measure on $`\mathbb{R}^{\iota}` is self-dual under
the dot product. The oscillatory integral $`\int \mathbf{e}(Q(x))\,dx` does not converge absolutely.
Damping it by the Gaussian $`\exp(-\pi \varepsilon |x|^2)` gives the absolutely convergent integrals

$`G_{\varepsilon} = \int \mathbf{e}(Q(x)) \exp(-\pi \varepsilon |x|^2)\,dx`,

and the *Weil index* is $`\gamma(Q) = |\det A|^{1/2} \lim_{\varepsilon \to 0^+} G_{\varepsilon}`
({forward}`Real.weilIndex`), computed from any proved limit by
{forward}`Real.weilIndex_eq_of_tendsto`. The definition uses
{name (full := Filter.limUnder)}`limUnder`, so it is meaningful only once the limit is shown to
exist. This file proves that for $`a x^2` on $`\mathbb{R}`;
{name (scope := "TauCeti.Analysis.Fourier.WeilIndex.Signature")}`Real.tendsto_integral_fourierChar_mul`
in {module -checked}`TauCeti.Analysis.Fourier.WeilIndex.Signature` proves it for every nondegenerate
$`Q`, with $`\gamma(Q) = \exp(\pi i (p - q) / 4)` for $`Q` of signature $`(p, q)`
({name (scope := "TauCeti.Analysis.Fourier.WeilIndex.Signature")}`Real.weilIndex_eq_exp_sigPos_sub_sigNeg`).
For degenerate $`Q` the factor $`|\det A|^{1/2}` makes the value the junk value $`0`
({forward}`Real.weilIndex_eq_zero_of_not_nondegenerate`).

As motivation (not proved here): the Gaussian $`\exp(-\pi \varepsilon |x|^2)` is its own Fourier
transform up to scaling, and widens to the constant $`1` as $`\varepsilon \to 0^+`, so the limit
should be the value at $`y = 0` of the Fourier transform of the distribution $`\mathbf{e} \circ Q`,
which the nonarchimedean definition
{name (scope := "TauCeti.NumberTheory.LocalField.AddChar.WeilIndex")}`AddChar.weilIndex` computes
with indicators of large boxes instead.

For $`Q x = a x^2` on $`\mathbb{R}`, with $`a \ne 0`, the damped integral is the complex Gaussian
integral $`G_{\varepsilon} = (\pi / (\pi \varepsilon - 2\pi i a))^{1/2}`
({name}`integral_gaussian_complex`), which tends to $`(i / (2a))^{1/2}`, and $`\det A = 2a`
({name}`QuadraticMap.det_toMatrix'_polarBilin_smul_proj_zero_zero`). So
$`\gamma(a x^2) = \exp(\pi i \operatorname{sgn}(a) / 4)`
({forward}`Real.weilIndex_smul_proj_zero_zero`): $`\exp(\pi i / 4)` for $`a > 0` and
$`\exp(-\pi i / 4)` for $`a < 0`. In dimension zero $`\gamma = 1`
({forward}`Real.weilIndex_of_isEmpty`).

## Main definitions

* {forward}`Real.weilIndex` $`Q`: the Weil index of a quadratic form on $`\mathbb{R}^{\iota}` for
  the character $`\mathbf{e}`.

## Main results

* {forward}`Real.weilIndex_eq_of_tendsto`: the Weil index is $`|\det A|^{1/2}` times any limit of
  the damped integrals.
* {forward}`Real.weilIndex_eq_zero_of_not_nondegenerate`: for degenerate $`B_Q` the Weil index is
  the junk value $`0`.
* {forward}`Real.weilIndex_of_isEmpty`: in dimension zero the Weil index is $`1`.
* {forward}`Real.weilIndex_smul_proj_zero_zero_of_pos`,
  {forward}`Real.weilIndex_smul_proj_zero_zero_of_neg`,
  {forward}`Real.weilIndex_smul_proj_zero_zero`:
  $`\gamma(a x^2) = \exp(\pi i \operatorname{sgn}(a) / 4)` for $`a \ne 0`.

## References

* A. Weil, _Sur certains groupes d'opérateurs unitaires_, Acta Math. 111 (1964), 143–211,
  I.§14, Théorème 2.
-/

public section

open MeasureTheory Filter Topology Complex
open scoped Real FourierTransform

namespace Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *Weil index*
$`\gamma(Q) = |\det A|^{1/2} \lim_{\varepsilon \to 0^+} \int \mathbf{e}(Q(x)) \exp(-\pi \varepsilon |x|^2)\,dx`
of a quadratic form {lean}`Q` on $`\mathbb{R}^{\iota}` for the standard character
$`\mathbf{e}(t) = \exp(2\pi i t)` and Lebesgue measure, where $`A` is the Gram matrix of the full
polar form $`B_Q (x, y) = Q (x + y) - Q x - Q y` and $`|x|^2 = \sum_i x_i^2`.

The limit is taken with {name}`limUnder`, so this is the Weil index only when the limit exists,
which {forward}`Real.weilIndex_eq_of_tendsto` turns into a value. The limit exists for every
nondegenerate {lean}`Q`
({name (scope := "TauCeti.Analysis.Fourier.WeilIndex.Signature")}`Real.tendsto_integral_fourierChar_mul`,
with the value
{name (scope := "TauCeti.Analysis.Fourier.WeilIndex.Signature")}`Real.weilIndex_eq_exp_sigPos_sub_sigNeg`,
in {module -checked}`TauCeti.Analysis.Fourier.WeilIndex.Signature`); for degenerate {lean}`Q`
($`\det A = 0`) the value is the junk value $`0`. -/
noncomputable def weilIndex (Q : QuadraticForm ℝ (ι → ℝ)) : ℂ :=
  (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ) *
    limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
      ∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2)

/-- Unfolding {name}`Real.weilIndex`. -/
theorem weilIndex_def (Q : QuadraticForm ℝ (ι → ℝ)) :
    weilIndex Q =
      (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ) *
        limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦
          ∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) :=
  (rfl)

/-- The Weil index is $`|\det A|^{1/2}` times any limit of the damped Gauss integrals as
$`\varepsilon \to 0^+`. -/
theorem weilIndex_eq_of_tendsto {Q : QuadraticForm ℝ (ι → ℝ)} {L : ℂ}
    (h : Tendsto (fun ε : ℝ ↦ ∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 L)) :
    weilIndex Q = (√|(LinearMap.BilinForm.toMatrix' (QuadraticMap.polarBilin Q)).det| : ℂ) * L := by
  rw [weilIndex_def, h.limUnder_eq]

/-- If the polar form of {lean}`Q` is degenerate, the Weil index is the junk value $`0`, because the
factor $`|\det A|^{1/2}` vanishes. -/
theorem weilIndex_eq_zero_of_not_nondegenerate {Q : QuadraticForm ℝ (ι → ℝ)}
    (hQ : ¬(QuadraticMap.polarBilin Q).Nondegenerate) : weilIndex Q = 0 := by
  have hdet := not_not.mp (mt LinearMap.BilinForm.nondegenerate_iff_det_toMatrix'_ne_zero.mpr hQ)
  simp [weilIndex_def, hdet]

/-- In dimension zero the Weil index is $`1`. -/
@[simp]
theorem weilIndex_of_isEmpty [IsEmpty ι] (Q : QuadraticForm ℝ (ι → ℝ)) : weilIndex Q = 1 := by
  have hx : ∀ x : ι → ℝ, x = 0 := fun x ↦ Subsingleton.elim x 0
  have hG : ∀ ε : ℝ, ∫ x : ι → ℝ, (𝐞 (Q x) : ℂ) * cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) = 1 :=
    fun ε ↦ by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero, mul_one]
      rw [show (fun x : ι → ℝ ↦ (𝐞 (Q x) : ℂ)) = fun _ ↦ 1 from
        funext fun x ↦ by rw [hx x, QuadraticMap.map_zero, AddChar.map_zero_eq_one,
          Circle.coe_one]]
      simp [measureReal_def, volume_pi, Measure.pi_of_empty (x := 0)]
  rw [weilIndex_eq_of_tendsto (L := 1) (by simp only [hG, tendsto_const_nhds])]
  simp [Matrix.det_isEmpty]

/-- The damped Gauss integral of $`x \mapsto a x_0^2` is the complex Gaussian integral
$`(\pi / (\pi \varepsilon - 2\pi i a))^{1/2}`. -/
theorem integral_fourierChar_smul_proj_zero_zero_mul (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Fin 1 → ℝ, (𝐞 ((a • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) x) : ℂ) *
        cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2) =
      (π / (π * ε - 2 * π * a * I)) ^ (1 / 2 : ℂ) := by
  have hb : 0 < (π * ε - 2 * π * a * I : ℂ).re := by
    simpa using mul_pos Real.pi_pos hε
  rw [← integral_gaussian_complex hb]
  have h := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (g := fun t : ℝ ↦ cexp (-(π * ε - 2 * π * a * I) * (t : ℂ) ^ 2))
  refine Eq.trans ?_ h
  congr 1
  funext x
  simp only [smul_apply, QuadraticMap.proj_apply, smul_eq_mul,
    fourierChar_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    MeasurableEquiv.funUnique_apply, Fin.isValue, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The damped Gauss integrals of $`x \mapsto a x_0^2` tend to $`(i / (2a))^{1/2}` as
$`\varepsilon \to 0^+`. -/
theorem tendsto_integral_fourierChar_smul_proj_zero_zero_mul {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun ε : ℝ ↦
        ∫ x : Fin 1 → ℝ, (𝐞 ((a • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) x) : ℂ) *
          cexp (-(π * ε) * ∑ i, (x i : ℂ) ^ 2))
      (𝓝[>] 0) (𝓝 ((I / (2 * a)) ^ (1 / 2 : ℂ))) := by
  have hz : (-(2 * π * a * I) : ℂ) ≠ 0 := by
    simp [ha, Real.pi_ne_zero]
  have hval : (π : ℂ) / -(2 * π * a * I) = I / (2 * a) := by
    have hI : I ≠ 0 := I_ne_zero
    field_simp
    rw [sq, I_mul_I]
  have hslit : I / (2 * a) ∈ slitPlane := by
    refine mem_slitPlane_iff.mpr (Or.inr ?_)
    simp [div_im, ha]
  have hcont : ContinuousAt (fun z : ℂ ↦ ((π : ℂ) / z) ^ (1 / 2 : ℂ)) (-(2 * π * a * I)) :=
    ContinuousAt.comp (f := fun z : ℂ ↦ (π : ℂ) / z) (g := fun w : ℂ ↦ w ^ (1 / 2 : ℂ))
      (by rw [hval]; exact continuousAt_cpow_const hslit)
      (continuousAt_const.div continuousAt_id hz)
  have hlin : Tendsto (fun ε : ℝ ↦ (π * ε - 2 * π * a * I : ℂ)) (𝓝[>] 0)
      (𝓝 (-(2 * π * a * I))) := by
    have : Continuous fun ε : ℝ ↦ (π * ε - 2 * π * a * I : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← hval]
  refine (hcont.tendsto.comp hlin).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_fourierChar_smul_proj_zero_zero_mul a hε).symm

/-- *The real Weil index of $`a x^2`.* For the standard character $`\mathbf{e}(t) = \exp(2\pi i t)`
and $`a \ne 0`, $`\gamma(a x^2) = \exp(\pi i \operatorname{sgn}(a) / 4)`. -/
theorem weilIndex_smul_proj_zero_zero {a : ℝ} (ha : a ≠ 0) :
    weilIndex (a • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) =
      cexp (π * Real.sign a / 4 * I) := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hsign : Real.sign (2 * a) = Real.sign a := by
    rcases ha.lt_or_gt with ha | ha
    · rw [Real.sign_of_neg ha, Real.sign_of_neg (by linarith)]
    · rw [Real.sign_of_pos ha, Real.sign_of_pos (by linarith)]
  -- The factors `√|2a|` and `√|(2a)⁻¹|` cancel.
  have hcancel : (√|2 * a| : ℂ) * (√|(2 * a)⁻¹| : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ h2a]
    simp
  -- The limit `(i / (2a))^{1/2}` is `√|(2a)⁻¹| exp (πi sgn(a) / 4)`.
  have hroot : (I / (2 * a)) ^ (1 / 2 : ℂ) = √|(2 * a)⁻¹| * cexp (π * Real.sign a / 4 * I) := by
    rw [show I / (2 * a) = (((2 * a)⁻¹ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.ofReal_mul_I_cpow_one_half, Real.sign_inv, hsign]
  rw [weilIndex_eq_of_tendsto (tendsto_integral_fourierChar_smul_proj_zero_zero_mul ha),
    QuadraticMap.det_toMatrix'_polarBilin_smul_proj_zero_zero, hroot, ← mul_assoc, hcancel,
    one_mul]

/-- *The real Weil index of $`a x^2` for $`a > 0`* is $`\exp(\pi i / 4)`. -/
theorem weilIndex_smul_proj_zero_zero_of_pos {a : ℝ} (ha : 0 < a) :
    weilIndex (a • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) = cexp (π / 4 * I) := by
  rw [weilIndex_smul_proj_zero_zero ha.ne', Real.sign_of_pos ha, Complex.ofReal_one, mul_one]

/-- *The real Weil index of $`a x^2` for $`a < 0`* is $`\exp(-\pi i / 4)`. -/
theorem weilIndex_smul_proj_zero_zero_of_neg {a : ℝ} (ha : a < 0) :
    weilIndex (a • QuadraticMap.proj (R := ℝ) (A := ℝ) (0 : Fin 1) 0) = cexp (-(π / 4) * I) := by
  rw [weilIndex_smul_proj_zero_zero ha.ne, Real.sign_of_neg ha, Complex.ofReal_neg,
    Complex.ofReal_one, mul_neg_one, neg_div]

end Real
