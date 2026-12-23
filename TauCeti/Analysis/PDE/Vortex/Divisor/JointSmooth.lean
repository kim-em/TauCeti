/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Divisor.Family
public import TauCeti.Analysis.PDE.Vortex.FramedGauge.Polynomial
import TauCeti.Analysis.PDE.Vortex.Reduced.HigherSmoothness
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Sobolev.BesselPotential.ZeroAtInfty
import scripts.DocRoles

set_option doc.verso true

/-!
# Joint smoothness of the plane vortices in the divisor and the point

For $`c \in \mathbb{C}^m` let $`P_c` = {name}`TauCeti.Polynomial.monicOfCoeff` $`c`, the monic
polynomial of degree $`m` with lower coefficients $`c`; the coefficients are symmetric coordinates
on the divisor space $`\operatorname{Sym}^m \mathbb{C}`, collisions of zeros included. Taubes's
plane vortex with zero divisor $`P_c` is the field {name}`TauCeti.Vortex.polynomialVortex` $`P_c`,
reconstructed from the amplitude $`u_0 + w_c` and the section $`P_c`, where
$`u_0 = -\log(1 + \|P_c\|^2) / 2` is the background amplitude and $`w_c` the reduced solution. This
file proves that the vortex fields form a smooth family of smooth fields:

* the reduced solution $`(c, z) \mapsto w_c(z)` is $`C^{\infty}` jointly in $`c` and $`z`
  ({forward}`TauCeti.Vortex.contDiff_reducedSolution_monicOfCoeff`);
* so is the vortex amplitude $`(c, z) \mapsto u_0(z) + w_c(z)`
  ({forward}`TauCeti.Vortex.contDiff_amplitude_monicOfCoeff`), and the vortex field
  $`(c, z) \mapsto x_c(z)` ({forward}`TauCeti.Vortex.contDiff_polynomialVortex_monicOfCoeff`);
* so is the normalized vortex $`(c, z) \mapsto y_c(z)`, where $`y_c = g_c \cdot x_c`
  ({forward}`TauCeti.Vortex.normalizedVortex`) is the end normalization of $`x_c` by the polynomial
  gauge $`g_c` ({name}`TauCeti.Vortex.polynomialGauge`), whose section has the fixed winding phase
  $`(z / |z|)^m` outside a disc ({forward}`TauCeti.Vortex.contDiff_normalizedVortex_uncurry`);
* the section of $`y_c` is $`g_c e^{u_0 + w_c} P_c`
  ({forward}`TauCeti.Vortex.sectionValue_normalizedVortex`), a nowhere vanishing factor
  ({forward}`TauCeti.Vortex.normalizedVortexFactor`), jointly smooth in $`c` and $`z`
  ({forward}`TauCeti.Vortex.contDiff_normalizedVortexFactor`), times the polynomial $`P_c`.

In particular all mixed derivatives of the vortex fields in the symmetric coordinates $`c` and in
the point $`z` exist and are continuous, over the whole divisor space, collisions included. These
are the derivatives in which the decay of the normalized families over compact divisor windows is
measured, and the regularity a vortex field inserted along a curve needs when its divisor varies
with the point of the curve.

*The proof.* The reduced solution $`w_c` depends smoothly on $`c` in every Sobolev space
$`H^s(\mathbb{C})` ({name}`TauCeti.Vortex.contDiff_ofRealSobolevFunction_reducedSolution`). For
$`s > n + 1` the Sobolev embedding of a $`C^n` family in $`H^s(\mathbb{C})` is $`C^n` jointly in the
parameter and the point ({name}`ContDiff.toZeroAtInfty_apply`), so $`(c, z) \mapsto w_c(z)` is
$`C^n` for every $`n`. The background amplitude and the polynomial gauge are explicit and jointly
smooth, and the fields are built from them by derivatives in $`z` and smooth operations.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

open Complex MeasureTheory Module
open TauCeti.Polynomial BesselPotentialSpace
open scoped ContDiff BesselPotentialSpace

namespace TauCeti.Vortex

variable {m : ℕ}

/-- *The reduced solution is jointly smooth in the divisor and the point.* The solution $`w_c` of
the reduced equation for the monic polynomial $`P_c` with lower coefficients $`c` satisfies:
$`(c, z) \mapsto w_c(z)` is $`C^{\infty}`. -/
theorem contDiff_reducedSolution_monicOfCoeff :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ reducedSolution (monicOfCoeff p.1) p.2 := by
  refine contDiff_infty.2 fun n ↦ ?_
  have hn : (finrank ℝ ℂ : ℝ) + 2 * n < 2 * (n + 2) := by
    rw [Complex.finrank_real_complex]
    push_cast
    linarith
  have h := ContDiff.toZeroAtInfty_apply hn
    (((contDiff_ofRealSobolevFunction_reducedSolution (m := m) (by positivity)).of_le
      (by exact_mod_cast le_top)).comp contDiff_fst) contDiff_snd
  convert reCLM.contDiff.comp h using 1
  ext p
  simp only [Function.comp_apply, reCLM_apply]
  rw [coe_toZeroAtInfty_ofRealSobolevFunction (contDiff_reducedSolution _).continuous, ofReal_re]

/-- *The vortex amplitude is jointly smooth in the divisor and the point.* The amplitude
$`u_0 + w_c` of the vortex with zero divisor $`P_c`, the background amplitude of $`P_c` plus the
reduced solution, satisfies: $`(c, z) \mapsto u_0(z) + w_c(z)` is $`C^{\infty}`. -/
theorem contDiff_amplitude_monicOfCoeff :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦
      backgroundAmplitude (monicOfCoeff p.1).eval p.2 + reducedSolution (monicOfCoeff p.1) p.2 :=
  (contDiff_parametric_backgroundAmplitude (f := fun c ↦ (monicOfCoeff c).eval)
    ((contDiff_eval_monicOfCoeff contDiff_fst contDiff_snd).restrict_scalars ℝ)).add
    contDiff_reducedSolution_monicOfCoeff

/-- *The plane vortices are jointly smooth in the divisor and the point.* The vortex field $`x_c`
with zero divisor $`P_c` ({name}`TauCeti.Vortex.polynomialVortex`) satisfies:
$`(c, z) \mapsto x_c(z)` is $`C^{\infty}`. -/
theorem contDiff_polynomialVortex_monicOfCoeff :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ polynomialVortex (monicOfCoeff p.1) p.2 := by
  simp only [polynomialVortex_def]
  exact contDiff_parametric_amplitudeField (n := ⊤)
    (u := fun c z ↦
      backgroundAmplitude (monicOfCoeff c).eval z + reducedSolution (monicOfCoeff c) z)
    (f := fun c ↦ (monicOfCoeff c).eval) (contDiff_amplitude_monicOfCoeff.of_le (by simp))
    ((contDiff_eval_monicOfCoeff contDiff_fst contDiff_snd).restrict_scalars ℝ)

/-- *The normalized plane vortex* with divisor coefficients $`c \in \mathbb{C}^m`: Taubes's vortex
{name}`TauCeti.Vortex.polynomialVortex` of the monic polynomial
$`P_c = \operatorname{monicOfCoeff}(c)`, followed by its end-normalizing gauge
{lean}`TauCeti.Vortex.polynomialGauge c`, so that outside a disc its section is a positive multiple
of the winding phase $`(z / |z|)^m`. -/
def normalizedVortex (c : Fin m → ℂ) : ℂ → EuclideanSpace ℝ (Fin 4) :=
  gaugeTransform (polynomialGauge c) (polynomialVortex (monicOfCoeff c))

theorem normalizedVortex_def (c : Fin m → ℂ) :
    normalizedVortex c = gaugeTransform (polynomialGauge c) (polynomialVortex (monicOfCoeff c)) :=
  (rfl)

/-- *The unit factor of the normalized vortex section*, $`g_c(w) e^{u_c(w)}`: the value at {lean}`w`
of the polynomial gauge $`g_c` ({name}`TauCeti.Vortex.polynomialGauge`) times the exponential of the
vortex amplitude $`u_c`, the background amplitude of $`P_c = \operatorname{monicOfCoeff}(c)` plus
the reduced solution. The section of the normalized vortex $`y_c` is this factor times $`P_c`
({forward}`TauCeti.Vortex.sectionValue_normalizedVortex`). -/
def normalizedVortexFactor (c : Fin m → ℂ) (w : ℂ) : ℂ :=
  (polynomialGauge c w : ℂ) * (Real.exp (backgroundAmplitude (monicOfCoeff c).eval w +
    reducedSolution (monicOfCoeff c) w) : ℂ)

theorem normalizedVortexFactor_def (c : Fin m → ℂ) (w : ℂ) :
    normalizedVortexFactor c w = (polynomialGauge c w : ℂ) *
      (Real.exp (backgroundAmplitude (monicOfCoeff c).eval w +
        reducedSolution (monicOfCoeff c) w) : ℂ) :=
  (rfl)

/-- The unit factor of the normalized vortex section vanishes nowhere. -/
theorem normalizedVortexFactor_ne_zero (c : Fin m → ℂ) (w : ℂ) : normalizedVortexFactor c w ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) (ofReal_ne_zero.2 (Real.exp_pos _).ne')

/-- The unit factor of the normalized vortex section is jointly smooth in the divisor and the
point. -/
theorem contDiff_normalizedVortexFactor :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ normalizedVortexFactor p.1 p.2 :=
  contDiff_polynomialGauge.mul
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_amplitude_monicOfCoeff))

/-- *The section of the normalized vortex* $`y_c` is $`g_c e^{u_c} P_c`, the unit factor
{name}`TauCeti.Vortex.normalizedVortexFactor` times the monic polynomial
$`P_c = \operatorname{monicOfCoeff}(c)`. -/
theorem sectionValue_normalizedVortex (c : Fin m → ℂ) (w : ℂ) :
    sectionValue (normalizedVortex c) w = normalizedVortexFactor c w * (monicOfCoeff c).eval w := by
  rw [normalizedVortex_def, sectionValue_gaugeTransform, sectionValue_polynomialVortex,
    normalizedVortexFactor_def, mul_assoc]

/-- *The normalized plane vortices are jointly smooth in the divisor and the point.* The vortex
field $`x_c` with zero divisor $`P_c`, transformed by the polynomial gauge $`g_c`
({name}`TauCeti.Vortex.polynomialGauge`), whose section has the winding phase $`(z / |z|)^m` outside
a disc, satisfies: $`(c, z) \mapsto (g_c \cdot x_c)(z)` is $`C^{\infty}`. -/
theorem contDiff_normalizedVortex_uncurry :
    ContDiff ℝ ∞ fun p : (Fin m → ℂ) × ℂ ↦ normalizedVortex p.1 p.2 :=
  contDiff_parametric_gaugeTransform (n := ∞) (x := fun c ↦ polynomialVortex (monicOfCoeff c))
    (contDiff_polynomialGauge.of_le (by simp)) contDiff_polynomialVortex_monicOfCoeff

/-- The normalized vortices with divisor coordinates moving along {lean}`σ` are differentiable at
every point over which {lean}`σ` is. -/
theorem differentiableAt_normalizedVortex_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : E → Fin m → ℂ} {p : E × ℂ} (hσ : DifferentiableAt ℝ σ p.1) :
    DifferentiableAt ℝ (fun q : E × ℂ ↦ normalizedVortex (σ q.1) q.2) p :=
  (contDiff_normalizedVortex_uncurry.differentiable (by simp)).differentiableAt.comp p
    ((hσ.comp p differentiableAt_fst).prodMk differentiableAt_snd)

/-- The normalized vortex is smooth. -/
theorem contDiff_normalizedVortex (c : Fin m → ℂ) : ContDiff ℝ ∞ (normalizedVortex c) :=
  contDiff_normalizedVortex_uncurry.comp (contDiff_const.prodMk contDiff_id)

end TauCeti.Vortex
