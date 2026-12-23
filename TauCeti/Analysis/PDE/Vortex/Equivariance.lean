/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Minimizer
public import TauCeti.Analysis.PDE.Vortex.Reconstruction
public import TauCeti.Analysis.PDE.Vortex.Symmetry
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import Mathlib.Analysis.Complex.Isometry
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Euclidean and line-frame symmetries of Taubes's reduced vortex problem

Taubes constructs the plane vortex with zero divisor $`P`, a complex polynomial, from a minimizer
$`w` of the functional $`I_P` = {forward_lean (ns := TauCeti.Vortex)}`sobolevReducedFunctional P` on
$`H^1(\mathbb{C})`: the field {forward_lean (ns := TauCeti.Vortex)}`amplitudeField (u₀ + w) P`, with
$`u_0` the background amplitude of $`P`, has section $`\exp (u_0 + w) P`. This file shows that the
reduced problem and the reconstruction transform naturally under the symmetries of the plane and of
the line at infinity.

The functional depends on $`P` only through the norms $`\|P\|` and $`\|P'\|`. Hence if $`g` is an
affine isometry of the plane and $`Q` is a polynomial with $`\|Q\| = \|P \circ g\|` and
$`\|Q'\| = \|P' \circ g\|`, then $`I_Q (u \circ g) = I_P u` for every $`u \in H^1(\mathbb{C})`
({forward}`TauCeti.Vortex.sobolevReducedFunctional_compAffineIsometryEquivL`), since $`g` preserves
the Lebesgue measure and the norm of the gradient. Consequently $`u` minimizes $`I_P` exactly when
$`u \circ g` minimizes $`I_Q`
({forward}`TauCeti.Vortex.forall_sobolevReducedFunctional_compAffineIsometryEquivL_le_iff`). The
three cases of interest are:

* *translations*, $`Q` =
  {forward_lean (ns := TauCeti.Vortex)}`P.comp (Polynomial.X + Polynomial.C a)` and $`g(z) = z + a`,
  which translate the divisor by $`-a`;
* *rotations*, $`Q` = {forward_lean (ns := TauCeti.Vortex)}`P.comp (Polynomial.C u * Polynomial.X)`
  with $`\|u\| = 1` and $`g(z) = u z`;
* *line frames*, $`Q = C(c) \cdot P` with $`\|c\| = 1` and $`g` the identity: the reduced problem
  does not see a constant change of phase of the section.

On the reconstruction side, {forward_lean (ns := TauCeti.Vortex)}`amplitudeField` intertwines the
pullback of the amplitude and of the holomorphic factor with the actions of
{module}`TauCeti.Analysis.PDE.Vortex.Symmetry`: translating or rotating $`(u, f)` translates or
rotates the field ({forward}`TauCeti.Vortex.translateField_amplitudeField`,
{forward}`TauCeti.Vortex.rotateField_amplitudeField`), and multiplying $`f` by a unit constant $`c`
is the constant gauge transformation by $`c` ({forward}`TauCeti.Vortex.amplitudeField_const_mul`).
The background amplitude $`-\log(1 + \|P\|^2) / 2` of $`P \circ g` is that of $`P` composed with
$`g`, so the amplitude $`u_0 + w` moves with the divisor exactly as $`w` does in the variational
statements above.

Since the minimizer is unique ({name}`TauCeti.Vortex.eq_reducedMinimizer_iff`), these laws become
equations for the minimizer $`w_P` = {forward_lean (ns := TauCeti.Vortex)}`reducedMinimizer P`: for
$`P` of degree at least one, $`w_{P \circ (X + C(a))}` is $`w_P (\cdot + a)`
({forward}`TauCeti.Vortex.reducedMinimizer_comp_X_add_C`), $`w_{P \circ (C(u) \cdot X)}` is
$`w_P (u \cdot)` ({forward}`TauCeti.Vortex.reducedMinimizer_comp_C_mul_X`), and
$`w_{C(c) \cdot P} = w_P` for $`\|c\| = 1` ({forward}`TauCeti.Vortex.reducedMinimizer_C_mul`). These
statements concern the reduced problem on $`H^1(\mathbb{C})` and the pointwise reconstruction; the
regularity of the minimizer is not treated here.

## References

* C. H. Taubes, _Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations_,
  Comm. Math. Phys. 72 (1980), 277–292.
* A. Jaffe and C. H. Taubes, _Vortices and Monopoles_, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
-/

public section

noncomputable section

namespace TauCeti.Vortex

open Complex MeasureTheory Polynomial TopologicalSpace
open scoped ENNReal

/-! ### Invariance of Taubes's functional -/

section Functional

variable {P Q : Polynomial ℂ}

/-- *Isometry invariance of Taubes's functional.* If an affine isometry {lean}`g` of the plane
carries the norms of {lean}`P` and $`P'` to those of {lean}`Q` and $`Q'`, then precomposition with
{lean}`g` carries Taubes's functional for {lean}`P` to that for {lean}`Q`. -/
theorem sobolevReducedFunctional_compAffineIsometryEquivL (g : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (hQ : ∀ z, ‖Q.eval z‖ = ‖P.eval (g z)‖)
    (hQ' : ∀ z, ‖Q.derivative.eval z‖ = ‖P.derivative.eval (g z)‖)
    (u : W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevReducedFunctional Q (W1p.compAffineIsometryEquivL g (by simp) u) =
      sobolevReducedFunctional P u := by
  have hUV : ((⊤ : Opens ℂ) : Set ℂ) = g ⁻¹' (⊤ : Opens ℂ) := by simp
  have hmp : MeasurePreserving g volume volume := g.measurePreserving
  have hemb : MeasurableEmbedding g := g.toHomeomorph.measurableEmbedding
  have hv : (W1p.value (W1p.compAffineIsometryEquivL g hUV u) : ℂ → ℝ) =ᵐ[volume]
      fun z ↦ W1p.value u (g z) := by
    simpa using W1p.value_compAffineIsometryEquivL_ae g hUV u
  -- The Dirichlet energy.
  have hD := W1p.norm_gradient_compAffineIsometryEquivL g hUV u
  -- The linear term.
  have hL : ∫ z, (2 * ‖Q.derivative.eval z‖ ^ 2 / (1 + ‖Q.eval z‖ ^ 2) ^ 2 -
        (1 + ‖Q.eval z‖ ^ 2)⁻¹ / 8) * W1p.value (W1p.compAffineIsometryEquivL g hUV u) z =
      ∫ z, (2 * ‖P.derivative.eval z‖ ^ 2 / (1 + ‖P.eval z‖ ^ 2) ^ 2 -
        (1 + ‖P.eval z‖ ^ 2)⁻¹ / 8) * W1p.value u z := by
    let c : ℂ → ℝ := fun z ↦ (2 * ‖P.derivative.eval z‖ ^ 2 / (1 + ‖P.eval z‖ ^ 2) ^ 2 -
      (1 + ‖P.eval z‖ ^ 2)⁻¹ / 8) * W1p.value u z
    rw [integral_congr_ae (g := fun z ↦ c (g z)) (hv.mono fun z hz ↦ by simp only [c, hz, hQ, hQ'])]
    exact hmp.integral_comp hemb c
  -- The potential.
  have hV : ∫⁻ z, ENNReal.ofReal (‖Q.eval z‖ ^ 2 / (1 + ‖Q.eval z‖ ^ 2) *
        (Real.exp (2 * W1p.value (W1p.compAffineIsometryEquivL g hUV u) z) - 1 -
          2 * W1p.value (W1p.compAffineIsometryEquivL g hUV u) z)) =
      ∫⁻ z, ENNReal.ofReal (‖P.eval z‖ ^ 2 / (1 + ‖P.eval z‖ ^ 2) *
        (Real.exp (2 * W1p.value u z) - 1 - 2 * W1p.value u z)) := by
    let V : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖P.eval z‖ ^ 2 / (1 + ‖P.eval z‖ ^ 2) *
      (Real.exp (2 * W1p.value u z) - 1 - 2 * W1p.value u z))
    rw [lintegral_congr_ae (g := fun z ↦ V (g z)) (hv.mono fun z hz ↦ by simp only [V, hz, hQ])]
    exact hmp.lintegral_comp_emb hemb V
  rw [sobolevReducedFunctional_def, sobolevReducedFunctional_def, hD, hL, hV]

/-- *Isometry invariance of the minimizers of Taubes's functional.* Under the hypotheses of
{name}`TauCeti.Vortex.sobolevReducedFunctional_compAffineIsometryEquivL`, $`u \circ g` minimizes
Taubes's functional for {lean}`Q` exactly when {lean}`u` minimizes Taubes's functional for
{lean}`P`. -/
theorem forall_sobolevReducedFunctional_compAffineIsometryEquivL_le_iff (g : ℂ ≃ᵃⁱ[ℝ] ℂ)
    (hQ : ∀ z, ‖Q.eval z‖ = ‖P.eval (g z)‖)
    (hQ' : ∀ z, ‖Q.derivative.eval z‖ = ‖P.derivative.eval (g z)‖)
    (u : W1p (volume : Measure ℂ) ⊤ 2) :
    (∀ v, sobolevReducedFunctional Q (W1p.compAffineIsometryEquivL g (by simp) u) ≤
        sobolevReducedFunctional Q v) ↔
      ∀ v, sobolevReducedFunctional P u ≤ sobolevReducedFunctional P v := by
  have hVU : ((⊤ : Opens ℂ) : Set ℂ) = g.symm ⁻¹' (⊤ : Opens ℂ) := by simp
  have hI := sobolevReducedFunctional_compAffineIsometryEquivL g hQ hQ'
  rw [hI u]
  refine ⟨fun h v ↦ (h _).trans_eq (hI v), fun h v ↦ ?_⟩
  -- Every `v` is `(v ∘ g⁻¹) ∘ g`.
  have hv := W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hVU
    (by simp) v
  rw [AffineIsometryEquiv.symm_symm] at hv
  rw [← hv, hI]
  exact h _

/-- Taubes's functional is invariant under translations: for $`Q` =
{forward_lean (ns := TauCeti.Vortex)}`P.comp (Polynomial.X + Polynomial.C a)`, whose zeros are those
of {lean}`P` translated by $`-a`, it takes the value of {lean}`P`'s functional at {lean}`u` on
$`u (\cdot + a)`. -/
theorem sobolevReducedFunctional_comp_X_add_C (a : ℂ)
    (u : W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevReducedFunctional (P.comp (X + C a))
        (W1p.compAffineIsometryEquivL (AffineIsometryEquiv.vaddConst ℝ a) (by simp) u) =
      sobolevReducedFunctional P u :=
  sobolevReducedFunctional_compAffineIsometryEquivL _ (fun z ↦ by simp)
    (fun z ↦ by simp [derivative_comp]) u

/-- Taubes's functional is invariant under rotations: for $`Q` =
{forward_lean (ns := TauCeti.Vortex)}`P.comp (Polynomial.C u * Polynomial.X)` with {lean}`u` on the
unit circle, it takes the value of {lean}`P`'s functional at {lean}`w` on $`w (u \cdot)`. -/
theorem sobolevReducedFunctional_comp_C_mul_X (u : Circle)
    (w : W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevReducedFunctional (P.comp (C (u : ℂ) * X))
        (W1p.compAffineIsometryEquivL (rotation u).toAffineIsometryEquiv (by simp) w) =
      sobolevReducedFunctional P w :=
  sobolevReducedFunctional_compAffineIsometryEquivL _ (fun z ↦ by simp)
    (fun z ↦ by simp [derivative_comp]) w

/-- Taubes's functional does not see a constant unit factor of the polynomial: the line-frame
law of the reduced problem. -/
theorem sobolevReducedFunctional_C_mul {c : ℂ} (hc : ‖c‖ = 1)
    (u : W1p (volume : Measure ℂ) ⊤ 2) :
    sobolevReducedFunctional (C c * P) u = sobolevReducedFunctional P u := by
  have hQ (z : ℂ) : ‖(C c * P).eval z‖ = ‖P.eval z‖ := by simp [hc]
  have hQ' (z : ℂ) : ‖(C c * P).derivative.eval z‖ = ‖P.derivative.eval z‖ := by simp [hc]
  simp only [sobolevReducedFunctional_def, hQ, hQ']

/-- A function minimizes Taubes's functional for {lean}`P` exactly when its translate by {lean}`a`
minimizes Taubes's functional for {lean}`P.comp (X + C a)`. -/
theorem forall_sobolevReducedFunctional_comp_X_add_C_le_iff (a : ℂ)
    (u : W1p (volume : Measure ℂ) ⊤ 2) :
    (∀ v, sobolevReducedFunctional (P.comp (X + C a))
        (W1p.compAffineIsometryEquivL (AffineIsometryEquiv.vaddConst ℝ a) (by simp) u) ≤
          sobolevReducedFunctional (P.comp (X + C a)) v) ↔
      ∀ v, sobolevReducedFunctional P u ≤ sobolevReducedFunctional P v :=
  forall_sobolevReducedFunctional_compAffineIsometryEquivL_le_iff _ (fun z ↦ by simp)
    (fun z ↦ by simp [derivative_comp]) u

/-- A function minimizes Taubes's functional for {lean}`P` exactly when its rotation by {lean}`u`
minimizes Taubes's functional for {lean}`P.comp (C (u : ℂ) * X)`. -/
theorem forall_sobolevReducedFunctional_comp_C_mul_X_le_iff (u : Circle)
    (w : W1p (volume : Measure ℂ) ⊤ 2) :
    (∀ v, sobolevReducedFunctional (P.comp (C (u : ℂ) * X))
        (W1p.compAffineIsometryEquivL (rotation u).toAffineIsometryEquiv (by simp) w) ≤
          sobolevReducedFunctional (P.comp (C (u : ℂ) * X)) v) ↔
      ∀ v, sobolevReducedFunctional P w ≤ sobolevReducedFunctional P v :=
  forall_sobolevReducedFunctional_compAffineIsometryEquivL_le_iff _ (fun z ↦ by simp)
    (fun z ↦ by simp [derivative_comp]) w

/-! ### Equivariance of the minimizer -/

/-- *Isometry equivariance of the minimizer of Taubes's functional.* Under the hypotheses of
{name}`TauCeti.Vortex.sobolevReducedFunctional_compAffineIsometryEquivL`, for {lean}`P` of degree at
least one, the minimizer for {lean}`Q` is the minimizer for {lean}`P` composed with {lean}`g`. The
degree of {lean}`Q` is then positive too, since $`\|Q'\| = \|P' \circ g\|` does not vanish
identically. -/
theorem reducedMinimizer_compAffineIsometryEquivL (hm : 0 < P.natDegree)
    (g : ℂ ≃ᵃⁱ[ℝ] ℂ) (hQ : ∀ z, ‖Q.eval z‖ = ‖P.eval (g z)‖)
    (hQ' : ∀ z, ‖Q.derivative.eval z‖ = ‖P.derivative.eval (g z)‖) :
    reducedMinimizer Q = W1p.compAffineIsometryEquivL g (by simp) (reducedMinimizer P) := by
  have hmQ : 0 < Q.natDegree := Nat.pos_of_ne_zero fun h ↦
    hm.ne' <| derivative_eq_zero.1 <| Polynomial.funext fun z ↦ by
      simpa [derivative_of_natDegree_zero h] using (hQ' (g.symm z)).symm
  exact ((eq_reducedMinimizer_iff hmQ).2
    ((forall_sobolevReducedFunctional_compAffineIsometryEquivL_le_iff g hQ hQ' _).2
      (forall_sobolevReducedFunctional_reducedMinimizer_le hm))).symm

/-- *The translation law of the minimizer.* For {lean}`P` of degree at least one, the minimizer for
{lean}`P.comp (X + C a)`, whose zeros are those of {lean}`P` translated by $`-a`, is the minimizer
for {lean}`P` composed with $`z \mapsto z + a`. -/
theorem reducedMinimizer_comp_X_add_C (hm : 0 < P.natDegree) (a : ℂ) :
    reducedMinimizer (P.comp (X + C a)) =
      W1p.compAffineIsometryEquivL (AffineIsometryEquiv.vaddConst ℝ a) (by simp)
        (reducedMinimizer P) :=
  reducedMinimizer_compAffineIsometryEquivL hm _ (fun z ↦ by simp)
    (fun z ↦ by simp [derivative_comp])

/-- *The rotation law of the minimizer.* For {lean}`P` of degree at least one and {lean}`u` on the
unit circle, the minimizer for {lean}`P.comp (C (u : ℂ) * X)` is the minimizer for {lean}`P`
composed with $`z \mapsto u z`. -/
theorem reducedMinimizer_comp_C_mul_X (hm : 0 < P.natDegree) (u : Circle) :
    reducedMinimizer (P.comp (C (u : ℂ) * X)) =
      W1p.compAffineIsometryEquivL (rotation u).toAffineIsometryEquiv (by simp)
        (reducedMinimizer P) :=
  reducedMinimizer_compAffineIsometryEquivL hm _ (fun z ↦ by simp)
    (fun z ↦ by simp [derivative_comp])

/-- *The line-frame law of the minimizer.* Multiplying {lean}`P` by a unit constant does not change
the minimizer of Taubes's functional. -/
@[simp]
theorem reducedMinimizer_C_mul {c : ℂ} (hc : ‖c‖ = 1) :
    reducedMinimizer (C c * P) = reducedMinimizer P :=
  reducedMinimizer_eq_of_forall_sobolevReducedFunctional_eq (sobolevReducedFunctional_C_mul hc)

end Functional

/-! ### Equivariance of the reconstruction -/

/-- Translating the amplitude and the holomorphic factor translates the reconstructed field. -/
@[simp]
theorem translateField_amplitudeField (a : ℂ) (u : ℂ → ℝ) (f : ℂ → ℂ) :
    translateField a (amplitudeField u f) =
      amplitudeField (fun z ↦ u (z + a)) (fun z ↦ f (z + a)) := by
  ext z i
  fin_cases i <;> simp [fderiv_comp_add_right]

/-- Rotating the amplitude and the holomorphic factor rotates the reconstructed field: the
connection $`i(-\partial_2 u \, ds + \partial_1 u \, dt)` of the rotated amplitude is the pullback
of the connection of {lean}`u`. -/
@[simp]
theorem rotateField_amplitudeField (v : Circle) (u : ℂ → ℝ) (f : ℂ → ℂ) :
    rotateField v (amplitudeField u f) =
      amplitudeField (fun z ↦ u (v * z)) (fun z ↦ f (v * z)) := by
  -- The chain rule, with the rotated direction expanded in the real basis `(1, I)`.
  have h (z w : ℂ) : fderiv ℝ (fun z ↦ u (v * z)) z w =
      (v * w).re * fderiv ℝ u (v * z) 1 + (v * w).im * fderiv ℝ u (v * z) I := by
    have hc := fderiv_comp_smul_apply (𝕜 := ℝ) u (v : ℂ) z w
    have hL := LinearMap.apply_eq_re_smul_one_add_im_smul_I
      (fderiv ℝ u (v * z) : ℂ →ₗ[ℝ] ℝ) (v * w)
    simp only [smul_eq_mul, ContinuousLinearMap.coe_coe] at hc hL
    rw [hc, hL]
  ext z i
  fin_cases i <;> simp [h]

/-- Multiplying the holomorphic factor by a unit constant {lean}`c` is the constant gauge
transformation by {lean}`c` of the reconstructed field. -/
theorem amplitudeField_const_mul (c : Circle) (u : ℂ → ℝ) (f : ℂ → ℂ) :
    amplitudeField u (fun z ↦ c * f z) = gaugeTransform (fun _ ↦ c) (amplitudeField u f) := by
  ext z i
  fin_cases i <;> simp [gaugeTransform_apply, mul_re, mul_im] <;> ring

end TauCeti.Vortex
