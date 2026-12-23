/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.LinearAlgebra.Matrix.PosDef
-- The remaining import is proof-only: the analytic and positive-definiteness facts about the
-- Gaussian factor.
import TauCeti.Analysis.Bochner.Gaussian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian regularization of positive-definite functions

The Gaussian regularization $`\varphi_{\varepsilon} = \varphi \cdot \exp(-\varepsilon\|\cdot\|^2)`
of a positive-definite function $`\varphi` on a real inner-product space is again positive definite
(a Schur product with the Gaussian kernel) and converges to $`\varphi` pointwise as
$`\varepsilon \to 0`. On a finite-dimensional space and for $`\varepsilon > 0` it is integrable
whenever $`\varphi` is bounded and almost-everywhere strongly measurable — in particular whenever
$`\varphi` has a positive-definite subtraction kernel and is continuous. This is the approximation
device of the second step of Bochner's theorem: it replaces a bounded positive-definite function by
an integrable one to which Fourier inversion applies.

The definition and pointwise convergence need only a norm on the domain. Continuity and
preservation of the value at zero hold on seminormed groups.

Adapted (Apache 2.0) from the Bochner–Minlos formalization by Michael R. Douglas
(https://github.com/mrdouglasny/bochner, revision [08eb302][bochner-08eb302]), source file
[Bochner/Main.lean][Main]; the positive-definiteness hypotheses are restated through
{name}`Matrix.PosSemidef`.

## Main declarations

* {forward}`TauCeti.gaussianRegularize`: the Gaussian regularization
  $`\varphi_{\varepsilon} = \varphi \cdot \exp(-\varepsilon\|\cdot\|^2)`.
* {forward}`TauCeti.posSemidef_gaussianRegularize`: $`\varphi_{\varepsilon}` has a positive-definite
  subtraction kernel whenever $`\varphi` does.
* {forward}`TauCeti.gaussianRegularize_apply_zero`: regularization preserves the value at the
  origin.
* {forward}`TauCeti.continuous_gaussianRegularize`,
  {forward}`TauCeti.integrable_gaussianRegularize`, {forward}`TauCeti.tendsto_gaussianRegularize`:
  the basic analytic facts about $`\varphi_{\varepsilon}`.

## References

* W. Rudin, _Fourier Analysis on Groups_ (1962), §1.4.
* G. B. Folland, _A Course in Abstract Harmonic Analysis_, §4.2.

[bochner-08eb302]: https://github.com/mrdouglasny/bochner/tree/08eb302f0d034474caa0e4574c22abb55fdf09c4
[Main]: https://github.com/mrdouglasny/bochner/blob/08eb302f0d034474caa0e4574c22abb55fdf09c4/Bochner/Main.lean
-/

public section

open Filter MeasureTheory
open scoped ComplexOrder Topology

namespace TauCeti

/-! ### The Gaussian regularization and its elementary properties -/

section Regularize

variable {V : Type*}

/-- The Gaussian regularization
$`\varphi_{\varepsilon} = \varphi \cdot \exp(-\varepsilon\|\cdot\|^2)` of a function {lean}`φ`. As
$`\varepsilon \to 0`, it recovers {lean}`φ` pointwise. -/
noncomputable def gaussianRegularize [Norm V] (φ : V → ℂ) (ε : ℝ) : V → ℂ :=
  fun x => φ x * Complex.exp (-(ε * ‖x‖ ^ 2 : ℝ))

/-- The defining formula of the Gaussian regularization. -/
@[simp]
theorem gaussianRegularize_apply [Norm V] (φ : V → ℂ) (ε : ℝ) (x : V) :
    gaussianRegularize φ ε x = φ x * Complex.exp (-(ε * ‖x‖ ^ 2 : ℝ)) := by
  simp [gaussianRegularize]

/-- Gaussian regularization preserves the value at zero. In particular, it preserves the
normalization {lean}`φ 0 = 1` used for probability representing measures. -/
theorem gaussianRegularize_apply_zero [SeminormedAddGroup V] (φ : V → ℂ) (ε : ℝ) :
    gaussianRegularize φ ε 0 = φ 0 := by
  simp [gaussianRegularize]

/-- Gaussian regularization is continuous on a seminormed group when {lean}`φ` is. -/
theorem continuous_gaussianRegularize [SeminormedAddGroup V] {φ : V → ℂ}
    (hcont : Continuous φ) (ε : ℝ) :
    Continuous (gaussianRegularize φ ε) :=
  hcont.mul (continuous_cexp_neg_mul_sq_norm ε)

/-- The Gaussian regularization converges to {lean}`φ` pointwise as $`\varepsilon \to 0`. -/
theorem tendsto_gaussianRegularize [Norm V] (φ : V → ℂ) (x : V) :
    Tendsto (fun ε : ℝ => gaussianRegularize φ ε x) (𝓝 0) (𝓝 (φ x)) := by
  simpa using tendsto_const_nhds.mul (tendsto_cexp_neg_mul_sq_norm x)

end Regularize

/-! ### Positive definiteness of the regularization -/

section PositiveDefinite

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Gaussian regularization of a function with positive-definite subtraction kernel again
has a positive-definite subtraction kernel: it is the Schur product of the original kernel with
the Gaussian kernel $`(a, b) \mapsto \exp(-\varepsilon\|a - b\|^2)`. -/
theorem posSemidef_gaussianRegularize {φ : V → ℂ}
    (hpd : Matrix.PosSemidef fun a b : V => φ (a - b)) {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.PosSemidef fun a b : V => gaussianRegularize φ ε (a - b) :=
  hpd.hadamard (posSemidef_cexp_neg_mul_sq_norm hε)

end PositiveDefinite

/-! ### Integrability of the regularization -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The Gaussian regularization of a bounded a.e. strongly measurable function is integrable for
every $`\varepsilon > 0`: the Gaussian factor is integrable and dominates. In particular this
applies to a continuous function with positive-definite subtraction kernel, which is bounded by
{lean}`(φ 0).re`. -/
theorem integrable_gaussianRegularize {φ : V → ℂ} {C : ℝ} (hb : ∀ x, ‖φ x‖ ≤ C)
    (hm : AEStronglyMeasurable φ volume) {ε : ℝ} (hε : 0 < ε) :
    Integrable (gaussianRegularize φ ε) := by
  have hgauss : Integrable fun x : V => Complex.exp (-(ε * ‖x‖ ^ 2 : ℝ)) :=
    integrable_cexp_neg_mul_sq_norm hε
  refine (hgauss.norm.const_mul C).mono
    (hm.mul (continuous_cexp_neg_mul_sq_norm ε).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [gaussianRegularize_apply, norm_mul, Real.norm_eq_abs, abs_norm]
  exact mul_le_mul_of_nonneg_right ((hb x).trans (le_abs_self C)) (norm_nonneg _)

end TauCeti
