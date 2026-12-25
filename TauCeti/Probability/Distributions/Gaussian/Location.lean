/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.Prod
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Kernel.Randomization

set_option doc.verso true

/-!
# Gaussian location kernels

$`\operatorname{gaussianLocationKernel}(E, \sigma)` is the Gaussian location experiment on a
finite-dimensional real inner product space: at $`\theta`, it is the law of $`\theta + \sigma Z` for
standard Gaussian noise $`Z`. On Euclidean space this is
$`\operatorname{multivariateGaussian}(\theta, \sigma^2 \cdot 1)`, including at $`\sigma = 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti

section LocationKernel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *Gaussian location experiment* $`\theta \mapsto N(\theta, \sigma^2 I)` on a
finite-dimensional real inner product space: the law of $`\theta + \sigma Z` for a standard Gaussian
$`Z`. -/
def gaussianLocationKernel (σ : ℝ) : Kernel E E :=
  (Kernel.deterministic id measurable_id ×ₖ Kernel.const E (stdGaussian E)).map
    (fun q ↦ q.1 + σ • q.2)

variable {E}

/-- The Gaussian location experiment at {lean}`θ` is the image of the standard Gaussian under
$`z \mapsto \theta + \sigma \cdot z`. -/
theorem gaussianLocationKernel_apply (σ : ℝ) (θ : E) :
    gaussianLocationKernel E σ θ = (stdGaussian E).map (fun z ↦ θ + σ • z) :=
  Kernel.map_id_prod_const_apply (stdGaussian E) _ (by fun_prop) θ

instance (σ : ℝ) : IsMarkovKernel (gaussianLocationKernel E σ) := by
  rw [gaussianLocationKernel]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- On {lean}`EuclideanSpace ℝ ι`, the Gaussian location experiment at {lean}`θ` is the multivariate
Gaussian law with mean {lean}`θ` and covariance matrix $`\sigma^2 I`. -/
theorem gaussianLocationKernel_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (θ : EuclideanSpace ℝ ι) :
    gaussianLocationKernel (EuclideanSpace ℝ ι) σ θ = multivariateGaussian θ (σ ^ 2 • 1) := by
  rw [gaussianLocationKernel_apply,
    EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian]

end LocationKernel

end TauCeti
