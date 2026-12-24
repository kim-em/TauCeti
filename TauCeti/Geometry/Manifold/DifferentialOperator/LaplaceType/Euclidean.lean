/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian of a Euclidean space in coordinates

Let $`F` be a finite-dimensional real inner product space, a Riemannian manifold for its flat
metric, and let $`b` be an orthonormal basis of $`F`. On the smooth functions $`C^{\infty}(F)` the
Laplace–Beltrami operator $`\Delta = \operatorname{div} \circ \operatorname{grad}`
({name}`TauCeti.smoothLaplaceBeltrami`) is the sum

$`\Delta = \sum_i \partial_i^2`

of the squares of the partial derivatives $`\partial_i f = df(b_i)` along the basis vectors
({name}`TauCeti.lineDerivation`). So $`-\sum_i \partial_i^2` is of Laplace type with constant $`1`
({name}`TauCeti.IsLaplaceType`), with Fourier principal symbol $`\xi \mapsto \|\xi\|^2`.

For a Haar measure $`\mu` on $`F`, such as Lebesgue measure, the formal transpose of $`\partial_i`
is $`-\partial_i`, since $`\int (\partial_i f)\, g \, d\mu = -\int f \, (\partial_i g) \, d\mu` for
compactly supported $`f` or $`g`. Hence $`-\Delta` is the operator $`D\cdot D` of the gradient
$`D f = (\partial_1 f, \ldots, \partial_n f)`:

$`\sum_i \partial_i^* \partial_i = -\Delta`

({forward}`TauCeti.sum_formalTranspose_lineDerivation_mul_lineDerivation`). On the real line this is
the statement that $`D = \partial_x` has $`D^* D = -\partial_x^2` for the density $`dx`, the model
of the operators $`D\cdot D` of Dirac type.

## Main results

* {forward}`TauCeti.smoothLaplaceBeltrami_eq_sum_lineDerivation_sq`: $`\Delta = \sum_i \partial_i^2`
  for an orthonormal basis.
* {forward}`TauCeti.isLaplaceType_neg_sum_lineDerivation_sq`: $`-\sum_i \partial_i^2` is of Laplace
  type with constant $`1`.
* {forward}`TauCeti.sum_formalTranspose_lineDerivation_mul_lineDerivation`:
  $`\sum_i \partial_i^* \partial_i = -\Delta` for every Haar measure.

## References

* P. B. Gilkey, _The spectral geometry of operators of Dirac and Laplace type_, in Handbook of
  Global Analysis, Elsevier, 2008, §2.
-/

public section

open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)

/-- *The Euclidean Laplacian in coordinates.* For an orthonormal basis {lean}`b` of a
finite-dimensional inner product space, the Laplace–Beltrami operator of the flat metric is the sum
$`\Delta = \sum_i \partial_i^2` of the squares of the partial derivatives along the basis vectors.
-/
theorem smoothLaplaceBeltrami_eq_sum_lineDerivation_sq :
    smoothLaplaceBeltrami 𝓘(ℝ, F) F =
      ∑ i, (lineDerivation ℝ (b i) : Module.End ℝ C^∞⟮𝓘(ℝ, F), F; ℝ⟯) ^ 2 := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_
  rw [smoothLaplaceBeltrami_apply,
    Manifold.laplaceBeltrami_eq_laplacian (f.contMDiff.contDiff.of_le (by simp)),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, LinearMap.sum_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivation_pow_apply]
  -- Both sides evaluate the second derivative on the pair `(bᵢ, bᵢ)`.
  congr 1
  ext j
  fin_cases j <;> rfl

/-- For every finite family {lean}`v` of directions in a normed space {lean}`E`, the sum
$`\sum_i \partial_i^2` of the squares of the derivatives along the $`v_i` is a differential operator
of order at most two. -/
theorem sum_lineDerivation_sq_mem_differentialOperators_two {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (v : ι → E) :
    ∑ i, (lineDerivation 𝕜 (v i) : Module.End 𝕜 C^∞⟮𝓘(𝕜, E), E; 𝕜⟯) ^ 2 ∈
      differentialOperators 𝕜 C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ 2 :=
  Submodule.sum_mem _ fun i _ ↦ by
    simpa using SetLike.pow_mem_graded 2 (lineDerivation 𝕜 (v i)).mem_differentialOperators_one

/-- The negative $`-\sum_i \partial_i^2` of the sum of the squares of the partial derivatives along
an orthonormal basis is of Laplace type with constant $`1`: it is $`-\Delta`. -/
theorem isLaplaceType_neg_sum_lineDerivation_sq :
    IsLaplaceType (-⟨_, sum_lineDerivation_sq_mem_differentialOperators_two b⟩) 1 := by
  convert isLaplaceType_neg_smoothLaplaceBeltrami (I := 𝓘(ℝ, F)) (M := F) using 3
  exact (smoothLaplaceBeltrami_eq_sum_lineDerivation_sq b).symm

/-- *$`-\Delta = D\cdot D` for the gradient.* For every Haar measure {lean}`μ`, the sum
$`\sum_i \partial_i^* \partial_i` over an orthonormal basis, where $`\partial_i^*` is the formal
transpose of $`\partial_i` for {lean}`μ`, is the negative $`-\Delta` of the Laplace–Beltrami
operator. -/
theorem sum_formalTranspose_lineDerivation_mul_lineDerivation [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∑ i, (lineDerivation ℝ (b i) : Module.End ℝ C^∞⟮𝓘(ℝ, F), F; ℝ⟯).formalTranspose μ *
      lineDerivation ℝ (b i) = -smoothLaplaceBeltrami 𝓘(ℝ, F) F := by
  rw [smoothLaplaceBeltrami_eq_sum_lineDerivation_sq b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.formalTranspose_lineDerivation, pow_two]
  exact neg_mul (lineDerivation ℝ (b i) : Module.End ℝ C^∞⟮𝓘(ℝ, F), F; ℝ⟯) _

end TauCeti
