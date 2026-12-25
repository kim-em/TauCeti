/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Inner
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hilbert–Schmidt energy of an $`L^2` operator field

For an $`L^2` field $`U` of operators on a finite-dimensional inner product space, the integral of
the squared pointwise Hilbert–Schmidt norm is the sum, over an orthonormal basis $`b`, of the
squared $`L^2` norms of the fields $`x \mapsto U(x)(b(i))`. For the gradient of a Sobolev function,
these fields are the directional derivatives. Likewise, for real scalars, the integral of the
pointwise Hilbert–Schmidt inner product of two $`L^2` operator fields is the sum of the $`L^2` inner
products of their columns.

## Main statements

* {forward}`MeasureTheory.Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq`:
  $`\int \|U(x)\|_{\mathrm{HS}}^2 \, d\mu = \sum_i \|U(\cdot)(b(i))\|^2` for $`U \in L^2`.
* {forward}`MeasureTheory.Lp.integral_hilbertSchmidtInner_eq_sum_inner`:
  $`\int \langle U(x), U'(x)\rangle_{\mathrm{HS}} \, d\mu = \sum_i \langle U(\cdot)(b(i)), U'(\cdot)(b(i))\rangle`
  for $`U, U' \in L^2`.
* {forward}`MeasureTheory.Lp.integral_hilbertSchmidtInner_of_isSymmetric`: an operator on $`L^2`
  operator fields that acts on each column by a symmetric operator is symmetric for the integrated
  Hilbert–Schmidt pairing.
-/

public section

namespace MeasureTheory

variable {α 𝕜 V W ι : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [Fintype ι]

/-- *The Hilbert–Schmidt energy of an $`L^2` operator field is the sum of the energies of its
columns.* For $`U \in L^2` and an orthonormal basis {lean}`b` of the source, the integral of
$`\|U(x)\|_{\mathrm{HS}}^2` is the sum of the squared $`L^2` norms of $`x \mapsto U(x)(b(i))`.
Completeness of the source is supplied by the finite basis. -/
theorem Lp.integral_sq_hilbertSchmidtNorm_eq_sum_norm_sq (U : Lp (V →L[𝕜] W) 2 μ)
    (b : OrthonormalBasis ι 𝕜 V) :
    letI := b.toBasis.finiteDimensional_of_finite
    letI := FiniteDimensional.completeSpace 𝕜 V
    ∫ x, (U x).hilbertSchmidtNorm ^ 2 ∂μ =
      ∑ i, ‖(ContinuousLinearMap.apply 𝕜 W (b i)).compLpL 2 μ U‖ ^ 2 := by
  simp_rw [ContinuousLinearMap.sq_hilbertSchmidtNorm_eq_sum _ b, ← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum _ fun i _ ↦ (Lp.memLp _).integrable_norm_pow two_ne_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦
    (ContinuousLinearMap.apply 𝕜 W (b i)).coeFn_compLpL U] with x hx
  simp only [hx, ContinuousLinearMap.apply_apply]

open scoped InnerProductSpace in
/-- *The integrated Hilbert–Schmidt inner product of $`L^2` operator fields is the sum of the $`L^2`
inner products of their columns.* For $`U, U' \in L^2` and an orthonormal basis {lean}`b` of the
finite-dimensional real source,
$`\int \langle U(x), U'(x)\rangle_{\mathrm{HS}} = \sum_i \langle U(\cdot)(b(i)), U'(\cdot)(b(i))\rangle`.
-/
theorem Lp.integral_hilbertSchmidtInner_eq_sum_inner {G H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U U' : Lp (G →L[ℝ] H) 2 μ) (b : OrthonormalBasis ι ℝ G) :
    ∫ x, (U x).hilbertSchmidtInner (U' x) ∂μ =
      ∑ i, ⟪(ContinuousLinearMap.apply ℝ H (b i)).compLpL 2 μ U,
        (ContinuousLinearMap.apply ℝ H (b i)).compLpL 2 μ U'⟫_ℝ := by
  simp_rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum _ _ b, L2.inner_def]
  rw [← integral_finsetSum _ fun i _ ↦ L2.integrable_inner _ _]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun i ↦ (ContinuousLinearMap.apply ℝ H (b i)).coeFn_compLpL U,
    ae_all_iff.2 fun i ↦ (ContinuousLinearMap.apply ℝ H (b i)).coeFn_compLpL U'] with x hx hx'
  simp only [hx, hx', ContinuousLinearMap.apply_apply]

open scoped InnerProductSpace in
/-- *Operators acting column by column are symmetric for the integrated Hilbert–Schmidt pairing.* If
{lean}`T` acts on $`L^2` operator fields through a symmetric operator {lean}`S` on each column
$`x \mapsto U x v`, then
$`\int \langle T(U), U'\rangle_{\mathrm{HS}} = \int \langle U, T(U')\rangle_{\mathrm{HS}}`. -/
theorem Lp.integral_hilbertSchmidtInner_of_isSymmetric {G H : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : Lp (G →L[ℝ] H) 2 μ → Lp (G →L[ℝ] H) 2 μ}
    {S : Lp H 2 μ → Lp H 2 μ} (hS : ∀ f g, ⟪S f, g⟫_ℝ = ⟪f, S g⟫_ℝ)
    (hT : ∀ v U, (ContinuousLinearMap.apply ℝ H v).compLpL 2 μ (T U) =
      S ((ContinuousLinearMap.apply ℝ H v).compLpL 2 μ U))
    (U U' : Lp (G →L[ℝ] H) 2 μ) :
    ∫ x, (T U x).hilbertSchmidtInner (U' x) ∂μ = ∫ x, (U x).hilbertSchmidtInner (T U' x) ∂μ := by
  set b := stdOrthonormalBasis ℝ G
  rw [integral_hilbertSchmidtInner_eq_sum_inner _ _ b,
    integral_hilbertSchmidtInner_eq_sum_inner _ _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hT, hT]
  exact hS _ _

end MeasureTheory
