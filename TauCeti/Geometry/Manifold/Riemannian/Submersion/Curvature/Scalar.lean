/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Curvature.Sectional
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.ONeill.NormSq
import scripts.DocRoles

set_option doc.verso true

/-!
# O'Neill's scalar-curvature formula for totally geodesic fibres

Let $`f : M \to N` be a Riemannian submersion. At a point $`x` of $`M`, horizontal lifts $`X_i` of
an orthonormal basis of $`T_{f x} N` together with an orthonormal basis $`V_a` of the vertical space
$`\ker (df_x)` form an orthonormal basis of $`T_x M`
({name (full := TauCeti.IsRiemannianSubmersion.horizontalVerticalBasis)}`IsRiemannianSubmersion.horizontalVerticalBasis`,
in {module}`TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic`). The squared norm
$`|A|^2 = \sum_{i,j} \|A_{X_i} X_j\|^2` of O'Neill's horizontal tensor
({name (full := TauCeti.IsRiemannianSubmersion.oneillANormSq)}`IsRiemannianSubmersion.oneillANormSq`,
in {module}`TauCeti.Geometry.Manifold.Riemannian.Submersion.ONeill.NormSq`) also satisfies
$`\sum_{i,a} \|A_{X_i} V_a\|^2 = |A|^2`.

Splitting the double trace
$`\operatorname{Scal} = \sum \operatorname{Rm}(e_\beta, e_\alpha, e_\alpha, e_\beta)` in this
adapted basis gives three kinds of terms. The horizontal-horizontal terms are
$`\operatorname{Scal}_N(f(x)) - 3 |A|^2` by O'Neill's horizontal curvature equation. When the
vertical tensor $`T` vanishes near $`x`, that is when the fibres are totally geodesic there, each
mixed term is $`\|A_{X_i} V_a\|^2` by O'Neill's mixed curvature equation, and the mixed terms add up
to $`2 |A|^2`. Hence

$`\operatorname{Scal}_M(x) = \operatorname{Scal}_N(f(x)) + \sum_{a,b} \operatorname{Rm}_M(V_b, V_a, V_a, V_b) - |A|^2`

({forward (full := TauCeti.IsRiemannianSubmersion.scalarCurvature_eq_of_eventually_oneillT_eq_zero)}`IsRiemannianSubmersion.scalarCurvature_eq_of_eventually_oneillT_eq_zero`).
The middle term is the trace of the curvature of $`M` over the vertical space. For totally geodesic
fibres the Gauss equation identifies it with the scalar curvature of the fibre through $`x`, which
turns this into O'Neill's formula
$`\operatorname{Scal}_M = \operatorname{Scal}_N \circ f + \operatorname{Scal}_F - |A|^2`; that
identification is not made here. This is the formula behind the scalar curvature
$`\operatorname{Scal}_N + \varepsilon^{-2} \operatorname{Scal}_F - \varepsilon^2 |A|^2` of a
connection metric whose totally geodesic fibres are scaled by $`\varepsilon^2`.

## Main results

* {forward}`TauCeti.IsRiemannianSubmersion.scalarCurvature_eq_of_eventually_oneillT_eq_zero`:
  O'Neill's scalar-curvature formula for totally geodesic fibres.

## References

* B. O'Neill, _The fundamental equations of a submersion_, Michigan Math. J. 13 (1966),
  459–469, Theorem 2 and Corollaries 1–2.
* A. L. Besse, _Einstein Manifolds_, Springer, 1987, Chapter 9, §D (Proposition 9.36 and
  Corollary 9.37).
-/

public section

open Bundle CovariantDerivative Filter Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.IsRiemannianSubmersion

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  {f : M → N} (h : IsRiemannianSubmersion I J f)
  {ι κ : Type*} [Fintype ι] [Fintype κ]

include h

/-! ### The scalar-curvature formula -/

section Scalar

variable [T2Space M] [T2Space N] {x : M}

/-- *O'Neill's scalar-curvature formula for totally geodesic fibres.* If the vertical tensor $`T`
vanishes near {lean}`x`, then for any orthonormal basis $`V_a` of the vertical space $`\ker (df_x)`,
$`\operatorname{Scal}_M(x) = \operatorname{Scal}_N(f(x)) + \sum_{a,b} \operatorname{Rm}_M(V_b, V_a, V_a, V_b) - |A|^2`.
The middle term is the trace of the curvature of {lean}`M` over the vertical space. -/
theorem scalarCurvature_eq_of_eventually_oneillT_eq_zero (hT : ∀ᶠ y in 𝓝 x, h.oneillT y = 0)
    (c : OrthonormalBasis κ ℝ (mfderiv I J f x).ker) :
    (leviCivitaConnection I M).scalarCurvature x =
      (leviCivitaConnection J N).scalarCurvature (f x) +
        (∑ a, ∑ a', (leviCivitaConnection I M).riemannCurvatureTensor x
          (c a') (c a) (c a) (c a')) - h.oneillANormSq x := by
  set b := stdOrthonormalBasis ℝ (TangentSpace J (f x))
  -- Each mixed term is `‖A_(X_i) V_a‖²`, whichever slot pair holds the horizontal vector.
  have hmixed (i) (a : κ) : (leviCivitaConnection I M).riemannCurvatureTensor x
      (h.horizontalLift x (b i)) (c a) (c a) (h.horizontalLift x (b i)) =
      ‖h.oneillA x (h.horizontalLift x (b i)) (c a)‖ ^ 2 := by
    rw [riemannCurvatureTensor_apply]
    exact h.inner_curvatureTensor_horizontal_vertical_self_of_eventually_oneillT_eq_zero hT
      (h.horizontalLift_mem_orthogonal_ker x (b i)) (c a).property
  have hmixed' (i) (a : κ) : (leviCivitaConnection I M).riemannCurvatureTensor x
      (c a) (h.horizontalLift x (b i)) (h.horizontalLift x (b i)) (c a) =
      ‖h.oneillA x (h.horizontalLift x (b i)) (c a)‖ ^ 2 := by
    rw [← hmixed, IsMetricCompatible.riemannCurvatureTensor_swap_pairs _
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)]
  have hA := h.sum_sum_norm_oneillA_horizontalLift_vertical b c
  have hA' : ∑ a, ∑ i, ‖h.oneillA x (h.horizontalLift x (b i)) (c a)‖ ^ 2 =
      h.oneillANormSq x := by
    rw [Finset.sum_comm]
    exact hA
  have hhor := h.scalarCurvature_eq_sum_horizontalLift b
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ ‖h.oneillA x (h.horizontalLift x (b i)) (h.horizontalLift x (b j))‖ ^ 2),
    ← h.oneillANormSq_eq_sum x b] at hhor
  rw [(leviCivitaConnection I M).scalarCurvature_eq_sum_riemannCurvatureTensor x
    (h.horizontalVerticalBasis x b c)]
  simp only [Fintype.sum_sum_type, horizontalVerticalBasis_inl, horizontalVerticalBasis_inr,
    Finset.sum_add_distrib, hmixed, hmixed']
  linarith

end Scalar

end TauCeti.IsRiemannianSubmersion
