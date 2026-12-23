/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.ExteriorSquare
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Bracket
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Trace
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sharp product and the operator form of the curvature reaction

Let $`V` be a finite-dimensional real inner product space. Identify $`\Lambda^2 V` with the
orthogonal Lie algebra $`\operatorname{so}(V)` as in {name}`TauCeti.bivectorAd`, whose bracket is
the linear map $`\operatorname{ad} : \Lambda^2 (\Lambda^2 V) \to \Lambda^2 V`. For two endomorphisms
$`R, S` of $`\Lambda^2 V`, Böhm and Wilking define the _sharp product_

$`R \# S = \operatorname{ad} \circ (R \wedge S) \circ \operatorname{ad}^*`,

where $`R \wedge S`, that is {name}`exteriorPower.symmMap₂` applied to $`R` and $`S`, acts on
$`\Lambda^2 (\Lambda^2 V)` by
$`(R \wedge S)(X \wedge Y) = \frac{1}{2} (R X \wedge S Y + S X \wedge R Y)`; this is
{forward}`TauCeti.bivectorSharp` applied to $`R` and $`S`, and
$`R^\# = R \# R = \operatorname{ad} \circ \Lambda^2 R \circ \operatorname{ad}^*`. Through the
adjoint formula $`\operatorname{ad}^* (u \wedge v) = \sum_p (u \wedge e_p) \wedge (v \wedge e_p)`
the sharp product becomes a contraction over an orthonormal basis $`(e_p)`
({forward}`TauCeti.inner_bivectorSharp_self_ιMulti`, polarized in
{forward}`TauCeti.inner_bivectorSharp_ιMulti`):

$`\langle R^\# (u \wedge v), z \wedge w \rangle = \sum_p \sum_q \left(\langle R (u \wedge e_p), z \wedge e_q \rangle \langle R (v \wedge e_p), w \wedge e_q \rangle - \langle R (u \wedge e_p), w \wedge e_q \rangle \langle R (v \wedge e_p), z \wedge e_q \rangle\right)`.

For the bivector operator $`R = \operatorname{curvatureEndomorphism}(r)` of a bivector-symmetric
four-tensor $`r` (in particular of an algebraic curvature tensor) these are exactly the last two
sums of the reaction tensor $`Q(r)` of the Ricci-flow curvature equation, while its first sum is the
square of $`R`. This gives the operator form of the reaction term
({forward}`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`),

$`\operatorname{curvatureEndomorphism}(Q(r)) = 2 (R^2 + R^\#)`,

and its polarization $`\operatorname{curvatureEndomorphism}(Q(r, s)) = R S + S R + 2 R \# S`. On the
identity curvature operator $`I`, the curvature operator of the unit sphere, this pins the
normalization $`I^\# = (n - 2) I` ({forward}`TauCeti.bivectorSharp_id_id`).

## Main definitions

* {forward}`TauCeti.bivectorSharp`: the sharp product
  $`R \# S = \operatorname{ad} \circ (R \wedge S) \circ \operatorname{ad}^*`.

## Main results

* {forward}`TauCeti.inner_bivectorSharp_ιMulti` and
  {forward}`TauCeti.inner_bivectorSharp_self_ιMulti`: the sharp product as a contraction in an
  orthonormal basis.
* {forward}`TauCeti.FourTensor.IsBivectorSymmetric.inner_curvatureEndomorphism_mul_ιMulti`: the
  product of two bivector operators in coordinates.
* {forward}`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionBilinear` and
  {forward}`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`:
  $`Q(r, s) = R S + S R + 2 R \# S` and $`Q(r) = 2 (R^2 + R^\#)` on the operator side.
* {forward}`TauCeti.bivectorSharp_id_id`: $`I^\# = (n - 2) I`.

## References

* R. S. Hamilton, _Four-manifolds with positive curvature operator_, J. Differential Geom. 24
  (1986), 153–179, Section 2.
* C. Böhm and B. Wilking, _Manifolds with positive curvature operators are space forms_,
  Ann. of Math. 167 (2008), 1079–1097, Section 2.
-/

public section

open exteriorPower
open scoped RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The *sharp product* of Böhm and Wilking,
$`R \# S = \operatorname{ad} \circ (R \wedge S) \circ \operatorname{ad}^*`, for endomorphisms
$`R, S` of $`\Lambda^2 V \cong \operatorname{so}(V)`. Here $`\operatorname{ad}` is the bracket of
$`\operatorname{so}(V)` and $`R \wedge S = \operatorname{symmMap_2}(R, S)`. Its diagonal $`R \# R`
is the operator $`R^\#` of the curvature reaction $`Q(R) = 2 (R^2 + R^\#)`. -/
def bivectorSharp :
    Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) →ₗ[ℝ] Module.End ℝ (⋀[ℝ]^2 V) :=
  symmMap₂.compr₂ (LinearMap.llcomp ℝ _ _ _ bivectorAd ∘ₗ
    LinearMap.lcomp ℝ _ (LinearMap.adjoint bivectorAd))

/-- $`R \# S = \operatorname{ad} \circ (R \wedge S) \circ \operatorname{ad}^*`. -/
theorem bivectorSharp_apply (R S : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R S = bivectorAd ∘ₗ symmMap₂ R S ∘ₗ LinearMap.adjoint bivectorAd :=
  (rfl)

/-- The sharp product is symmetric. -/
theorem bivectorSharp_comm (R S : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R S = bivectorSharp S R := by
  rw [bivectorSharp_apply, bivectorSharp_apply, symmMap₂_comm]

/-- $`R^\# = \operatorname{ad} \circ \Lambda^2 R \circ \operatorname{ad}^*`. -/
theorem bivectorSharp_self (R : Module.End ℝ (⋀[ℝ]^2 V)) :
    bivectorSharp R R = bivectorAd ∘ₗ map 2 R ∘ₗ LinearMap.adjoint bivectorAd := by
  rw [bivectorSharp_apply, symmMap₂_self]

/-- *$`R^\#` in an orthonormal basis.* For every orthonormal basis $`(e_p)` of {lean}`V`,
$`\langle R^\# (u \wedge v), z \wedge w \rangle = \sum_p \sum_q \left(\langle R (u \wedge e_p), z \wedge e_q \rangle \langle R (v \wedge e_p), w \wedge e_q \rangle - \langle R (u \wedge e_p), w \wedge e_q \rangle \langle R (v \wedge e_p), z \wedge e_q \rangle\right)`.
-/
theorem inner_bivectorSharp_self_ιMulti {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (R : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ⟪bivectorSharp R R (ιMulti ℝ 2 ![u, v]), ιMulti ℝ 2 ![z, w]⟫ =
      ∑ p, ∑ q,
        (⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫) := by
  rw [bivectorSharp_self, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.adjoint_inner_right, adjoint_bivectorAd_ιMulti b, adjoint_bivectorAd_ιMulti b,
    map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_apply_ιMulti_two, inner_ιMulti_two]

/-- *The sharp product in an orthonormal basis.* For every orthonormal basis $`(e_p)` of {lean}`V`,
$`\langle (R \# S)(u \wedge v), z \wedge w \rangle` is half the sum over $`p, q` of
$`\langle R (u \wedge e_p), z \wedge e_q \rangle \langle S (v \wedge e_p), w \wedge e_q \rangle - \langle R (u \wedge e_p), w \wedge e_q \rangle \langle S (v \wedge e_p), z \wedge e_q \rangle`
and of the same expression with {lean}`R` and {lean}`S` interchanged. -/
theorem inner_bivectorSharp_ιMulti {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (R S : Module.End ℝ (⋀[ℝ]^2 V)) (u v z w : V) :
    ⟪bivectorSharp R S (ιMulti ℝ 2 ![u, v]), ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 2 : ℝ) * ∑ p, ∑ q,
        (⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪S (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪R (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪S (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫ +
          ⟪S (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![z, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![w, b q]⟫ -
          ⟪S (ιMulti ℝ 2 ![u, b p]), ιMulti ℝ 2 ![w, b q]⟫ *
            ⟪R (ιMulti ℝ 2 ![v, b p]), ιMulti ℝ 2 ![z, b q]⟫) := by
  -- Polarize the diagonal formula.
  have hpol : bivectorSharp R S = (1 / 2 : ℝ) •
      (bivectorSharp (R + S) (R + S) - bivectorSharp R R - bivectorSharp S S) := by
    simp only [map_add, LinearMap.add_apply, bivectorSharp_comm S R]
    module
  rw [hpol, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, real_inner_smul_left,
    inner_sub_left, inner_sub_left, inner_bivectorSharp_self_ιMulti b,
    inner_bivectorSharp_self_ιMulti b, inner_bivectorSharp_self_ιMulti b, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [LinearMap.add_apply, inner_add_left]
  ring

namespace FourTensor

/-- *The product of two bivector operators in coordinates.* Let $`R` and $`S` be the bivector
operators of a bivector-symmetric four-tensor {lean}`r` and of a four-tensor {lean}`s` antisymmetric
in each pair. For every orthonormal basis $`(e_p)` of {lean}`V`,
$`\langle R (S (u \wedge v)), z \wedge w \rangle = \frac{1}{2} \sum_p \sum_q s(u, v, e_p, e_q) r(z, w, e_p, e_q)`.
-/
theorem IsBivectorSymmetric.inner_curvatureEndomorphism_mul_ιMulti {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {r s : FourTensor V} (hr : IsBivectorSymmetric r)
    (hs₁ : ∀ u v z w, s ![u, v, z, w] = -s ![v, u, z, w])
    (hs₂ : ∀ u v z w, s ![u, v, z, w] = -s ![u, v, w, z]) (u v z w : V) :
    ⟪(curvatureEndomorphism r * curvatureEndomorphism s) (ιMulti ℝ 2 ![u, v]),
        ιMulti ℝ 2 ![z, w]⟫ =
      (1 / 2 : ℝ) * ∑ p, ∑ q, s ![u, v, b p, b q] * r ![z, w, b p, b q] := by
  have h := b.sum_sum_inner_ιMulti_two_mul_inner_ιMulti_two
    (curvatureEndomorphism s (ιMulti ℝ 2 ![u, v])) (curvatureEndomorphism r (ιMulti ℝ 2 ![z, w]))
  simp only [inner_curvatureEndomorphism_ιMulti_of_antisymm hs₁ hs₂,
    hr.inner_curvatureEndomorphism_ιMulti] at h
  rw [mul_apply_eq_comp, hr.isSymmetric_curvatureEndomorphism, h]
  ring

/-- *The polarized reaction tensor on the operator side.* For bivector-symmetric four-tensors
{lean}`r` and {lean}`s` with bivector operators $`R` and $`S`, the bivector operator of $`Q(r, s)`
is $`R S + S R + 2 R \# S`. -/
theorem IsBivectorSymmetric.curvatureEndomorphism_reactionBilinear {r s : FourTensor V}
    (hr : IsBivectorSymmetric r) (hs : IsBivectorSymmetric s) :
    curvatureEndomorphism (FourTensor.reactionBilinear V r s) =
      curvatureEndomorphism r * curvatureEndomorphism s +
        curvatureEndomorphism s * curvatureEndomorphism r +
        (2 : ℝ) • bivectorSharp (curvatureEndomorphism r) (curvatureEndomorphism s) := by
  let b := stdOrthonormalBasis ℝ V
  refine linearMap_ext_inner_ιMulti_two fun u v z w ↦ ?_
  rw [(hr.reactionBilinear hs).inner_curvatureEndomorphism_ιMulti,
    reactionBilinear_apply_orthonormalBasis b, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.smul_apply, inner_add_left, inner_add_left, real_inner_smul_left,
    hr.inner_curvatureEndomorphism_mul_ιMulti b hs.antisymm_first hs.antisymm_last,
    hs.inner_curvatureEndomorphism_mul_ιMulti b hr.antisymm_first hr.antisymm_last,
    inner_bivectorSharp_ιMulti b]
  simp only [hr.inner_curvatureEndomorphism_ιMulti, hs.inner_curvatureEndomorphism_ιMulti,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- *The reaction tensor on the operator side*, $`Q(R) = 2 (R^2 + R^\#)`: for a bivector-symmetric
four-tensor {lean}`r`, in particular an algebraic curvature tensor, with bivector operator $`R`, the
bivector operator of the reaction tensor $`Q(r)` is $`2 (R^2 + R^\#)`. -/
theorem IsBivectorSymmetric.curvatureEndomorphism_reactionTensor {r : FourTensor V}
    (hr : IsBivectorSymmetric r) :
    curvatureEndomorphism (reactionTensor r) =
      (2 : ℝ) • (curvatureEndomorphism r * curvatureEndomorphism r +
        bivectorSharp (curvatureEndomorphism r) (curvatureEndomorphism r)) := by
  rw [← reactionBilinear_self, hr.curvatureEndomorphism_reactionBilinear hr]
  module

end FourTensor

/-- *The normalization $`I^\# = (n - 2) I`*: on the identity curvature operator $`I` of
$`\Lambda^2 V`, the curvature operator of the unit sphere, the sharp product is $`(n - 2) I` with
$`n = \dim V`. -/
@[simp] theorem bivectorSharp_id_id :
    bivectorSharp (LinearMap.id : Module.End ℝ (⋀[ℝ]^2 V)) LinearMap.id =
      ((Module.finrank ℝ V : ℝ) - 2) • LinearMap.id := by
  have h := (FourTensor.isAlgebraicCurvature_constantCurvature (V := V)).isBivectorSymmetric
    |>.curvatureEndomorphism_reactionTensor
  rw [FourTensor.reactionTensor_constantCurvature, map_smul,
    FourTensor.curvatureEndomorphism_constantCurvature, Module.End.mul_eq_comp,
    LinearMap.id_comp] at h
  linear_combination (norm := module) (-(2 : ℝ)⁻¹) • h

end TauCeti
