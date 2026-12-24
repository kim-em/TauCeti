/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Quotient.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The marked line through two points meets $`H \times \{p\} \times \{q\}` with sign $`+1`

A line of $`\mathbb{P}^n = \mathbb{P}(\mathbb{k}^{n+1})` with three marked points is given in
homogeneous coordinates by a linear map $`A : \mathbb{k}^2 \to \mathbb{k}^{n+1}`, marked at the
images of $`0 = [0 : 1]`, $`1 = [1 : 1]` and $`\infty = [1 : 0]`, and $`A` and its nonzero multiples
give the same marked line. Let $`H = \mathbb{P}(\ker \varphi)` be a hyperplane and $`p = [v]`,
$`q = [w]` two distinct points off $`H`. The marked line $`A_0`, that is {name}`TauCeti.markedLine`
of $`\varphi`, $`v` and $`w`, the line through $`p` and $`q` marked at its point $`h` on $`H`, is
the one marked line that the evaluation at the marked points sends to $`H \times \{p\} \times \{q\}`
({name}`TauCeti.existsUnique_markedLine`), and there the evaluation is transverse to
$`H \times \{p\} \times \{q\}` ({name}`TauCeti.range_markedPointsMFDeriv_markedLine_sup_eq_top`),
the variations sent into its tangent space being the multiples of $`A_0`
({name}`TauCeti.comap_markedPointsMFDeriv_markedLine`).

This file computes the local sign of that intersection at the level of tangent spaces. Variations of
$`A_0` modulo the rescalings $`\mathbb{k} \cdot A_0` model the tangent space of the space of marked
lines at $`[A_0]`. The normal space of $`H \times \{p\} \times \{q\}` at the image point is
$`(T_h \mathbb{P}^n / T_h H) \times T_p \mathbb{P}^n \times T_q \mathbb{P}^n`, where $`T_h H` is the
image of $`\ker \varphi` under the derivative of the projection at the marked point $`0`, as in
{module}`TauCeti.Geometry.Manifold.Projectivization.MarkedLine`. By transversality the derivative of
the evaluation induces an isomorphism between the two ({forward}`TauCeti.markedLineNormalEquiv`,
built from the general {name}`LinearMap.quotientComapEquivOfSupEqTop`).

Over $`\mathbb{C}` this isomorphism is complex-linear, so it carries the canonical orientation of
the tangent space of marked lines to the canonical orientation of the normal space
({name}`LinearEquiv.map_complexOrientation`), which is the ordered product of the canonical
orientations of the three factors ({name}`TauCeti.prod_complexOrientation`): the complex
orientations of the normal spaces of $`H`, $`\{p\}` and $`\{q\}`. The intersection point therefore
counts with sign $`+1` for complex orientations
({forward}`TauCeti.map_complexOrientation_markedLineNormalEquiv`). This is the local contribution to
the count of lines through two points meeting a hyperplane, the three-point invariant
$`\langle x, x^n, x^n\rangle_L = 1` of the hyperplane class $`x` in the class $`L` of a line.

The same holds for the evaluation {name}`TauCeti.markedLineEval` as a map of manifolds, defined on
the open subset {name}`TauCeti.markedLineSpace` of $`\mathbb{P}^{2n+1}`. By the transversality of
{module}`TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation`, its derivative at
$`[A_0]`, followed by the projection onto the normal space of $`H \times \{p\} \times \{q\}`, is an
isomorphism from the tangent space of $`\mathbb{P}^{2n+1}` at $`[A_0]`
({forward}`TauCeti.markedLineEvalNormalEquiv`). Along the derivative of the projection
$`\mathbb{k}^{2n+2} \setminus 0 \to \mathbb{P}^{2n+1}` it is the isomorphism of homogeneous
coordinates above ({forward}`TauCeti.markedLineEvalNormalEquiv_mfderivMk`). Over $`\mathbb{C}` it
carries the canonical orientation of the complex manifold $`\mathbb{C}\mathbb{P}^{2n+1}` at $`[A_0]`
to the product of the complex orientations of the normal factors
({forward}`TauCeti.map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv`): for the
complex orientations of the manifolds $`\mathbb{C}\mathbb{P}^{2n+1}` and $`\mathbb{C}\mathbb{P}^n`,
the evaluation meets $`H \times \{p\} \times \{q\}` at $`[A_0]` with sign $`+1`.

## Main definitions

* {forward}`TauCeti.markedLineNormalEquiv`: the isomorphism, induced by the derivative of the
  evaluation, from variations of the marked line modulo rescaling onto the normal space of
  $`H \times \{p\} \times \{q\}`.
* {forward}`TauCeti.markedLineEvalNormalEquiv`: the isomorphism, induced by the derivative of the
  evaluation on $`\mathbb{P}^{2n+1}`, from the tangent space at the marked line onto the same normal
  space.

## Main results

* {forward}`TauCeti.map_complexOrientation_markedLineNormalEquiv`: over $`\mathbb{C}`, the
  isomorphism carries the canonical orientation of its source to the product of the complex
  orientations of the normal spaces of $`H`, $`\{p\}` and $`\{q\}`, so the intersection has sign
  $`+1`.
* {forward}`TauCeti.markedLineEvalNormalEquiv_mfderivMk`: the two isomorphisms agree along the
  derivative of the projection.
* {forward}`TauCeti.map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv`: over
  $`\mathbb{C}`, the normal derivative on $`\mathbb{C}\mathbb{P}^{2n+1}` carries its canonical
  orientation at the marked line to the product of the complex orientations of the normal factors.

## References

* W. Fulton and R. Pandharipande, _Notes on stable maps and quantum cohomology_,
  arXiv:alg-geom/9608011, §10, for the count of lines through two points meeting a hyperplane in
  the quantum cohomology of $`\mathbb{P}^n`.
-/

public section

open scoped Manifold

namespace TauCeti

open Module Projectivization Submodule
open scoped LinearAlgebra.Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
variable {φ : Dual 𝕜 (Fin (n + 1) → 𝕜)} {v w : Fin (n + 1) → 𝕜}

/-- *The normal derivative of the evaluation of marked lines.* At the line through $`[v]` and $`[w]`
marked at its point $`h = [u]` on $`\ker \varphi`, for {lean}`v` and {lean}`w` linearly independent
and off $`\ker \varphi`, the derivative of the evaluation at the marked points induces an
isomorphism from the variations of the marked line modulo its rescalings onto the normal space
$`(T_h \mathbb{P}^n / T_h \mathbb{P}(\ker \varphi)) \times T_v \mathbb{P}^n \times T_w \mathbb{P}^n`
of $`\mathbb{P}(\ker \varphi) \times \{[v]\} \times \{[w]\}`
({forward}`TauCeti.markedLineNormalEquiv_mk`). Here $`T_h \mathbb{P}(\ker \varphi)` is taken to be
the image of $`\ker \varphi` under the derivative of the projection at $`u`. -/
noncomputable def markedLineNormalEquiv (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) :
    (((Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) ⧸ (𝕜 ∙ markedLine φ v w)) ≃ₗ[𝕜]
      ((Fin n → 𝕜) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap) ×
        (Fin n → 𝕜) × (Fin n → 𝕜) :=
  (quotEquivOfEq _ _ (comap_markedPointsMFDeriv_markedLine hvw hv hw).symm).trans <|
    (LinearMap.quotientComapEquivOfSupEqTop _ _
      (range_markedPointsMFDeriv_markedLine_sup_eq_top hvw hv hw)).trans <|
      (quotientProdEquiv _ ⊥).trans <| .prodCongr (.refl 𝕜 _) (quotEquivOfEqBot ⊥ rfl)

/-- The normal derivative of the evaluation sends the class of a variation {lean}`A` to the class of
the derivative of the projection at the marked point $`0` along $`A[0 : 1]`, and to the derivatives
of the projection at the marked points $`1` and $`\infty` along $`A[1 : 1]` and $`A[1 : 0]`. -/
@[simp]
theorem markedLineNormalEquiv_mk (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (A : (Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) :
    markedLineNormalEquiv hvw hv hw (Submodule.Quotient.mk A) =
      (Submodule.Quotient.mk (mfderivMk (markedLine φ v w (Pi.single 1 1)) (A (Pi.single 1 1))),
        mfderivMk (markedLine φ v w 1) (A 1),
        mfderivMk (markedLine φ v w (Pi.single 0 1)) (A (Pi.single 0 1))) := by
  simp [markedLineNormalEquiv]

/-- *The marked line through two points meets $`H \times \{p\} \times \{q\}` with sign $`+1`.* At
the line through $`[v]` and $`[w]` marked at its point on the hyperplane $`\mathbb{P}(\ker \varphi)`
of $`\mathbb{C}\mathbb{P}^n`, the isomorphism induced by the derivative of the evaluation, from
variations of the marked line modulo rescaling onto the normal space of
$`\mathbb{P}(\ker \varphi) \times \{[v]\} \times \{[w]\}`, carries the canonical orientation of its
source to the ordered product of the canonical orientations of the three normal factors
$`T_h \mathbb{P}^n / T_h \mathbb{P}(\ker \varphi)`, $`T_v \mathbb{P}^n` and $`T_w \mathbb{P}^n`,
with no sign. -/
theorem map_complexOrientation_markedLineNormalEquiv {φ : Dual ℂ (Fin (n + 1) → ℂ)}
    {v w : Fin (n + 1) → ℂ} (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    Orientation.map _ ((markedLineNormalEquiv hvw hv hw).restrictScalars ℝ)
        (complexOrientation _) =
      Orientation.reindex ℝ _
        (finCongr (by rw [(markedLineNormalEquiv hvw hv hw).finrank_eq, finrank_prod,
          finrank_prod]; ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin n → ℂ)).prod (complexOrientation (Fin n → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) :=
  (markedLineNormalEquiv hvw hv hw).map_complexOrientation_eq_prod_prod

/-! ### The normal derivative of the evaluation on projective space -/

variable {v₀ : Fin (2 * n + 1 + 1) → 𝕜}

/-- *The normal derivative of the evaluation of marked lines on $`\mathbb{P}^{2n+1}`.* At the point
$`[v_0]` of the space of marked lines whose linear map is the line through $`[v]` and $`[w]` marked
at its point $`h = [u]` on $`\mathbb{P}(\ker \varphi)`, for {lean}`v` and {lean}`w` linearly
independent and off $`\ker \varphi`, the derivative of the evaluation {name}`TauCeti.markedLineEval`
at $`[v_0]`, followed by the projection onto the normal space
$`(T_h \mathbb{P}^n / T_h \mathbb{P}(\ker \varphi)) \times T_v \mathbb{P}^n \times T_w \mathbb{P}^n`
of $`\mathbb{P}(\ker \varphi) \times \{[v]\} \times \{[w]\}`, is an isomorphism from the tangent
space $`\mathbb{k}^{2n+1}` of $`\mathbb{P}^{2n+1}` at $`[v_0]`
({forward}`TauCeti.markedLineEvalNormalEquiv_apply`). Here $`T_h \mathbb{P}(\ker \varphi)` is the
image of $`\ker \varphi` under the derivative of the projection at $`u`. -/
noncomputable def markedLineEvalNormalEquiv (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0) (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w) :
    (Fin (2 * n + 1) → 𝕜) ≃ₗ[𝕜]
      ((Fin n → 𝕜) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap) ×
        (Fin n → 𝕜) × (Fin n → 𝕜) :=
  -- The tangent spaces of `ℙ²ⁿ⁺¹` and of `ℙⁿ × ℙⁿ × ℙⁿ` are their model spaces, so the derivative
  -- of the evaluation is read as a linear map between the model spaces. The kernel is elaborated
  -- last (`by exact`), so that it is stated on the model spaces too.
  (quotEquivOfEqBot _
    (by exact comap_mfderiv_markedLineEval_eq_bot hvw hv hw hv₀ h₀)).symm.trans <|
    (LinearMap.quotientComapEquivOfSupEqTop
      (ContinuousLinearMap.toLinearMap (R := 𝕜) (S := 𝕜) (M := Fin (2 * n + 1) → 𝕜)
        (M₂ := (Fin n → 𝕜) × (Fin n → 𝕜) × (Fin n → 𝕜))
        (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
          (𝓘(𝕜, Fin n → 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) (markedLineEval 𝕜 n)
          (mk 𝕜 v₀ hv₀))) _
      (range_mfderiv_markedLineEval_sup_eq_top hvw hv hw hv₀ h₀)).trans <|
      (quotientProdEquiv _ ⊥).trans <| .prodCongr (.refl 𝕜 _) (quotEquivOfEqBot ⊥ rfl)

/-- The normal derivative of the evaluation sends a tangent vector {lean}`X` at $`[v_0]` to the
class of the first component of the derivative of the evaluation along {lean}`X`, and to its other
two components. -/
@[simp]
theorem markedLineEvalNormalEquiv_apply (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0) (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w)
    (X : Fin (2 * n + 1) → 𝕜) :
    markedLineEvalNormalEquiv hvw hv hw hv₀ h₀ X =
      (Submodule.Quotient.mk (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (𝓘(𝕜, Fin n → 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) (markedLineEval 𝕜 n)
        (mk 𝕜 v₀ hv₀) X).1,
        (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (𝓘(𝕜, Fin n → 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) (markedLineEval 𝕜 n)
        (mk 𝕜 v₀ hv₀) X).2) := by
  simp only [markedLineEvalNormalEquiv, LinearEquiv.trans_apply]
  -- `erw`: the tangent spaces of the derivative are its model spaces only up to unfolding.
  erw [quotEquivOfEqBot_symm_apply, LinearMap.quotientComapEquivOfSupEqTop_mk,
    quotientProdEquiv_apply_mk, ContinuousLinearMap.coe_coe]
  simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, quotEquivOfEqBot_apply_mk]

/-- *The two normal derivatives agree.* Along the derivative of the projection
$`\mathbb{k}^{2n+2} \setminus 0 \to \mathbb{P}^{2n+1}` at {lean}`v₀`, the normal derivative of the
evaluation on $`\mathbb{P}^{2n+1}` is the normal derivative {name}`TauCeti.markedLineNormalEquiv` of
the evaluation in homogeneous coordinates, applied to the class of the linear map with the same
coordinates. -/
theorem markedLineEvalNormalEquiv_mfderivMk (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0) (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w)
    (u : Fin (2 * n + 1 + 1) → 𝕜) :
    markedLineEvalNormalEquiv hvw hv hw hv₀ h₀ (mfderivMk v₀ u) =
      markedLineNormalEquiv hvw hv hw (Submodule.Quotient.mk (markedLineCoords 𝕜 n u)) := by
  have h := mfderiv_markedLineEval_mfderivMk hv₀
    (mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀) u
  rw [markedPointsMFDeriv_apply, h₀] at h
  rw [markedLineEvalNormalEquiv_apply, markedLineNormalEquiv_mk, h]

/-- *On $`\mathbb{C}\mathbb{P}^{2n+1}`, the marked line through two points meets
$`H \times \{p\} \times \{q\}` with sign $`+1`.* At the line through $`[v]` and $`[w]` marked at its
point on the hyperplane $`\mathbb{P}(\ker \varphi)` of $`\mathbb{C}\mathbb{P}^n`, the normal
derivative of the evaluation on $`\mathbb{C}\mathbb{P}^{2n+1}` carries the canonical orientation of
the complex manifold $`\mathbb{C}\mathbb{P}^{2n+1}` at that point to the ordered product of the
canonical orientations of the three normal factors
$`T_h \mathbb{C}\mathbb{P}^n / T_h \mathbb{P}(\ker \varphi)`, $`T_{[v]} \mathbb{C}\mathbb{P}^n` and
$`T_{[w]} \mathbb{C}\mathbb{P}^n`, with no sign. The last two are the canonical orientations of
$`\mathbb{C}\mathbb{P}^n` at $`[v]` and $`[w]`
({name}`TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation`). -/
theorem map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv
    {φ : Dual ℂ (Fin (n + 1) → ℂ)} {v w : Fin (n + 1) → ℂ} {v₀ : Fin (2 * n + 1 + 1) → ℂ}
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ n v₀ = markedLine φ v w) :
    Orientation.map _ ((markedLineEvalNormalEquiv hvw hv hw hv₀ h₀).restrictScalars ℝ)
        ((complexManifoldOrientation (Fin (2 * n + 1) → ℂ)
          (ℙ ℂ (Fin (2 * n + 1 + 1) → ℂ))).orientationAt (mk ℂ v₀ hv₀)) =
      Orientation.reindex ℝ _
        (finCongr (by rw [(markedLineEvalNormalEquiv hvw hv hw hv₀ h₀).finrank_eq, finrank_prod,
          finrank_prod]; ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin n → ℂ)).prod (complexOrientation (Fin n → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation]
  exact (markedLineEvalNormalEquiv hvw hv hw hv₀ h₀).map_complexOrientation_eq_prod_prod

end TauCeti
