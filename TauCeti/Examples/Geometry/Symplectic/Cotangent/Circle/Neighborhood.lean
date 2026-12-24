/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.ActionAngle.Polar
public import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.LinearAlgebra.Determinant.Cons
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: the Lagrangian neighbourhood of the unit circle in the plane

The unit circle is a compact Lagrangian submanifold of the plane $`\mathbb{C} = \mathbb{R}^2` with
its area form $`dx \land dy = \operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}`
({name}`TauCeti.imInnerSymplecticForm`), so by Weinstein's Lagrangian neighbourhood theorem
({name (scope := "TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Neighborhood")}`TauCeti.SmoothTwoForm.IsSymplectic.exists_diffeomorph_opens_cotangent_of_isLagrangianEmbedding`)
a neighbourhood of it is symplectomorphic to a neighbourhood of the zero section of the cotangent
bundle of the circle $`S^1 = \operatorname{Fin}(1) \to \mathbb{R} / 2\pi\mathbb{Z}`, with its
canonical form $`d\theta \land dI`. This file writes such a symplectomorphism down, in the shape of
that theorem, and shows that the naive chart agreeing with it along the circle is not one.
Unqualified names below are in the namespace TauCeti.Examples.CotangentCircleNeighborhood.

Both charts are the covector fields $`\Phi_h : q \mapsto h(\|q\|) \, d\theta` over the polar angle
of $`q` ({name}`TauCeti.CotangentBundle.polarCovector`), which in polar coordinates are
$`(r, \theta) \mapsto (\theta, I = h(r))` and pull $`d\theta \land dI` back to
$`-(h'(r) / r) dx \land dy`.

* *The chart $`I = (1 - r^2) / 2` is a symplectomorphism.* It restricts to a diffeomorphism from the
  punctured plane onto the half-cylinder $`\{I < 1 / 2\}` of $`T\cdot S^1`, which pulls
  $`d\theta \land dI` back to $`dx \land dy` and sends each point $`e^{i\theta}` of the unit circle
  to the zero covector at $`\theta`
  ({forward (full := TauCeti.Examples.CotangentCircleNeighborhood.exists_diffeomorph_opens_cotangent_unitCircle)}`exists_diffeomorph_opens_cotangent_unitCircle`):
  in polar coordinates,
  $`d\theta \land dI = d\theta \land (-r \, dr) = r \, dr \land d\theta = dx \land dy`.
* *The chart $`I = 1 - r` is not.* It also sends the unit circle to the zero section, but it pulls
  $`d\theta \land dI` back to $`(1 / r) dx \land dy`
  ({name}`TauCeti.CotangentBundle.eval₂_symplecticForm_mfderiv_polarCovector_one_sub`), so it is
  symplectic at no point off the circle
  ({forward (full := TauCeti.Examples.CotangentCircleNeighborhood.exists_eval₂_mfderiv_polarCovector_one_sub_ne)}`exists_eval₂_mfderiv_polarCovector_one_sub_ne`).
  A chart sending the Lagrangian circle to the zero section need not be symplectic: the forms must
  also be matched off the submanifold, which is the work done by the Moser argument in Weinstein's
  theorem.

## Main results

* {forward (full := TauCeti.Examples.CotangentCircleNeighborhood.exists_diffeomorph_opens_cotangent_unitCircle)}`exists_diffeomorph_opens_cotangent_unitCircle`:
  the chart $`I = (1 - r^2) / 2` is a symplectomorphism from the punctured plane onto
  $`\{I < 1 / 2\}`, sending the unit circle to the zero section.
* {forward (full := TauCeti.Examples.CotangentCircleNeighborhood.exists_eval₂_mfderiv_polarCovector_one_sub_ne)}`exists_eval₂_mfderiv_polarCovector_one_sub_ne`:
  the chart $`I = 1 - r` is symplectic at no point off the unit circle.

## References

* A. Weinstein, _Symplectic manifolds and their Lagrangian submanifolds_, Advances in
  Mathematics 6 (1971), 329–346.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Theorems 8.4 and 9.3.
-/

public section

noncomputable section

open Bundle Real TopologicalSpace TauCeti.CotangentBundle
open scoped Manifold ContDiff

namespace TauCeti.Examples.CotangentCircleNeighborhood

local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- *The Lagrangian neighbourhood of the unit circle.* The punctured plane
$`\mathbb{C} \setminus \{0\}`, with the area form $`dx \land dy`, is symplectomorphic to the
half-cylinder $`\{I < 1 / 2\}` of the cotangent bundle of
$`S^1 = \operatorname{Fin}(1) \to \mathbb{R} / 2\pi\mathbb{Z}`, with its canonical form
$`d\theta \land dI`, by the chart $`(r, \theta) \mapsto (\theta, I = (1 - r^2) / 2)`
({name}`TauCeti.CotangentBundle.polarCovector`). It sends each point $`e^{i\theta}` of the unit
circle to the zero covector at $`\theta`. -/
theorem exists_diffeomorph_opens_cotangent_unitCircle :
    ∃ (U : Opens ℂ)
      (W : Opens (CotangentBundle (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
        (Fin 1 → AddCircle (2 * π))))
      (φ : U ≃ₘ⟮𝓘(ℝ, ℂ), (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)⟯ W),
      (U : Set ℂ) = {0}ᶜ ∧ (W : Set _) = {z | torusActions (2 * π) z (0 : Fin 1) < 1 / 2} ∧
      (∀ x : U, (φ x : CotangentBundle _ _) =
        polarCovector Complex.orthonormalBasisOneI (fun r ↦ (1 - r ^ 2) / 2) x) ∧
      (∀ θ : Fin 1 → AddCircle (2 * π), ∃ h : (AddCircle.toCircle (θ 0) : ℂ) ∈ U,
        (φ ⟨_, h⟩ : CotangentBundle _ _) =
          zeroSection ((Fin 1 → ℝ) →L[ℝ] ℝ)
            (fun y : Fin 1 → AddCircle (2 * π) ↦
              TangentSpace (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) y →L[ℝ] ℝ) θ) ∧
      SmoothForm.mpullback φ φ.contMDiff
          (SmoothForm.mpullback (Subtype.val : W → CotangentBundle _ _) contMDiff_subtypeVal
            (symplecticForm (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ))
              (Fin 1 → AddCircle (2 * π)))) =
        SmoothForm.mpullback (Subtype.val : U → ℂ) contMDiff_subtypeVal
          (imInnerSymplecticForm ℂ).constSmooth := by
  set b := Complex.orthonormalBasisOneI
  set Φ₀ := polarCovector b fun r ↦ (1 - r ^ 2) / 2
  have hΦ₀ : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) ((ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
      𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)) ∞ Φ₀ {0}ᶜ := fun q ↦
    isLocalDiffeomorphAt_polarCovector_one_sub_sq_div_two b q.property
  let Φ := hΦ₀.partialDiffeomorphOfInjOn isOpen_compl_singleton
    (injOn_polarCovector_one_sub_sq_div_two b)
  have hsrc : Φ.source = {0}ᶜ := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _
  have htgt : Φ.target = Φ₀ '' {0}ᶜ := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _
  -- `ψ` is the chart `(r, θ) ↦ (θ, (1 - r²) / 2)`, from the punctured plane onto its image.
  let ψ := Φ.toDiffeomorphSourceTarget
  have hψ (x) : (ψ x : CotangentBundle _ _) = Φ₀ x := by
    rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe,
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
  refine ⟨_, _, ψ, hsrc, htgt.trans (polarCovector_one_sub_sq_div_two_image_compl_zero b), hψ,
    fun θ ↦ ?_, ?_⟩
  · -- The point `e^{it}` of the unit circle is `1 • e_r(t)` in polar coordinates.
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (θ 0)
    have hθ : θ = fun _ ↦ (t : AddCircle (2 * π)) := funext fun i ↦ by
      rw [Subsingleton.elim i 0, ← ht]
    have hx : (AddCircle.toCircle (θ 0) : ℂ) = polarRadialUnit (b 0) (b 1) t := by
      rw [← ht]
      simp [b, AddCircle.toCircle_apply_mk, Circle.coe_exp, polarRadialUnit_apply,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h0 : (AddCircle.toCircle (θ 0) : ℂ) ∈ Φ.source := by
      rw [hsrc]
      exact Circle.coe_ne_zero _
    refine ⟨h0, ?_⟩
    -- It has norm `1`, so it goes to the zero covector over its polar angle, which is `t`.
    rw [hψ, Subtype.coe_mk, hx, hθ]
    simpa using polarCovector_smul_polarRadialUnit_eq_zeroSection b one_pos (by norm_num) t
  · refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    have hcomp : Subtype.val ∘ ψ = Φ₀ ∘ Subtype.val := funext hψ
    have hx0 : (x : ℂ) ≠ 0 := (Set.ext_iff.1 hsrc _).1 x.property
    -- The pullback through `ψ` is the pullback through `Φ₀` restricted to the punctured plane.
    rw [SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_congr _ (hcomp ▸ contMDiff_subtypeVal.comp ψ.contMDiff) hcomp,
      SmoothTwoForm.eval₂_mpullback_comp_subtype_val, SmoothTwoForm.eval₂_mpullback_subtype_val]
    exact (eval₂_symplecticForm_mfderiv_polarCovector_one_sub_sq_div_two b hx0 u v).trans
      ((det_orthonormalBasisOneI_eq_imInnerSymplecticForm u v).trans
        (SymplecticForm.fromTangentSpace_constSmooth_apply _ _ u v).symm)

/-- *The chart $`I = 1 - r` is not symplectic off the unit circle.* At every point {lean}`q` of the
punctured plane with $`\|q\| \ne 1`, the chart $`(r, \theta) \mapsto (\theta, I = 1 - r)` does not
pull $`d\theta \land dI` back to the area form $`dx \land dy`, although like the chart
$`I = (1 - r^2) / 2` of {name}`exists_diffeomorph_opens_cotangent_unitCircle` it sends the unit
circle to the zero section ({name}`TauCeti.CotangentBundle.polarCovector_eq_zeroSection_iff`). -/
theorem exists_eval₂_mfderiv_polarCovector_one_sub_ne {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin 2) ℝ V) {q : V} (hq : q ≠ 0)
    (h1 : ‖q‖ ≠ 1) :
    ∃ u v : TangentSpace 𝓘(ℝ, V) q,
      SmoothBundleForm.eval₂
          (symplecticForm (ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)) (Fin 1 → AddCircle (2 * π)))
          (polarCovector b (fun r ↦ 1 - r) q)
          (mfderiv 𝓘(ℝ, V) ((ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
            𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)) (polarCovector b fun r ↦ 1 - r) q u)
          (mfderiv 𝓘(ℝ, V) ((ModelWithCorners.pi fun _ : Fin 1 ↦ 𝓘(ℝ)).prod
            𝓘(ℝ, (Fin 1 → ℝ) →L[ℝ] ℝ)) (polarCovector b fun r ↦ 1 - r) q v) ≠
        b.toBasis.det ![u, v] := by
  -- On the basis vectors `b₀, b₁`, of area `1`, the pullback is `1 / ‖q‖`.
  have hdet : b.toBasis.det ![b 0, b 1] = 1 := by
    simpa using b.toBasis.det_vecCons_fin_two_self
  refine ⟨b 0, b 1, fun h ↦ h1 ?_⟩
  have h' := (eval₂_symplecticForm_mfderiv_polarCovector_one_sub b hq (b 0) (b 1)).symm.trans h
  rw [hdet, mul_one] at h'
  exact inv_eq_one.1 h'

end TauCeti.Examples.CotangentCircleNeighborhood
