/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Flux.Hamiltonian
import TauCeti.Geometry.Manifold.Riemannian.Interval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The pullback of a form along the motion of a Hamiltonian diffeotopy

Let $`\sigma` be a two-form on a manifold $`M` and let $`\varphi_t`, $`t \in [0, 1]`, be a smooth
diffeotopy of $`M` through diffeomorphisms preserving $`\sigma`, with motion
$`\Phi (x, t) = \varphi_t x` on the cylinder $`M \times [0, 1]` and a Hamiltonian $`F` read along
the motion ({name}`TauCeti.Diffeotopy.HasHamiltonian`):
$`\sigma_{\varphi_t x}(\partial_t \varphi_t x, d\varphi_t v) = d(F_t)_x(v)`. This file computes the
whole pullback $`\Phi^* \sigma`. A tangent vector of the cylinder at $`(x, t)` is
$`u = (v, a \partial_t)`, a spatial vector $`v` plus a multiple of the unit time vector, and

$`(\Phi^* \sigma)(u, u') = \sigma(v, v') + a\, d(F_t)(v') - b\, d(F_t)(v)`

for $`u = (v, a \partial_t)` and $`u' = (v', b \partial_t)`
({forward}`TauCeti.Diffeotopy.HasHamiltonian.eval₂_mpullback_cylinderMap`). On two spatial vectors
this is $`\sigma`, because $`\varphi_t` preserves $`\sigma`; on $`\partial_t` and a spatial vector
it is the defining identity of the Hamiltonian; and
$`\sigma(\partial_t \varphi_t x, \partial_t \varphi_t x) = 0`. The right side is the value of
$`\operatorname{pr}^* \sigma - d(F\, dt)`, by the formula $`d(F\, dt) = dF \wedge dt`
({name}`TauCeti.mextDeriv_smulTimeForm_apply`), in which the time derivative of $`F` cancels: the
motion of a Hamiltonian diffeotopy changes $`\sigma` by the exact form $`-d(F\, dt)`. Reading the
motion along time reparametrizations, this is how the fibre forms of the mapping tori of isotopic
monodromies are compared.

## Main results

* {forward}`TauCeti.Diffeotopy.HasHamiltonian.eval₂_mpullback_cylinderMap`: the pullback of
  $`\sigma` along the motion, on two tangent vectors of the cylinder.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (Hamiltonian isotopies and the flux).
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

namespace Diffeotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {σ : SmoothForm J M ℝ 2} {Φ : Diffeotopy J ∞ M} {F : M × unitInterval → ℝ}

/-- *The pullback of {lean}`σ` along the motion of a Hamiltonian diffeotopy.* If every $`\varphi_t`
preserves {lean}`σ` and {lean}`F` is a Hamiltonian of $`\varphi_t`, read along the motion
$`\Phi (x, t) = \varphi_t x`, then on tangent vectors $`u = (v, a \partial_t)` and
$`u' = (v', b \partial_t)` of the cylinder at $`(x, t)`, where $`a` and $`b` are the time components
of {lean}`u` and {lean}`u'` read in $`\mathbb{R}`,

$`(\Phi^* \sigma)(u, u') = \sigma(v, v') + (a\, d(F_t)(v') - b\, d(F_t)(v))`. -/
theorem HasHamiltonian.eval₂_mpullback_cylinderMap (h : Φ.HasHamiltonian σ F)
    (hΦσ : ∀ t, Φ.timeSlice t ∈ SmoothForm.diffeomorphStabilizer σ) (p : M × unitInterval)
    (u u' : TangentSpace (J.prod (𝓡∂ 1)) p) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback Φ.cylinderMap Φ.contMDiff_cylinderMap σ) p u u' =
      SmoothBundleForm.eval₂ σ p.1 u.1 u'.1 +
        (mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 u.2 *
            mvfderiv (J.prod (𝓡∂ 1)) F p (u'.1, (0 : EuclideanSpace ℝ (Fin 1))) -
          mvfderiv (𝓡∂ 1) (Subtype.val : unitInterval → ℝ) p.2 u'.2 *
            mvfderiv (J.prod (𝓡∂ 1)) F p (u.1, (0 : EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨x, t⟩ := p
  rw [SmoothForm.eval₂_mpullback]
  set D := mfderiv (J.prod (𝓡∂ 1)) J Φ.cylinderMap (x, t)
  -- On two spatial vectors the pullback is `σ`, because `φ_t` preserves `σ`.
  have hss : ∀ v v' : E, SmoothBundleForm.eval₂ σ (Φ.cylinderMap (x, t))
      (D (v, (0 : EuclideanSpace ℝ (Fin 1)))) (D (v', (0 : EuclideanSpace ℝ (Fin 1)))) =
        SmoothBundleForm.eval₂ σ x v v' := fun v v' ↦ by
    rw [show D (v, (0 : EuclideanSpace ℝ (Fin 1))) = mfderiv J J (Φ.timeSlice t) x v from
        Φ.mfderiv_cylinderMap_inl (by simp) (x, t) v,
      show D (v', (0 : EuclideanSpace ℝ (Fin 1))) = mfderiv J J (Φ.timeSlice t) x v' from
        Φ.mfderiv_cylinderMap_inl (by simp) (x, t) v']
    exact (SmoothForm.eval₂_congr_basePoint σ (y := Φ.timeSlice t x)
      ((Φ.cylinderMap_apply (x, t)).trans (Φ.timeSlice_apply t x).symm) _ _).trans
      (SmoothForm.eval₂_mfderiv_of_mem_diffeomorphStabilizer (hΦσ t) x v v')
  -- On `∂ₜ` and a spatial vector it is the spatial derivative of `F`.
  have hts : ∀ v : E, SmoothBundleForm.eval₂ σ (Φ.cylinderMap (x, t))
      (D ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))) (D (v, (0 : EuclideanSpace ℝ (Fin 1)))) =
        mvfderiv (J.prod (𝓡∂ 1)) F (x, t) (v, (0 : EuclideanSpace ℝ (Fin 1))) := fun v ↦ by
    rw [SmoothBundleForm.eval₂_apply]
    exact (mpullback_apply_pair _ _ _ _ _).symm.trans (h.mpullback_cylinderMap_apply (x, t) v)
  have hst : ∀ v : E, SmoothBundleForm.eval₂ σ (Φ.cylinderMap (x, t))
      (D (v, (0 : EuclideanSpace ℝ (Fin 1)))) (D ((0 : E), (1 : TangentSpace (𝓡∂ 1) t))) =
        -mvfderiv (J.prod (𝓡∂ 1)) F (x, t) (v, (0 : EuclideanSpace ℝ (Fin 1))) := fun v ↦ by
    rw [SmoothBundleForm.eval₂_swap, hts]
  rw [D.apply_eq_apply_add_smul_apply_one_Icc u, D.apply_eq_apply_add_smul_apply_one_Icc u']
  simp only [SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
    SmoothBundleForm.eval₂_smul_left, SmoothBundleForm.eval₂_smul_right,
    SmoothBundleForm.eval₂_self, hss, hts, hst, smul_eq_mul, mul_zero]
  ring

end Diffeotopy

end TauCeti
