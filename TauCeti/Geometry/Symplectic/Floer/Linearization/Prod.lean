/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Prod.Hamiltonian
import Mathlib.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator of split Floer data

Let $`(V_1, \omega_1)` and $`(V_2, \omega_2)` be finite-dimensional symplectic inner product spaces,
and let $`(J_1, K_{s,1}, K_{t,1})` and $`(J_2, K_{s,2}, K_{t,2})` be Floer data on them, with maps
$`u_1 : \mathbb{R} \times \mathbb{R} \to V_1` and $`u_2 : \mathbb{R} \times \mathbb{R} \to V_2`. On
the Euclidean direct sum {forward_lean}`WithLp 2 (V₁ × V₂)` with the direct-sum form
$`\omega_1 \oplus \omega_2` ({name}`TauCeti.SymplecticForm.prodL2`), the _split_ Floer data are the
block-sum structures $`J(z, p) = J_1(z, p_1) \oplus J_2(z, p_2)` and the split Hamiltonians
$`K(z, p) = K_1(z, p_1) + K_2(z, p_2)`, along the map $`u = (u_1, u_2)`. This file proves that the
zeroth-order part of the linearized Floer operator of split data is the block sum of the
zeroth-order parts of the two factors
({forward}`TauCeti.SymplecticForm.floerLinearizationCoeff_prodL2`), at a point where the data and
the maps are regular enough for every derivative in it to be the derivative of the factors. So the
linearized Floer operator of split data is the direct sum of the linearized operators of the
factors.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, Section 3.1, on the linearized operator, and Appendix C.1, on the
  direct-sum property of the index of real Cauchy–Riemann operators.
-/

public section

open Filter Topology

namespace TauCeti.SymplecticForm

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]

/-- *The zeroth-order part of the linearized Floer operator of split data is the block sum.* For the
direct-sum form $`\omega_1 \oplus \omega_2` on {lean}`WithLp 2 (V₁ × V₂)`, the block-sum structures
$`J_1 \oplus J_2`, the split Hamiltonians $`K_1 + K_2` and the map $`u = (u_1, u_2)`, the
zeroth-order part of the linearized Floer operator at {lean}`z` is the block sum of those of the two
factors, when at {lean}`z` the maps $`u_i` and the structures $`J_i(z, \cdot)` at $`u_i(z)` are
differentiable and the Hamiltonians $`K_{s,i}(z, \cdot)`, $`K_{t,i}(z, \cdot)` are $`C^2` near
$`u_i(z)`. -/
theorem floerLinearizationCoeff_prodL2 (ω₁ : SymplecticForm V₁) (ω₂ : SymplecticForm V₂)
    {J₁ : ℝ × ℝ → V₁ → V₁ →L[ℝ] V₁} {J₂ : ℝ × ℝ → V₂ → V₂ →L[ℝ] V₂}
    {Ks₁ Kt₁ : ℝ × ℝ → V₁ → ℝ} {Ks₂ Kt₂ : ℝ × ℝ → V₂ → ℝ} {u₁ : ℝ × ℝ → V₁}
    {u₂ : ℝ × ℝ → V₂} {z : ℝ × ℝ} (hJ₁ : DifferentiableAt ℝ (J₁ z) (u₁ z))
    (hJ₂ : DifferentiableAt ℝ (J₂ z) (u₂ z)) (hKs₁ : ContDiffAt ℝ 2 (Ks₁ z) (u₁ z))
    (hKs₂ : ContDiffAt ℝ 2 (Ks₂ z) (u₂ z)) (hKt₁ : ContDiffAt ℝ 2 (Kt₁ z) (u₁ z))
    (hKt₂ : ContDiffAt ℝ 2 (Kt₂ z) (u₂ z)) (hu₁ : DifferentiableAt ℝ u₁ z)
    (hu₂ : DifferentiableAt ℝ u₂ z) :
    (ω₁.prodL2 ω₂).floerLinearizationCoeff (fun z p ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
        (fun z p ↦ Ks₁ z p.fst + Ks₂ z p.snd) (fun z p ↦ Kt₁ z p.fst + Kt₂ z p.snd)
        (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z)) z =
      (ω₁.floerLinearizationCoeff J₁ Ks₁ Kt₁ u₁ z).withLpProdMap 2
        (ω₂.floerLinearizationCoeff J₂ Ks₂ Kt₂ u₂ z) := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂
  -- The block sum `(A, B) ↦ A ⊕ B` of operators is continuous linear.
  set Φ : (V₁ →L[ℝ] V₁) × (V₂ →L[ℝ] V₂) →L[ℝ]
      (WithLp 2 (V₁ × V₂) →L[ℝ] WithLp 2 (V₁ × V₂)) :=
    (e.symm.arrowCongr e.symm : (V₁ × V₂ →L[ℝ] V₁ × V₂) ≃L[ℝ] _).toContinuousLinearMap ∘L
      ContinuousLinearMap.prodMapL ℝ V₁ V₁ V₂ V₂ with hΦ
  have hJfun : (fun p : WithLp 2 (V₁ × V₂) ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd)) =
      fun p ↦ Φ (J₁ z p.fst, J₂ z p.snd) :=
    funext fun p ↦ ContinuousLinearMap.ext fun x ↦ by simp [hΦ, e, Prod.map]
  have hJ : HasFDerivAt (fun p : WithLp 2 (V₁ × V₂) ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
      (Φ ∘L ((fderiv ℝ (J₁ z) (u₁ z)).comp (WithLp.fstL 2 ℝ V₁ V₂)).prod
        ((fderiv ℝ (J₂ z) (u₂ z)).comp (WithLp.sndL 2 ℝ V₁ V₂))) (WithLp.toLp 2 (u₁ z, u₂ z)) := by
    rw [hJfun]
    set p : WithLp 2 (V₁ × V₂) := WithLp.toLp 2 (u₁ z, u₂ z)
    exact Φ.hasFDerivAt.comp _
      ((hJ₁.hasFDerivAt.comp p (WithLp.fstL 2 ℝ V₁ V₂).hasFDerivAt).prodMk
        (hJ₂.hasFDerivAt.comp p (WithLp.sndL 2 ℝ V₁ V₂).hasFDerivAt))
  have hu : HasFDerivAt (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z))
      ((e.symm : V₁ × V₂ →L[ℝ] WithLp 2 (V₁ × V₂)) ∘L
        (fderiv ℝ u₁ z).prod (fderiv ℝ u₂ z)) z :=
    e.symm.hasFDerivAt.comp z (hu₁.hasFDerivAt.prodMk hu₂.hasFDerivAt)
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [floerLinearizationCoeff_apply, hJ.fderiv, hu.fderiv,
    fderiv_hamiltonianVectorField_prodL2 ω₁ ω₂ hKs₁ hKs₂,
    fderiv_hamiltonianVectorField_prodL2 ω₁ ω₂ hKt₁ hKt₂,
    hamiltonianVectorField_prodL2 ω₁ ω₂ (hKt₁.differentiableAt (by norm_num))
      (hKt₂.differentiableAt (by norm_num))]
  simp [hΦ, e, floerLinearizationCoeff_apply, WithLp.ext_iff]

end TauCeti.SymplecticForm
