/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.Matrix.Contraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace of a second-order iterated gradient along a linear isometry

A second-order iterated gradient $`A`, a continuous $`\mathbb{R}`-linear map from $`E` to $`E`, is
an endomorphism, and its trace is the Laplacian when $`A` is a Hessian. Pulling $`A` back along a
linear isometry $`e`, a real linear isometric equivalence from $`E` to $`E'`
({name}`LinearIsometryEquiv.iteratedGradientCongr`) conjugates it by $`e`, so the trace does not
change ({forward}`LinearIsometryEquiv.trace_iteratedGradientCongr_symm_one`). This is the invariance
of the Laplacian under isometries, at the level of the Hessian fields that weak second derivatives
take values in. More generally, for an endomorphism $`B` of $`E`, the trace of $`B` composed with
the pullback of $`A` along $`e` is that of $`(e B e^{-1}) \circ A`
({forward}`LinearIsometryEquiv.trace_comp_iteratedGradientCongr_symm_one`): a constant coefficient
operator $`tr (B \circ D^2u)` transforms by conjugating its coefficient. In coordinates, for a
linear isometry $`e : \mathbb{R}^n \simeq V` and a matrix $`A`, the contraction
$`\sum_{i,j} A_{ij} \langle H'(e_i), e_j \rangle` of the pullback $`H'` of $`H` along $`e` is the
trace of $`(e A e^{-1}) \circ H`
({forward}`LinearIsometryEquiv.contraction_iteratedGradientCongr_symm_one`).
-/

public section

namespace LinearIsometryEquiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] (e : E ≃ₗᵢ[ℝ] E')

/-- The pullback of a second-order iterated gradient {lean}`A` along a linear isometry {lean}`e` is
a conjugate of it, so its composite with an endomorphism {lean}`B` has the trace of
$`(e B e^{-1}) \circ A`. -/
theorem trace_comp_iteratedGradientCongr_symm_one (B : E →L[ℝ] E)
    (A : TauCeti.IteratedGradient E' 1) :
    LinearMap.trace ℝ E (B ∘L (e.iteratedGradientCongr 1).symm A : E →L[ℝ] E) =
      LinearMap.trace ℝ E' (((e : E →L[ℝ] E') ∘L B ∘L (e.symm : E' →L[ℝ] E)) ∘L A :
        E' →L[ℝ] E') := by
  rw [iteratedGradientCongr_symm_succ_apply, iteratedGradientCongr_zero,
    ← LinearMap.trace_conj' _ e.toLinearEquiv]
  congr 1
  ext x
  simp [LinearEquiv.conj_apply]

/-- The pullback of a second-order iterated gradient along a linear isometry is a conjugate of it,
so it has the same trace. -/
theorem trace_iteratedGradientCongr_symm_one (A : TauCeti.IteratedGradient E' 1) :
    LinearMap.trace ℝ E ((e.iteratedGradientCongr 1).symm A : E →ₗ[ℝ] E) =
      LinearMap.trace ℝ E' (A : E' →ₗ[ℝ] E') := by
  simpa using trace_comp_iteratedGradientCongr_symm_one e (ContinuousLinearMap.id ℝ E) A

/-- The contraction with a matrix {lean}`A` of the pullback of an endomorphism {lean}`H` of
{lean}`V` along a linear isometry $`e : \mathbb{R}^n \simeq V` is the trace of the conjugated
operator $`e \circ A \circ e^{-1}` composed with {lean}`H`. -/
theorem contraction_iteratedGradientCongr_symm_one {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V)
    (A : Matrix (Fin n) (Fin n) ℝ) (H : TauCeti.IteratedGradient V 1) :
    Matrix.contraction A ((e.iteratedGradientCongr 1).symm H) =
      TauCeti.traceCLM ℝ V (((e : EuclideanSpace ℝ (Fin n) →L[ℝ] V) ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) A ∘L (e.symm : V →L[ℝ] EuclideanSpace ℝ (Fin n))) ∘L
          H) := by
  rw [Matrix.contraction_apply_eq_traceCLM, TauCeti.traceCLM_apply, TauCeti.traceCLM_apply,
    trace_comp_iteratedGradientCongr_symm_one]

end LinearIsometryEquiv
