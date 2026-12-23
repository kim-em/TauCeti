/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

set_option doc.verso true

/-!
# The finite symmetric calculus and modulus agree with the continuous functional calculus

On a finite-dimensional inner product space $`E` over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`,
there are two functional calculi for a symmetric operator $`T`: the spectral sum
{name}`LinearMap.IsSymmetric.cfc`, defined for every real function through an orthonormal
eigenbasis, and Mathlib's continuous functional calculus $`\operatorname{cfc}(f, T)` of the
self-adjoint bounded operator $`T`. Likewise there are two square roots of a positive operator and
two moduli $`\sqrt{A^\dagger A}` of a linear map. This file proves that the two constructions
coincide after the identification {name}`LinearMap.toContinuousLinearMap` of linear maps with
bounded operators, so that results proved for either can be used for both.

The comparison rests on the eigenvector description of the continuous functional calculus. The
spectrum of a finite-dimensional operator is finite, so $`\operatorname{cfc}(f, T)` acts on every
eigenvector of $`T` for the eigenvalue $`\mu` as multiplication by $`f \mu`
({name}`TauCeti.cfc_smul_of_smul_eq_algebraMap_smul`), which characterizes the spectral sum
({name}`LinearMap.IsSymmetric.eq_cfc_iff`). In particular no continuity of $`f` is needed.

The statements are uniform in the scalar field. They assume a real algebra structure on
$`E \to_{L[\mathbb{k}]} E` compatible with the $`\mathbb{k}`-scalars and a continuous functional
calculus over {lean}`ℝ` for self-adjoint operators, the setting of Mathlib's star order on bounded
operators ({module}`Mathlib.Analysis.InnerProductSpace.StarOrder`); the square-root statements
also assume that this order makes $`E \to_{L[\mathbb{k}]} E` a star-ordered ring. At
$`\mathbb{k} = \mathbb{C}` all of this is Mathlib's structure on the complex $`C^\star`-algebra
$`E \to_{L[\mathbb{C}]} E`, and at $`\mathbb{k} = \mathbb{R}` it is supplied by
{name}`ContinuousLinearMap.instContinuousFunctionalCalculusRealIsSelfAdjoint`. Completeness of
$`E`, automatic in finite dimension, is assumed because Mathlib's adjoint on
$`E \to_{L[\mathbb{k}]} E` requires it. The exception is
{forward}`LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus`, which omits the real-algebra,
functional-calculus and star-ordered-ring instances and needs only completeness of both $`E` and
$`F`.

## Main results

* {forward}`ContinuousLinearMap.cfc_apply_of_apply_eq_smul`: if $`T(x) = \mu x`, then
  $`f(T)(x) = f(\mu) x`.
* {forward}`LinearMap.IsSymmetric.toContinuousLinearMap_cfc`: the finite spectral calculus
  $`f(T)` is the continuous functional calculus $`\operatorname{cfc}(f, T)`.
* {forward}`ContinuousLinearMap.cfc_indicator_eq_starProjection`: the spectral projector
  $`\operatorname{cfc}(\mathbf{1}_\Omega, T)` of a self-adjoint $`T` is the orthogonal projection
  onto the point-spectral subspace {name}`Module.End.pointSpectralSubspace` of $`T` for $`\Omega`.
* {forward}`LinearMap.IsPositive.toContinuousLinearMap_sqrt`: the finite positive square root is
  {name}`CFC.sqrt`.
* {forward}`LinearMap.toContinuousLinearMap_operatorAbs`: the finite modulus of a rectangular map
  $`A` is the square root {name}`CFC.sqrt` of its source Gram operator $`A^\dagger A`.
* {forward}`LinearMap.toContinuousLinearMap_operatorAbs_eq_cfcAbs`: the finite modulus of an
  endomorphism is its absolute value {name}`CFC.abs` in the $`C^\star`-algebra sense.
* {forward}`LinearMap.toContinuousLinearMap_operatorAbs_eq_modulus`: the finite and bounded
  modulus constructions coincide for every finite-dimensional real or complex inner product space.
-/

public section

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

namespace ContinuousLinearMap

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]

/-- *Eigenvector action of the continuous functional calculus.* On a finite-dimensional space, if a
self-adjoint operator {lean}`T` satisfies $`T x = \mu x`, then $`f(T) x = f(\mu) x` for every real
function {lean}`f`. -/
theorem cfc_apply_of_apply_eq_smul (f : ℝ → ℝ) {T : E →L[𝕜] E} {x : E} {μ : ℝ}
    (hx : T x = (μ : 𝕜) • x) (hT : IsSelfAdjoint T := by cfc_tac) :
    cfc f T x = (f μ : 𝕜) • x := by
  have halg (r : ℝ) : algebraMap ℝ (E →L[𝕜] E) r • x = (r : 𝕜) • x := by
    rw [ContinuousLinearMap.smul_def, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
      algebraMap_apply, RCLike.algebraMap_eq_ofReal]
  rw [← ContinuousLinearMap.smul_def, ← halg] at hx ⊢
  exact TauCeti.cfc_smul_of_smul_eq_algebraMap_smul f hx ((T.finite_spectrum ℝ).continuousOn _)
    hT

end ContinuousLinearMap

namespace LinearMap

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]

/-- *Agreement of the finite and continuous functional calculi.* For a symmetric operator {lean}`T`
on a finite-dimensional space and any real function {lean}`f`, the spectral sum $`f(T)` is the
continuous functional calculus $`\operatorname{cfc}(f, T)` of {lean}`T` viewed as a bounded
operator. -/
theorem IsSymmetric.toContinuousLinearMap_cfc {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
    (f : ℝ → ℝ) : toContinuousLinearMap (hT.cfc f) = _root_.cfc f (toContinuousLinearMap T) := by
  have hT' : IsSelfAdjoint (toContinuousLinearMap T) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hT
  have h : hT.cfc f = (_root_.cfc f (toContinuousLinearMap T) : E →L[𝕜] E).toLinearMap :=
    ((hT.eq_cfc_iff f).mpr fun _ _ hx ↦
      ContinuousLinearMap.cfc_apply_of_apply_eq_smul f (by rwa [coe_toContinuousLinearMap'])).symm
  ext x
  simp [h]

variable [StarOrderedRing (E →L[𝕜] E)]

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- The finite positive square root of a positive operator is the continuous-functional-calculus
square root {name}`CFC.sqrt`. -/
theorem IsPositive.toContinuousLinearMap_sqrt {T : E →ₗ[𝕜] E} (hT : T.IsPositive) :
    toContinuousLinearMap hT.sqrt = CFC.sqrt (toContinuousLinearMap T) := by
  refine (CFC.sqrt_unique ?_ ?_).symm
  · rw [← ContinuousLinearMap.coe_inj, ContinuousLinearMap.toLinearMap_mul, Module.End.mul_eq_comp]
    simp
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr hT.sqrt_isPositive

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- The finite modulus $`|A|` of a rectangular linear map {lean}`A` is the
continuous-functional-calculus square root of the source Gram operator {lean}`A.adjoint ∘ₗ A`. -/
theorem toContinuousLinearMap_operatorAbs (A : E →ₗ[𝕜] F) :
    toContinuousLinearMap A.operatorAbs =
      CFC.sqrt (toContinuousLinearMap A.adjoint ∘L toContinuousLinearMap A) := by
  rw [(isPositive_adjoint_comp_self A).sqrt_unique A.isPositive_operatorAbs A.operatorAbs_sq]
  exact (isPositive_adjoint_comp_self A).toContinuousLinearMap_sqrt.trans
    (congrArg CFC.sqrt (by ext; simp))

omit [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] in
/-- *The finite modulus is the absolute value.* For an endomorphism {lean}`A` of a
finite-dimensional space, the finite modulus $`|A| = \sqrt{A^\dagger A}` is the absolute value
{lean}`CFC.abs (toContinuousLinearMap A)` of {lean}`A` in the bounded operators. -/
theorem toContinuousLinearMap_operatorAbs_eq_cfcAbs (A : E →ₗ[𝕜] E) :
    toContinuousLinearMap A.operatorAbs = CFC.abs (toContinuousLinearMap A) := by
  rw [toContinuousLinearMap_operatorAbs, CFC.abs, ContinuousLinearMap.star_eq_adjoint,
    ← adjoint_toContinuousLinearMap, ContinuousLinearMap.mul_def]

omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint] [StarOrderedRing (E →L[𝕜] E)] in
/-- *Agreement of the finite and bounded moduli.* For a linear map between
finite-dimensional real or complex inner product spaces, the finite spectral modulus is the
bounded-operator modulus after converting the maps to continuous linear maps. -/
theorem toContinuousLinearMap_operatorAbs_eq_modulus [CompleteSpace F]
    (A : E →ₗ[𝕜] F) :
    toContinuousLinearMap A.operatorAbs = (toContinuousLinearMap A).modulus := by
  refine ContinuousLinearMap.eq_modulus_iff.2
    ⟨(LinearMap.isPositive_toContinuousLinearMap_iff _).mpr A.isPositive_operatorAbs, ?_⟩
  ext x
  have h := congr($(A.operatorAbs_sq) x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  simpa [← adjoint_toContinuousLinearMap] using h

end LinearMap

namespace ContinuousLinearMap

variable [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [ContinuousFunctionalCalculus ℝ (E →L[𝕜] E) IsSelfAdjoint]

/-- *The spectral projector is an orthogonal projection.* For a self-adjoint operator {lean}`T` on a
finite-dimensional space and a set $`\Omega \subseteq \mathbb{R}`, {lean}`cfc (Ω.indicator 1) T` is
the orthogonal projection onto the sum of the eigenspaces of {lean}`T` at the eigenvalues in
{lean}`Ω`. -/
theorem cfc_indicator_eq_starProjection (Ω : Set ℝ) {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    cfc (Ω.indicator 1) T =
      (Module.End.pointSpectralSubspace (T : E →ₗ[𝕜] E) Ω).starProjection := by
  have hs : (T : E →ₗ[𝕜] E).IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hT
  have h := hs.toContinuousLinearMap_cfc (Ω.indicator 1)
  have hT' : LinearMap.toContinuousLinearMap (T : E →ₗ[𝕜] E) = T := by
    ext
    simp
  rw [← hs.coe_starProjection_pointSpectralSubspace, hT'] at h
  ext v
  simpa using congr($h v).symm

end ContinuousLinearMap
