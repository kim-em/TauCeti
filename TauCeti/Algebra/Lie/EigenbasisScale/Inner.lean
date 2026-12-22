/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Derivation.Killing
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Lie.EigenbasisScale
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigenbasis scaling {name (full := Module.Basis.sqrtAbsLieEquiv)}`sqrtAbsLieEquiv` is inner

Let $`b` be a basis of eigenvectors of a bracket-preserving endomorphism $`N` of a complex Lie
algebra $`L` with nonzero real eigenvalues $`\nu`. Since
$`\log \sqrt{|}s t| = \log \sqrt{|}s| + \log \sqrt{|}t|` for nonzero $`s` and $`t`, the scaling of
each eigenvector of eigenvalue $`\nu` by $`\log \sqrt{|}\nu|` is a derivation of $`L`
({forward}`Module.Basis.logSqrtAbsLieDerivation`, an instance of
{name}`Module.Basis.scaleLieDerivation`), the logarithm of the automorphism
{name}`Module.Basis.sqrtAbsLieEquiv` scaling each eigenvector of eigenvalue $`\nu` by
$`\sqrt{|}\nu|`.

When the Killing form of $`L` is nondegenerate every derivation is inner
({name}`LieDerivation.IsKilling.exists_eq_ad`), so $`\log \sqrt{|}\cdot|` scaling is
$`\operatorname{ad}(X)` for some $`X \in L`, and
{name (full := Module.Basis.sqrtAbsLieEquiv)}`sqrtAbsLieEquiv` is the inner automorphism
$`\exp(\operatorname{ad}(X))`: in the basis $`b`, its matrix is the matrix exponential of the matrix
of $`\operatorname{ad}(X)` ({forward}`Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`). Both
matrices are diagonal, with entries $`\sqrt{|}\nu i|` and $`\log \sqrt{|}\nu i|`.

## Main definitions

* {forward}`Module.Basis.logSqrtAbsLieDerivation`: the derivation scaling each eigenvector of
  eigenvalue $`\nu \ne 0` by $`\log \sqrt{|}\nu|`.

## Main results

* {forward}`Module.Basis.logSqrtAbsLieDerivation_apply_of_eigenvector`:
  {forward (full := Module.Basis.logSqrtAbsLieDerivation)}`logSqrtAbsLieDerivation` acts on an
  eigenvector of eigenvalue $`\mu` by $`\log \sqrt{|}\mu|`.
* {forward}`Module.Basis.exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad`:
  {name (full := Module.Basis.sqrtAbsLieEquiv)}`sqrtAbsLieEquiv` is $`\exp(\operatorname{ad}(X))`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Birkhäuser, 2002, Chapter VI, §2.
-/

public section

namespace Module.Basis

variable {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Basis ι ℂ L) (ν : ι → ℝ)
  {N : L →ₗ[ℂ] L} (hb : ∀ i, N (b i) = (ν i : ℂ) • b i)
include hb

/-- The derivation scaling each eigenvector of eigenvalue $`\nu \ne 0` of a bracket-preserving
endomorphism by $`\log \sqrt{|}\nu|`, the logarithm of {name}`Module.Basis.sqrtAbsLieEquiv`. -/
noncomputable def logSqrtAbsLieDerivation (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆)
    (hν : ∀ i, ν i ≠ 0) : LieDerivation ℂ L L :=
  b.scaleLieDerivation ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) hN hν
    (fun t ↦ Real.log √|t|)
    fun s t hs ht ↦ by
      rw [abs_mul, Real.sqrt_mul (abs_nonneg s), Real.log_mul
        (Real.sqrt_pos.2 (abs_pos.2 hs)).ne' (Real.sqrt_pos.2 (abs_pos.2 ht)).ne']

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)

/-- {name}`logSqrtAbsLieDerivation` is the scaling by $`\log \sqrt{|}\cdot|`. -/
@[simp]
theorem logSqrtAbsLieDerivation_apply (x : L) :
    b.logSqrtAbsLieDerivation ν hb hN hν x = b.scale ν (fun t ↦ Real.log √|t|) x := by
  rw [logSqrtAbsLieDerivation, scaleLieDerivation_apply]

/-- {name}`logSqrtAbsLieDerivation` scales an eigenvector of eigenvalue {lean}`μ` by
$`\log \sqrt{|}\mu|`. -/
theorem logSqrtAbsLieDerivation_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    b.logSqrtAbsLieDerivation ν hb hN hν v = ((Real.log √|μ| : ℝ) : ℂ) • v := by
  rw [logSqrtAbsLieDerivation_apply,
    b.scale_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) _
    (by rwa [Complex.coe_algebraMap]), Complex.coe_algebraMap]

/-- {name}`logSqrtAbsLieDerivation` scales {lean}`b i` by $`\log \sqrt{|}\nu i|`. -/
theorem logSqrtAbsLieDerivation_apply_basis (i : ι) :
    b.logSqrtAbsLieDerivation ν hb hN hν (b i) = ((Real.log √|ν i| : ℝ) : ℂ) • b i :=
  b.logSqrtAbsLieDerivation_apply_of_eigenvector ν hb hN hν (hb i)

/-- *{name}`sqrtAbsLieEquiv` is inner.* For a Lie algebra with nondegenerate Killing form, the
automorphism {lean}`b.sqrtAbsLieEquiv ν`, scaling each eigenvector of eigenvalue $`\nu i` by
$`\sqrt{|}\nu i|`, is $`\exp(\operatorname{ad}(X))` for some $`X \in L`, with
$`[X, b(i)] = \log \sqrt{|\nu(i)|} \cdot b(i)`: in the basis {lean}`b`, its matrix is the matrix
exponential of the matrix of $`\operatorname{ad}(X)`. -/
theorem exists_toMatrix_sqrtAbsLieEquiv_eq_exp_ad [Fintype ι] [DecidableEq ι]
    [LieAlgebra.IsKilling ℂ L] :
    ∃ X : L, (∀ i, ⁅X, b i⁆ = ((Real.log √|ν i| : ℝ) : ℂ) • b i) ∧
      LinearMap.toMatrix b b (b.sqrtAbsLieEquiv ν hb hN hν : L →ₗ[ℂ] L) =
        NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X)) := by
  have := Module.Finite.of_basis b
  obtain ⟨X, hX⟩ := LieDerivation.IsKilling.exists_eq_ad (b.logSqrtAbsLieDerivation ν hb hN hν)
  have hXb (i : ι) : ⁅X, b i⁆ = ((Real.log √|ν i| : ℝ) : ℂ) • b i := by
    rw [← logSqrtAbsLieDerivation_apply_basis b ν hb hN hν, ← hX]
    exact (LinearMap.congr_fun (LieDerivation.coe_ad_apply_eq_ad_apply X) (b i)).symm
  refine ⟨X, hXb, ?_⟩
  rw [(b.toMatrix_eq_diagonal_iff b (LieAlgebra.ad ℂ L X) _).2 hXb,
    (b.toMatrix_eq_diagonal_iff b (b.sqrtAbsLieEquiv ν hb hN hν : L →ₗ[ℂ] L) _).2
      fun i ↦ b.sqrtAbsLieEquiv_apply_of_eigenvector ν hb hN hν (hb i),
    Matrix.exp_diagonal]
  congr 1
  ext i
  simp [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log, hν i]

end Module.Basis
