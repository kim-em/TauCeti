/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.LinearAlgebra.Eigenspace.Scale
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import scripts.DocRoles

set_option doc.verso true

/-!
# Scaling an eigenbasis of a Lie endomorphism

Let $`K` be an algebra over a field $`k`, $`N` a $`K`-linear endomorphism of a Lie algebra $`L` over
$`K` preserving brackets, and $`b` a basis of eigenvectors of $`N` with eigenvalues $`\nu` in $`k`.
The bracket of eigenvectors of eigenvalues $`s` and $`t` is an eigenvector of eigenvalue $`s t`, so
for a multiplicative function $`F`, the scaling {name}`Module.Basis.scale` (for $`b`, $`\nu` and
$`F`) of each eigenvector of eigenvalue $`s` by $`F(s)` preserves brackets. For a complex Lie
algebra and nonzero real eigenvalues, $`F = \sqrt{|}\cdot|` gives a Lie automorphism of $`L`. When
the eigenvalues are nonzero and $`F(s t) = F(s) + F(t)` on nonzero arguments,
{name}`Module.Basis.scale` (for $`b`, $`\nu` and $`F`) is instead a derivation of $`L`.

## Main definitions

* {forward}`Module.Basis.scaleLieDerivation`: the scaling of an eigenbasis by an additive function
  of the eigenvalues, as a derivation.
* {forward}`Module.Basis.sqrtAbsLieEquiv`: the Lie automorphism scaling each eigenvector of
  eigenvalue $`\nu \ne 0` by $`\sqrt{|}\nu|`.

## Main results

* {forward}`Module.Basis.scale_lie_basis`: the scaling acts on the bracket of two basis vectors by
  $`F` of the product of their eigenvalues.
* {forward}`Module.Basis.scale_lie`: the scaling of an eigenbasis of a bracket-preserving
  endomorphism by a multiplicative function of the eigenvalues preserves brackets.
* {forward}`Module.Basis.scale_lie_eq_add`: the scaling by an additive function satisfies the
  Leibniz rule.
* {forward}`Module.Basis.sqrtAbsLieEquiv_apply_of_eigenvector` and
  {forward}`Module.Basis.sqrtAbsLieEquiv_symm_apply_of_eigenvector`:
  {forward (full := Module.Basis.sqrtAbsLieEquiv)}`sqrtAbsLieEquiv` and its inverse act on an
  eigenvector of eigenvalue $`\mu` by $`\sqrt{|}\mu|` and $`(\sqrt{|}\mu|)^{-1}`.
-/

public section

namespace Module.Basis

section ScaleLie

variable {ι k K L : Type*} [Field k] [CommRing K] [IsDomain K] [Algebra k K] [LieRing L]
  [LieAlgebra K L] (b : Basis ι K L) (ν : ι → k) {N : L →ₗ[K] L}
  (hb : ∀ i, N (b i) = algebraMap k K (ν i) • b i)
include hb

/-- The bracket of basis vectors {lean}`b i` and {lean}`b j` is an eigenvector of {lean}`N` of
eigenvalue {lean}`ν i * ν j`, so {lean}`b.scale ν F` scales it by {lean}`F (ν i * ν j)`. -/
theorem scale_lie_basis (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (F : k → k) (i j : ι) :
    b.scale ν F ⁅b i, b j⁆ = algebraMap k K (F (ν i * ν j)) • ⁅b i, b j⁆ :=
  b.scale_apply_of_eigenvector ν hb F (by rw [hN, hb, hb, smul_lie, lie_smul, smul_smul, map_mul])

/-- *Scaling an eigenbasis of a bracket-preserving endomorphism preserves brackets.* If {lean}`b` is
a basis of eigenvectors of a bracket-preserving {lean}`N` with eigenvalues {lean}`ν` and {lean}`F`
is multiplicative, then {lean}`b.scale ν F` preserves brackets. -/
theorem scale_lie (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (F : k → k)
    (hF : ∀ s t, F (s * t) = F s * F t) (x y : L) :
    b.scale ν F ⁅x, y⁆ = ⁅b.scale ν F x, b.scale ν F y⁆ := by
  have h : (LieAlgebra.ad K L : L →ₗ[K] Module.End K L).compr₂ (b.scale ν F) =
      (LieAlgebra.ad K L : L →ₗ[K] Module.End K L).compl₁₂ (b.scale ν F) (b.scale ν F) :=
    LinearMap.ext_basis b b fun i j ↦ by
      simp [b.scale_lie_basis ν hb hN, smul_smul, hF, mul_comm]
  simpa using LinearMap.congr_fun₂ h x y

/-- *Scaling an eigenbasis by an additive function satisfies the Leibniz rule.* If {lean}`b` is a
basis of eigenvectors of a bracket-preserving {lean}`N` with nonzero eigenvalues {lean}`ν` and
$`F(s t) = F(s) + F(t)` for nonzero $`s` and $`t`, then {lean}`b.scale ν F` satisfies the Leibniz
rule. -/
theorem scale_lie_eq_add (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0) (F : k → k)
    (hF : ∀ s t, s ≠ 0 → t ≠ 0 → F (s * t) = F s + F t) (x y : L) :
    b.scale ν F ⁅x, y⁆ = ⁅b.scale ν F x, y⁆ + ⁅x, b.scale ν F y⁆ := by
  have h : (LieAlgebra.ad K L : L →ₗ[K] Module.End K L).compr₂ (b.scale ν F) =
      (LieAlgebra.ad K L : L →ₗ[K] Module.End K L) ∘ₗ b.scale ν F +
        (LieAlgebra.ad K L : L →ₗ[K] Module.End K L).compl₂ (b.scale ν F) :=
    LinearMap.ext_basis b b fun i j ↦ by
      simp [b.scale_lie_basis ν hb hN, hF _ _ (hν i) (hν j), add_smul]
  simpa using LinearMap.congr_fun₂ h x y

/-- The scaling {lean}`b.scale ν F` of an eigenbasis of a bracket-preserving endomorphism with
nonzero eigenvalues, by a function {lean}`F` with $`F(s t) = F(s) + F(t)` on nonzero arguments, as a
derivation of {lean}`L` ({name}`Module.Basis.scale_lie_eq_add`). -/
noncomputable def scaleLieDerivation (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)
    (F : k → k) (hF : ∀ s t, s ≠ 0 → t ≠ 0 → F (s * t) = F s + F t) : LieDerivation K L L where
  __ := b.scale ν F
  leibniz' x y := by
    rw [b.scale_lie_eq_add ν hb hN hν F hF, ← lie_skew y (b.scale ν F x), sub_neg_eq_add,
      add_comm]

/-- {name}`scaleLieDerivation` is the scaling {lean}`b.scale ν F`. -/
@[simp]
theorem scaleLieDerivation_apply (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)
    (F : k → k) (hF : ∀ s t, s ≠ 0 → t ≠ 0 → F (s * t) = F s + F t) (x : L) :
    b.scaleLieDerivation ν hb hN hν F hF x = b.scale ν F x :=
  (rfl)

end ScaleLie

section SqrtAbs

variable {ι L : Type*} [LieRing L] [LieAlgebra ℂ L] (b : Basis ι ℂ L) (ν : ι → ℝ)
  {N : L →ₗ[ℂ] L} (hb : ∀ i, N (b i) = (ν i : ℂ) • b i)
include hb

/-- An eigenbasis hypothesis {lean}`N (b i) = (ν i : ℂ) • b i` with real eigenvalues, restated with
the cast $`\mathbb{R} \to \mathbb{C}` written as {lean}`algebraMap ℝ ℂ`, the form
{name}`Module.Basis.scale` expects. -/
theorem apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul (i : ι) :
    N (b i) = algebraMap ℝ ℂ (ν i) • b i := by
  rw [Complex.coe_algebraMap, hb]

/-- The Lie automorphism scaling each eigenvector of eigenvalue $`\nu \ne 0` of a bracket-preserving
endomorphism {lean}`N` by $`\sqrt{|}\nu|`, for an eigenbasis {lean}`b` of {lean}`N`: the basis
equivalence from {lean}`b` to its rescaling by $`\sqrt{|}\nu i|`. -/
noncomputable def sqrtAbsLieEquiv (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0) :
    L ≃ₗ⁅ℂ⁆ L :=
  have hw (i : ι) : IsUnit (algebraMap ℝ ℂ √|ν i|) :=
    ((map_ne_zero _).mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hν i))).ne').isUnit
  { b.equiv (b.isUnitSMul hw) (Equiv.refl ι) with
    map_lie' {x y} := by
      simpa only [LinearEquiv.toFun_eq_coe, b.equiv_isUnitSMul_apply ν (fun t ↦ √|t|) hw] using
        b.scale_lie ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) hN _
          (fun s t ↦ by rw [abs_mul, Real.sqrt_mul (abs_nonneg s)]) x y }

variable (hN : ∀ x y, N ⁅x, y⁆ = ⁅N x, N y⁆) (hν : ∀ i, ν i ≠ 0)

/-- {name}`sqrtAbsLieEquiv` is the scaling by $`\sqrt{|\cdot|}`. -/
@[simp]
theorem sqrtAbsLieEquiv_apply (x : L) :
    b.sqrtAbsLieEquiv ν hb hN hν x = b.scale ν (fun t ↦ √|t|) x :=
  b.equiv_isUnitSMul_apply ν (fun t ↦ √|t|) _ x

/-- The inverse of {name}`sqrtAbsLieEquiv` is the scaling by $`(\sqrt{|}\cdot|)^{-1}`. -/
@[simp]
theorem sqrtAbsLieEquiv_symm_apply (x : L) :
    (b.sqrtAbsLieEquiv ν hb hN hν).symm x = b.scale ν (fun t ↦ (√|t|)⁻¹) x := by
  have h : ((b.sqrtAbsLieEquiv ν hb hN hν).symm.toLinearEquiv : L →ₗ[ℂ] L) =
      b.scale ν fun t ↦ (√|t|)⁻¹ := b.ext fun i ↦ by
    rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_eq]
    simp [-Complex.coe_smul, smul_smul, (Real.sqrt_pos.mpr (abs_pos.mpr (hν i))).ne']
  exact LinearMap.congr_fun h x

/-- {name}`sqrtAbsLieEquiv` scales an eigenvector of eigenvalue {lean}`μ` by $`\sqrt{|}\mu|`. -/
theorem sqrtAbsLieEquiv_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    b.sqrtAbsLieEquiv ν hb hN hν v = ((√|μ| : ℝ) : ℂ) • v := by
  rw [sqrtAbsLieEquiv_apply,
    b.scale_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) _
    (by rwa [Complex.coe_algebraMap]), Complex.coe_algebraMap]

/-- The inverse of {name}`sqrtAbsLieEquiv` scales an eigenvector of eigenvalue {lean}`μ` by
$`(\sqrt{|}\mu|)^{-1}`. -/
theorem sqrtAbsLieEquiv_symm_apply_of_eigenvector {v : L} {μ : ℝ} (hv : N v = (μ : ℂ) • v) :
    (b.sqrtAbsLieEquiv ν hb hN hν).symm v = (((√|μ|)⁻¹ : ℝ) : ℂ) • v := by
  rw [sqrtAbsLieEquiv_symm_apply,
    b.scale_apply_of_eigenvector ν (b.apply_eq_algebraMap_smul_of_apply_eq_ofReal_smul ν hb) _
    (by rwa [Complex.coe_algebraMap]), Complex.coe_algebraMap]

end SqrtAbs

end Module.Basis
