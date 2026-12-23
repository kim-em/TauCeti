/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.SkewLaurent.Ext.Basic
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PositiveSlope
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Vec
import scripts.DocRoles

set_option doc.verso true

/-!
# Morphisms and extensions between integral-slope normal forms

Let $`\mathbb{k}` be a nontrivially normed field, $`K = \mathbb{k}(\{z\})` the field of meromorphic
germs at zero, and $`\sigma` the shift $`f(z) \mapsto f(qz)` for a unit $`q`. A difference module is
in *integral-slope normal form* of slope $`\mu` in a basis when its system matrix there is
$`z^{-\mu} C`, with $`C` constant and invertible. Let $`N` and $`M` be in normal form of slopes
$`\nu` and $`\mu`, with bases indexed by $`\iota` and $`\kappa`. In these bases, the difference
operator $`f \mapsto \Phi_M \circ f \circ \Phi_N^{-1} - f` on $`K`-linear maps from $`N` to $`M`,
whose kernel and cokernel compute $`\operatorname{Hom}(N, M)` and $`\operatorname{Ext}^1(N, M)`,
becomes a block difference operator
({forward (full := TauCeti.FrobeniusModuleCat.systemMatrix_mul_toMatrix_homFrobeniusSubOne)}`systemMatrix_mul_toMatrix_homFrobeniusSubOne`).
Consequently:

* if $`\mu \ne \nu`, the operator is injective and there are no nonzero morphisms
  $`N \longrightarrow M`
  ({forward (full := TauCeti.FrobeniusModuleCat.subsingleton_hom_of_ne)}`subsingleton_hom_of_ne`);
* if $`\nu < \mu`, $`\|q\| < 1` and $`\mathbb{k}` is complete, the operator is bijective
  ({forward (full := TauCeti.FrobeniusModuleCat.homFrobeniusSubOne_bijective_of_lt)}`homFrobeniusSubOne_bijective_of_lt`),
  so every extension of $`N` by $`M` splits
  ({forward (full := TauCeti.FrobeniusModuleCat.subsingleton_extOne_of_lt)}`subsingleton_extOne_of_lt`);
* if $`\mu < \nu`, $`\|q\| < 1` and $`\mathbb{k}` is complete, the Laurent polynomials
  $`\sum_{-\nu \le \mathcal{l} < -\mu} U_{\mathcal{l}} z^{\mathcal{l}}` with constant
  $`\kappa \times \iota` matrices $`U_{\mathcal{l}}` represent the cokernel exactly once
  ({forward (full := TauCeti.FrobeniusModuleCat.blockLaurentPolyAddEquivCokerHom)}`blockLaurentPolyAddEquivCokerHom`),
  which identifies $`\operatorname{Ext}^1(N, M)` with $`\nu - \mu` copies of
  {forward_lean}`Matrix κ ι 𝕜`
  ({forward (full := TauCeti.FrobeniusModuleCat.blockLaurentPolyAddEquivExtOne)}`blockLaurentPolyAddEquivExtOne`).
  The cokernel of the block operator is a $`\mathbb{k}`-vector space of dimension
  $`|\kappa| |\iota| (\nu - \mu)`
  ({name (full := TauCeti.meromorphicGerms.finrank_quotient_range_blockDiffOp)}`finrank_quotient_range_blockDiffOp`).

The statements allow any automorphism $`\sigma` of $`K` that agrees with
$`\operatorname{rescale}(q)`. This covers the generator of an action of {lean}`Multiplicative ℤ`
acting through $`\operatorname{rescale}(q)`, which is the form of the shift required by the
comparison {name}`TauCeti.FrobeniusModuleCat.extOneAddEquivCokerHom` with $`\operatorname{Ext}`.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque *355* (2013), §§3.1–3.2 and Appendix A.7.
* M. van der Put and M. Reversat, _Galois theory of q-difference equations_, Ann. Fac. Sci.
  Toulouse *16* (2007), §1.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian Function Module Multiplicative
open scoped Kronecker Matrix

namespace TauCeti.FrobeniusModuleCat

open meromorphicGerms

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section NormalForm

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "K" => meromorphicGerms 𝕜 0

variable {q : 𝕜ˣ} {σ : meromorphicGerms 𝕜 0 ≃+* meromorphicGerms 𝕜 0}
  {N M : FrobeniusModuleCat (σ : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0)}
  {b : Basis ι (meromorphicGerms 𝕜 0) N.carrier} {c : Basis κ (meromorphicGerms 𝕜 0) M.carrier}
  {μ ν : ℤ} {A : GL κ 𝕜} {B : GL ι 𝕜}
  (hσ : ∀ f, σ f = rescale q f)
  (hN : (N.systemMatrix b).val =
    coordinate (0 : 𝕜) ^ (-ν) • B.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
  (hM : (M.systemMatrix c).val =
    coordinate (0 : 𝕜) ^ (-μ) • A.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
include hσ hN hM

omit hN hM in
/-- Applying {lean}`σ` entrywise to a matrix is applying {lean}`rescale q` entrywise. -/
private theorem map_eq_map_rescale {m n : Type*} (X : Matrix m n K) :
    X.map σ = X.map (rescale q) :=
  congrArg _ (funext hσ)

/-- For modules in integral-slope normal form $`z^{-\nu} B` and $`z^{-\mu} A`, clearing the system
matrix of the target turns the difference operator on $`K`-linear maps from $`N` to $`M` into the
block operator $`X \mapsto X(qz) z^{-\nu} B - z^{-\mu} A X`. -/
theorem systemMatrix_mul_toMatrix_homFrobeniusSubOne (f : N.carrier →ₗ[K] M.carrier) :
    (M.systemMatrix c).val * LinearMap.toMatrix b c (homFrobeniusSubOne N M f) =
      blockDiffOp q μ ν A.val B.val (LinearMap.toMatrix b c f) := by
  rw [toMatrix_homFrobeniusSubOne, blockDiffOp_apply, ← hN, ← hM, map_eq_map_rescale hσ]
  simp [Matrix.mul_sub, ← Matrix.mul_assoc]

omit hσ hN in
/-- The inverse of a system matrix in integral-slope normal form $`z^{-\mu} A` is $`z^{\mu} A^{-1}`.
-/
theorem val_inv_systemMatrix_of_eq_zpow_smul :
    ((M.systemMatrix c)⁻¹).val = coordinate (0 : 𝕜) ^ μ • (A⁻¹).val.map (algebraMap 𝕜 K) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  simp only [hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, Units.mul_inv,
    ← zpow_add₀ (coordinate_ne_zero (0 : 𝕜)), add_neg_cancel, zpow_zero, one_smul, Matrix.map_one,
    map_zero, map_one]

/-- When the source has the smaller slope, the vectorized difference operator on $`K`-linear maps
from $`N` to $`M` is the normalized positive-slope operator of the gap $`\mu - \nu`. -/
private theorem vec_toMatrix_homFrobeniusSubOne (hνμ : ν < μ) (f : N.carrier →ₗ[K] M.carrier) :
    (LinearMap.toMatrix b c (homFrobeniusSubOne N M f)).vec =
      monomialMulRescaleSub q (μ - ν).toNat ((B.val)ᵀ ⊗ₖ (A⁻¹).val)
        (LinearMap.toMatrix b c f).vec := by
  have hgap : coordinate (0 : 𝕜) ^ (-ν) * coordinate (0 : 𝕜) ^ μ =
      coordinate (0 : 𝕜) ^ (μ - ν).toNat := by
    rw [← zpow_add₀ (coordinate_ne_zero 0), ← zpow_natCast, Int.toNat_of_nonneg (by omega),
      neg_add_eq_sub]
  rw [toMatrix_homFrobeniusSubOne, val_inv_systemMatrix_of_eq_zpow_smul hM, hN,
    map_eq_map_rescale hσ, monomialMulRescaleSub_eq_mulVec, ← Matrix.vec_map, Matrix.map_kronecker,
    Matrix.transpose_map, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hgap, Matrix.vec_sub, Matrix.vec_smul]

/-- Between integral-slope normal forms of distinct slopes, the difference operator on $`K`-linear
maps from $`N` to $`M` is injective. -/
theorem homFrobeniusSubOne_injective_of_ne (hμν : μ ≠ ν) :
    Injective (homFrobeniusSubOne N M) := by
  intro f g h
  apply (LinearMap.toMatrix b c).injective
  rcases lt_or_gt_of_ne hμν with hlt | hgt
  · apply blockDiffOp_injective q hlt A B
    rw [← systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM,
      ← systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM, h]
  · apply Matrix.vec_inj.mp
    apply monomialMulRescaleSub_injective q (by omega : 0 < (μ - ν).toNat)
    rw [← vec_toMatrix_homFrobeniusSubOne hσ hN hM hgt,
      ← vec_toMatrix_homFrobeniusSubOne hσ hN hM hgt, h]

/-- *Hom vanishing between distinct slopes.* There are no nonzero morphisms between modules in
integral-slope normal forms of distinct slopes. -/
theorem subsingleton_hom_of_ne (hμν : μ ≠ ν) : Subsingleton (N ⟶ M) :=
  ⟨fun f g ↦ hom_ext <| ModuleCat.hom_ext <| homFrobeniusSubOne_injective_of_ne hσ hN hM hμν <| by
    rw [homFrobeniusSubOne_hom_eq_zero, homFrobeniusSubOne_hom_eq_zero]⟩

/-- When the source has the smaller slope, $`\|q\| < 1` and {lean}`𝕜` is complete, the difference
operator on $`K`-linear maps from $`N` to $`M` is bijective. -/
theorem homFrobeniusSubOne_bijective_of_lt [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1)
    (hνμ : ν < μ) : Bijective (homFrobeniusSubOne N M) := by
  let e := (LinearMap.toMatrix b c).toEquiv.trans (Matrix.vecLinearEquiv K).toEquiv
  have he (f : N.carrier →ₗ[K] M.carrier) : e f = (LinearMap.toMatrix b c f).vec := by
    simp [e, Matrix.vecLinearEquiv_apply]
  apply (Bijective.of_comp_iff' e.bijective _).mp
  have hcomp : e ∘ homFrobeniusSubOne N M =
      monomialMulRescaleSub q (μ - ν).toNat ((B.val)ᵀ ⊗ₖ (A⁻¹).val) ∘ e := by
    funext f
    simp only [comp_apply, he, vec_toMatrix_homFrobeniusSubOne hσ hN hM hνμ]
  rw [hcomp]
  exact (monomialMulRescaleSub_bijective q hq (by omega) _).comp e.bijective

omit hσ hN hM in
/-- Clearing the system matrix of the target, $`f \mapsto A_M X_f`, as an additive equivalence. -/
private def systemMatrixMulToMatrix : (N.carrier →ₗ[K] M.carrier) ≃+ Matrix κ ι K where
  toFun f := (M.systemMatrix c).val * LinearMap.toMatrix b c f
  invFun Y := Matrix.toLin b c (((M.systemMatrix c)⁻¹).val * Y)
  left_inv f := by simp [← Matrix.mul_assoc]
  right_inv Y := by simp [← Matrix.mul_assoc]
  map_add' f g := by simp [Matrix.mul_add]

omit hσ hN hM in
/-- {name}`systemMatrixMulToMatrix` sends {lean}`f` to $`A_M X_f`. -/
private theorem systemMatrixMulToMatrix_apply (f : N.carrier →ₗ[K] M.carrier) :
    systemMatrixMulToMatrix (b := b) (c := c) f =
      (M.systemMatrix c).val * LinearMap.toMatrix b c f :=
  rfl

omit hσ hN hM in
/-- The inverse of {name}`systemMatrixMulToMatrix` sends {lean}`Y` to the map with matrix
$`A_M^{-1} Y`. -/
private theorem systemMatrixMulToMatrix_symm_apply (Y : Matrix κ ι K) :
    (systemMatrixMulToMatrix (b := b) (c := c)).symm Y =
      Matrix.toLin b c (((M.systemMatrix c)⁻¹).val * Y) :=
  rfl

/-- Clearing the system matrix of the target carries the range of the difference operator onto
the range of the block operator. -/
private theorem map_systemMatrixMulToMatrix_range :
    (LinearMap.range (homFrobeniusSubOne N M)).toAddSubgroup.map
        (systemMatrixMulToMatrix (b := b) (c := c) :
          (N.carrier →ₗ[K] M.carrier) →+ Matrix κ ι K) =
      (LinearMap.range (blockDiffOp q μ ν A.val B.val)).toAddSubgroup := by
  ext Y
  refine AddSubgroup.mem_map_equiv.trans ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩
    refine ⟨LinearMap.toMatrix b c g, ?_⟩
    rw [← systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM, ← systemMatrixMulToMatrix_apply,
      hg, AddEquiv.apply_symm_apply]
  · rintro ⟨X, hX⟩
    refine ⟨Matrix.toLin b c X, (systemMatrixMulToMatrix (b := b) (c := c)).injective ?_⟩
    rw [AddEquiv.apply_symm_apply, systemMatrixMulToMatrix_apply,
      systemMatrix_mul_toMatrix_homFrobeniusSubOne hσ hN hM, LinearMap.toMatrix_toLin, hX]

/-- *Cokernel for an increasing slope gap.* When the target has the smaller slope $`\mu < \nu`,
$`\|q\| < 1` and {lean}`𝕜` is complete, the Laurent polynomials
$`\sum_{-\nu \le \mathcal{l} < -\mu} U_{\mathcal{l}} z^{\mathcal{l}}` with constant
$`\kappa \times \iota` matrices $`U_{\mathcal{l}}` represent the cokernel of the difference operator
on $`K`-linear maps from $`N` to $`M` exactly once: a tuple $`U` goes to the class of the map whose
matrix is $`A_M^{-1} \sum_{\mathcal{l}} U_{\mathcal{l}} z^{\mathcal{l}}`. -/
def blockLaurentPolyAddEquivCokerHom [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν) :
    (Fin (ν - μ).toNat → Matrix κ ι 𝕜) ≃+
      (N.carrier →ₗ[K] M.carrier) ⧸
        LinearMap.range (homFrobeniusSubOne N M) :=
  (blockLaurentPolyEquivQuotientRange q hq hμν A B).toAddEquiv.trans
    (QuotientAddGroup.congr (LinearMap.range (homFrobeniusSubOne N M)).toAddSubgroup
      (LinearMap.range (blockDiffOp q μ ν A.val B.val)).toAddSubgroup systemMatrixMulToMatrix
      (map_systemMatrixMulToMatrix_range hσ hN hM)).symm

/-- The Laurent polynomial coordinates of the class of {lean}`f` are those of the class of
$`A_M X_f` in the cokernel of the block operator, where $`X_f` is the matrix of {lean}`f`. -/
@[simp]
theorem blockLaurentPolyAddEquivCokerHom_symm_mk [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1)
    (hμν : μ < ν) (f : N.carrier →ₗ[K] M.carrier) :
    (blockLaurentPolyAddEquivCokerHom hσ hN hM hq hμν).symm (Submodule.Quotient.mk f) =
      (blockLaurentPolyEquivQuotientRange q hq hμν A B).symm
        (Submodule.Quotient.mk ((M.systemMatrix c).val * LinearMap.toMatrix b c f)) :=
  -- `rfl` rather than a rewrite: `QuotientGroup.congr_mk` and `QuotientGroup.congr_symm` have no
  -- additive versions in Mathlib, and the definition composes an equivalence of `Submodule`
  -- quotients with one of `AddSubgroup` quotients, which agree only definitionally, so after
  -- unfolding it the goal is not type-correct at the transparency `rw` uses. Every step is an
  -- `rfl` lemma: `Submodule.Quotient.quotientAddGroupMk_eq_mk` and `QuotientGroup.congr_mk`.
  (rfl)

/-- {name}`blockLaurentPolyAddEquivCokerHom` sends $`U` to the class of the map with matrix
$`A_M^{-1} \sum_{\mathcal{l}} U_{\mathcal{l}} z^{\mathcal{l}}`. -/
@[simp]
theorem blockLaurentPolyAddEquivCokerHom_apply [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1)
    (hμν : μ < ν) (u : Fin (ν - μ).toNat → Matrix κ ι 𝕜) :
    blockLaurentPolyAddEquivCokerHom hσ hN hM hq hμν u =
      Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)) := by
  refine (AddEquiv.eq_symm_apply _).mp ?_
  rw [blockLaurentPolyAddEquivCokerHom_symm_mk, ← systemMatrixMulToMatrix_symm_apply,
    ← systemMatrixMulToMatrix_apply, AddEquiv.apply_symm_apply,
    ← blockLaurentPolyEquivQuotientRange_apply q hq hμν A B, LinearEquiv.symm_apply_apply]

end NormalForm

section Ext

universe w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MulSemiringAction (Multiplicative ℤ) (meromorphicGerms 𝕜 0)]

/-- If the generator of the action acts through {lean}`rescale q`, then so does the automorphism it
induces. -/
private theorem toRingEquiv_ofAdd_one_apply {q : 𝕜ˣ}
    (hτ : ∀ f, (ofAdd (1 : ℤ) : Multiplicative ℤ) • f = rescale q f) (f : meromorphicGerms 𝕜 0) :
    MulSemiringAction.toRingEquiv (Multiplicative ℤ) (meromorphicGerms 𝕜 0) (ofAdd (1 : ℤ)) f =
      rescale q f :=
  (MulSemiringAction.toRingEquiv_apply_apply _ _ _ _).trans (hτ f)

variable [HasExt.{w} (FrobeniusModuleCat (MulSemiringAction.toRingEquiv (Multiplicative ℤ)
    (meromorphicGerms 𝕜 0) (ofAdd (1 : ℤ)) : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0))]
  {q : 𝕜ˣ} {N M : FrobeniusModuleCat (MulSemiringAction.toRingEquiv (Multiplicative ℤ)
    (meromorphicGerms 𝕜 0) (ofAdd (1 : ℤ)) : meromorphicGerms 𝕜 0 →+* meromorphicGerms 𝕜 0)}
  {b : Basis ι (meromorphicGerms 𝕜 0) N.carrier} {c : Basis κ (meromorphicGerms 𝕜 0) M.carrier}
  {μ ν : ℤ} {A : GL κ 𝕜} {B : GL ι 𝕜}
  (hτ : ∀ f, (ofAdd (1 : ℤ) : Multiplicative ℤ) • f = rescale q f)
  (hN : (N.systemMatrix b).val =
    coordinate (0 : 𝕜) ^ (-ν) • B.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
  (hM : (M.systemMatrix c).val =
    coordinate (0 : 𝕜) ^ (-μ) • A.val.map (algebraMap 𝕜 (meromorphicGerms 𝕜 0)))
include hτ hN hM

/-- *Extensions in increasing slope order split.* For the shift generating an action of
{lean}`Multiplicative ℤ`, if the source has the smaller slope $`\nu < \mu`, $`\|q\| < 1` and
{lean}`𝕜` is complete, then $`\operatorname{Ext}^1(N, M)` vanishes. -/
theorem subsingleton_extOne_of_lt [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hνμ : ν < μ) :
    Subsingleton (Ext.{w} N M 1) := by
  have := Module.Free.of_basis b
  have hsurj :=
    (homFrobeniusSubOne_bijective_of_lt (toRingEquiv_ofAdd_one_apply hτ) hN hM hq hνμ).2
  have : Subsingleton ((N.carrier →ₗ[meromorphicGerms 𝕜 0] M.carrier) ⧸
      LinearMap.range (homFrobeniusSubOne N M)) :=
    Submodule.Quotient.subsingleton_iff.mpr (LinearMap.range_eq_top.mpr hsurj)
  exact (extOneAddEquivCokerHom N M).injective.subsingleton

/-- *$`\operatorname{Ext}^1` for an increasing slope gap.* For the shift generating an action of
{lean}`Multiplicative ℤ`, if the target has the smaller slope $`\mu < \nu`, $`\|q\| < 1` and
{lean}`𝕜` is complete, then $`\operatorname{Ext}^1(N, M)` is identified with $`\nu - \mu` copies of
{lean}`Matrix κ ι 𝕜`: a tuple $`U` goes to the class of the cocycle with matrix
$`A_M^{-1} \sum_{-\nu \le \mathcal{l} < -\mu} U_{\mathcal{l}} z^{\mathcal{l}}`. -/
def blockLaurentPolyAddEquivExtOne [CompleteSpace 𝕜] (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν) :
    (Fin (ν - μ).toNat → Matrix κ ι 𝕜) ≃+ Ext.{w} N M 1 :=
  have := Module.Free.of_basis b
  (blockLaurentPolyAddEquivCokerHom (toRingEquiv_ofAdd_one_apply hτ) hN hM hq hμν).trans
    (extOneAddEquivCokerHom N M).symm

/-- Under {name}`extOneAddEquivCokerHom`, a Laurent polynomial tuple $`U` goes to the class of the
map with matrix $`A_M^{-1} \sum_{-\nu \le \mathcal{l} < -\mu} U_{\mathcal{l}} z^{\mathcal{l}}`. -/
@[simp]
theorem extOneAddEquivCokerHom_blockLaurentPolyAddEquivExtOne [CompleteSpace 𝕜]
    (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν)
    (u : Fin (ν - μ).toNat → Matrix κ ι 𝕜) :
    extOneAddEquivCokerHom N M (blockLaurentPolyAddEquivExtOne hτ hN hM hq hμν u) =
      Submodule.Quotient.mk (Matrix.toLin b c
        (((M.systemMatrix c)⁻¹).val * blockLaurentPolyToGerm μ ν u)) :=
  ((extOneAddEquivCokerHom N M).apply_symm_apply _).trans
    (blockLaurentPolyAddEquivCokerHom_apply _ hN hM hq hμν u)

/-- The Laurent polynomial coordinates of the extension class of a cocycle {lean}`f` are those of
the class of $`A_M X_f` in the cokernel of the block operator, where $`X_f` is the matrix of
{lean}`f`. -/
@[simp]
theorem blockLaurentPolyAddEquivExtOne_symm_extOneAddEquivCokerHom_symm_mk [CompleteSpace 𝕜]
    (hq : ‖(q : 𝕜)‖ < 1) (hμν : μ < ν)
    (f : N.carrier →ₗ[meromorphicGerms 𝕜 0] M.carrier) :
    (blockLaurentPolyAddEquivExtOne hτ hN hM hq hμν).symm
        ((extOneAddEquivCokerHom N M).symm (Submodule.Quotient.mk f)) =
      (blockLaurentPolyEquivQuotientRange q hq hμν A B).symm
        (Submodule.Quotient.mk ((M.systemMatrix c).val * LinearMap.toMatrix b c f)) := by
  have hσ := toRingEquiv_ofAdd_one_apply hτ
  rw [AddEquiv.symm_apply_eq, AddEquiv.symm_apply_eq]
  refine Eq.trans ?_
    (extOneAddEquivCokerHom_blockLaurentPolyAddEquivExtOne hτ hN hM hq hμν _).symm
  rw [← blockLaurentPolyAddEquivCokerHom_apply hσ hN hM hq hμν,
    ← blockLaurentPolyAddEquivCokerHom_symm_mk hσ hN hM hq hμν, AddEquiv.apply_symm_apply]

end Ext

end TauCeti.FrobeniusModuleCat
