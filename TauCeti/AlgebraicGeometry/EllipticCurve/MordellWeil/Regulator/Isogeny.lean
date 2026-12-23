/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.Regulator.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Cokernel
import TauCeti.GroupTheory.QuotientGroup.Index
import TauCeti.LinearAlgebra.BilinearMap.GramCongruence
import TauCeti.LinearAlgebra.FreeModule.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The regulator along an isogeny

Let $`f : W_1 \to W_2` be a nonzero morphism of elliptic curves over a field with a theory of
heights, and write $`E_1 = \operatorname{Point}(W_1) / \mathrm{torsion}` and
$`E_2 = \operatorname{Point}(W_2) / \mathrm{torsion}` for the points modulo torsion, assumed
finitely generated. The map $`E_1 \to E_2` induced by $`f`, again written $`f`, is injective, its
image has finite index, and $`E_1`, $`E_2` have the same rank $`r`; these facts are proved in
{module}`TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.PointModTorsion.Isogeny`. This file
proves how the regulator changes along $`f`:

  $`\operatorname{Reg}(W_1) \cdot (\deg f)^r = [E_2 : f E_1]^2 \cdot \operatorname{Reg}(W_2)`.

Indeed, by {name}`TauCeti.Isogeny.Hom.neronTatePairing_pointMap` the Néron–Tate pairing satisfies
$`\langle f P, f Q\rangle = \deg f \cdot \langle P, Q\rangle`. So on a basis $`(P_i)` of $`E_1` the
Gram matrix of $`(f P_i)` is $`\deg f` times the Gram matrix of $`(P_i)`. Expanding $`(f P_i)` in a
basis of $`E_2` instead writes it as $`M^T G M` for the matrix $`M` of $`f`, whose determinant is
$`\pm [E_2 : f E_1]`. Since $`[E_2 : f E_1] \cdot [E_1 : \hat{f} E_2] = (\deg f)^r`, this is
equivalent to the symmetric form

  $`\operatorname{Reg}(W_1) \cdot [E_1 : \hat{f} E_2] = [E_2 : f E_1] \cdot \operatorname{Reg}(W_2)`,

the regulator part of Cassels' theorem that the Birch and Swinnerton-Dyer quotient is invariant
under isogeny. The indices here are those of the free quotients. Neither statement needs the
Néron–Tate pairing to be positive definite.

The Birch and Swinnerton-Dyer quotient involves the regulator through
$`\operatorname{Reg}(W) / \#W(F)_{\mathrm{tors}}^2`, and Cassels' proof compares the global points
through the cokernel/kernel ratios of $`f` and $`\hat{f}` on the points themselves, not on the free
quotients. Combining the symmetric form with the torsion correction
{name}`TauCeti.Isogeny.Hom.index_range_mul_card_torsion`, for $`f` and for $`\hat{f}`, gives

  $`\operatorname{Reg}(W_1) / \#W_1(F)_{\mathrm{tors}}^2 \cdot (\#\operatorname{coker} \hat{f} / \#\ker \hat{f}) = (\#\operatorname{coker} f / \#\ker f) \cdot \operatorname{Reg}(W_2) / \#W_2(F)_{\mathrm{tors}}^2`,

with $`\#\operatorname{coker} f = [W_2(F) : f W_1(F)]` and $`\#\ker f` the order of the kernel of
$`f` on points. No finiteness of the torsion is assumed: the torsion subgroups of $`W_1` and $`W_2`
are finite or infinite together, and in the infinite case both sides read $`0`.

## Main results

* {forward}`TauCeti.Isogeny.Hom.regulator_mul_degree_pow_eq_index_sq_mul_regulator`:
  $`\operatorname{Reg}(W_1) \cdot (\deg f)^r = [E_2 : f E_1]^2 \cdot \operatorname{Reg}(W_2)`.
* {forward}`TauCeti.Isogeny.Hom.regulator_mul_index_dual_eq_index_mul_regulator`:
  $`\operatorname{Reg}(W_1) \cdot [E_1 : \hat{f} E_2] = [E_2 : f E_1] \cdot \operatorname{Reg}(W_2)`.
* {forward}`TauCeti.Isogeny.Hom.regulator_div_card_torsion_sq_mul_index_dual_div_card_ker_eq`: the
  transformation of $`\operatorname{Reg}(W) / \#W(F)_{\mathrm{tors}}^2` by the cokernel/kernel
  ratios of $`f` and $`\hat{f}`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], VIII.9 and III.6.
* J. W. S. Cassels, *Arithmetic on curves of genus 1. VIII. On conjectures of Birch and
  Swinnerton-Dyer*, J. Reine Angew. Math. 217 (1965), 180–199.
-/

public section

open Height Matrix Module WeierstrassCurve.Affine

namespace TauCeti.Isogeny.Hom

variable {F : Type*} [Field F] [DecidableEq F] [AdmissibleAbsValues F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
  [Module.Finite ℤ (PointModTorsion W₁)] [Module.Finite ℤ (PointModTorsion W₂)]

/-- *The regulator along an isogeny*: for a nonzero morphism $`f : W_1 \to W_2` and $`r` the rank,
$`\operatorname{Reg}(W_1) \cdot (\deg f)^r = [E_2 : f E_1]^2 \cdot \operatorname{Reg}(W_2)`, where
$`[E_2 : f E_1]` is the index of the image of the points of {lean}`W₁` modulo torsion in the points
of {lean}`W₂` modulo torsion. -/
theorem regulator_mul_degree_pow_eq_index_sq_mul_regulator {f : Hom W₁ W₂} (hf : f ≠ 0) :
    regulator W₁ * (f.degree : ℝ) ^ finrank ℤ (PointModTorsion W₁) =
      ((LinearMap.range f.pointModTorsionMap).toAddSubgroup.index : ℝ) ^ 2 * regulator W₂ := by
  let b₁ := finBasisOfFinrankEq ℤ (PointModTorsion W₁) rfl
  let b₂ := finBasisOfFinrankEq ℤ (PointModTorsion W₂) (finrank_pointModTorsion_eq hf).symm
  -- the Gram matrix of `(f Pᵢ)`, computed once through `⟨f x, f y⟩ = deg f · ⟨x, y⟩` and once by
  -- expanding `f Pᵢ` in the basis `b₂`
  have hgram : (f.degree : ℝ) • neronTateGramMatrix W₁ b₁ =
      ((LinearMap.toMatrix b₁ b₂ f.pointModTorsionMap).map (algebraMap ℤ ℝ))ᵀ *
        neronTateGramMatrix W₂ b₂ * (LinearMap.toMatrix b₁ b₂ f.pointModTorsionMap).map
          (algebraMap ℤ ℝ) := by
    rw [neronTateGramMatrix_eq_toMatrix₂Aux, neronTateGramMatrix_eq_toMatrix₂Aux,
      ← LinearMap.toMatrix₂Aux_compl₁₂]
    ext i j
    simp
  have hdet := congrArg Matrix.det hgram
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin,
    algebraMap_int_eq, ← RingHom.mapMatrix_apply, ← RingHom.map_det, eq_intCast] at hdet
  rw [regulator_eq_abs_det_neronTateGramMatrix W₁ b₁,
    regulator_eq_abs_det_neronTateGramMatrix W₂ b₂,
    LinearMap.index_range_eq_natAbs_det_toMatrix b₁ b₂ f.pointModTorsionMap,
    Nat.cast_natAbs, Int.cast_abs]
  have hd : (0 : ℝ) ≤ (f.degree : ℝ) ^ finrank ℤ (PointModTorsion W₁) := by positivity
  calc _ = |(f.degree : ℝ) ^ finrank ℤ (PointModTorsion W₁) * (neronTateGramMatrix W₁ b₁).det| := by
        rw [abs_mul, abs_of_nonneg hd, mul_comm]
    _ = _ := by
        rw [hdet, abs_mul, abs_mul, sq]
        ring

/-- *The regulator along an isogeny, in Cassels' form*: for a nonzero morphism $`f : W_1 \to W_2`,
$`\operatorname{Reg}(W_1) \cdot [E_1 : \hat{f} E_2] = [E_2 : f E_1] \cdot \operatorname{Reg}(W_2)`,
where the indices are those of the images of the points modulo torsion under {lean}`f` and its dual.
-/
theorem regulator_mul_index_dual_eq_index_mul_regulator {f : Hom W₁ W₂} (hf : f ≠ 0) :
    regulator W₁ * (LinearMap.range f.dual.pointModTorsionMap).toAddSubgroup.index =
      (LinearMap.range f.pointModTorsionMap).toAddSubgroup.index * regulator W₂ := by
  have h := regulator_mul_degree_pow_eq_index_sq_mul_regulator hf
  have hidx := index_mul_index_dual_eq_degree_pow hf
  have hne : ((LinearMap.range f.pointModTorsionMap).toAddSubgroup.index : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (index_range_pointModTorsionMap_ne_zero hf)
  rw [← Nat.cast_inj (R := ℝ), Nat.cast_mul, Nat.cast_pow] at hidx
  rw [← hidx] at h
  refine mul_left_cancel₀ hne ?_
  linear_combination h

/-- *The regulator over the squared torsion order along an isogeny*: for a nonzero morphism
$`f : W_1 \to W_2`,

  $`\operatorname{Reg}(W_1) / \#W_1(F)_{\mathrm{tors}}^2 \cdot (\#\operatorname{coker} \hat{f} / \#\ker \hat{f}) = (\#\operatorname{coker} f / \#\ker f) \cdot \operatorname{Reg}(W_2) / \#W_2(F)_{\mathrm{tors}}^2`,

where $`\#\operatorname{coker} f` is the index of $`f(W_1(F))` in $`W_2(F)` and $`\#\ker f` is the
order of the kernel of {lean}`f` on points, and similarly for the dual $`\hat{f}`. This is the
transformation of the regulator and torsion factor $`\operatorname{Reg} / \#\mathrm{tors}^2` of the
Birch and Swinnerton-Dyer quotient under isogeny. Orders and indices are read as $`0` when infinite.
The kernels are finite and the images modulo torsion have finite index, so the torsion subgroups of
{lean}`W₁` and {lean}`W₂` are finite or infinite together, and when they are infinite both sides
read $`0`. -/
theorem regulator_div_card_torsion_sq_mul_index_dual_div_card_ker_eq {f : Hom W₁ W₂}
    (hf : f ≠ 0) :
    regulator W₁ / Nat.card (AddCommGroup.torsion W₁.Point) ^ 2 *
        (f.dual.pointMapHom.range.index / Nat.card f.dual.pointMapHom.ker) =
      f.pointMapHom.range.index / Nat.card f.pointMapHom.ker *
        (regulator W₂ / Nat.card (AddCommGroup.torsion W₂.Point) ^ 2) := by
  have hf' : f.dual ≠ 0 := dual_eq_zero_iff.not.2 hf
  -- the torsion corrections for `f` and `f̂`, against the indices modulo torsion
  have h₁ := f.index_range_mul_card_torsion hf
  have h₂ := f.dual.index_range_mul_card_torsion hf'
  simp only [AddSubgroup.index_map_mk'_eq_index_sup, ← index_range_pointModTorsionMap] at h₁ h₂
  have := f.finite_ker_pointMapHom hf
  have := f.dual.finite_ker_pointMapHom hf'
  have hk₁ : Nat.card f.pointMapHom.ker ≠ 0 := Nat.card_pos.ne'
  have hk₂ : Nat.card f.dual.pointMapHom.ker ≠ 0 := Nat.card_pos.ne'
  have hi₁ := index_range_pointModTorsionMap_ne_zero hf
  have hi₂ := index_range_pointModTorsionMap_ne_zero hf'
  by_cases ht₁ : Nat.card (AddCommGroup.torsion W₁.Point) = 0
  · -- infinite torsion on `W₁` forces infinite torsion on `W₂`, and both sides vanish
    have ht₂ : Nat.card (AddCommGroup.torsion W₂.Point) = 0 := by
      by_contra ht₂
      rw [ht₁, mul_zero] at h₁
      exact mul_ne_zero (mul_ne_zero hi₁ ht₂) hk₁ h₁.symm
    simp [ht₁, ht₂]
  · have ht₂ : Nat.card (AddCommGroup.torsion W₂.Point) ≠ 0 := by
      intro ht₂
      rw [ht₂, mul_zero] at h₂
      exact mul_ne_zero (mul_ne_zero hi₂ ht₁) hk₂ h₂.symm
    have hreg := regulator_mul_index_dual_eq_index_mul_regulator hf
    rw [← Nat.cast_inj (R := ℝ)] at h₁ h₂
    push_cast at h₁ h₂
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    -- cross-multiplied, the identity is a combination of the two torsion corrections and the
    -- symmetric form of the regulator transformation
    linear_combination
      regulator W₁ * Nat.card f.pointMapHom.ker * (Nat.card (AddCommGroup.torsion W₂.Point) : ℝ) *
          h₂ +
        Nat.card f.pointMapHom.ker * Nat.card (AddCommGroup.torsion W₂.Point) *
          Nat.card (AddCommGroup.torsion W₁.Point) * (Nat.card f.dual.pointMapHom.ker : ℝ) * hreg -
        regulator W₂ * Nat.card (AddCommGroup.torsion W₁.Point) *
          (Nat.card f.dual.pointMapHom.ker : ℝ) * h₁

end TauCeti.Isogeny.Hom
