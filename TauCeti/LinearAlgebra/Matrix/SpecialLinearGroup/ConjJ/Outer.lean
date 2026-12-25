/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Square
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ.Basic
public import TauCeti.LinearAlgebra.Matrix.Transvection.FinTwo
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# When conjugation by a coordinate reflection is an inner automorphism of $`\operatorname{SL}_2`

Conjugation by the coordinate reflection $`\operatorname{diag}(-1, 1)` is an automorphism of
$`\operatorname{SL}_2(R)` ({name}`Matrix.SpecialLinearGroup.conjJMulAut`), although
$`\operatorname{diag}(-1, 1)` has determinant $`-1`. It is inner exactly when $`-1` is a square in
$`R` ({forward}`Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_eq_one_iff`). If
$`-1 = c \cdot c`, conjugation by $`c \cdot \operatorname{diag}(-1, 1) \in \operatorname{SL}_2(R)`
has the same effect. Conversely, if conjugation by $`g \in \operatorname{SL}_2(R)` agrees with it,
then $`\operatorname{diag}(-1, 1) \cdot g` commutes with the two standard transvections, so it is a
scalar $`c` ({name}`Matrix.mem_range_scalar_of_commute_transvection_and_transpose_fin_two`), and
$`1 = \det g = -c^2`.

Since conjugation by $`\operatorname{diag}(-1, 1)` is an involution, its outer class has order two
exactly when $`-1` is not a square. This holds over every linearly ordered ring, such as
$`\mathbb{Z}`, so conjugation by $`\operatorname{diag}(-1, 1)` (equivalently, by
$`\operatorname{diag}(1, -1)`) is an outer automorphism of $`\operatorname{SL}_2(\mathbb{Z})` of
order two in $`\operatorname{OuterAut}(\operatorname{SL}_2(\mathbb{Z}))`. Under
$`\operatorname{SL}_2(\mathbb{Z}) \cong \operatorname{Mod}_{1,0}` it is the automorphism induced by
an orientation-reversing homeomorphism of the torus.

## Main results

* {forward}`Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_eq_one_iff`: conjugation by
  $`\operatorname{diag}(-1, 1)` is inner on $`\operatorname{SL}_2(R)` exactly when $`-1` is a square
  in $`R`.
* {forward}`Matrix.SpecialLinearGroup.orderOf_outerAut_mk_conjJMulAut_eq_two_iff`: its outer class
  has order two exactly when $`-1` is not a square in $`R`.
* {forward}`Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_ne_one` and
  {forward}`Matrix.SpecialLinearGroup.orderOf_outerAut_mk_conjJMulAut`: over a linearly ordered
  ring, such as $`\mathbb{Z}`, it is not inner and its outer class has order two.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The coordinate reflection $`\operatorname{diag}(-1, 1)` squares to the identity. -/
private theorem reflection_mul_self :
    (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) R) * !![-1, 0; 0, 1] = 1 := by
  simp [Matrix.one_fin_two]

/-- The scaled reflection $`c \cdot \operatorname{diag}(-1, 1)`, of determinant $`-c^2`, as an
element of $`\operatorname{SL}_2(R)` when $`-1 = c \cdot c`. -/
private def scaledReflection {c : R} (hc : -1 = c * c) : SL(2, R) :=
  .mk (c • !![-1, 0; 0, 1]) (by simp [det_fin_two, ← hc])

/-- The underlying matrix of {lean}`scaledReflection hc` is $`c \cdot \operatorname{diag}(-1, 1)`.
-/
private theorem coe_scaledReflection {c : R} (hc : -1 = c * c) :
    (scaledReflection hc : Matrix (Fin 2) (Fin 2) R) = c • !![-1, 0; 0, 1] :=
  rfl

/-- *Conjugation by $`\operatorname{diag}(-1, 1)` is inner on $`\operatorname{SL}_2(R)` exactly when
$`-1` is a square in {lean}`R`.* -/
theorem outerAut_mk_conjJMulAut_eq_one_iff :
    ((conjJMulAut : MulAut (SL(2, R))) : TauCeti.OuterAut (SL(2, R))) = 1 ↔
      IsSquare (-1 : R) := by
  rw [TauCeti.OuterAut.mk_eq_one_iff]
  let D : Matrix (Fin 2) (Fin 2) R := !![-1, 0; 0, 1]
  have hD : D * D = 1 := reflection_mul_self
  constructor
  · rintro ⟨g, hg⟩
    -- `D g` commutes with every element of `SL₂(R)`, where `D = diag(-1, 1)`.
    have hcomm (γ : SL(2, R)) : Commute (D * (g : Matrix (Fin 2) (Fin 2) R)) γ := by
      have h := congrArg (fun γ : SL(2, R) => (γ : Matrix (Fin 2) (Fin 2) R))
        (DFunLike.congr_fun hg γ)
      simp only [MulAut.conj_apply, coe_mul, conjJMulAut_apply] at h
      have hconj : (conjJ γ : Matrix (Fin 2) (Fin 2) R) = D * γ * D := coe_conjJ_eq_mul γ
      rw [hconj] at h
      have hg' : ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * g = 1 := by
        rw [← coe_mul, inv_mul_cancel, coe_one]
      calc D * g * γ = D * (g * γ * (g⁻¹ : SL(2, R))) * g := by
            simp only [Matrix.mul_assoc, hg', Matrix.mul_one]
        _ = γ * (D * g) := by
            rw [h]
            simp only [← Matrix.mul_assoc, hD, Matrix.one_mul]
    obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_transvection_and_transpose_fin_two
      (D * (g : Matrix (Fin 2) (Fin 2) R))
      (hcomm (transvection (Fin.zero_ne_one) 1))
      (hcomm (transvection (Fin.zero_ne_one) 1)ᵀ)
    refine ⟨c, ?_⟩
    have hgD : (g : Matrix (Fin 2) (Fin 2) R) = D * scalar (Fin 2) c := by
      rw [hc, ← Matrix.mul_assoc, hD, Matrix.one_mul]
    have hdet : -(c * c) = 1 := by simpa [hgD, D, det_fin_two] using g.det_coe
    linear_combination hdet
  · rintro ⟨c, hc⟩
    refine ⟨scaledReflection hc, ?_⟩
    ext1 γ
    rw [MulAut.conj_apply, conjJMulAut_apply, mul_inv_eq_iff_eq_mul]
    ext1
    -- `(c • D) * γ = (D * γ * D) * (c • D)`, where `D = diag(-1, 1)` and `D * D = 1`. Keeping `D`
    -- opaque stops `simp` from expanding the explicit matrices entrywise.
    have hconj : (conjJ γ : Matrix (Fin 2) (Fin 2) R) = D * γ * D := coe_conjJ_eq_mul γ
    have hS : (scaledReflection hc : Matrix (Fin 2) (Fin 2) R) = c • D := coe_scaledReflection hc
    simp [hconj, hS, Matrix.mul_assoc, hD, -coe_conjJ]

/-- The outer class of conjugation by $`\operatorname{diag}(-1, 1)` has order two in
$`\operatorname{OuterAut}(\operatorname{SL}_2(R))` exactly when $`-1` is not a square in {lean}`R`.
-/
theorem orderOf_outerAut_mk_conjJMulAut_eq_two_iff :
    orderOf ((conjJMulAut : MulAut (SL(2, R))) : TauCeti.OuterAut (SL(2, R))) = 2 ↔
      ¬IsSquare (-1 : R) := by
  rw [← not_congr outerAut_mk_conjJMulAut_eq_one_iff]
  refine ⟨fun h h1 ↦ by simp [h1] at h, orderOf_eq_prime ?_⟩
  rw [sq, ← QuotientGroup.mk_mul, conjJMulAut_mul_self, QuotientGroup.mk_one]

section LinearOrder

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- *Conjugation by $`\operatorname{diag}(-1, 1)` is an outer automorphism of
$`\operatorname{SL}_2(R)`* over a linearly ordered ring, such as $`\mathbb{Z}`, since $`-1` is not a
square there. -/
theorem outerAut_mk_conjJMulAut_ne_one :
    ((conjJMulAut : MulAut (SL(2, R))) : TauCeti.OuterAut (SL(2, R))) ≠ 1 :=
  outerAut_mk_conjJMulAut_eq_one_iff.not.mpr TauCeti.not_isSquare_neg_one

/-- Over a linearly ordered ring, such as $`\mathbb{Z}`, the outer class of conjugation by
$`\operatorname{diag}(-1, 1)` has order two in $`\operatorname{OuterAut}(\operatorname{SL}_2(R))`.
-/
theorem orderOf_outerAut_mk_conjJMulAut :
    orderOf ((conjJMulAut : MulAut (SL(2, R))) : TauCeti.OuterAut (SL(2, R))) = 2 :=
  orderOf_outerAut_mk_conjJMulAut_eq_two_iff.mpr TauCeti.not_isSquare_neg_one

end LinearOrder

end Matrix.SpecialLinearGroup
