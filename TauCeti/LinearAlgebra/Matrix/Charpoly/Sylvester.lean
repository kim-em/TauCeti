/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Algebra.Sylvester
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Polynomial.LinearFactor.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Sylvester equations and reordering of linear matrix factors

Let $`X` and $`Y` be square matrices over a commutative ring $`R` whose characteristic polynomials
are coprime. By Sylvester's theorem the operator
$`\Lambda \mapsto Y \cdot \Lambda - \Lambda \cdot X` is invertible, so the equation
$`Y \cdot \Lambda - \Lambda \cdot X = Z` has a unique solution for every $`Z`. Over an algebraically
closed field coprimality means that $`X` and $`Y` have no common eigenvalue.

This governs the reordering of the monic linear factors $`\operatorname{charmatrix}(X) = z(I) - X`
and $`\operatorname{charmatrix}(Y) = z(I) - Y` of a matrix polynomial. Let $`\Lambda` solve
$`Y \cdot \Lambda - \Lambda \cdot X = 1`. If $`\Lambda` is invertible, then with
$`S = X + \Lambda^{-1} = \Lambda^{-1} Y \Lambda` and
$`T = Y - \Lambda^{-1} = \Lambda X \Lambda^{-1}`,
```
(z I - X) (z I - Y) = (z I - S) (z I - T),
```
where $`S` has the characteristic polynomial of $`Y` and $`T` that of $`X`. Such a factorization
with exchanged characteristic polynomials is unique, and it exists exactly when $`\Lambda` is
invertible. Over a field the reordering therefore exists exactly where $`\det \Lambda \ne 0`.

## Main results

* {forward}`Matrix.isUnit_mulLeft_sub_mulRight_of_isCoprime`,
  {forward}`Matrix.existsUnique_mul_sub_mul_eq_of_isCoprime`: Sylvester's theorem for matrices with
  coprime characteristic polynomials.
* {forward}`Matrix.existsUnique_mul_sub_mul_eq_of_isAlgClosed`: the same over an algebraically
  closed field, for matrices without a common eigenvalue.
* {forward}`Matrix.charmatrix_mul_charmatrix_eq_add_inv`, {forward}`Matrix.charpoly_add_inv`,
  {forward}`Matrix.charpoly_sub_inv`: the reordering identity and the exchange of characteristic
  polynomials.
* {forward}`Matrix.eq_and_eq_of_charmatrix_mul_charmatrix_eq`: uniqueness of the reordered factors.
* {forward}`Matrix.exists_charmatrix_mul_charmatrix_eq_iff_isUnit`: a reordering with exchanged
  characteristic polynomials exists if and only if the Sylvester solution $`\Lambda` is invertible.
* {forward}`Matrix.existsUnique_charmatrix_mul_charmatrix_eq`: when $`\Lambda` is invertible, the
  reordering is unique.

## References

* J. J. Sylvester, _Sur l'équation en matrices $`px = xq`_, C. R. Acad. Sci. Paris *99* (1884).
* A. Borodin, _Isomonodromy transformations of linear systems of difference equations_, Ann. of
  Math. *160* (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

section Sylvester

variable {X Y : Matrix n n R}

/-- *Sylvester's theorem for matrices.* If the characteristic polynomials of {name}`X` and {lean}`Y`
are coprime, the Sylvester operator $`\Lambda \mapsto Y \cdot \Lambda - \Lambda \cdot X` is
invertible. -/
theorem isUnit_mulLeft_sub_mulRight_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly) :
    IsUnit (LinearMap.mulLeft R Y - LinearMap.mulRight R X) :=
  LinearMap.isUnit_mulLeft_sub_mulRight (aeval_self_charpoly X)
    (isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm)

/-- If the characteristic polynomials of {name}`X` and {lean}`Y` are coprime,
$`\Lambda \mapsto Y \cdot \Lambda - \Lambda \cdot X` is injective. -/
theorem mul_sub_mul_injective_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly) :
    Function.Injective fun Λ ↦ Y * Λ - Λ * X := fun _ _ hab ↦
  ((Module.End.isUnit_iff _).1 (isUnit_mulLeft_sub_mulRight_of_isCoprime h)).1 <| by
    simpa only [LinearMap.mulLeft_sub_mulRight_apply] using hab

/-- If the characteristic polynomials of {name}`X` and {lean}`Y` are coprime, the Sylvester equation
$`Y \cdot \Lambda - \Lambda \cdot X = Z` has a unique solution $`\Lambda` for every {lean}`Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isCoprime (h : IsCoprime X.charpoly Y.charpoly)
    (Z : Matrix n n R) : ∃! Λ, Y * Λ - Λ * X = Z :=
  TauCeti.existsUnique_mul_sub_mul_eq (aeval_self_charpoly X)
    (isUnit_aeval_of_isCoprime (aeval_self_charpoly Y) h.symm) Z

/-- Over an algebraically closed field, if {name}`X` and {lean}`Y` have no common eigenvalue, the
Sylvester equation $`Y \cdot \Lambda - \Lambda \cdot X = Z` has a unique solution $`\Lambda` for
every {lean}`Z`. -/
theorem existsUnique_mul_sub_mul_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {X Y : Matrix n n K} (h : ∀ a, X.charpoly.IsRoot a → ¬Y.charpoly.IsRoot a)
    (Z : Matrix n n K) : ∃! Λ, Y * Λ - Λ * X = Z := by
  refine existsUnique_mul_sub_mul_eq_of_isCoprime
    ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K _ _).2 fun a ↦ ?_) Z
  simpa [or_iff_not_imp_left] using h a

end Sylvester

section Reordering

variable {X Y S T : Matrix n n R}

/-- *Reordering two linear matrix factors.* If $`Y \cdot \Lambda - \Lambda \cdot X = 1` for an
invertible {lean}`Λ`, then
$`(z I - X) (z I - Y) = (z I - (X + \Lambda^{-1})) (z I - (Y - \Lambda^{-1}))`. -/
theorem charmatrix_mul_charmatrix_eq_add_inv {Λ : (Matrix n n R)ˣ} (h : Y * Λ - Λ * X = 1) :
    charmatrix X * charmatrix Y =
      charmatrix (X + (↑Λ⁻¹ : Matrix n n R)) * charmatrix (Y - (↑Λ⁻¹ : Matrix n n R)) :=
  charmatrix_mul_charmatrix_eq_iff.2 <|
    X_sub_C_mul_X_sub_C_eq_iff.1 (X_sub_C_mul_X_sub_C_eq_add_inv h)

/-- If $`Y \cdot \Lambda - \Lambda \cdot X = 1` for an invertible {lean}`Λ`, the left reordered
factor $`X + \Lambda^{-1}` has the characteristic polynomial of {lean}`Y`. -/
theorem charpoly_add_inv {Λ : (Matrix n n R)ˣ} (h : Y * Λ - Λ * X = 1) :
    (X + ↑Λ⁻¹).charpoly = Y.charpoly := by
  rw [← Λ.inv_mul_mul_eq_add_inv h, coe_units_inv, charpoly_units_conj']

/-- If $`Y \cdot \Lambda - \Lambda \cdot X = 1` for an invertible {lean}`Λ`, the right reordered
factor $`Y - \Lambda^{-1}` has the characteristic polynomial of {name}`X`. -/
theorem charpoly_sub_inv {Λ : (Matrix n n R)ˣ} (h : Y * Λ - Λ * X = 1) :
    (Y - ↑Λ⁻¹).charpoly = X.charpoly := by
  rw [← Λ.mul_mul_inv_eq_sub_inv h, coe_units_inv, charpoly_units_conj]

/-- *Uniqueness of reordered factors.* If $`(z I - S)(z I - T) = (z I - S')(z I - T')` and the
characteristic polynomials of {lean}`T'` and {lean}`S` are coprime, then $`S = S'` and $`T = T'`. -/
theorem eq_and_eq_of_charmatrix_mul_charmatrix_eq {S' T' : Matrix n n R}
    (h : charmatrix S * charmatrix T = charmatrix S' * charmatrix T')
    (hc : IsCoprime T'.charpoly S.charpoly) : S = S' ∧ T = T' :=
  eq_and_eq_of_X_sub_C_mul_X_sub_C_eq
    (X_sub_C_mul_X_sub_C_eq_iff.2 (charmatrix_mul_charmatrix_eq_iff.1 h))
    (mul_sub_mul_injective_of_isCoprime hc)

/-- *Existence of a reordering.* Let the characteristic polynomials of {name}`X` and {lean}`Y` be
coprime and let $`Y \cdot \Lambda - \Lambda \cdot X = 1`. Then
$`(z I - X)(z I - Y) = (z I - S)(z I - T)` for some $`S` with the characteristic polynomial of
{lean}`Y` and $`T` with that of {name}`X` if and only if {lean}`Λ` is invertible. -/
theorem exists_charmatrix_mul_charmatrix_eq_iff_isUnit {Λ : Matrix n n R}
    (hc : IsCoprime X.charpoly Y.charpoly) (hΛ : Y * Λ - Λ * X = 1) :
    (∃ S T : Matrix n n R, S.charpoly = Y.charpoly ∧ T.charpoly = X.charpoly ∧
      charmatrix X * charmatrix Y = charmatrix S * charmatrix T) ↔ IsUnit Λ := by
  refine ⟨fun ⟨S, T, hS, hT, hST⟩ ↦ ?_, fun ⟨Λ', hΛ'⟩ ↦ ?_⟩
  · have hinv := mul_sub_eq_one_and_sub_mul_eq_one_of_X_sub_C_mul_X_sub_C_eq hΛ
      (X_sub_C_mul_X_sub_C_eq_iff.2 (charmatrix_mul_charmatrix_eq_iff.1 hST))
      (mul_sub_mul_injective_of_isCoprime (hT ▸ hc)) (mul_sub_mul_injective_of_isCoprime (hS ▸ hc))
    exact ⟨⟨Λ, S - X, hinv.1, hinv.2⟩, rfl⟩
  · subst hΛ'
    exact ⟨_, _, charpoly_add_inv hΛ, charpoly_sub_inv hΛ, charmatrix_mul_charmatrix_eq_add_inv hΛ⟩

/-- *Unique reordering.* Let the characteristic polynomials of {name}`X` and {lean}`Y` be coprime,
and let $`Y \cdot \Lambda - \Lambda \cdot X = 1` with {lean}`Λ` invertible. Then there is exactly
one pair $`(S, T)` with $`(z I - X)(z I - Y) = (z I - S)(z I - T)` such that $`S` has the
characteristic polynomial of {lean}`Y` and $`T` that of {name}`X`. -/
theorem existsUnique_charmatrix_mul_charmatrix_eq {Λ : Matrix n n R}
    (hc : IsCoprime X.charpoly Y.charpoly) (hΛ : Y * Λ - Λ * X = 1) (hu : IsUnit Λ) :
    ∃! ST : Matrix n n R × Matrix n n R, ST.1.charpoly = Y.charpoly ∧ ST.2.charpoly = X.charpoly ∧
      charmatrix X * charmatrix Y = charmatrix ST.1 * charmatrix ST.2 := by
  obtain ⟨S, T, hST⟩ := (exists_charmatrix_mul_charmatrix_eq_iff_isUnit hc hΛ).2 hu
  refine ⟨(S, T), hST, fun ⟨S', T'⟩ ⟨hS', _, h'⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_charmatrix_mul_charmatrix_eq (h'.symm.trans hST.2.2)
    (by rw [hST.2.1, hS']; exact hc)
  rfl

end Reordering

end Matrix
