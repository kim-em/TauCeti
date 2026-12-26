/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of a rational Weyl module is a Laurent symmetric polynomial

A Young diagram has nonnegative row lengths, so Schur polynomials only reach the _polynomial_
representations of $`\operatorname{GL} n`. The character of the rational Weyl module $`V_\lambda`,
built by {name}`TauCeti.rationalWeylRep` from $`k`, $`n` and $`\lambda` of a general dominant weight
$`\lambda` is instead a *Laurent* symmetric polynomial on the diagonal torus: with $`m = \lambda_n`
the determinant-twist exponent ({name}`TauCeti.DominantWeight.detShift`) and $`\mu` the polynomial
part of $`\lambda` ({name}`TauCeti.DominantWeight.detShiftShape`),

$`\chi_{V_\lambda}(\operatorname{diag}(t)) = (\prod_i t_i)^m \cdot s_\mu(t)`,

the determinant character to a possibly negative power times a genuine Schur polynomial.  That is
{forward}`TauCeti.char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly`.

The presentation of $`\lambda` as a shifted diagram is not unique unless the diagram is required to
have at most $`n - 1` rows, and the formula does not care which presentation is used:
{forward}`TauCeti.char_rationalWeylRep_shift_weightOfShape_diagonal` evaluates the character of
$`V_{\nu + m\cdot(1, \ldots, 1)}` as $`(\prod_i t_i)^m \cdot s_\nu(t)` for _every_ Young diagram
$`\nu` with at most $`n` rows, not only for the polynomial part. Two facts combine to give it.
Shifting a weight multiplies the torus character by a power of the determinant
({forward}`TauCeti.char_rationalWeylRep_shift_diagonal`), the twist being invisible to the
polynomial part. And a weight that is already the weight of a diagram $`\nu` needs no twist at all:
the rational Weyl module of {forward_lean}`TauCeti.weightOfShape n ν` has the same character as the
Weyl module $`\mathbb{S}^{\nu}(k^n)`
({forward}`TauCeti.char_rationalWeylRep_weightOfShape_diagonal`), even when $`\nu` has a nonzero
$`n`-th row and the canonical presentation therefore carries a nontrivial determinant twist. That
last identity is the representation-theoretic reading of
{name}`TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add`: the full column block that the
canonical presentation strips off the diagram is exactly the determinant character it puts back.

Identifying $`V_\lambda`, built by {name}`TauCeti.rationalWeylRep` from $`k`, $`n` and $`\lambda` as
_the_ irreducible of highest weight $`\lambda` belongs to the highest-weight classification and is
not claimed here, so these are statements about the construction, not yet about a classified
irreducible.

## Main results

* {forward}`TauCeti.char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly` and its bundled form
  {forward}`TauCeti.char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly`: *the torus character
  of a rational Weyl module is a determinant twist of a Schur polynomial*.
* {forward}`TauCeti.char_rationalWeylRep_shift_diagonal` and its bundled form
  {forward}`TauCeti.char_rationalWeylFDRep_shift_diagonal`: shifting the weight by $`m` multiplies
  the torus character by the $`m`-th power of the determinant.
* {forward}`TauCeti.char_rationalWeylRep_weightOfShape_diagonal` and its bundled form
  {forward}`TauCeti.char_rationalWeylFDRep_weightOfShape_diagonal`: on the weight of a Young diagram
  the rational Weyl module has the character of the Weyl module of that diagram.
* {forward}`TauCeti.char_rationalWeylRep_shift_weightOfShape_diagonal` and its bundled form
  {forward}`TauCeti.char_rationalWeylFDRep_shift_weightOfShape_diagonal`: *the Laurent character
  read off an arbitrary presentation* $`\lambda = \nu + m\cdot(1, \ldots, 1)` of the weight.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15, where the
  rational representations of $`\operatorname{GL} n` are the determinant twists of the polynomial
  ones and their characters are the corresponding Laurent symmetric functions.
-/

public section

open Matrix MvPolynomial

namespace TauCeti

universe u

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- *The torus character of a rational Weyl module is a Laurent symmetric polynomial*: it is the
determinant character to the power $`\lambda_n` times the Schur polynomial of the polynomial part of
$`\lambda`. Both factors are needed, the power being negative exactly when $`\lambda_n` is. -/
theorem char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly (l : DominantWeight n)
    (t : Fin n → kˣ) :
    Representation.character (V := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
        (rationalWeylRep k n l) (GeneralLinearGroup.diagonal t) =
      (((∏ i, t i) ^ l.detShift : kˣ) : k) *
        eval (fun i => (t i : k)) (diagramSchurPoly n k l.detShiftShape) := by
  rw [char_rationalWeylRep, det_diagGL, char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

/-- The Laurent character of the bundled rational Weyl module, the same identity read in
{name}`FDRep`. -/
theorem char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly (l : DominantWeight n)
    (t : Fin n → kˣ) :
    (rationalWeylFDRep k n l).character (GeneralLinearGroup.diagonal t) =
      (((∏ i, t i) ^ l.detShift : kˣ) : k) *
        eval (fun i => (t i : k)) (diagramSchurPoly n k l.detShiftShape) :=
  char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly k n l t

/-- *Shifting a dominant weight by {lean}`m` twists the torus character by $`\det^m`.* The
polynomial part of a weight is unchanged by the shift, so the two characters differ by the
determinant factor alone. -/
theorem char_rationalWeylRep_shift_diagonal (l : DominantWeight n) (m : ℤ) (t : Fin n → kˣ) :
    Representation.character (V := ↥(weylModuleOfShape k n (l.shift m).detShiftShape).toSubmodule)
        (rationalWeylRep k n (l.shift m)) (GeneralLinearGroup.diagonal t) =
      (((∏ i, t i) ^ m : kˣ) : k) *
        Representation.character (V := ↥(weylModuleOfShape k n l.detShiftShape).toSubmodule)
          (rationalWeylRep k n l) (GeneralLinearGroup.diagonal t) := by
  rw [char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly,
    char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly,
    DominantWeight.detShiftShape_shift]
  cases n with
  | zero => simp
  | succ n =>
    rw [DominantWeight.detShift_shift, _root_.zpow_add, Units.val_mul]
    ring

/-- The determinant twist along a shift of the weight, for the bundled rational Weyl module. -/
theorem char_rationalWeylFDRep_shift_diagonal (l : DominantWeight n) (m : ℤ) (t : Fin n → kˣ) :
    (rationalWeylFDRep k n (l.shift m)).character (GeneralLinearGroup.diagonal t) =
      (((∏ i, t i) ^ m : kˣ) : k) * (rationalWeylFDRep k n l).character
          (GeneralLinearGroup.diagonal t) :=
  char_rationalWeylRep_shift_diagonal k n l m t

/-- *On the weight of a Young diagram the determinant twist is invisible*: the rational Weyl module
of {lean}`TauCeti.weightOfShape n ν` has the torus character of the Weyl module
$`\mathbb{S}^{\nu}(k^n)`. The canonical presentation of that weight strips the full column block of
height {lean}`n` off {lean}`ν` and records it as a power of the determinant, and
{name}`TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add` says that the two cancel. -/
theorem char_rationalWeylRep_weightOfShape_diagonal {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n)
    (t : Fin n → kˣ) :
    Representation.character
        (V := ↥(weylModuleOfShape k n (weightOfShape n ν).detShiftShape).toSubmodule)
        (rationalWeylRep k n (weightOfShape n ν)) (GeneralLinearGroup.diagonal t) =
      Representation.character (V := ↥(weylModuleOfShape k n ν).toSubmodule)
        (weylRepOfShape k n ν) (GeneralLinearGroup.diagonal t) := by
  set l := weightOfShape n ν
  obtain ⟨c, hc⟩ : ∃ c : ℕ, l.detShift = (c : ℤ) :=
    ⟨l.detShift.toNat, (Int.toNat_of_nonneg
      ((DominantWeight.isPolynomial_iff_zero_le_detShift l).mp
        (isPolynomial_weightOfShape n ν))).symm⟩
  have hrow : ∀ j < n, ν.rowLen j = l.detShiftShape.rowLen j + c := by
    intro j hj
    have hshape := DominantWeight.rowLen_detShiftShape l ⟨j, hj⟩
    have hval : l.val ⟨j, hj⟩ = (ν.rowLen j : ℤ) := weightOfShape_apply n ν ⟨j, hj⟩
    have hle := DominantWeight.detShift_le l ⟨j, hj⟩
    simp only [hval] at hshape hle
    omega
  rw [char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add k
      l.colLen_zero_detShiftShape_le hν hrow,
    hc, zpow_natCast, eval_mul, eval_pow, eval_prod]
  simp only [eval_X, Units.val_pow_eq_pow_val, Units.coe_prod]

/-- The absence of a determinant twist on the weight of a Young diagram, for the bundled rational
Weyl module. -/
theorem char_rationalWeylFDRep_weightOfShape_diagonal {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n)
    (t : Fin n → kˣ) :
    (rationalWeylFDRep k n (weightOfShape n ν)).character (GeneralLinearGroup.diagonal t) =
      (weylFDRepOfShape k n ν).character (GeneralLinearGroup.diagonal t) :=
  char_rationalWeylRep_weightOfShape_diagonal k n hν t

/-- *The Laurent character of a rational Weyl module, read off an arbitrary presentation of its
weight*: for every Young diagram {lean}`ν` with at most {lean}`n` rows and every {lean}`m`, the
torus character of $`V_{\nu + m\cdot(1, \ldots, 1)}` is $`(\prod_i t_i)^m \cdot s_\nu(t)`. The
canonical presentation {name}`TauCeti.char_rationalWeylRep_diagonal_eq_eval_diagramSchurPoly` is the
case where {lean}`ν` has at most $`n - 1` rows; here the number of rows is only bounded by
{lean}`n`, so the shift {lean}`m` need not be the last entry of the weight. -/
theorem char_rationalWeylRep_shift_weightOfShape_diagonal {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ n) (m : ℤ) (t : Fin n → kˣ) :
    Representation.character
        (V := ↥(weylModuleOfShape k n ((weightOfShape n ν).shift m).detShiftShape).toSubmodule)
        (rationalWeylRep k n ((weightOfShape n ν).shift m)) (GeneralLinearGroup.diagonal t) =
      (((∏ i, t i) ^ m : kˣ) : k) * eval (fun i => (t i : k)) (diagramSchurPoly n k ν) := by
  rw [char_rationalWeylRep_shift_diagonal, char_rationalWeylRep_weightOfShape_diagonal k n hν,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]

/-- The Laurent character read off an arbitrary presentation, for the bundled rational Weyl
module. -/
theorem char_rationalWeylFDRep_shift_weightOfShape_diagonal {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ n) (m : ℤ) (t : Fin n → kˣ) :
    (rationalWeylFDRep k n ((weightOfShape n ν).shift m)).character
        (GeneralLinearGroup.diagonal t) =
      (((∏ i, t i) ^ m : kˣ) : k) * eval (fun i => (t i : k)) (diagramSchurPoly n k ν) :=
  char_rationalWeylRep_shift_weightOfShape_diagonal k n hν m t

end TauCeti
