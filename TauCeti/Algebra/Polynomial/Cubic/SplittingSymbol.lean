/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import TauCeti.RingTheory.MvPolynomial.FactorizationType
import TauCeti.Algebra.BigOperators.Multiset.WeightedSum
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.MvPolynomial.Prime
import scripts.DocRoles

set_option doc.verso true

/-!
# The splitting symbol of a binary cubic form

A nonzero binary cubic form $`f = a u^3 + b u^2 v + c u v^2 + d v^3` over a field $`K` factors in
$`K[u, v]` into irreducible binary forms. Its *splitting symbol* {forward}`Cubic.splittingSymbol` of
$`P` is the multiset of pairs $`(f_i, e_i)` of the degrees and multiplicities of the distinct
irreducible factors, the factorization type {name}`MvPolynomial.factorizationType` of $`f`. Over a
finite field $`\mathbb{F}_p`, an irreducible factor of degree $`f_i` and multiplicity $`e_i`
corresponds to a Frobenius orbit of $`f_i` zeros of $`f` on the projective line over an algebraic
closure, each of multiplicity $`e_i`; for the reduction modulo $`p` of an integral form this is the
splitting symbol $`(f, p)` of Davenport and Heilbronn, written $`(111)`, $`(12)`, $`(3)`, $`(1^21)`
and $`(1^3)`.

Since $`\sum f_i e_i = 3`, a nonzero form has one of these five symbols
({forward}`Cubic.splittingSymbol_eq_or`), and the symbol is an invariant of the determinant-twisted
$`\operatorname{GL}_2(K)`-action ({forward}`Cubic.splittingSymbol_smul`): the action is an
invertible linear change of variables followed by a scalar, which permutes the irreducible factors
preserving their degrees and multiplicities. The leading coefficient may vanish; the factor $`v`
then accounts for the zero $`(1 : 0)` at infinity. The zero form has the empty symbol.

## Main definitions

* {forward}`Cubic.splittingSymbol` of $`P`: the multiset of pairs (degree, multiplicity) of the
  irreducible factors of the binary cubic form of $`P`.

## Main results

* {forward}`Cubic.splittingSymbol_smul`: the symbol is invariant under the twisted
  $`\operatorname{GL}_2(K)`-action.
* {forward}`Cubic.sum_map_mul_splittingSymbol`: $`\sum f_i e_i = 3` for a nonzero form.
* {forward}`Cubic.splittingSymbol_eq_zero_iff`: only the zero form has the empty symbol.
* {forward}`Cubic.splittingSymbol_eq_or`: a nonzero form has one of the five symbols $`(111)`,
  $`(12)`, $`(3)`, $`(1^21)` and $`(1^3)`.
* {forward}`Cubic.splittingSymbol_of_irreducible`, {forward}`Cubic.splittingSymbol_u_mul_v_mul_sub`,
  {forward}`Cubic.splittingSymbol_u_sq_mul_v`, {forward}`Cubic.splittingSymbol_u_cube` and
  {forward}`Cubic.splittingSymbol_v_cube`: the symbols $`(3)`, $`(111)`, $`(1^21)` and $`(1^3)` of
  an irreducible form and of $`u v (u - v)`, $`u^2 v`, $`u^3` and $`v^3`.

## References

* H. Davenport and H. Heilbronn, _On the density of discriminants of cubic fields. II_,
  Proc. Roy. Soc. London Ser. A *322* (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. *193* (2013), 439–499, §4.
-/

public section

open MvPolynomial Matrix

namespace Cubic

variable {K : Type*} [Field K]

/-- The *splitting symbol* of a binary cubic form $`a u^3 + b u^2 v + c u v^2 + d v^3`: the multiset
of pairs $`(f_i, e_i)` of the degrees $`f_i` and multiplicities $`e_i` of its distinct irreducible
factors in $`K[u, v]`, counted up to scalars. For a nonzero form $`\sum f_i e_i = 3`; the zero form
has the empty symbol. -/
noncomputable def splittingSymbol (P : Cubic K) : Multiset (ℕ × ℕ) :=
  (P.toPoly.homogenize 3).factorizationType

/-- The splitting symbol is the factorization type of the binary cubic form. -/
theorem splittingSymbol_eq_factorizationType (P : Cubic K) :
    P.splittingSymbol = (P.toPoly.homogenize 3).factorizationType :=
  (rfl)

/-- The zero form has the empty splitting symbol. -/
@[simp]
theorem splittingSymbol_zero : (0 : Cubic K).splittingSymbol = 0 := by
  rw [splittingSymbol, homogenize_toPoly_eq_zero_iff.mpr rfl, factorizationType_zero]

/-- *Invariance of the splitting symbol.* The twisted action
$`(g \cdot f)(u, v) = \det(g)^{-1} f((u, v) g)` of $`\operatorname{GL}_2(K)` preserves the splitting
symbol. -/
@[simp]
theorem splittingSymbol_smul (g : GL (Fin 2) K) (P : Cubic K) :
    (g • P).splittingSymbol = P.splittingSymbol := by
  set gt : GL (Fin 2) K := (GeneralLinearGroup.transposeMulEquiv (Fin 2) g).unop
  have hgt : (gt : Matrix (Fin 2) (Fin 2) K) = (g : Matrix (Fin 2) (Fin 2) K)ᵀ := by
    simp [gt]
  rw [splittingSymbol, splittingSymbol, homogenize_toPoly_smul, ← hgt,
    (associated_unit_mul_left _ _
      ((GeneralLinearGroup.det g)⁻¹.isUnit.map C)).factorizationType_eq,
    ← linearSubstAlgEquiv_apply]
  exact factorizationType_map_mulEquiv (linearSubstAlgEquiv gt).toMulEquiv
    (fun q ↦ by simp) _

/-- For a nonzero form, the degrees weighted by the multiplicities add up to three:
$`\sum f_i e_i = 3`. -/
@[simp]
theorem sum_map_mul_splittingSymbol {P : Cubic K} (hP : P ≠ 0) :
    (P.splittingSymbol.map fun x ↦ x.1 * x.2).sum = 3 := by
  rw [splittingSymbol, sum_map_mul_factorizationType, totalDegree_homogenize_toPoly hP]

/-- Only the zero form has the empty splitting symbol. -/
@[simp]
theorem splittingSymbol_eq_zero_iff {P : Cubic K} : P.splittingSymbol = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ by_contra fun hP ↦ ?_, fun h ↦ h ▸ splittingSymbol_zero⟩
  simpa [h] using sum_map_mul_splittingSymbol hP

/-- *The five splitting symbols.* A nonzero binary cubic form has one of the splitting symbols
$`(111)`, $`(12)`, $`(3)`, $`(1^21)` and $`(1^3)`. -/
theorem splittingSymbol_eq_or {P : Cubic K} (hP : P ≠ 0) :
    P.splittingSymbol = {(1, 1), (1, 1), (1, 1)} ∨ P.splittingSymbol = {(1, 1), (2, 1)} ∨
      P.splittingSymbol = {(3, 1)} ∨ P.splittingSymbol = {(1, 2), (1, 1)} ∨
      P.splittingSymbol = {(1, 3)} :=
  Multiset.eq_or_of_sum_map_mul_eq_three (fun _ hx ↦ pos_fst_of_mem_factorizationType hx)
    (fun _ hx ↦ pos_snd_of_mem_factorizationType hx) (sum_map_mul_splittingSymbol hP)

/-- A form that is irreducible in $`K[u, v]` has the splitting symbol $`(3)`. -/
theorem splittingSymbol_of_irreducible {P : Cubic K} (h : Irreducible (P.toPoly.homogenize 3)) :
    P.splittingSymbol = {(3, 1)} := by
  have hP : P ≠ 0 := by
    rintro rfl
    exact h.ne_zero (by simp)
  rw [splittingSymbol, factorizationType_of_irreducible h, totalDegree_homogenize_toPoly hP]

section Representatives

/-- The form $`u v (u - v)` has the splitting symbol $`(111)`. -/
theorem splittingSymbol_u_mul_v_mul_sub : (⟨0, 1, -1, 0⟩ : Cubic K).splittingSymbol =
    {(1, 1), (1, 1), (1, 1)} := by
  have h : (⟨0, 1, -1, 0⟩ : Cubic K).toPoly.homogenize 3 = X 0 * X 1 * (X 0 - X 1) := by
    simp only [homogenize_toPoly, map_zero, map_one, map_neg]
    ring
  have h01 : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (X_dvd_X.not.mpr (by decide))
  have h0 : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) := by
    simpa only [mul_one] using (IsRelPrime.mul_sub_left_right_iff (z := 1)).mpr h01
  have h1 : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) := by
    simpa only [mul_one] using (IsRelPrime.sub_mul_left_right_iff (z := 1)).mpr h01.symm
  rw [splittingSymbol, h, factorizationType_mul (IsRelPrime.mul_left_iff.mpr ⟨h0, h1⟩),
    factorizationType_mul h01, factorizationType_of_irreducible prime_X.irreducible,
    factorizationType_of_irreducible prime_X.irreducible,
    factorizationType_of_irreducible (prime_X_sub_X (by decide : (0 : Fin 2) ≠ 1)).irreducible,
    totalDegree_X_sub_X (by decide)]
  simp

/-- The form $`u^2 v` has the splitting symbol $`(1^21)`. -/
theorem splittingSymbol_u_sq_mul_v : (⟨0, 1, 0, 0⟩ : Cubic K).splittingSymbol =
    {(1, 2), (1, 1)} := by
  have h : (⟨0, 1, 0, 0⟩ : Cubic K).toPoly.homogenize 3 = X 0 ^ 2 * X 1 := by
    simp [homogenize_toPoly]
  have h01 : IsRelPrime (X 0 ^ 2 : MvPolynomial (Fin 2) K) (X 1) :=
    (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (X_dvd_X.not.mpr (by decide))).pow_left
  rw [splittingSymbol, h, factorizationType_mul h01, factorizationType_pow_of_irreducible
    prime_X.irreducible two_ne_zero, factorizationType_of_irreducible prime_X.irreducible]
  simp

/-- The form $`u^3` has the splitting symbol $`(1^3)`. -/
theorem splittingSymbol_u_cube : (⟨1, 0, 0, 0⟩ : Cubic K).splittingSymbol = {(1, 3)} := by
  have h : (⟨1, 0, 0, 0⟩ : Cubic K).toPoly.homogenize 3 = X 0 ^ 3 := by
    simp [homogenize_toPoly]
  simp [splittingSymbol, h, factorizationType_pow_of_irreducible prime_X.irreducible three_ne_zero]

/-- The form $`v^3` has the splitting symbol $`(1^3)`. -/
theorem splittingSymbol_v_cube : (⟨0, 0, 0, 1⟩ : Cubic K).splittingSymbol = {(1, 3)} := by
  have h : (⟨0, 0, 0, 1⟩ : Cubic K).toPoly.homogenize 3 = X 1 ^ 3 := by
    simp [homogenize_toPoly]
  simp [splittingSymbol, h, factorizationType_pow_of_irreducible prime_X.irreducible three_ne_zero]

end Representatives

end Cubic
