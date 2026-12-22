/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.Polynomial
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of leading principal minors as functions on $`\operatorname{GL}_n`

For a partition $`c`, let $`\Delta_c = \prod_a \Delta_a^{c_a - c_{a+1}}` be the product of the
leading principal minors $`\Delta_a` of the generic matrix with weight $`c`
({name}`TauCeti.leadingMinorProd`), the highest weight vector of E. Eischen, M. Harris, J.-S. Li and
C. Skinner, Lemma 4.4.8. This file studies it as a function on $`\operatorname{GL}_n` over a
commutative ring $`R`, together with its twists

$$`F = \Delta_c \cdot \det^{e}`

by integer powers of the determinant ({forward}`TauCeti.GeneralLinear.leadingMinorFunction`), which
extend the construction from partitions $`c` to all weakly decreasing integer vectors $`c + e`.

The formulas $`\Delta_c(x y) = \chi_c(x) \Delta_c(y)` for a lower triangular $`x` and
$`\Delta_c(x y) = \Delta_c(x) \chi_c(y)` for an upper triangular $`y`, with
$`\chi_c(b) = \prod_j b_{jj}^{c_j}`, are stated for the comultiplication of
$`O(\operatorname{GL}_n)`: they are identities between functions on
$`\operatorname{GL}_n \times \operatorname{GL}_n`, that is, they hold for points $`x` and $`y` with
coefficients in every commutative $`R`-algebra, not only in $`R`. They follow from the
multiplicativity of leading principal minors
({name}`TauCeti.aeval_leadingMinorProd_mul_of_isLowerTriangular` and
{name}`TauCeti.aeval_leadingMinorProd_mul_of_isUpperTriangular`) and from the evaluation of the
comultiplication of a polynomial function at a product of two generic matrices
({name}`TauCeti.GeneralLinear.map_comul_coordinateRingMap`).

## Main declarations

* {forward}`TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular`
  and
  {forward}`TauCeti.GeneralLinear.map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular`:
  $`\Delta_c(x y) = \chi_c(x) \Delta_c(y)` for a lower triangular $`x`, and
  $`\Delta_c(x y) = \Delta_c(x) \chi_c(y)` for an upper triangular $`y`.
* {forward}`TauCeti.GeneralLinear.leadingMinorFunction`: the function $`F = \Delta_c \cdot \det^e`.
* {forward}`TauCeti.GeneralLinear.counit_leadingMinorFunction` and
  {forward}`TauCeti.GeneralLinear.leadingMinorFunction_ne_zero`: $`F` takes the value $`1` at the
  identity matrix, so it is nonzero over a nonzero ring.

## References

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, _p-adic L-functions for unitary groups_,
  Forum Math. Pi 8 (2020), Lemma 4.4.8, for the products $`\Delta_c` of leading principal minors and
  their weight.
* J. C. Jantzen, _Representations of Algebraic Groups_, 2nd ed., II.2.2 to II.2.6.
-/

public section

open scoped TensorProduct

namespace TauCeti.GeneralLinear

variable (R : Type*) [CommRing R] {n : ℕ}

section Comul

variable {R} {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- *Leading minors at a product with a lower triangular left factor.* Let {lean}`f` and {lean}`g`
be algebra maps out of the coordinate algebra of $`\operatorname{GL}_n`, with the image of the
generic matrix under {lean}`f` lower triangular. The image under $`f \otimes g` of the
comultiplication of the product $`\Delta_c` of leading principal minors is
$`\prod_j f(x_{jj})^{c_j} \otimes g(\Delta_c)`: on points with coefficients in every commutative
{lean}`R`-algebra, $`\Delta_c(x y) = \chi_c(x) \Delta_c(y)` for a lower triangular matrix $`x`. -/
theorem map_comul_coordinateRingMap_leadingMinorProd_of_isLowerTriangular
    {f : coordinateHopfAlgebra R n →ₐ[R] A}
    (hf : ((genericMatrix R n).map f).IsLowerTriangular)
    (g : coordinateHopfAlgebra R n →ₐ[R] B) (m : Fin n → ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) =
      (∏ j, f (genericMatrix R n j j) ^ leadingMinorWeight m j) ⊗ₜ[R]
        g (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m))) := by
  rw [map_comul_coordinateRingMap, aeval_leadingMinorProd_mul_of_isLowerTriangular
    (hf.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := A) (B := B)))]
  -- Pull both tensor inclusions out of the evaluation and out of the product of diagonal entries,
  -- then multiply the two pure tensors, keeping the product collected.
  simp only [Matrix.map_apply, ← MvPolynomial.comp_aeval_apply, aeval_genericMatrix, ← map_pow,
    ← map_prod]
  simp [-map_prod, -map_pow]

/-- *Leading minors at a product with an upper triangular right factor.* Let {lean}`f` and {lean}`g`
be algebra maps out of the coordinate algebra of $`\operatorname{GL}_n`, with the image of the
generic matrix under {lean}`g` upper triangular. The image under $`f \otimes g` of the
comultiplication of the product $`\Delta_c` of leading principal minors is
$`f(\Delta_c) \otimes \prod_j g(x_{jj})^{c_j}`: on points with coefficients in every commutative
{lean}`R`-algebra, $`\Delta_c(x y) = \Delta_c(x) \chi_c(y)` for an upper triangular matrix $`y`. -/
theorem map_comul_coordinateRingMap_leadingMinorProd_of_isUpperTriangular
    (f : coordinateHopfAlgebra R n →ₐ[R] A) {g : coordinateHopfAlgebra R n →ₐ[R] B}
    (hg : ((genericMatrix R n).map g).IsUpperTriangular) (m : Fin n → ℕ) :
    Algebra.TensorProduct.map f g (Coalgebra.comul (R := R)
        (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)))) =
      f (coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m))) ⊗ₜ[R]
        ∏ j, g (genericMatrix R n j j) ^ leadingMinorWeight m j := by
  rw [map_comul_coordinateRingMap, aeval_leadingMinorProd_mul_of_isUpperTriangular
    (hg.map (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B)))]
  -- Pull both tensor inclusions out of the evaluation and out of the product of diagonal entries,
  -- then multiply the two pure tensors, keeping the product collected.
  simp only [Matrix.map_apply, ← MvPolynomial.comp_aeval_apply, aeval_genericMatrix, ← map_pow,
    ← map_prod]
  simp [-map_prod, -map_pow]

end Comul

/-! ### The determinant twists -/

/-- The function $`g \mapsto \det(g)^e \prod_a \Delta_a(g)^{m_a}` on $`\operatorname{GL}_n`, where
$`\Delta_a` is the leading principal minor on the indices $`\le a`: the product of leading principal
minors with exponents {lean}`m`, times the power $`\det^e` of the determinant, for an integer
{lean}`e`. Its weight is the integer vector $`j \mapsto \sum_{a \ge j} m_a + e`: over every
commutative ring it lies in the module induced from the corresponding character of the lower
triangular Borel subgroup, it is a weight vector of this weight for the upper triangular Borel
subgroup, and it is fixed by the upper unitriangular subgroup. Over a nonzero ring it is nonzero,
hence a highest weight vector of the induced module. -/
noncomputable def leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) : coordinateHopfAlgebra R n :=
  coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) *
    ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
      coordinateHopfAlgebra R n)

/-- The defining formula of {name}`TauCeti.GeneralLinear.leadingMinorFunction`. -/
theorem leadingMinorFunction_def (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e =
      coordinateHopfAlgebraAlgEquiv R n (coordinateRingMap R n (leadingMinorProd R m)) *
        ((determinantGroupLike R n ^ e : GroupLike R (coordinateHopfAlgebra R n)) :
          coordinateHopfAlgebra R n) :=
  (rfl)

/-- The functions $`\Delta_c \cdot \det^e` take the value $`1` at the identity matrix. -/
@[simp]
theorem counit_leadingMinorFunction (m : Fin n → ℕ) (e : ℤ) :
    Coalgebra.counit (R := R) (leadingMinorFunction R m e) = 1 := by
  rw [leadingMinorFunction_def, ← Bialgebra.counitAlgHom_apply, map_mul,
    Bialgebra.counitAlgHom_apply, Bialgebra.counitAlgHom_apply,
    (GroupLike.isGroupLikeElem_val _).counit_eq_one, mul_one,
    counit_coordinateHopfAlgebraAlgEquiv_coordinateRingMap, eval_leadingMinorProd_one]

/-- Over a nonzero ring, the functions $`\Delta_c \cdot \det^e` are nonzero. -/
theorem leadingMinorFunction_ne_zero [Nontrivial R] (m : Fin n → ℕ) (e : ℤ) :
    leadingMinorFunction R m e ≠ 0 := fun h ↦
  one_ne_zero ((counit_leadingMinorFunction R m e).symm.trans (by rw [h, map_zero]))

end TauCeti.GeneralLinear
