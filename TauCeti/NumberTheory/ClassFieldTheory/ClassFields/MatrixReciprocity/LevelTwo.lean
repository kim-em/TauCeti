/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
import TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Two.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Level-two multiplication-matrix reciprocity over the Hilbert class field

For a number field $`K` and a ring isomorphism
$`e : \mathcal{O}_K \simeq_{+*} \operatorname{QuadraticAlgebra}(\mathbb{Z}, a, b)` with
$`\operatorname{discr}(a, b) < -4`, $`\operatorname{unitPeriodMatrixSubgroup}(a, b, 2) = \bot`
({name}`QuadraticAlgebra.unitPeriodMatrixSubgroup_two_eq_bot_of_discr_lt_neg_four`), so the
level-$`2` multiplication-matrix group {name}`QuadraticAlgebra.periodMatrixGroup` of $`a` and $`b`
cast to {name}`ZMod` $`2` itself identifies with
$`\operatorname{Gal}(\operatorname{rayClassField}(\operatorname{Modulus.spanNat}(K, 2)) / \operatorname{hilbertClassField}(K))`:

* {forward}`TauCeti.ClassFieldTheory.periodMatrixArtinEquivTwo`: group isomorphism
  from {name}`QuadraticAlgebra.periodMatrixGroup` of $`a` and $`b` cast to {name}`ZMod` $`2` onto
  this Galois group.
* {forward}`TauCeti.ClassFieldTheory.periodMatrixArtinEquivTwo_apply`: evaluation via
  $`\operatorname{periodMatrixQuotientArtinEquiv}(e, 2)`.
* {forward}`TauCeti.ClassFieldTheory.algebraMap_norm_hilbertClassField_periodMatrixTwo`: relative
  norm product indexed directly by {name}`QuadraticAlgebra.periodMatrixGroup` of $`a` and $`b` cast
  to {name}`ZMod` $`2`.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §§2, 4.
* D. A. Cox, _Primes of the Form x² + ny²_, §§9, 11.
* J. Neukirch, _Algebraic Number Theory_, Chapter VI, §§1, 6.
-/

public noncomputable section

open NumberField QuadraticAlgebra TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- *Level-$`2` multiplication-matrix reciprocity for {lean}`discr a b < -4`*: since
$`-1 \equiv 1 (\operatorname{mod}(2))`, the reduced global-unit subgroup is trivial and
{lean}`periodMatrixGroup (a : ZMod 2) (b : ZMod 2)` itself maps isomorphically onto
{lean}`Gal(rayClassField (Modulus.spanNat K 2) / hilbertClassField K)`. -/
def periodMatrixArtinEquivTwo {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
    (hd : QuadraticAlgebra.discr a b < -4)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))] :
    periodMatrixGroup (a : ZMod 2) (b : ZMod 2) ≃*
      Gal(rayClassField (Modulus.spanNat K 2)/hilbertClassField K) :=
  ((QuotientGroup.quotientBot.symm).trans
    (QuotientGroup.quotientMulEquivOfEq
      (unitPeriodMatrixSubgroup_two_eq_bot_of_discr_lt_neg_four hd).symm)).trans
    (periodMatrixQuotientArtinEquiv e 2)

/-- {name}`periodMatrixArtinEquivTwo` sends a matrix {lean}`M` to
{lean}`periodMatrixQuotientArtinEquiv e 2` on the coset of {lean}`M`. -/
@[simp]
theorem periodMatrixArtinEquivTwo_apply {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
    (hd : QuadraticAlgebra.discr a b < -4)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))]
    (M : periodMatrixGroup (a : ZMod 2) (b : ZMod 2)) :
    periodMatrixArtinEquivTwo e hd M =
      periodMatrixQuotientArtinEquiv e 2
        (M : periodMatrixGroup (a : ZMod 2) (b : ZMod 2) ⧸ unitPeriodMatrixSubgroup a b 2) := by
  simp [periodMatrixArtinEquivTwo]

/-- *Level-$`2` norm product for {lean}`discr a b < -4`* indexed directly by
{lean}`periodMatrixGroup (a : ZMod 2) (b : ZMod 2)`. -/
theorem algebraMap_norm_hilbertClassField_periodMatrixTwo {a b : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) (hd : QuadraticAlgebra.discr a b < -4)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))]
    (y : rayClassField (Modulus.spanNat K 2)) :
    algebraMap (hilbertClassField K) (rayClassField (Modulus.spanNat K 2))
        (Algebra.norm (hilbertClassField K) y) =
      ∏ᶠ M : periodMatrixGroup (a : ZMod 2) (b : ZMod 2),
        periodMatrixArtinEquivTwo e hd M y := by
  rw [algebraMap_norm_hilbertClassField_periodMatrixQuotient e 2 y,
    ← finprod_comp_equiv ((QuotientGroup.quotientBot.symm).trans
      (QuotientGroup.quotientMulEquivOfEq
        (unitPeriodMatrixSubgroup_two_eq_bot_of_discr_lt_neg_four hd).symm)).toEquiv]
  simp [periodMatrixArtinEquivTwo]

end TauCeti.ClassFieldTheory
