/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.MatrixReciprocity.Basic
public import TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Three
import scripts.DocRoles

set_option doc.verso true

/-!
# Level-three unipotent multiplication-matrix reciprocity over the Hilbert class field

For a number field $`K` and a ring isomorphism $`e` of type
{forward_lean (ns := TauCeti.ClassFieldTheory)}`𝓞 K ≃+* QuadraticAlgebra ℤ a b` with
$`\operatorname{discr}(a, b) < -4` and
{forward_lean (ns := TauCeti.ClassFieldTheory)}`(a : ZMod 3) = 0 ∧ (b : ZMod 3) = 0` — supplied by
{name (scope := "TauCeti.NumberTheory.NumberField.Quadratic.PeriodAlgebra")}`TauCeti.NumberField.exists_ringOfIntegers_algEquiv_of_odd_dvd_discr`
(with $`m = 3`) whenever $`3` ramifies ($`3 \mid D` and $`D < -4`, for example
$`D \equiv 0 (\operatorname{mod}(12))` or $`D \equiv 9, 21 (\operatorname{mod}(24))`) — the three
lower-triangular unipotent matrices {forward_lean}`!![1, 0; s, 1]` ($`s` in {lean}`ZMod 3`) identify
{lean}`Multiplicative (ZMod 3)` with $`\operatorname{Gal}(K_3 / H_K)`, the Galois group of
the ray class field {name}`TauCeti.ClassFieldTheory.rayClassField` of modulus
{name}`TauCeti.GlobalNumberFields.Modulus.spanNat` $`3` over the Hilbert class field
{name}`TauCeti.ClassFieldTheory.hilbertClassField`:

* {forward}`TauCeti.ClassFieldTheory.unipotentLevelThreeArtinEquiv`: group isomorphism
  $`\operatorname{Multiplicative}(\mathbb{Z}/3) \simeq_{*} \operatorname{Gal}(K_3 / H_K)`.
* {forward}`TauCeti.ClassFieldTheory.unipotentLevelThreeArtinEquiv_ofAdd`: evaluation on
  {forward_lean}`Multiplicative.ofAdd s`.
* {forward}`TauCeti.ClassFieldTheory.algebraMap_norm_hilbertClassField_unipotentLevelThree`:
  three-factor relative norm product from $`K_3` to $`H_K`.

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

/-- *Level-$`3` unipotent reciprocity when $`3` divides {lean}`a` and {lean}`b` and
{lean}`discr a b < -4`* (supplied by
{name (scope := "TauCeti.NumberTheory.NumberField.Quadratic.PeriodAlgebra")}`TauCeti.NumberField.exists_ringOfIntegers_algEquiv_of_odd_dvd_discr`
with $`m = 3` whenever $`3` ramifies, i.e. $`3 \mid D` and $`D < -4`, for example
$`D \equiv 0 (\operatorname{mod}(12))` or $`D \equiv 9, 21 (\operatorname{mod}(24))`): the three
unipotent matrices {forward_lean}`!![1, 0; s, 1]` ($`s` in {lean}`ZMod 3`) identify
{lean}`Multiplicative (ZMod 3)` with
{lean}`Gal(rayClassField (Modulus.spanNat K 3) / hilbertClassField K)`. -/
def unipotentLevelThreeArtinEquiv {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
    (hd : QuadraticAlgebra.discr a b < -4) (ha : (a : ZMod 3) = 0) (hb : (b : ZMod 3) = 0)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))] :
    Multiplicative (ZMod 3) ≃*
      Gal(rayClassField (Modulus.spanNat K 3)/hilbertClassField K) :=
  (unipotentPeriodMatrixQuotientEquivZModThree.trans
    (periodMatrixQuotientEquivZpowersNegOne hd ha hb)).trans
    (periodMatrixQuotientArtinEquiv e 3)

/-- Unfolding lemma for {name}`unipotentLevelThreeArtinEquiv`. -/
theorem unipotentLevelThreeArtinEquiv_def {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
    (hd : QuadraticAlgebra.discr a b < -4) (ha : (a : ZMod 3) = 0) (hb : (b : ZMod 3) = 0)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))] :
    unipotentLevelThreeArtinEquiv e hd ha hb =
      (unipotentPeriodMatrixQuotientEquivZModThree.trans
        (periodMatrixQuotientEquivZpowersNegOne hd ha hb)).trans
        (periodMatrixQuotientArtinEquiv e 3) :=
  (rfl)

/-- {name}`unipotentLevelThreeArtinEquiv` sends {lean}`Multiplicative.ofAdd s` to the
{name}`periodMatrixQuotientArtinEquiv` action of the unipotent matrix {lean}`!![1, 0; s, 1]`. -/
@[simp]
theorem unipotentLevelThreeArtinEquiv_ofAdd {a b : ℤ} (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b)
    (hd : QuadraticAlgebra.discr a b < -4) (ha : (a : ZMod 3) = 0) (hb : (b : ZMod 3) = 0)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))]
    (s : ZMod 3) :
    unipotentLevelThreeArtinEquiv e hd ha hb (Multiplicative.ofAdd s) =
      periodMatrixQuotientArtinEquiv e 3
        ((⟨(unipotentPeriodMatrixHom (ZMod 3) (Multiplicative.ofAdd s) : GL (Fin 2) (ZMod 3)),
          by
            rw [ha, hb]
            exact (unipotentPeriodMatrixHom (ZMod 3) (Multiplicative.ofAdd s)).property⟩ :
            periodMatrixGroup (a : ZMod 3) (b : ZMod 3)) :
          periodMatrixGroup (a : ZMod 3) (b : ZMod 3) ⧸ unitPeriodMatrixSubgroup a b 3) := by
  simp [unipotentLevelThreeArtinEquiv]

/-- *Three-factor unipotent norm product from $`K_3` to $`H_K`* when {lean}`discr a b < -4` and
{forward_lean (ns := TauCeti.ClassFieldTheory)}`(a : ZMod 3) = 0 ∧ (b : ZMod 3) = 0`. -/
theorem algebraMap_norm_hilbertClassField_unipotentLevelThree {a b : ℤ}
    (e : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) (hd : QuadraticAlgebra.discr a b < -4)
    (ha : (a : ZMod 3) = 0) (hb : (b : ZMod 3) = 0)
    [Algebra (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))]
    [IsScalarTower K (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))]
    (y : rayClassField (Modulus.spanNat K 3)) :
    algebraMap (hilbertClassField K) (rayClassField (Modulus.spanNat K 3))
        (Algebra.norm (hilbertClassField K) y) =
      ∏ s : ZMod 3, unipotentLevelThreeArtinEquiv e hd ha hb (Multiplicative.ofAdd s) y := by
  rw [algebraMap_norm_hilbertClassField_periodMatrixQuotient e 3 y,
    ← finprod_comp_equiv (Multiplicative.ofAdd.trans
      (unipotentPeriodMatrixQuotientEquivZModThree.trans
        (periodMatrixQuotientEquivZpowersNegOne hd ha hb)).toEquiv),
    finprod_eq_prod_of_fintype]
  simp [unipotentLevelThreeArtinEquiv]

end TauCeti.ClassFieldTheory
