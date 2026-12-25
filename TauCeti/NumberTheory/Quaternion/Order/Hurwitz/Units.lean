/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Data.ZMod.Three
public import TauCeti.NumberTheory.Quaternion.Order.Hurwitz.Map
public import TauCeti.NumberTheory.Quaternion.Order.Units
import TauCeti.Algebra.Quaternion.Basic
import TauCeti.Algebra.Quaternion.SpecialLinear
import TauCeti.Algebra.Quaternion.SplittingCriterion
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Three
import TauCeti.RepresentationTheory.SU2.BinaryTetrahedral
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Field.ZMod
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit group of the Hurwitz order

The unit group $`O_H^x` of the Hurwitz order $`O_H \subset \mathbb{H}[\mathbb{Q},-1,-1]` consists of
the $`24` quaternions

```
± 1, ± i, ± j, ± k, (± 1 ± i ± j ± k) / 2,
```

the elements $`\langle A/2, B/2, C/2, D/2\rangle` with $`A^2 + B^2 + C^2 + D^2 = 4`. Every unit has
reduced norm $`1`, as the reduced norm of the definite algebra $`\mathbb{H}[\mathbb{Q},-1,-1]` is
positive.

Writing a Hurwitz quaternion as $`\langle A/2, B/2, C/2, D/2\rangle` with integers $`A, B, C, D`,
the assignment $`\langle A/2, B/2, C/2, D/2\rangle \mapsto 2^{-1} \cdot \langle A, B, C, D\rangle`
is a ring homomorphism from $`O_H` to $`\mathbb{H}[R,-1,-1]` for every commutative ring $`R` in
which $`2` is invertible ({name}`TauCeti.QuaternionAlgebra.hurwitzOrderHom`). It carries the reduced
norm to the norm form, so it maps $`O_H^x` to the norm-one group
$`\operatorname{unitary}(\mathbb{H}[R,-1,-1])`. For $`R = \mathbb{F}_3` this reduction modulo $`3`
is injective on units: a unit $`\gamma \equiv 1` has doubled coordinates $`A \equiv 2` and
$`B \equiv C \equiv D \equiv 0` modulo $`3`, and $`A^2 + B^2 + C^2 + D^2 = 4` leaves only
$`\gamma = 1`. Both groups have $`24` elements, so
$`O_H^x \simeq_{*} \operatorname{unitary}(\mathbb{H}[\mathbb{F}_3,-1,-1])`. Since $`-1 = 1^2 + 1^2`
in $`\mathbb{F}_3`, the algebra $`\mathbb{H}[\mathbb{F}_3,-1,-1]` is split, and its norm-one group
is $`\operatorname{SL}_2(\mathbb{F}_3)`; hence
$`O_H^x \simeq_{*} \operatorname{SL}_2(\mathbb{F}_3)`.

## Main definitions

* {forward}`TauCeti.QuaternionAlgebra.unitsHurwitzOrderHom` $`R`: the restriction a monoid
  homomorphism from $`O_H^x` to $`\operatorname{unitary}(\mathbb{H}[R,-1,-1])` of
  {name}`TauCeti.QuaternionAlgebra.hurwitzOrderHom` $`R` to units.
* {forward}`TauCeti.QuaternionAlgebra.unitsHurwitzOrderMulEquiv`: reduction modulo $`3`,
  $`O_H^x \simeq_{*} \operatorname{unitary}(\mathbb{H}[\operatorname{ZMod}(3),-1,-1])`.

## Main results

* {forward}`TauCeti.QuaternionAlgebra.normOne_hurwitzOrder`: $`O_H^1 = O_H^x`.
* {forward}`TauCeti.QuaternionAlgebra.mem_units_hurwitzOrder_iff`: the units of $`O_H` are the
  quaternions $`\langle A/2, B/2, C/2, D/2\rangle` with $`A^2 + B^2 + C^2 + D^2 = 4`.
* {forward}`TauCeti.QuaternionAlgebra.card_units_hurwitzOrder`: $`O_H^x` has $`24` elements.
* {forward}`TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_zmod_three`:
  $`\mathbb{H}[\mathbb{F}_3,-1,-1]` is split.
* {forward}`TauCeti.QuaternionAlgebra.nonempty_units_hurwitzOrder_mulEquiv_specialLinearGroup`:
  $`O_H^x \simeq_{*} \operatorname{SL}_2(\mathbb{F}_3)`.

## References

* J. Voight, _Quaternion algebras_, Graduate Texts in Mathematics 288 (2021), Section 11.2, in
  particular Lemma 11.2.1 and the sequence (11.2.3).
-/

public section

open TauCeti.IntegralOrder QuaternionAlgebra

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

/-! ### The units of the Hurwitz order -/

/-- *Every unit of the Hurwitz order has reduced norm $`1`:* $`O_H^1 = O_H^x`, since the reduced
norm of the definite algebra $`\mathbb{H}[\mathbb{Q},-1,-1]` is positive. -/
theorem normOne_hurwitzOrder : normOne hurwitzOrder = hurwitzOrder.toSubmonoid.units :=
  isOrder_hurwitzOrder.normOne_eq_units_of_nonneg fun x _ =>
    (posDef_normForm_of_neg (by norm_num) (by norm_num)).nonneg x

/-- A unit of $`\mathbb{H}[\mathbb{Q},-1,-1]` is a unit of the Hurwitz order exactly when it lies in
the Hurwitz order and has reduced norm $`1`. -/
theorem mem_units_hurwitzOrder_iff_normForm {γ : ℍ[ℚ,-1,-1]ˣ} :
    γ ∈ hurwitzOrder.toSubmonoid.units ↔
      (γ : ℍ[ℚ,-1,-1]) ∈ hurwitzOrder ∧ normForm (-1 : ℚ) 0 (-1) (γ : ℍ[ℚ,-1,-1]) = 1 := by
  rw [← normOne_hurwitzOrder, isOrder_hurwitzOrder.mem_normOne_iff]

/-- *The units of the Hurwitz order* are the quaternions $`\langle A/2, B/2, C/2, D/2\rangle` with
$`A^2 + B^2 + C^2 + D^2 = 4`: the eight quaternions $`\pm 1, \pm i, \pm j, \pm k` and the sixteen
quaternions $`(\pm 1 \pm i \pm j \pm k) / 2`. -/
theorem mem_units_hurwitzOrder_iff {γ : ℍ[ℚ,-1,-1]ˣ} :
    γ ∈ hurwitzOrder.toSubmonoid.units ↔
      ∃ A B C D : ℤ, A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = 4 ∧
        (γ : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩ := by
  rw [mem_units_hurwitzOrder_iff_normForm]
  refine ⟨fun ⟨hγ, h₁⟩ => ?_, fun ⟨A, B, C, D, h, hγ⟩ => ?_⟩
  · obtain ⟨A, B, C, D, -, hγ'⟩ := mem_hurwitzOrder_iff_exists_div_two.1 hγ
    refine ⟨A, B, C, D, ?_, hγ'⟩
    rw [hγ', ← Quaternion.normSq_eq_normForm, Quaternion.normSq_mk_div_two,
      div_eq_one_iff_eq four_ne_zero] at h₁
    exact_mod_cast h₁
  · rw [hγ, ← Quaternion.normSq_eq_normForm, Quaternion.normSq_mk_div_two,
      div_eq_one_iff_eq four_ne_zero]
    exact ⟨mem_hurwitzOrder_iff_exists_div_two.2 ⟨A, B, C, D, by rw [h], rfl⟩, by exact_mod_cast h⟩

/-- *The Hurwitz order has $`24` units.* -/
theorem card_units_hurwitzOrder : Nat.card hurwitzOrder.toSubmonoid.units = 24 := by
  -- the doubled coordinates identify `O_Hˣ` with the integer points of the sphere of radius `2`,
  -- which are the doubled coordinates of the binary tetrahedral group
  let f : hurwitzOrder.toSubmonoid.units → Fin 4 → ℤ := fun γ =>
    let x : ℍ[ℚ,-1,-1] := (γ : ℍ[ℚ,-1,-1]ˣ)
    ![⌊2 * x.re⌋, ⌊2 * x.imI⌋, ⌊2 * x.imJ⌋, ⌊2 * x.imK⌋]
  have hf {γ : hurwitzOrder.toSubmonoid.units} {A B C D : ℤ}
      (hγ : ((γ : ℍ[ℚ,-1,-1]ˣ) : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩) :
      f γ = ![A, B, C, D] := by
    simp [f, hγ, mul_div_cancel₀]
  have hinj : Function.Injective f := by
    intro γ δ h
    obtain ⟨A, B, C, D, -, hγ⟩ := mem_units_hurwitzOrder_iff.1 γ.property
    obtain ⟨A', B', C', D', -, hδ⟩ := mem_units_hurwitzOrder_iff.1 δ.property
    rw [hf hγ, hf hδ] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ : A = A' ∧ B = B' ∧ C = C' ∧ D = D' :=
      ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
    exact Subtype.ext (Units.ext (hγ.trans hδ.symm))
  have hrange : Set.range f = SU2.binaryTetrahedralCoords := by
    ext v
    rw [Finset.mem_coe, SU2.mem_binaryTetrahedralCoords_iff, Fin.sum_univ_four]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨γ, rfl⟩
      obtain ⟨A, B, C, D, h, hγ⟩ := mem_units_hurwitzOrder_iff.1 γ.property
      simpa [hf hγ] using h
    · have h' : ((v 0 : ℚ) ^ 2 + (v 1 : ℚ) ^ 2 + (v 2 : ℚ) ^ 2 + (v 3 : ℚ) ^ 2) = 4 := by
        exact_mod_cast h
      have hunit : IsUnit (⟨v 0 / 2, v 1 / 2, v 2 / 2, v 3 / 2⟩ : ℍ[ℚ,-1,-1]) := by
        rw [isUnit_iff_normForm_isUnit, ← Quaternion.normSq_eq_normForm,
          Quaternion.normSq_mk_div_two, h']
        norm_num
      refine ⟨⟨hunit.unit, mem_units_hurwitzOrder_iff.2 ⟨_, _, _, _, h, rfl⟩⟩, (hf rfl).trans ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [← Nat.card_range_of_injective hinj, hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    SU2.card_binaryTetrahedralCoords]

/-! ### The restriction of {name}`hurwitzOrderHom` to units -/

section Hom

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The units of the Hurwitz order have reduced norm $`1`, as integers. -/
private theorem reducedNorm_units_hurwitzOrder (γ : hurwitzOrder.toSubmonoid.units) :
    isOrder_hurwitzOrder.reducedNorm ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩ = 1 := by
  have h := isOrder_hurwitzOrder.algebraMap_reducedNorm ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩
  rw [eq_intCast] at h
  exact_mod_cast h.trans (mem_units_hurwitzOrder_iff_normForm.1 γ.property).2

/-- The restriction of {name}`hurwitzOrderHom` to units, a monoid homomorphism from $`O_H^x` to
$`\operatorname{unitary}(\mathbb{H}[R,-1,-1])`: the units of the Hurwitz order have reduced norm
$`1`, so their images lie in the norm-one group. -/
noncomputable def unitsHurwitzOrderHom :
    hurwitzOrder.toSubmonoid.units →* unitary ℍ[R,-1,-1] where
  toFun γ := ⟨hurwitzOrderHom R ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩, by
    rw [mem_unitary_iff_normForm_eq_one, normForm_hurwitzOrderHom, reducedNorm_units_hurwitzOrder,
      Int.cast_one]⟩
  map_one' := Subtype.ext (map_one (hurwitzOrderHom R))
  map_mul' γ δ := Subtype.ext <|
    (congrArg (hurwitzOrderHom R) (Subtype.ext (by simp))).trans (map_mul _ _ _)

/-- {name}`unitsHurwitzOrderHom` evaluates {name}`hurwitzOrderHom`. -/
@[simp]
theorem coe_unitsHurwitzOrderHom_apply (γ : hurwitzOrder.toSubmonoid.units) :
    (unitsHurwitzOrderHom R γ : ℍ[R,-1,-1]) =
      hurwitzOrderHom R ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩ :=
  (rfl)

end Hom

/-! ### Reduction modulo $`3` -/

section ZModThree

/-- *$`\mathbb{H}[\mathbb{F}_3,-1,-1]` is split*, as $`-1 = 1^2 + 1^2` in $`\mathbb{F}_3`. -/
theorem nonempty_algEquiv_matrix_zmod_three :
    Nonempty (ℍ[ZMod 3,-1,-1] ≃ₐ[ZMod 3] Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  simpa using (nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq (K := ZMod 3) (-1) (-1)).2
    ⟨1, 1, by decide⟩

/-- *Reduction modulo $`3` is injective on $`O_H^x`.* A unit $`\gamma \equiv 1` has doubled
coordinates $`A \equiv 2` and $`B \equiv C \equiv D \equiv 0` modulo $`3`, and
$`A^2 + B^2 + C^2 + D^2 = 4` then forces $`\gamma = 1`. -/
private theorem unitsHurwitzOrderHom_zmod_three_injective :
    Function.Injective (unitsHurwitzOrderHom (ZMod 3)) := by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  obtain ⟨A, B, C, D, hsum, hγA⟩ := mem_units_hurwitzOrder_iff.1 γ.property
  have h := congrArg (fun q : unitary ℍ[ZMod 3,-1,-1] => (q : ℍ[ZMod 3,-1,-1])) hγ
  simp only [coe_unitsHurwitzOrderHom_apply, OneMemClass.coe_one,
    hurwitzOrderHom_apply (ZMod 3) (x := ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩) hγA] at h
  have h3 : (3 : ZMod 3) = 0 := by decide
  have h2 : (⅟2 : ZMod 3) = -1 := by decide
  -- read off the doubled coordinates modulo `3`
  have hA : (3 : ℤ) ∣ A - 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.re h
    simp only [h2, QuaternionAlgebra.re_one] at this ⊢
    push_cast
    linear_combination -this - h3
  have hB : (3 : ℤ) ∣ B := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.imI h
    simp only [h2, QuaternionAlgebra.imI_one] at this
    linear_combination -this
  have hC : (3 : ℤ) ∣ C := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.imJ h
    simp only [h2, QuaternionAlgebra.imJ_one] at this
    linear_combination -this
  have hD : (3 : ℤ) ∣ D := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 <| by
    have := congrArg QuaternionAlgebra.imK h
    simp only [h2, QuaternionAlgebra.imK_one] at this
    linear_combination -this
  -- the only such point of the sphere `A² + B² + C² + D² = 4` is `(2, 0, 0, 0)`
  have hv : ![A, B, C, D] ∈ SU2.binaryTetrahedralCoords :=
    SU2.mem_binaryTetrahedralCoords_iff.2 (by simpa [Fin.sum_univ_four] using hsum)
  have hv₁ : ![A, B, C, D] = ![2, 0, 0, 0] :=
    (by rw [SU2.binaryTetrahedralCoords_def]; decide : ∀ v ∈ SU2.binaryTetrahedralCoords,
      (3 : ℤ) ∣ v 0 - 2 → 3 ∣ v 1 → 3 ∣ v 2 → 3 ∣ v 3 → v = ![2, 0, 0, 0]) _ hv hA hB hC hD
  obtain ⟨rfl, rfl, rfl, rfl⟩ : A = 2 ∧ B = 0 ∧ C = 0 ∧ D = 0 :=
    ⟨congrFun hv₁ 0, congrFun hv₁ 1, congrFun hv₁ 2, congrFun hv₁ 3⟩
  exact Subtype.ext (Units.ext (hγA.trans (by ext <;> norm_num)))

/-- *Reduction modulo $`3` identifies $`O_H^x` with the norm-one group of
$`\mathbb{H}[\mathbb{F}_3,-1,-1]`.* It is injective, and both groups have $`24` elements. -/
noncomputable def unitsHurwitzOrderMulEquiv :
    hurwitzOrder.toSubmonoid.units ≃* unitary ℍ[ZMod 3,-1,-1] :=
  MulEquiv.ofBijective (unitsHurwitzOrderHom (ZMod 3)) <| by
    obtain ⟨e⟩ := nonempty_algEquiv_matrix_zmod_three
    have hcard : Nat.card (unitary ℍ[ZMod 3,-1,-1]) = 24 := by
      rw [Nat.card_congr (unitaryEquivSpecialLinearOfAlgEquiv e).toEquiv, natCard_sl2_zmod_three]
    have : Finite (unitary ℍ[ZMod 3,-1,-1]) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
    exact unitsHurwitzOrderHom_zmod_three_injective.bijective_of_nat_card_le
      (by rw [hcard, card_units_hurwitzOrder])

/-- {name}`unitsHurwitzOrderMulEquiv` in doubled coordinates: as {lean}`(⅟2 : ZMod 3) = -1` in
$`\mathbb{F}_3`, it sends a unit $`\langle A/2, B/2, C/2, D/2\rangle` to
$`\langle-A, -B, -C, -D\rangle`. -/
theorem coe_unitsHurwitzOrderMulEquiv_apply {γ : hurwitzOrder.toSubmonoid.units} {A B C D : ℤ}
    (hγ : ((γ : ℍ[ℚ,-1,-1]ˣ) : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩) :
    (unitsHurwitzOrderMulEquiv γ : ℍ[ZMod 3,-1,-1]) = ⟨-A, -B, -C, -D⟩ := by
  have h2 : (⅟2 : ZMod 3) = -1 := by decide
  rw [unitsHurwitzOrderMulEquiv, MulEquiv.ofBijective_apply, coe_unitsHurwitzOrderHom_apply,
    hurwitzOrderHom_apply (ZMod 3) (x := ⟨(γ : ℍ[ℚ,-1,-1]ˣ), γ.property.1⟩) hγ, h2]
  ext <;> simp

/-- *The unit group of the Hurwitz order is $`\operatorname{SL}_2(\mathbb{F}_3)`.* The algebra
$`\mathbb{H}[\mathbb{F}_3,-1,-1]` is split, as $`-1 = 1^2 + 1^2` in $`\mathbb{F}_3`, and a splitting
identifies its norm-one group with $`\operatorname{SL}_2(\mathbb{F}_3)`; composing with reduction
modulo $`3` gives $`O_H^x \simeq_{*} \operatorname{SL}_2(\mathbb{F}_3)`. -/
theorem nonempty_units_hurwitzOrder_mulEquiv_specialLinearGroup :
    Nonempty (hurwitzOrder.toSubmonoid.units ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  obtain ⟨e⟩ := nonempty_algEquiv_matrix_zmod_three
  exact ⟨unitsHurwitzOrderMulEquiv.trans (unitaryEquivSpecialLinearOfAlgEquiv e)⟩

end ZModThree

end TauCeti.QuaternionAlgebra
