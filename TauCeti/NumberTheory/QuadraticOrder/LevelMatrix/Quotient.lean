/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Discriminant
public import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix
public import TauCeti.NumberTheory.QuadraticOrder.Reduction
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.IntervalCases
import scripts.DocRoles

set_option doc.verso true

/-!
# Residue-unit quotients of quadratic multiplication matrices

Let $`\mathbb{Z}[\omega]` = {forward_lean (ns := QuadraticAlgebra)}`QuadraticAlgebra ℤ a b`, so
$`\omega^2 = a + b\omega` and $`\operatorname{discr}(a, b) = b^2 + 4a`. Combining the reduction
isomorphism
{name (full := QuadraticAlgebra.quotientSpanNatCastEquiv)}`quotientSpanNatCastEquiv`,
$`\mathbb{Z}[\omega]/(N) \simeq_{+*} (\mathbb{Z}/N)[\omega]`, of
{module}`TauCeti.NumberTheory.QuadraticOrder.Reduction` with the period-matrix representation the
multiplicative isomorphism
$`((\mathbb{Z}/N)[\omega])^\times \simeq_{*} \operatorname{periodMatrixGroup}(a, b)` (with $`a, b`
read in $`\mathbb{Z}/N`) of {module}`TauCeti.Algebra.QuadraticAlgebra.UnitMatrix` identifies
$`(\mathbb{Z}[\omega]/(N))^x` with the group of invertible multiplication matrices modulo $`N`, and
carries the image of the global units $`(\mathbb{Z}[\omega])^x` onto the actual reduced unit
subgroup {forward_lean (ns := QuadraticAlgebra)}`unitPeriodMatrixSubgroup a b N`.

For any commutative ring $`R` equipped with a ring isomorphism
$`e : R \simeq_{+*} \operatorname{QuadraticAlgebra}(\mathbb{Z}, a, b)`, this induces a canonical
group isomorphism
({forward (full := QuadraticAlgebra.residueUnitsQuotientPeriodMatrixEquiv)}`residueUnitsQuotientPeriodMatrixEquiv`)
between $`(R / (N))^x` modulo the image of $`R^x` and the matrix quotient
$`\operatorname{periodMatrixGroup}(a, b) / \operatorname{unitPeriodMatrixSubgroup}(a, b, N)`.

When {forward_lean (ns := QuadraticAlgebra)}`discr a b < -4`, the only integral units of
$`\mathbb{Z}[\omega]` are $`\pm1` (Mathlib's
{name}`QuadraticAlgebra.Int.isUnit_iff_eq_one_or_neg_one`), so
{forward_lean (ns := QuadraticAlgebra)}`unitPeriodMatrixSubgroup a b N` collapses to the scalar sign
subgroup {name}`Subgroup.zpowers` of $`-1`
({forward (full := QuadraticAlgebra.unitPeriodMatrixSubgroup_eq_zpowers_neg_one)}`unitPeriodMatrixSubgroup_eq_zpowers_neg_one`).
For equal discriminants,
{forward (full := QuadraticAlgebra.unitPeriodMatrixSubgroup_eq_top_of_discr_eq)}`unitPeriodMatrixSubgroup_eq_top_of_discr_eq`
transports surjectivity ($`= \top`) across models.

For {forward_lean (ns := QuadraticAlgebra)}`discr a b ≤ 0` the image of the units is described
explicitly: a matrix lies in {forward_lean (ns := QuadraticAlgebra)}`unitPeriodMatrixSubgroup a b N`
exactly when it is the reduction of $`\begin{pmatrix} t + b s & a s \\ s & t \end{pmatrix}` with
$`t^2 + b t s - a s^2 = 1`
({forward (full := QuadraticAlgebra.mem_unitPeriodMatrixSubgroup_iff_exists_norm_eq_one)}`mem_unitPeriodMatrixSubgroup_iff_exists_norm_eq_one`).
For {forward_lean (ns := QuadraticAlgebra)}`discr a b < 0` and $`3 \le N` the reduction of units is
injective
({forward (full := QuadraticAlgebra.unitPeriodMatrixHom_injective)}`unitPeriodMatrixHom_injective`),
so the image has as many elements as the unit group. The image strictly contains $`\{\pm 1\}`
exactly when {forward_lean (ns := QuadraticAlgebra)}`discr a b ∈ ({-3, -4} : Set ℤ)` and $`N \ne 1`
({forward (full := QuadraticAlgebra.zpowers_neg_one_lt_unitPeriodMatrixSubgroup_iff)}`zpowers_neg_one_lt_unitPeriodMatrixSubgroup_iff`);
in the models {lean}`QuadraticAlgebra ℤ (-1) 0` ($`\omega^2 = -1`) and
{lean}`QuadraticAlgebra ℤ (-3) 3` ($`\omega^2 = 3\omega - 3`), whose generators have minimal
polynomials $`X^2 + 1` and $`X^2 - 3X + 3`, the image consists of the four, respectively six,
explicit matrices of
{forward (full := QuadraticAlgebra.mem_unitPeriodMatrixSubgroup_neg_one_zero_iff)}`mem_unitPeriodMatrixSubgroup_neg_one_zero_iff`
and
{forward (full := QuadraticAlgebra.mem_unitPeriodMatrixSubgroup_neg_three_three_iff)}`mem_unitPeriodMatrixSubgroup_neg_three_three_iff`.

For the level-$`2` specializations (including the Gaussian and Eisenstein exceptions), see
{module -checked}`TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Two.Quotient`; for the level-$`3`
unipotent coset representatives over $`(a, b) = (0, 0)` in {lean}`ZMod 3`, see
{module -checked}`TauCeti.NumberTheory.QuadraticOrder.LevelMatrix.Three`.

## References

* D. H. Shin, _Generation of class fields by Siegel–Ramachandra invariants_, §§2, 4.
-/

public noncomputable section

open Matrix

namespace QuadraticAlgebra

/-! ### Reduction of global units into the period-matrix group -/

/-- Reduction of integral units of {lean}`QuadraticAlgebra ℤ a b` into the level-{lean}`N`
multiplication-matrix group {lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N)`. -/
def unitPeriodMatrixHom (a b : ℤ) (N : ℕ) :
    (QuadraticAlgebra ℤ a b)ˣ →* periodMatrixGroup (a : ZMod N) (b : ZMod N) :=
  periodUnitMatrixEquiv.toMonoidHom.comp
    (Units.map (mapRingHom (Int.castRingHom (ZMod N)) a b).toMonoidHom)

/-- Evaluation of {name}`unitPeriodMatrixHom`. -/
theorem unitPeriodMatrixHom_apply (a b : ℤ) (N : ℕ) (u : (QuadraticAlgebra ℤ a b)ˣ) :
    unitPeriodMatrixHom a b N u =
      periodUnitMatrixEquiv
        (Units.map (mapRingHom (Int.castRingHom (ZMod N)) a b).toMonoidHom u) :=
  (rfl)

/-- Underlying matrix in {lean}`GL (Fin 2) (ZMod N)` of {lean}`unitPeriodMatrixHom a b N u`. -/
@[simp]
theorem coe_unitPeriodMatrixHom (a b : ℤ) (N : ℕ) (u : (QuadraticAlgebra ℤ a b)ˣ) :
    (unitPeriodMatrixHom a b N u : GL (Fin 2) (ZMod N)) =
      GeneralLinearGroup.map (Int.castRingHom (ZMod N)) (periodUnitMatrix u) := by
  simpa [unitPeriodMatrixHom] using periodUnitMatrix_mapRingHom (Int.castRingHom (ZMod N)) u

/-- {name}`unitPeriodMatrixHom` commutes with negation. -/
@[simp]
theorem unitPeriodMatrixHom_neg (a b : ℤ) (N : ℕ) (u : (QuadraticAlgebra ℤ a b)ˣ) :
    unitPeriodMatrixHom a b N (-u) = -unitPeriodMatrixHom a b N u :=
  Subtype.ext <| Units.ext <| by simp [coe_unitPeriodMatrixHom, GeneralLinearGroup.map]

/-- The subgroup of {lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N)` consisting of reductions of
actual integral units of {lean}`QuadraticAlgebra ℤ a b`. -/
def unitPeriodMatrixSubgroup (a b : ℤ) (N : ℕ) :
    Subgroup (periodMatrixGroup (a : ZMod N) (b : ZMod N)) :=
  (unitPeriodMatrixHom a b N).range

/-- Unfolding lemma for {name}`unitPeriodMatrixSubgroup`. -/
theorem unitPeriodMatrixSubgroup_def (a b : ℤ) (N : ℕ) :
    unitPeriodMatrixSubgroup a b N = (unitPeriodMatrixHom a b N).range := (rfl)

/-- A period matrix lies in {lean}`unitPeriodMatrixSubgroup a b N` if and only if it is the
reduction of an integral unit of {lean}`QuadraticAlgebra ℤ a b`. -/
@[simp]
theorem mem_unitPeriodMatrixSubgroup_iff {a b : ℤ} {N : ℕ}
    {M : periodMatrixGroup (a : ZMod N) (b : ZMod N)} :
    M ∈ unitPeriodMatrixSubgroup a b N ↔ ∃ u, unitPeriodMatrixHom a b N u = M :=
  Iff.rfl

/-- The units of $`\mathbb{Z}[\omega]/(N)` are canonically isomorphic to the level-{lean}`N`
multiplication-matrix group {lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N)`. -/
def unitsQuotientSpanNatCastPeriodEquiv (a b : ℤ) (N : ℕ) :
    (QuadraticAlgebra ℤ a b ⧸ Ideal.span {(N : QuadraticAlgebra ℤ a b)})ˣ ≃*
      periodMatrixGroup (a : ZMod N) (b : ZMod N) :=
  (Units.mapEquiv (quotientSpanNatCastEquiv a b N).toMulEquiv).trans periodUnitMatrixEquiv

/-- Evaluation of {name}`unitsQuotientSpanNatCastPeriodEquiv` on an arbitrary residue unit via
{name}`quotientSpanNatCastEquiv` and {name}`periodUnitMatrixEquiv`. -/
theorem unitsQuotientSpanNatCastPeriodEquiv_apply (a b : ℤ) (N : ℕ)
    (u : (QuadraticAlgebra ℤ a b ⧸ Ideal.span {(N : QuadraticAlgebra ℤ a b)})ˣ) :
    unitsQuotientSpanNatCastPeriodEquiv a b N u =
      periodUnitMatrixEquiv (Units.map (quotientSpanNatCastEquiv a b N).toRingHom.toMonoidHom u) :=
  Subtype.ext <| Units.ext <| by simp [unitsQuotientSpanNatCastPeriodEquiv]

/-- Underlying matrix in {lean}`GL (Fin 2) (ZMod N)` of
{lean}`unitsQuotientSpanNatCastPeriodEquiv a b N u`. -/
@[simp]
theorem coe_unitsQuotientSpanNatCastPeriodEquiv (a b : ℤ) (N : ℕ)
    (u : (QuadraticAlgebra ℤ a b ⧸ Ideal.span {(N : QuadraticAlgebra ℤ a b)})ˣ) :
    (unitsQuotientSpanNatCastPeriodEquiv a b N u : GL (Fin 2) (ZMod N)) =
      periodUnitMatrix (Units.map (quotientSpanNatCastEquiv a b N).toRingHom.toMonoidHom u) := by
  rw [unitsQuotientSpanNatCastPeriodEquiv_apply, coe_periodUnitMatrixEquiv]

/-- The inverse of {name}`unitsQuotientSpanNatCastPeriodEquiv` pulls back
the inverse of {name}`periodUnitMatrixEquiv` along {name}`quotientSpanNatCastEquiv`. -/
@[simp]
theorem unitsQuotientSpanNatCastPeriodEquiv_symm_apply (a b : ℤ) (N : ℕ)
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N)) :
    (unitsQuotientSpanNatCastPeriodEquiv a b N).symm M =
      Units.map (quotientSpanNatCastEquiv a b N).symm.toRingHom.toMonoidHom
        (periodUnitMatrixEquiv.symm M) :=
  Units.ext <| by simp [unitsQuotientSpanNatCastPeriodEquiv]

/-- The residue element underlying {lean}`(unitsQuotientSpanNatCastPeriodEquiv a b N).symm M` is
obtained from the bottom row of {lean}`M` via {lean}`(quotientSpanNatCastEquiv a b N).symm`. -/
theorem coe_unitsQuotientSpanNatCastPeriodEquiv_symm (a b : ℤ) (N : ℕ)
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N)) :
    ((unitsQuotientSpanNatCastPeriodEquiv a b N).symm M :
        QuadraticAlgebra ℤ a b ⧸ Ideal.span {(N : QuadraticAlgebra ℤ a b)}) =
      (quotientSpanNatCastEquiv a b N).symm
        ⟨(M : GL (Fin 2) (ZMod N)) 1 1, (M : GL (Fin 2) (ZMod N)) 1 0⟩ := by
  simp

/-- {name}`unitsQuotientSpanNatCastPeriodEquiv` sends the residue of an integral unit {lean}`u` to
{lean}`unitPeriodMatrixHom a b N u`. -/
@[simp]
theorem unitsQuotientSpanNatCastPeriodEquiv_map_mk (a b : ℤ) (N : ℕ)
    (u : (QuadraticAlgebra ℤ a b)ˣ) :
    unitsQuotientSpanNatCastPeriodEquiv a b N
        (Units.map (Ideal.Quotient.mk (Ideal.span {(N : QuadraticAlgebra ℤ a b)})) u) =
      unitPeriodMatrixHom a b N u :=
  Subtype.ext <| Units.ext <| by simp [unitsQuotientSpanNatCastPeriodEquiv, unitPeriodMatrixHom]

/-- Given a ring isomorphism {lean}`e : R ≃+* QuadraticAlgebra ℤ a b`, the units of $`R / (N)` are
canonically isomorphic to {lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N)`. -/
def unitsQuotientSpanNatCastPeriodEquivOfRingEquiv {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) :
    (R ⧸ Ideal.span {(N : R)})ˣ ≃* periodMatrixGroup (a : ZMod N) (b : ZMod N) :=
  (Units.mapEquiv (Ideal.quotientEquiv (Ideal.span {(N : R)})
    (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) e
    (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).toMulEquiv).trans
    (unitsQuotientSpanNatCastPeriodEquiv a b N)

/-- Evaluation of {name}`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv` on an arbitrary residue
unit via {name}`Ideal.quotientEquiv` and {name}`unitsQuotientSpanNatCastPeriodEquiv`. -/
theorem unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_apply {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) (u : (R ⧸ Ideal.span {(N : R)})ˣ) :
    unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N u =
      unitsQuotientSpanNatCastPeriodEquiv a b N
        (Units.map (Ideal.quotientEquiv (Ideal.span {(N : R)})
          (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) e
          (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).toMonoidHom u) :=
  Subtype.ext <| Units.ext <| by
    simp [unitsQuotientSpanNatCastPeriodEquivOfRingEquiv, unitsQuotientSpanNatCastPeriodEquiv]

/-- Underlying matrix in {lean}`GL (Fin 2) (ZMod N)` of
{lean}`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N u`. -/
@[simp]
theorem coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) (u : (R ⧸ Ideal.span {(N : R)})ˣ) :
    (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N u : GL (Fin 2) (ZMod N)) =
      periodUnitMatrix
        (Units.map (quotientSpanNatCastEquiv a b N).toRingHom.toMonoidHom
          (Units.map (Ideal.quotientEquiv (Ideal.span {(N : R)})
            (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) e
            (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).toMonoidHom u)) := by
  rw [unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_apply, coe_unitsQuotientSpanNatCastPeriodEquiv]

/-- The inverse of {name}`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv` pulls back
{lean}`(unitsQuotientSpanNatCastPeriodEquiv a b N).symm` along {lean}`e`. -/
@[simp]
theorem unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm_apply {R : Type*} [CommRing R]
    {a b : ℤ} (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ)
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N)) :
    (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M =
      Units.map (Ideal.quotientEquiv (Ideal.span {(N : R)})
        (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) e
        (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).symm.toMonoidHom
        ((unitsQuotientSpanNatCastPeriodEquiv a b N).symm M) :=
  Units.ext <| by simp [unitsQuotientSpanNatCastPeriodEquivOfRingEquiv]

/-- The residue element underlying
{lean}`(unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M` is obtained from the bottom row
of {lean}`M` via {lean}`(quotientSpanNatCastEquiv a b N).symm` and {lean}`e.symm`. -/
theorem coe_unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_symm {R : Type*} [CommRing R]
    {a b : ℤ} (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ)
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N)) :
    ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M : R ⧸ Ideal.span {(N : R)}) =
      (Ideal.quotientEquiv (Ideal.span {(N : R)})
        (Ideal.span {(N : QuadraticAlgebra ℤ a b)}) e
        (by rw [Ideal.map_span, Set.image_singleton, map_natCast])).symm
        ((quotientSpanNatCastEquiv a b N).symm
          ⟨(M : GL (Fin 2) (ZMod N)) 1 1, (M : GL (Fin 2) (ZMod N)) 1 0⟩) := by
  simp

/-- {name}`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv` intertwines reduction of $`R^x` modulo
$`(N)` with {name}`unitPeriodMatrixHom` along {lean}`e`. -/
@[simp]
theorem unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_map_mk {R : Type*} [CommRing R]
    {a b : ℤ} (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) (u : Rˣ) :
    unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N
        (Units.map (Ideal.Quotient.mk (Ideal.span {(N : R)})) u) =
      unitPeriodMatrixHom a b N (Units.map e.toRingHom.toMonoidHom u) := by
  rw [← unitsQuotientSpanNatCastPeriodEquiv_map_mk]
  dsimp only [unitsQuotientSpanNatCastPeriodEquivOfRingEquiv, MulEquiv.trans_apply]
  congr 1

/-- Under {name}`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv`, the image of $`R^x` in
$`(R / (N))^x` maps onto {lean}`unitPeriodMatrixSubgroup a b N`. -/
theorem map_range_units_eq_unitPeriodMatrixSubgroup {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) :
    (Units.map (Ideal.Quotient.mk (Ideal.span {(N : R)}) :
        R →* R ⧸ Ideal.span {(N : R)})).range.map
        (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).toMonoidHom =
      unitPeriodMatrixSubgroup a b N := by
  ext M
  simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and,
    MulEquiv.coe_toMonoidHom, unitsQuotientSpanNatCastPeriodEquivOfRingEquiv_map_mk,
    mem_unitPeriodMatrixSubgroup_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨Units.map e.toRingHom.toMonoidHom u, hu⟩,
    fun ⟨v, hv⟩ ↦ ⟨Units.map e.symm.toRingHom.toMonoidHom v,
      hv ▸ congrArg (unitPeriodMatrixHom a b N) (Units.ext (by simp))⟩⟩

/-- *Matrix presentation of the residue-unit quotient*: any ring isomorphism
{lean}`e : R ≃+* QuadraticAlgebra ℤ a b` induces a canonical group isomorphism from $`(R / (N))^x`
modulo the image of $`R^x` onto
{lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N) ⧸ unitPeriodMatrixSubgroup a b N`. -/
def residueUnitsQuotientPeriodMatrixEquiv {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) :
    (R ⧸ Ideal.span {(N : R)})ˣ ⧸
        (Units.map (Ideal.Quotient.mk (Ideal.span {(N : R)}) :
          R →* R ⧸ Ideal.span {(N : R)})).range ≃*
      periodMatrixGroup (a : ZMod N) (b : ZMod N) ⧸ unitPeriodMatrixSubgroup a b N :=
  QuotientGroup.congr _ _ (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N)
    (map_range_units_eq_unitPeriodMatrixSubgroup e N)

/-- {name}`residueUnitsQuotientPeriodMatrixEquiv` sends the coset of {lean}`u` to the coset of
{lean}`unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N u`. -/
@[simp]
theorem residueUnitsQuotientPeriodMatrixEquiv_mk {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ) (u : (R ⧸ Ideal.span {(N : R)})ˣ) :
    residueUnitsQuotientPeriodMatrixEquiv e N u =
      (unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N u :
        periodMatrixGroup (a : ZMod N) (b : ZMod N) ⧸ unitPeriodMatrixSubgroup a b N) := (rfl)

/-- The inverse of {name}`residueUnitsQuotientPeriodMatrixEquiv` sends the coset of {lean}`M` to the
coset of {lean}`(unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M`. -/
@[simp]
theorem residueUnitsQuotientPeriodMatrixEquiv_symm_mk {R : Type*} [CommRing R] {a b : ℤ}
    (e : R ≃+* QuadraticAlgebra ℤ a b) (N : ℕ)
    (M : periodMatrixGroup (a : ZMod N) (b : ZMod N)) :
    (residueUnitsQuotientPeriodMatrixEquiv e N).symm M =
      ((unitsQuotientSpanNatCastPeriodEquivOfRingEquiv e N).symm M :
        (R ⧸ Ideal.span {(N : R)})ˣ ⧸
          (Units.map (Ideal.Quotient.mk (Ideal.span {(N : R)}) :
            R →* R ⧸ Ideal.span {(N : R)})).range) := (rfl)

/-! ### Discriminants strictly below $`-4` versus the Gaussian and Eisenstein cases -/

/-- When {lean}`discr a b < -4`, the reduced global-unit subgroup
{lean}`unitPeriodMatrixSubgroup a b N` is the scalar sign subgroup $`\{\pm I\} =`
{lean}`Subgroup.zpowers (-1 : periodMatrixGroup (a : ZMod N) (b : ZMod N))`.
-/
theorem unitPeriodMatrixSubgroup_eq_zpowers_neg_one {a b : ℤ} (hd : discr a b < -4) (N : ℕ) :
    unitPeriodMatrixSubgroup a b N = Subgroup.zpowers (-1) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ⟨-1, by simp⟩)
  rintro _ ⟨u, rfl⟩
  rcases (Int.isUnit_iff_eq_one_or_neg_one hd).mp u.isUnit with h | h
  · obtain rfl : u = 1 := Units.ext h
    exact ⟨0, by simp⟩
  · obtain rfl : u = -1 := Units.ext h
    exact ⟨1, by simp⟩

/-- For {lean}`discr a b < -4`, rewriting {lean}`(a : ZMod N) = a'` and {lean}`(b : ZMod N) = b'`
identifies {lean}`periodMatrixGroup a' b' ⧸ Subgroup.zpowers (-1)` with
{lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N) ⧸ unitPeriodMatrixSubgroup a b N`. -/
def periodMatrixQuotientEquivZpowersNegOne {a b : ℤ} {N : ℕ} {a' b' : ZMod N}
    (hd : discr a b < -4) (ha : (a : ZMod N) = a') (hb : (b : ZMod N) = b') :
    periodMatrixGroup a' b' ⧸ Subgroup.zpowers (-1 : periodMatrixGroup a' b') ≃*
      periodMatrixGroup (a : ZMod N) (b : ZMod N) ⧸ unitPeriodMatrixSubgroup a b N :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr (by rw [ha, hb])) <| by
    rw [unitPeriodMatrixSubgroup_eq_zpowers_neg_one hd N]
    subst ha; subst hb; rw [MonoidHom.map_zpowers]; congr 1

/-- {name}`periodMatrixQuotientEquivZpowersNegOne` sends the coset of {lean}`M` to the coset of the
same matrix viewed in {lean}`periodMatrixGroup (a : ZMod N) (b : ZMod N)`. -/
@[simp]
theorem periodMatrixQuotientEquivZpowersNegOne_mk {a b : ℤ} {N : ℕ} {a' b' : ZMod N}
    (hd : discr a b < -4) (ha : (a : ZMod N) = a') (hb : (b : ZMod N) = b')
    (M : periodMatrixGroup a' b') :
    periodMatrixQuotientEquivZpowersNegOne hd ha hb M =
      (⟨(M : GL (Fin 2) (ZMod N)), by rw [ha, hb]; exact M.property⟩ :
        periodMatrixGroup (a : ZMod N) (b : ZMod N)) := (rfl)

/-- Transport {lean}`unitPeriodMatrixSubgroup a' b' N = ⊤` along equal discriminants using the
residue-unit quotient identification {name}`residueUnitsQuotientPeriodMatrixEquiv`. -/
theorem unitPeriodMatrixSubgroup_eq_top_of_discr_eq {a b a' b' : ℤ} {N : ℕ}
    (hd : discr a b = discr a' b') (htop : unitPeriodMatrixSubgroup a' b' N = ⊤) :
    unitPeriodMatrixSubgroup a b N = ⊤ := by
  obtain ⟨e⟩ := nonempty_algEquiv_int_iff.mpr hd
  let φ :=
    (residueUnitsQuotientPeriodMatrixEquiv (RingEquiv.refl (QuadraticAlgebra ℤ a b)) N).symm.trans
      (residueUnitsQuotientPeriodMatrixEquiv e.toRingEquiv N)
  rw [eq_top_iff]
  rintro M -
  rw [← QuotientGroup.eq_one_iff]
  apply φ.injective
  rw [map_one]
  obtain ⟨M', hM'⟩ := QuotientGroup.mk_surjective
    (φ (M : periodMatrixGroup (a : ZMod N) (b : ZMod N) ⧸ unitPeriodMatrixSubgroup a b N))
  rw [← hM', QuotientGroup.eq_one_iff, htop]
  trivial

/-! ### The unit image explicitly, and the exceptional discriminants $`-3` and $`-4` -/

/-- The reduction of an integral unit $`u = t + s \omega` is the multiplication matrix
$`\begin{pmatrix} t + b s & a s \\ s & t \end{pmatrix}` read modulo {lean}`N`. -/
theorem coe_coe_unitPeriodMatrixHom (a b : ℤ) (N : ℕ) (u : (QuadraticAlgebra ℤ a b)ˣ) :
    ((unitPeriodMatrixHom a b N u : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![(((u : QuadraticAlgebra ℤ a b).re + b * (u : QuadraticAlgebra ℤ a b).im : ℤ) : ZMod N),
        ((a * (u : QuadraticAlgebra ℤ a b).im : ℤ) : ZMod N);
        ((u : QuadraticAlgebra ℤ a b).im : ZMod N),
        ((u : QuadraticAlgebra ℤ a b).re : ZMod N)] := by
  rw [coe_unitPeriodMatrixHom]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map, periodMulMatrix_eq]

/-- For a negative discriminant and $`3 \le N`, distinct integral units stay distinct modulo
{lean}`N`: no unit other than $`1` is congruent to $`1`
({name}`ker_unitsMap_quotient_span_natCast`). -/
theorem unitPeriodMatrixHom_injective {a b : ℤ} (hd : discr a b < 0) {N : ℕ} (hN : 3 ≤ N) :
    Function.Injective (unitPeriodMatrixHom a b N) := by
  have hker := ker_unitsMap_quotient_span_natCast hd (N := N) (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hker
  intro u v h
  rw [← unitsQuotientSpanNatCastPeriodEquiv_map_mk, ← unitsQuotientSpanNatCastPeriodEquiv_map_mk]
    at h
  exact (MonoidHom.ker_eq_bot_iff _).mp hker
    ((unitsQuotientSpanNatCastPeriodEquiv a b N).injective h)

/-- For a negative discriminant and $`3 \le N`, the level-{lean}`N` image of the integral units has
as many elements as the unit group itself. -/
theorem card_unitPeriodMatrixSubgroup {a b : ℤ} (hd : discr a b < 0) {N : ℕ} (hN : 3 ≤ N) :
    Nat.card (unitPeriodMatrixSubgroup a b N) = Nat.card (QuadraticAlgebra ℤ a b)ˣ := by
  rw [unitPeriodMatrixSubgroup_def]
  exact Nat.card_congr (MonoidHom.ofInjective (unitPeriodMatrixHom_injective hd hN)).toEquiv.symm

/-- *The image of the integral units, explicitly.* When {lean}`discr a b ≤ 0`, a level-{lean}`N`
multiplication matrix is the reduction of an integral unit exactly when it is the reduction of
$`\begin{pmatrix} t + b s & a s \\ s & t \end{pmatrix}`, the multiplication matrix of
$`t + s \omega`, for integers $`s, t` with $`t^2 + b t s - a s^2 = 1`. -/
theorem mem_unitPeriodMatrixSubgroup_iff_exists_norm_eq_one {a b : ℤ} (hd : discr a b ≤ 0)
    {N : ℕ} {M : periodMatrixGroup (a : ZMod N) (b : ZMod N)} :
    M ∈ unitPeriodMatrixSubgroup a b N ↔ ∃ s t : ℤ, t ^ 2 + b * t * s - a * s ^ 2 = 1 ∧
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
        !![((t + b * s : ℤ) : ZMod N), ((a * s : ℤ) : ZMod N); (s : ZMod N), (t : ZMod N)] := by
  rw [mem_unitPeriodMatrixSubgroup_iff]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(u : QuadraticAlgebra ℤ a b).im, (u : QuadraticAlgebra ℤ a b).re, ?_,
      coe_coe_unitPeriodMatrixHom a b N u⟩
    have h := norm_eq_one_of_discr_nonpos hd u
    rw [norm_def] at h
    linear_combination h
  · rintro ⟨s, t, hn, hM⟩
    have hz : IsUnit (⟨t, s⟩ : QuadraticAlgebra ℤ a b) := isUnit_iff_norm_isUnit.mpr <| by
      rw [show norm (⟨t, s⟩ : QuadraticAlgebra ℤ a b) = 1 by rw [norm_def]; linear_combination hn]
      exact isUnit_one
    refine ⟨hz.unit, Subtype.ext (Units.ext ?_)⟩
    rw [coe_coe_unitPeriodMatrixHom, hM, IsUnit.unit_spec]

/-- The reductions of $`\pm1` have vanishing bottom-left entry. -/
private theorem coe_apply_one_zero_of_mem_zpowers_neg_one {N : ℕ} {a b : ZMod N}
    {M : periodMatrixGroup a b} (hM : M ∈ Subgroup.zpowers (-1)) :
    ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 = 0 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hM
  rcases Int.even_or_odd k with hk | hk <;> simp [hk.neg_one_zpow]

/-- *Exactly at discriminants $`-3` and $`-4` the unit image exceeds $`\pm1`.* For a negative
discriminant and $`N \ne 1`, the level-{lean}`N` image of the integral units strictly contains the
sign subgroup $`\{\pm 1\}` if and only if {lean}`discr a b ≥ -4`, that is
{forward_lean (ns := QuadraticAlgebra)}`discr a b ∈ ({-3, -4} : Set ℤ)`; below $`-4` the two agree
({name}`unitPeriodMatrixSubgroup_eq_zpowers_neg_one`). -/
theorem zpowers_neg_one_lt_unitPeriodMatrixSubgroup_iff {a b : ℤ} (hd : discr a b < 0) {N : ℕ}
    (hN : N ≠ 1) :
    Subgroup.zpowers (-1) < unitPeriodMatrixSubgroup a b N ↔ -4 ≤ discr a b := by
  constructor
  · intro h
    by_contra h4
    rw [unitPeriodMatrixSubgroup_eq_zpowers_neg_one (not_le.mp h4) N] at h
    exact lt_irrefl _ h
  · intro h4
    have hnt : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr hN
    have hn : (-(b / 2)) ^ 2 + b * (-(b / 2)) * 1 - a * 1 ^ 2 = 1 := by
      have h4' := discr_emod_four_eq_zero_or_one a b
      rw [discr_def] at hd h4 h4'
      have hb := Int.emod_add_mul_ediv b 2
      rcases Int.emod_two_eq_zero_or_one b with hr | hr <;> rw [hr] at hb <;> nlinarith
    obtain ⟨M, hM⟩ : ∃ M : periodMatrixGroup (a : ZMod N) (b : ZMod N),
        M ∈ unitPeriodMatrixSubgroup a b N ∧
          ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) 1 0 = 1 := by
      let u : (QuadraticAlgebra ℤ a b)ˣ := Unitary.toUnits
        ⟨⟨-(b / 2), 1⟩, mem_unitary (by rw [norm_def]; linear_combination hn)⟩
      refine ⟨unitPeriodMatrixHom a b N u, ?_, ?_⟩
      · exact mem_unitPeriodMatrixSubgroup_iff.mpr ⟨u, rfl⟩
      · rw [coe_coe_unitPeriodMatrixHom]
        simp [u]
    refine lt_of_le_of_ne (Subgroup.zpowers_le.mpr ⟨-1, by simp⟩) fun h ↦ ?_
    have := coe_apply_one_zero_of_mem_zpowers_neg_one (h ▸ hM.1)
    rw [hM.2] at this
    exact one_ne_zero this

/-- *The exceptional unit image at discriminant $`-4`.* In {lean}`QuadraticAlgebra ℤ (-1) 0`, where
$`\omega^2 = -1`, the level-{lean}`N` image of the four units $`\pm1, \pm\omega` consists of the
matrices $`\pm1` and $`\pm\begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}`, the last two being the
multiplication matrices of $`\pm\omega`. -/
theorem mem_unitPeriodMatrixSubgroup_neg_one_zero_iff {N : ℕ}
    {M : periodMatrixGroup ((-1 : ℤ) : ZMod N) ((0 : ℤ) : ZMod N)} :
    M ∈ unitPeriodMatrixSubgroup (-1) 0 N ↔
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![0, -1; 1, 0] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![0, 1; -1, 0] := by
  rw [mem_unitPeriodMatrixSubgroup_iff_exists_norm_eq_one (by norm_num [discr_def])]
  constructor
  · rintro ⟨s, t, hn, hM⟩
    rw [hM]
    have hs1 : -1 ≤ s := by nlinarith [sq_nonneg t]
    have hs2 : s ≤ 1 := by nlinarith [sq_nonneg t]
    have ht1 : -1 ≤ t := by nlinarith [sq_nonneg s]
    have ht2 : t ≤ 1 := by nlinarith [sq_nonneg s]
    interval_cases s <;> interval_cases t <;> norm_num at hn
    all_goals simp [← Matrix.ext_iff, Fin.forall_fin_two]
  · rintro (h | h | h | h) <;>
      [refine ⟨0, 1, ?_, ?_⟩; refine ⟨0, -1, ?_, ?_⟩;
        refine ⟨1, 0, ?_, ?_⟩; refine ⟨-1, 0, ?_, ?_⟩] <;>
      norm_num [h, ← Matrix.ext_iff, Fin.forall_fin_two]

/-- *The exceptional unit image at discriminant $`-3`.* In {lean}`QuadraticAlgebra ℤ (-3) 3`, where
$`\omega^2 = 3\omega - 3` (so $`\omega = (3 + \sqrt{-}3) / 2` and $`\omega - 1` is a primitive sixth
root of unity), the level-{lean}`N` image of the six units $`\pm1, \pm(\omega - 1), \pm(\omega - 2)`
consists of the matrices $`\pm1`, $`\pm\begin{pmatrix} 2 & -3 \\ 1 & -1 \end{pmatrix}` and
$`\pm\begin{pmatrix} 1 & -3 \\ 1 & -2 \end{pmatrix}`. -/
theorem mem_unitPeriodMatrixSubgroup_neg_three_three_iff {N : ℕ}
    {M : periodMatrixGroup ((-3 : ℤ) : ZMod N) ((3 : ℤ) : ZMod N)} :
    M ∈ unitPeriodMatrixSubgroup (-3) 3 N ↔
      ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = 1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = -1 ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![2, -3; 1, -1] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![-2, 3; -1, 1] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![1, -3; 1, -2] ∨
        ((M : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) = !![-1, 3; -1, 2] := by
  rw [mem_unitPeriodMatrixSubgroup_iff_exists_norm_eq_one (by norm_num [discr_def])]
  constructor
  · rintro ⟨s, t, hn, hM⟩
    rw [hM]
    have hs1 : -1 ≤ s := by nlinarith [sq_nonneg (2 * t + 3 * s)]
    have hs2 : s ≤ 1 := by nlinarith [sq_nonneg (2 * t + 3 * s)]
    have hts1 : -2 ≤ 2 * t + 3 * s := by nlinarith [sq_nonneg s]
    have hts2 : 2 * t + 3 * s ≤ 2 := by nlinarith [sq_nonneg s]
    have ht1 : -2 ≤ t := by omega
    have ht2 : t ≤ 2 := by omega
    interval_cases s <;> interval_cases t <;> norm_num at hn
    all_goals simp [← Matrix.ext_iff, Fin.forall_fin_two]
  · rintro (h | h | h | h | h | h) <;>
      [refine ⟨0, 1, ?_, ?_⟩; refine ⟨0, -1, ?_, ?_⟩;
        refine ⟨1, -1, ?_, ?_⟩; refine ⟨-1, 1, ?_, ?_⟩;
        refine ⟨1, -2, ?_, ?_⟩; refine ⟨-1, 2, ?_, ?_⟩] <;>
      norm_num [h, ← Matrix.ext_iff, Fin.forall_fin_two]

end QuadraticAlgebra
