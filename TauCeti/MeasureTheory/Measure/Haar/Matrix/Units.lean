/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Ring.QPochhammer.Basic
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.MeasureTheory.Group.Measure
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Haar measure of the invertible matrices over a local ring

Let $`R` be a commutative local ring with finite residue field of $`q` elements, whose maximal ideal
is measurable (for instance the ring of integers of a nonarchimedean local field, with its Borel
σ-algebra). For every left-invariant measure $`\mu` on $`M_n(R)`, such as the additive Haar
probability measure when $`R` is compact,
$`\mu(\operatorname{GL}_n(R)) = \#\operatorname{GL}_n(F_q) / q^{n^2} \cdot \mu(M_n(R)) = (q^{-1}; q^{-1})_n \cdot \mu(M_n(R))`,
where the q-Pochhammer product $`(q^{-1}; q^{-1})_n` is $`\prod_{i=1}^n (1 - q^{-i})`.

Indeed a matrix is invertible exactly when its reduction modulo the maximal ideal is
({name}`Matrix.isUnit_map_iff`), so $`\operatorname{GL}_n(R)` is the preimage of
$`\operatorname{GL}_n(F_q)` under reduction. The fibres of reduction are the cosets of its kernel,
which all have the same measure by translation invariance
({name}`MeasureTheory.measure_preimage_addMonoidHom`), and there are $`q^{n^2}` of them. The count
$`\#\operatorname{GL}_n(F_q) = \prod_{i=0}^{n-1} (q^n - q^i)` is Mathlib's
{name}`Matrix.card_GL_field`, and {name}`TauCeti.prod_range_pow_sub_pow_div_pow` rewrites
$`\#\operatorname{GL}_n(F_q) / q^{n^2}` as $`(q^{-1}; q^{-1})_n`.

## Main results

* {forward}`Matrix.measure_setOf_isUnit`:
  $`\mu(\operatorname{GL}_n(R)) = \#\operatorname{GL}_n(F_q) / q^{n^2} \cdot \mu(M_n(R))`.
* {forward}`Matrix.measureReal_setOf_isUnit`: for a probability measure,
  $`\mu(\operatorname{GL}_n(R)) = (q^{-1}; q^{-1})_n = \prod_{i=1}^n (1 - q^{-i})`.
* {forward}`IsLocalRing.measureReal_setOf_isUnit`: the case $`n = 1`, transported along
  $`R \simeq M_1(R)`: the units of $`R` have measure $`1 - q^{-1}` for every left-invariant
  probability measure on $`R`.
-/

public section

open MeasureTheory Set IsLocalRing
open scoped ENNReal

namespace Matrix

variable {R : Type*} [CommRing R] [IsLocalRing R] [MeasurableSpace R] [MeasurableAdd R]
  [Finite (ResidueField R)] (n : ℕ)

/-- *Measure of the invertible matrices over a local ring.* If {lean}`R` is a commutative local ring
with measurable maximal ideal and finite residue field of $`q` elements, then every left-invariant
measure {lean}`μ` on $`M_n(R)` gives the invertible matrices measure
$`\#\operatorname{GL}_n(F_q) / q^{n^2} \cdot \mu(M_n(R)) = \prod_{i=0}^{n-1} (q^n - q^i) / q^{n^2} \cdot \mu(M_n(R))`.
-/
theorem measure_setOf_isUnit (hm : MeasurableSet (maximalIdeal R : Set R))
    (μ : Measure (Matrix (Fin n) (Fin n) R)) [μ.IsAddLeftInvariant] :
    μ {M | IsUnit M} = ((∏ i : Fin n, (Nat.card (ResidueField R) ^ n -
      Nat.card (ResidueField R) ^ (i : ℕ)) : ℕ) : ℝ≥0∞) /
        (Nat.card (ResidueField R) ^ (n * n) : ℕ) * μ univ := by
  let k := ResidueField R
  have : Fintype k := Fintype.ofFinite k
  let φ : Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) k :=
    (residue R).mapMatrix.toAddMonoidHom
  have hφ : Function.Surjective φ := fun N =>
    ⟨N.map (Function.surjInv (residue_surjective (R := R))), by
      ext i j; simp [φ, Function.surjInv_eq]⟩
  have hker : MeasurableSet (φ.ker : Set (Matrix (Fin n) (Fin n) R)) := by
    have : (φ.ker : Set (Matrix (Fin n) (Fin n) R)) =
        ⋂ i, ⋂ j, (fun M : Matrix (Fin n) (Fin n) R => M i j) ⁻¹' (maximalIdeal R : Set R) := by
      ext M
      simp [φ, AddMonoidHom.mem_ker, ← Matrix.ext_iff, residue_eq_zero_iff]
    rw [this]
    exact .iInter fun i => .iInter fun j => hm.preimage Matrix.measurable_apply
  have hset : {M : Matrix (Fin n) (Fin n) R | IsUnit M} = φ ⁻¹' {N | IsUnit N} := by
    ext M
    simp [φ, RingHom.mapMatrix_apply]
  have hGL : Nat.card {N : Matrix (Fin n) (Fin n) k | IsUnit N} =
      ∏ i : Fin n, (Nat.card k ^ n - Nat.card k ^ (i : ℕ)) := by
    have e : GL (Fin n) k ≃ {N : Matrix (Fin n) (Fin n) k | IsUnit N} :=
      Submonoid.unitsTypeEquivIsUnitSubmonoid.toEquiv.trans <|
        Equiv.subtypeEquivRight fun N ↦ IsUnit.mem_submonoid_iff N
    rw [← Nat.card_congr e, card_GL_field, Nat.card_eq_fintype_card (α := k)]
  have hM : Nat.card (Matrix (Fin n) (Fin n) k) = Nat.card k ^ (n * n) := by
    rw [card_matrix, Nat.card_fin]
  rw [hset, measure_preimage_addMonoidHom μ φ hφ hker, hGL, hM]

/-- *Haar probability of the invertible matrices over a local ring.* If {lean}`R` is a commutative
local ring with measurable maximal ideal and finite residue field of $`q` elements, then every
left-invariant probability measure on $`M_n(R)`, such as its additive Haar probability measure,
gives the invertible matrices measure the q-Pochhammer product
$`(q^{-1}; q^{-1})_n = \prod_{i=1}^n (1 - q^{-i})`. -/
theorem measureReal_setOf_isUnit (hm : MeasurableSet (maximalIdeal R : Set R))
    (μ : Measure (Matrix (Fin n) (Fin n) R)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    μ.real {M | IsUnit M} = TauCeti.qPochhammer ((Nat.card (ResidueField R) : ℝ)⁻¹)
      (Nat.card (ResidueField R) : ℝ)⁻¹ n := by
  rw [measureReal_def, measure_setOf_isUnit n hm μ, measure_univ, mul_one, ENNReal.toReal_div]
  set q := Nat.card (ResidueField R)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [ENNReal.toReal_natCast]
  rw [Nat.cast_prod_pow_sub_pow (q := q) Nat.card_pos n n, Nat.cast_pow,
    Fin.prod_univ_eq_prod_range (fun i => (q : ℝ) ^ n - (q : ℝ) ^ i),
    TauCeti.prod_range_pow_sub_pow_div_pow hq]

end Matrix

namespace IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] [MeasurableSpace R] [MeasurableAdd R]
  [Finite (ResidueField R)]

/-- *Haar probability of the units of a local ring.* If {lean}`R` is a commutative local ring with
measurable maximal ideal and finite residue field of $`q` elements, then every left-invariant
probability measure on {lean}`R`, such as its additive Haar probability measure, gives the units
measure $`1 - q^{-1}`. This is the case $`n = 1` of {name}`Matrix.measureReal_setOf_isUnit`,
transported along $`R \simeq M_1(R)`. -/
theorem measureReal_setOf_isUnit (hm : MeasurableSet (maximalIdeal R : Set R)) (μ : Measure R)
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    μ.real {x | IsUnit x} = 1 - (Nat.card (ResidueField R) : ℝ)⁻¹ := by
  let e : R ≃ᵐ Matrix (Fin 1) (Fin 1) R :=
    (MeasurableEquiv.funUnique (Fin 1) R).symm.trans <|
      (MeasurableEquiv.funUnique (Fin 1) (Fin 1 → R)).symm.trans (Matrix.ofMeasurableEquiv _ _ _)
  let f : R →ₙ+ Matrix (Fin 1) (Fin 1) R :=
    { toFun := e
      map_add' := fun x y ↦ by ext i j; simp [e] }
  have : (μ.map e).IsAddLeftInvariant := isAddLeftInvariant_map f e.measurable e.surjective
  have hset : e ⁻¹' {M | IsUnit M} = {x | IsUnit x} := by
    ext x
    simp [e, Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
  have h := Matrix.measureReal_setOf_isUnit 1 hm (μ.map e)
  rwa [measureReal_def, e.map_apply, hset, ← measureReal_def, TauCeti.qPochhammer_one] at h

end IsLocalRing
