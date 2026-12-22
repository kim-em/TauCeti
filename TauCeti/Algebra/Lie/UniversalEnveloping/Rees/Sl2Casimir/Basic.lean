/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Center
public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.DividedCommutator.Basic
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The deformed $`sl_2` Casimir element in the PBW Rees algebra

Let $`L` be a Lie algebra over a commutative ring $`R`, and let $`h, e, f : L` satisfy the $`sl_2`
relations $`[e, f] = h`, $`[h, e] = (2 : R) \cdot e`, and $`[h, f] = -((2 : R) \cdot f)`. Inside
$`\operatorname{reesAlgebra}(R, L)`, the *deformed Casimir element*

$`\operatorname{reesSl2Casimir}(R, L, h, e, f) = j(h)^2 + 2 \cdot t \cdot j(h) + 4 \cdot j(f) \cdot j(e)`

lifts the classical enveloping-algebra Casimir $`\iota(h)^2 + 2 \iota(h) + 4 \iota(f) \iota(e)` into
homogeneous Rees degree $`2`. Using
{forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesDividedCommutator`, we show that
$`\operatorname{reesSl2Casimir}(R, L, h, e, f)` commutes with
$`\operatorname{reesGenerator}(R, L, e)`, $`\operatorname{reesGenerator}(R, L, f)`, and
$`\operatorname{reesGenerator}(R, L, h)` over any commutative ring $`R` without characteristic or
nontriviality assumptions.

For $`L` equal to {name}`LieAlgebra.SpecialLinear.sl` applied to $`\operatorname{Fin}(2)` and $`R`,
the standard triple
$`(\operatorname{slFinTwoBasis}(R, 2), \operatorname{slFinTwoBasis}(R, 0), \operatorname{slFinTwoBasis}(R, 1))`
spans $`\operatorname{sl}(\operatorname{Fin}(2), R)`, so
{forward (full := TauCeti.UniversalEnvelopingAlgebra.reesSl2Casimir)}`reesSl2Casimir` belongs to the
center ({name}`Subalgebra.center`) of the $`R`-algebra
$`\operatorname{reesAlgebra}(R, \operatorname{sl}(\operatorname{Fin}(2), R))` and
specializes at $`t = 1` to
{name}`TauCeti.slTwoOmega` of $`R`.

## Main definitions

* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesSl2Casimir`:
  $`j(h)^2 + 2 \cdot t \cdot j(h) + 4 \cdot j(f) \cdot j(e)` in $`\operatorname{reesAlgebra}(R, L)`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesSlFinTwoCasimir`: specialization to the standard
  basis of $`\operatorname{sl}(\operatorname{Fin}(2), R)`.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.evalOne_reesSlFinTwoCasimir`: specialization at
  $`t = 1` recovers {name}`TauCeti.slTwoOmega` of $`R`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.commute_reesSl2Casimir_reesGenerator_e`,
  {forward (full := TauCeti.UniversalEnvelopingAlgebra.commute_reesSl2Casimir_reesGenerator_f)}`commute_reesSl2Casimir_reesGenerator_f`,
  {forward (full := TauCeti.UniversalEnvelopingAlgebra.commute_reesSl2Casimir_reesGenerator_h)}`commute_reesSl2Casimir_reesGenerator_h`:
  commutation of
  {forward (full := TauCeti.UniversalEnvelopingAlgebra.reesSl2Casimir)}`reesSl2Casimir` with the
  Rees generators of any $`sl_2` triple.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesSlFinTwoCasimir_mem_center`: centrality in
  $`\operatorname{reesAlgebra}(R, \operatorname{sl}(\operatorname{Fin}(2), R))`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §6.2 and §23.1
  (the Casimir element of $`sl_2` and central invariants).
* J. Dixmier, _Enveloping Algebras_, Graduate Studies in Mathematics 11, AMS (1996), §2.4.
-/

public section

open LieAlgebra

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v

section AbstractTriple

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The *deformed $`sl_2` Casimir element*
$`j(h)^2 + 2 \cdot t \cdot j(h) + 4 \cdot j(f) \cdot j(e)` in {lean}`reesAlgebra R L`. -/
noncomputable def reesSl2Casimir (h e f : L) : reesAlgebra R L :=
  reesGenerator R L h ^ 2 + 2 * reesParameter R L * reesGenerator R L h +
    4 * reesGenerator R L f * reesGenerator R L e

/-- Defining polynomial expression for {name}`reesSl2Casimir`. -/
theorem reesSl2Casimir_def (h e f : L) :
    reesSl2Casimir R L h e f =
      reesGenerator R L h ^ 2 + 2 * reesParameter R L * reesGenerator R L h +
        4 * reesGenerator R L f * reesGenerator R L e :=
  (rfl)

/-- Specializing {name}`reesSl2Casimir` at $`t = 1` recovers the classical enveloping-algebra
Casimir $`\iota(h)^2 + 2 \cdot \iota(h) + 4 \cdot \iota(f) \cdot \iota(e)`. -/
@[simp]
theorem evalOne_reesSl2Casimir (h e f : L) :
    coeffSubalgebra.evalOne (pbwFiltration R L) (reesSl2Casimir R L h e f) =
      _root_.UniversalEnvelopingAlgebra.ι R h ^ 2 +
        2 * _root_.UniversalEnvelopingAlgebra.ι R h +
        4 * _root_.UniversalEnvelopingAlgebra.ι R f *
          _root_.UniversalEnvelopingAlgebra.ι R e := by
  simp [reesSl2Casimir, map_ofNat]

/-- Negating {lean}`h` and swapping {lean}`e` and {lean}`f` leaves {name}`reesSl2Casimir` unchanged
whenever {lean}`⁅e, f⁆ = h`. -/
theorem reesSl2Casimir_neg_swap {R : Type u} {L : Type v} [CommRing R] [LieRing L]
    [LieAlgebra R L] {h e f : L} (hef : ⁅e, f⁆ = h) :
    reesSl2Casimir R L (-h) f e = reesSl2Casimir R L h e f := by
  have hrel : reesGenerator R L e * reesGenerator R L f =
      reesGenerator R L f * reesGenerator R L e +
        reesParameter R L * reesGenerator R L h := by
    have hsub := reesGenerator_mul_sub_mul R L e f
    rw [hef] at hsub
    exact sub_eq_iff_eq_add'.mp hsub
  rw [reesSl2Casimir, reesSl2Casimir, map_neg, mul_assoc 4, hrel]
  noncomm_ring [neg_neg]

/-- {lean}`reesSl2Casimir R L h e f` commutes with {lean}`reesGenerator R L e` for any elements
obeying {lean}`⁅e, f⁆ = h` and {lean}`⁅h, e⁆ = (2 : R) • e`. -/
theorem commute_reesSl2Casimir_reesGenerator_e {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : R) • e) :
    Commute (reesSl2Casimir R L h e f) (reesGenerator R L e) := by
  refine (reesDividedCommutator_eq_zero_iff R L).mp ?_
  have hfe : ⁅f, e⁆ = -h := by rw [← hef, lie_skew]
  have h2e : ((2 : R) • reesGenerator R L e : reesAlgebra R L) =
      2 * reesGenerator R L e := by
    rw [Algebra.smul_def, map_ofNat]
  have hcomm_he : reesGenerator R L e * reesGenerator R L h =
      reesGenerator R L h * reesGenerator R L e -
        reesParameter R L * (2 * reesGenerator R L e) := by
    have hsub := reesGenerator_mul_sub_mul R L h e
    rw [hhe, map_smul, h2e] at hsub
    exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsub).symm
  rw [reesSl2Casimir, sq, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
  repeat rw [reesDividedCommutator_mul_left]
  simp only [reesDividedCommutator_reesGenerator, reesDividedCommutator_reesParameter_left,
    reesDividedCommutator_ofNat_left, hhe, hfe, lie_self, map_zero, map_smul, map_neg, h2e,
    mul_zero, zero_mul, add_zero, zero_add]
  rw [mul_assoc 2 (reesGenerator R L e) (reesGenerator R L h), hcomm_he]
  noncomm_ring [neg_neg]

/-- {lean}`reesSl2Casimir R L h e f` commutes with {lean}`reesGenerator R L f` for any elements
obeying {lean}`⁅e, f⁆ = h` and {lean}`⁅h, f⁆ = -((2 : R) • f)`. -/
theorem commute_reesSl2Casimir_reesGenerator_f {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhf : ⁅h, f⁆ = -((2 : R) • f)) :
    Commute (reesSl2Casimir R L h e f) (reesGenerator R L f) := by
  rw [← reesSl2Casimir_neg_swap hef]
  refine commute_reesSl2Casimir_reesGenerator_e
    (by rw [← hef, lie_skew])
    (by rw [neg_lie, hhf, neg_neg])

/-- {lean}`reesSl2Casimir R L h e f` commutes with {lean}`reesGenerator R L h` for any elements
obeying {lean}`⁅e, f⁆ = h`, {lean}`⁅h, e⁆ = (2 : R) • e`, and {lean}`⁅h, f⁆ = -((2 : R) • f)`. -/
theorem commute_reesSl2Casimir_reesGenerator_h {R : Type u} {L : Type v} [CommRing R]
    [LieRing L] [LieAlgebra R L] {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = (2 : R) • e) (hhf : ⁅h, f⁆ = -((2 : R) • f)) :
    Commute (reesSl2Casimir R L h e f) (reesGenerator R L h) := by
  have hce := commute_reesSl2Casimir_reesGenerator_e hef hhe
  have hcf := commute_reesSl2Casimir_reesGenerator_f hef hhf
  have hXh : reesParameter R L * reesGenerator R L h =
      reesGenerator R L e * reesGenerator R L f -
        reesGenerator R L f * reesGenerator R L e := by
    rw [← hef, ← reesGenerator_mul_sub_mul]
  have hcomm_Xh : Commute (reesSl2Casimir R L h e f)
      (reesParameter R L * reesGenerator R L h) := by
    rw [hXh]
    exact (hce.mul_right hcf).sub_right (hcf.mul_right hce)
  rw [Commute, SemiconjBy]
  apply reesParameter_mul_injective R L
  calc
    reesParameter R L * (reesSl2Casimir R L h e f * reesGenerator R L h)
      = reesSl2Casimir R L h e f * (reesParameter R L * reesGenerator R L h) :=
        (commute_reesParameter R L _).left_comm _
    _ = (reesParameter R L * reesGenerator R L h) * reesSl2Casimir R L h e f := hcomm_Xh.eq
    _ = reesParameter R L * (reesGenerator R L h * reesSl2Casimir R L h e f) := mul_assoc _ _ _

end AbstractTriple

/-! ### Specialization to $`\operatorname{sl}(\operatorname{Fin}(2), R)` -/

section SlFinTwo

variable (R : Type u) [CommRing R]

/-- The deformed Casimir element of the standard triple $`(h, e, f)` of
$`\operatorname{sl}(\operatorname{Fin}(2), R)`. -/
noncomputable def reesSlFinTwoCasimir :
    reesAlgebra R (SpecialLinear.sl (Fin 2) R) :=
  reesSl2Casimir R (SpecialLinear.sl (Fin 2) R)
    (TauCeti.slFinTwoBasis R 2) (TauCeti.slFinTwoBasis R 0) (TauCeti.slFinTwoBasis R 1)

/-- Defining expression for {name}`reesSlFinTwoCasimir`. -/
theorem reesSlFinTwoCasimir_def :
    reesSlFinTwoCasimir R =
      reesSl2Casimir R (SpecialLinear.sl (Fin 2) R)
        (TauCeti.slFinTwoBasis R 2) (TauCeti.slFinTwoBasis R 0) (TauCeti.slFinTwoBasis R 1) :=
  (rfl)

/-- Specializing {lean}`reesSlFinTwoCasimir R` at $`t = 1` recovers {lean}`TauCeti.slTwoOmega R`. -/
@[simp]
theorem evalOne_reesSlFinTwoCasimir :
    coeffSubalgebra.evalOne (pbwFiltration R (SpecialLinear.sl (Fin 2) R))
        (reesSlFinTwoCasimir R) =
      TauCeti.slTwoOmega R := by
  rw [reesSlFinTwoCasimir_def]
  simp [TauCeti.slTwoOmega_def, sq, Algebra.smul_def, map_ofNat, mul_assoc]

/-- *Centrality of the deformed $`sl_2` Casimir element* in
{lean}`reesAlgebra R (SpecialLinear.sl (Fin 2) R)`, over any commutative ring {lean}`R`. -/
theorem reesSlFinTwoCasimir_mem_center :
    reesSlFinTwoCasimir R ∈
      Subalgebra.center R (reesAlgebra R (SpecialLinear.sl (Fin 2) R)) := by
  rw [reesSlFinTwoCasimir_def, mem_center_reesAlgebra_iff]
  have hce := commute_reesSl2Casimir_reesGenerator_e
    (TauCeti.lie_slFinTwoBasis_zero_one R) (TauCeti.lie_slFinTwoBasis_two_zero R)
  have hcf := commute_reesSl2Casimir_reesGenerator_f
    (TauCeti.lie_slFinTwoBasis_zero_one R) (TauCeti.lie_slFinTwoBasis_two_one R)
  have hch := commute_reesSl2Casimir_reesGenerator_h
    (TauCeti.lie_slFinTwoBasis_zero_one R) (TauCeti.lie_slFinTwoBasis_two_zero R)
    (TauCeti.lie_slFinTwoBasis_two_one R)
  intro x
  rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x zero_ne_one,
    ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one, ← TauCeti.slFinTwoBasis_two,
    map_add, map_add, map_smul, map_smul, map_smul]
  exact ((hce.smul_right _).add_right (hcf.smul_right _)).add_right (hch.smul_right _)

end SlFinTwo

end TauCeti.UniversalEnvelopingAlgebra
