/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.HighestWeight
public import TauCeti.QuantumGroups.UqSl2.ClassicalSpecialization.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The classical specialization of $`L_m^+` as the irreducible highest weight module $`L(m)`

The classical specialization
{forward_lean (ns := TauCeti.UqSl2.ClassicalLadder)}`ClassicalLadder K m` of the positive ladder
module $`L_m^+` of $`U_q(sl_2)` is the $`sl_2`-module on $`K^{m+1}` whose ladder basis satisfies
$`E v_j = (m - j + 1) v_{j - 1}`, $`F v_j = (j + 1) v_{j + 1}` and $`H v_j = (m - 2j) v_j`. The
general highest weight theory has its own irreducible module of highest weight $`m`: the irreducible
quotient $`L(m)` of the Verma module for the diagonal Cartan subalgebra and the positive base in
which $`e = E_{01}` is positive, with its canonical generator $`v^+`.

This file gives the explicit isomorphism between the two over a field of characteristic zero. It
sends $`v_0` to $`v^+`, and because the ladder basis is normalized by $`F^j v_0 = j! v_j`, it sends
the ladder vector $`v_j` to $`(j!)^{-1} F^j v^+`. That formula is forced on every module map out of
the classical specialization, so the isomorphism is the only module map sending $`v_0` to $`v^+`.

## Main definitions

* {forward}`TauCeti.UqSl2.ClassicalLadder.equivIrreducibleQuotient`: the isomorphism of
  $`\operatorname{sl}(\operatorname{Fin}(2), K)`-modules from the classical specialization of
  $`L_m^+` to $`L(m)`.

## Main results

* {forward}`TauCeti.UqSl2.ClassicalLadder.equivIrreducibleQuotient_basis_zero` and
  {forward (full := TauCeti.UqSl2.ClassicalLadder.equivIrreducibleQuotient_basis)}`equivIrreducibleQuotient_basis`:
  the isomorphism sends $`v_0` to $`v^+` and $`v_j` to $`(j!)^{-1} F^j v^+`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, Graduate Texts in
  Mathematics 9, Sections 7.2 and 20.3.
-/

public section

open LieAlgebra LieModule Module

namespace TauCeti

namespace UqSl2

namespace ClassicalLadder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}

variable (K m) in
/-- *The classical specialization of $`L_m^+` is the irreducible highest weight module $`L(m)`* of
the general highest weight theory, for the diagonal Cartan subalgebra and the positive base of
{lean}`SpecialLinear.sl (Fin 2) K`: the isomorphism sending $`v_0` to the canonical generator $`v^+`
of $`L(m)`, and hence the ladder vector $`v_j` to $`(j!)^{-1} F^j v^+`
({forward}`equivIrreducibleQuotient_basis`).
-/
noncomputable def equivIrreducibleQuotient :
    ClassicalLadder K m ≃ₗ⁅K, SpecialLinear.sl (Fin 2) K⁆
      irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (m : K)) :=
  (equivSl2Std K m).trans <| lieModuleEquivOfIsHighestWeightVector
    Sl2Std.isHighestWeightVector_basis_zero (isHighestWeightVector_irreducibleQuotientGenerator _ _)

variable (K m) in
/-- The isomorphism with $`L(m)` sends $`v_0` to the canonical generator $`v^+`. -/
@[simp]
theorem equivIrreducibleQuotient_basis_zero :
    equivIrreducibleQuotient K m (basis K m 0) =
      irreducibleQuotientGenerator (slTwoPositiveBase K) (slTwoWeight (m : K)) := by
  simp [equivIrreducibleQuotient, equivSl2Std_basis]

variable (K m) in
/-- The inverse of the isomorphism with $`L(m)` sends the canonical generator $`v^+` to $`v_0`. -/
@[simp]
theorem equivIrreducibleQuotient_symm_irreducibleQuotientGenerator :
    (equivIrreducibleQuotient K m).symm
        (irreducibleQuotientGenerator (slTwoPositiveBase K) (slTwoWeight (m : K))) =
      basis K m 0 :=
  (LieModuleEquiv.symm_apply_eq _).mpr (equivIrreducibleQuotient_basis_zero K m).symm

/-- *The isomorphism with $`L(m)` retains the ladder normalization*: it sends the ladder vector
$`v_j` to $`(j!)^{-1} F^j v^+`, where $`F` is the element {name}`f` of the standard $`sl_2` triple
and $`v^+` the canonical generator of $`L(m)`. -/
theorem equivIrreducibleQuotient_basis (j : Fin (m + 1)) :
    equivIrreducibleQuotient K m (basis K m j) = ((j : ℕ).factorial : K)⁻¹ •
      (toEnd K (SpecialLinear.sl (Fin 2) K)
          (irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (m : K)))
          (slFinTwoBasis K 1) ^ (j : ℕ))
        (irreducibleQuotientGenerator (slTwoPositiveBase K) (slTwoWeight (m : K))) := by
  rw [← equivIrreducibleQuotient_basis_zero K m]
  exact map_basis (equivIrreducibleQuotient K m).toLieModuleHom j

/-- *The isomorphism with $`L(m)` is the only module map sending $`v_0` to $`v^+`.* -/
theorem eq_equivIrreducibleQuotient_iff
    (φ : ClassicalLadder K m →ₗ⁅K,SpecialLinear.sl (Fin 2) K⁆
      irreducibleQuotient (slTwoPositiveBase K) (slTwoWeight (m : K))) :
    φ = (equivIrreducibleQuotient K m).toLieModuleHom ↔
      φ (basis K m 0) = irreducibleQuotientGenerator (slTwoPositiveBase K) (slTwoWeight (m : K)) :=
  ⟨fun h => h ▸ equivIrreducibleQuotient_basis_zero K m,
    fun h => lieModuleHom_ext (h.trans (equivIrreducibleQuotient_basis_zero K m).symm)⟩

end ClassicalLadder

end UqSl2

end TauCeti
