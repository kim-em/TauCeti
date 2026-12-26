/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.BinaryDihedral
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import TauCeti.Analysis.Matrix.UnitaryGroup.TwistedCommutator
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import scripts.DocRoles

set_option doc.verso true

/-!
# Genus-one twisted $`\operatorname{SU}(r)` relation set and rank-two checks

Let $`\zeta : \mathbb{C}` be a primitive $`r`-th root of unity. At genus one, the twisted relation
$`[A, B] = \zeta \cdot 1` in $`\operatorname{SU}(r)` is equivalent to the Weyl commutation relation
$`A \cdot B = \zeta \cdot (B \cdot A)` ({name}`Matrix.coe_commutatorElement_eq_smul_one_iff`). By
{module}`TauCeti.Analysis.Matrix.UnitaryGroup.TwistedCommutator`, this relation admits a solution in
$`\operatorname{SU}(r)` ({name}`Matrix.exists_coe_commutatorElement_eq_smul_one`), and any two
solutions in $`\operatorname{SU}(r)` are simultaneously $`\operatorname{SU}(r)`-conjugate
({name}`Matrix.exists_conj_eq_of_coe_commutatorElement_eq_smul_one`).

Consequently, {forward_lean}`TauCeti.relationSet r ζ 1` is nonempty
({forward}`TauCeti.nonempty_relationSet_genus_one`), simultaneous conjugation by
$`\operatorname{SU}(r)` and $`\operatorname{PSU}(r)` acts pretransitively on
{forward_lean (ns := TauCeti)}`relationSet r ζ 1`
({forward}`TauCeti.isPretransitive_conjAct_relationSet_genus_one`,
{forward}`TauCeti.isPretransitive_psu_relationSet_genus_one`), and
{forward_lean}`TauCeti.relationSet r ζ g` is nonempty for every positive genus $`g \ge 1`
({forward}`TauCeti.nonempty_relationSet_of_pos`). For the resulting single-point moduli space and
orbit homeomorphism from $`\operatorname{PSU}(r)` onto
{forward_lean (ns := TauCeti)}`relationSet r ζ 1`, see
{module -checked}`TauCeti.Geometry.Symplectic.GaugeModuli.RelationModel.GenusOne`.

This module also verifies concrete rank-two witnesses:
* at the coprime parameter $`r = 2, \zeta = -1`, the quaternion-group generators
  {lean}`(TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹)` lie in
  {forward_lean (ns := TauCeti)}`relationSet 2 (-1) 1`
  ({forward}`TauCeti.binaryDihedralRotation_two_weylElement_inv_mem_relationSet`);
* at the non-coprime parameter $`r = 2, \zeta = 1`, $`\operatorname{SU}(2)`-conjugation on
  {forward_lean (ns := TauCeti)}`relationSet 2 1 g` admits non-central stabilizers
  ({forward}`TauCeti.exists_notMem_center_conjAct_smul_eq_self_relationSet_two_one`).

## Main results

* {forward}`TauCeti.nonempty_relationSet_genus_one`: nonemptiness of
  {forward_lean (ns := TauCeti)}`relationSet r ζ 1` for primitive $`\zeta`.
* {forward}`TauCeti.isPretransitive_conjAct_relationSet_genus_one` and
  {forward}`TauCeti.isPretransitive_psu_relationSet_genus_one`: pretransitivity of the
  $`\operatorname{SU}(r)` and $`\operatorname{PSU}(r)` conjugation actions on
  {forward_lean (ns := TauCeti)}`relationSet r ζ 1`.
* {forward}`TauCeti.nonempty_relationSet_of_pos`: nonemptiness of
  {forward_lean (ns := TauCeti)}`relationSet r ζ g` for $`g \ge 1`.
* {forward}`TauCeti.binaryDihedralRotation_two_weylElement_inv_mem_relationSet` and
  {forward}`TauCeti.exists_notMem_center_conjAct_smul_eq_self_relationSet_two_one`: concrete
  rank-two witnesses at $`\zeta = -1` and $`\zeta = 1`.
-/

public section

open Matrix Matrix.specialUnitaryGroup
open scoped commutatorElement

namespace TauCeti

/-- For every primitive {lean}`r`-th root of unity {lean}`ζ`, the genus-one twisted relation set
{lean}`relationSet r ζ 1` is nonempty. -/
theorem nonempty_relationSet_genus_one (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r) :
    Nonempty (relationSet r ζ 1) := by
  obtain ⟨A, B, hAB⟩ :=
    Matrix.exists_coe_commutatorElement_eq_smul_one (n := Fin r) (by simpa using hζ)
  exact ⟨⟨fun _ => (A, B), by simpa [mem_relationSet_one_iff] using hAB⟩⟩

/-- At genus one, for a primitive {lean}`r`-th root of unity {lean}`ζ`, simultaneous conjugation by
$`\operatorname{SU}(r)` acts pretransitively on {lean}`relationSet r ζ 1`. -/
theorem isPretransitive_conjAct_relationSet_genus_one {r : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    MulAction.IsPretransitive (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ))
      (relationSet r ζ 1) := by
  refine ⟨fun y z => ?_⟩
  obtain ⟨g, hg₁, hg₂⟩ := Matrix.exists_conj_eq_of_coe_commutatorElement_eq_smul_one
    (by simpa using hζ) (mem_relationSet_one_iff.mp y.property)
    (mem_relationSet_one_iff.mp z.property)
  refine ⟨ConjAct.toConjAct g, Subtype.ext <| funext fun j => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simpa [ConjAct.smul_def, mul_assoc] using Prod.ext hg₁ hg₂

/-- At genus one, for a primitive {lean}`r`-th root of unity {lean}`ζ`, the $`\operatorname{PSU}(r)`
action on {lean}`relationSet r ζ 1` is pretransitive. -/
theorem isPretransitive_psu_relationSet_genus_one {r : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    MulAction.IsPretransitive (toPSL : Matrix.specialUnitaryGroup (Fin r) ℂ →*
      ProjectiveSpecialLinearGroup (Fin r) ℂ).range (relationSet r ζ 1) := by
  have := isPretransitive_conjAct_relationSet_genus_one hζ
  refine ⟨fun x y => ?_⟩
  obtain ⟨u, hu⟩ :=
    MulAction.exists_smul_eq (ConjAct (Matrix.specialUnitaryGroup (Fin r) ℂ)) x y
  exact ⟨toPSL.rangeRestrict (ConjAct.ofConjAct u), by
    simpa [toPSL_rangeRestrict_smul_relationSet] using hu⟩

/-- For every positive genus $`g \ge 1` and primitive {lean}`r`-th root of unity {lean}`ζ`, the
twisted relation set {lean}`relationSet r ζ g` is nonempty. -/
theorem nonempty_relationSet_of_pos (r : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (g : ℕ) (hg : 1 ≤ g) : Nonempty (relationSet r ζ g) := by
  obtain ⟨g', rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨⟨x₁, hx₁⟩⟩ := nonempty_relationSet_genus_one r ζ hζ
  let tuple : Fin (g' + 1) →
      Matrix.specialUnitaryGroup (Fin r) ℂ × Matrix.specialUnitaryGroup (Fin r) ℂ :=
    Fin.cons (x₁ 0) (fun _ : Fin g' => (1, 1))
  refine ⟨⟨tuple, ?_⟩⟩
  simpa [tuple, Prod.mk_one_one, ← Pi.one_def] using hx₁

/-- At the coprime rank-two parameter $`r = 2`, $`\zeta = -1`, $`g = 1`, the concrete
quaternion-group generators
{lean}`(TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹)` solve
$`[A, B] = (-1) \cdot 1` and hence lie in {lean}`relationSet 2 (-1) 1`. -/
theorem binaryDihedralRotation_two_weylElement_inv_mem_relationSet :
    (fun _ : Fin 1 =>
        (TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹)) ∈
      relationSet 2 (-1) 1 := by
  rw [mem_relationSet_one_iff]
  have hconj :
      TauCeti.SU2.weylElement⁻¹ * ((TauCeti.SU2.binaryDihedralRotation 2)⁻¹ *
          TauCeti.SU2.weylElement) =
        TauCeti.SU2.binaryDihedralRotation 2 := by
    simpa [mul_assoc] using
      congrArg Inv.inv (TauCeti.SU2.weylElement_inv_conj_binaryDihedralRotation 2)
  have hcomm :
      ⁅TauCeti.SU2.binaryDihedralRotation 2, TauCeti.SU2.weylElement⁻¹⁆ =
        TauCeti.SU2.binaryDihedralRotation 2 ^ 2 := by
    simp [commutatorElement_def, mul_assoc, hconj, sq]
  rw [hcomm, TauCeti.SU2.coe_binaryDihedralRotation_pow_self]
  simp

/-- At the non-coprime parameter $`r = 2`, $`\zeta = 1`, the simultaneous
$`\operatorname{SU}(2)`-conjugation action on {lean}`relationSet 2 1 g` admits non-central
stabilizers (for example {lean}`TauCeti.SU2.binaryDihedralRotation 2` fixes the trivial tuple $`1`).
-/
theorem exists_notMem_center_conjAct_smul_eq_self_relationSet_two_one (g : ℕ) :
    ∃ (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (x : relationSet 2 1 g),
      u ∉ Subgroup.center (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
        ConjAct.toConjAct u • x = x := by
  refine ⟨TauCeti.SU2.binaryDihedralRotation 2, ⟨1, one_mem_relationSet 2 g⟩, ?_,
    Subtype.ext (smul_one _)⟩
  rw [Matrix.specialUnitaryGroup.mem_center_iff]
  rintro ⟨c, hc, hscal⟩
  refine TauCeti.SU2.binaryDihedralRotation_pow_self_ne_one 2 ?_
  apply Subtype.ext
  have hc2 : c * c = 1 := by simpa [sq] using hc
  simp [sq, Submonoid.coe_mul, ← hscal, hc2]

end TauCeti
