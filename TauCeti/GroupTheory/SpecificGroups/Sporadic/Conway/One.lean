/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.ModTwo
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.ModTwo
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Action.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# The lattice Conway quotient and its faithful actions

{forward (full := TauCeti.Sporadic.Co0)}`Co0` is the full isometry group of the canonical Leech
lattice. The quotient {forward (full := TauCeti.Sporadic.Co1)}`Co1` by negation is finite and acts
faithfully on the 98280 antipodal pairs of minimal vectors. The kernel calculation uses the actual
lattice action, rather than a presumed Conway generating set. No identification with a sporadic
presentation, order formula or simplicity result is asserted here.

Reduction modulo two induces an action of {forward (full := TauCeti.Sporadic.Co1)}`Co1` on the
mod-two Leech module $`\Lambda / 2\Lambda`, since negation acts trivially there. This action is
faithful as well: by {name}`TauCeti.congruenceSubgroup_two_leechLattice`, only identity and negation
act trivially on $`\Lambda / 2\Lambda`. The action permutes the type-2 classes, and the
identification {name}`TauCeti.leechAntipodalPairsEquivModTwo` of minimal pairs with type-2 classes
is {forward (full := TauCeti.Sporadic.Co1)}`Co1`-equivariant, so a minimal pair and its type-2 class
have the same stabilizer in {forward (full := TauCeti.Sporadic.Co1)}`Co1`.

The action on $`\Lambda / 2\Lambda` is linear over {lean}`ZMod 2` and preserves the quadratic form
$`Q_2(x \bmod 2\Lambda) = B(x, x) / 2 \bmod 2`
({forward}`TauCeti.Sporadic.Co1.reduceModTwo_quadraticForm_smul`), so it is a faithful homomorphism
{forward}`TauCeti.Sporadic.Co1.reductionModTwoHom` from
{forward (full := TauCeti.Sporadic.Co1)}`Co1` to the orthogonal group of the quadratic space
$`\Lambda / 2\Lambda`, which has dimension $`24` and Arf invariant $`0`
({name (scope := "TauCeti.LinearAlgebra.IntegralLattice.Rank24.Leech.Arf")}`TauCeti.arf_reduceModTwo_quadraticForm_leechLattice`).
The space $`\Lambda / 2\Lambda` is irreducible under this action, which is proved in
{module -checked}`TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Irreducible`.

## References

* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 10.
* R. A. Wilson, _The Finite Simple Groups_, §5.4.
-/

public section

namespace TauCeti.Sporadic

open IntegralLattice

/-- The full isometry group of the canonical Leech lattice. -/
abbrev Co0 := Isometry leechLattice leechLattice

/-- The first Conway lattice group, the quotient of the full Leech isometry group by negation.
This definition does not identify it with any abstract presentation. -/
abbrev Co1 := Co0 ⧸ Subgroup.zpowers (Isometry.neg leechLattice)

/-- The first Conway lattice group's permutation representation on Leech minimal pairs. -/
noncomputable def Co1.antipodalPairsHom : Co1 →* Equiv.Perm (leechLattice.antipodalPairs 4) :=
  QuotientGroup.lift _ (Isometry.antipodalPairsHom leechLattice 4)
    ker_antipodalPairsHom_leechLattice.symm.le

/-- On a quotient representative, the pair action is the original lattice-isometry action. -/
@[simp]
theorem Co1.antipodalPairsHom_mk (e : Co0) :
    Co1.antipodalPairsHom (e : Co1) = Isometry.antipodalPairsHom leechLattice 4 e :=
  QuotientGroup.lift_mk _ _ e

/-- The permutation representation of the first Conway lattice group is faithful. -/
theorem Co1.antipodalPairsHom_injective : Function.Injective Co1.antipodalPairsHom :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr ker_antipodalPairsHom_leechLattice.symm

/-- The first Conway lattice group acts on the antipodal pairs of Leech minimal vectors. -/
noncomputable instance Co1.instMulAction : MulAction Co1 (leechLattice.antipodalPairs 4) :=
  MulAction.compHom _ Co1.antipodalPairsHom

/-- The Conway action on minimal pairs is given by the pair permutation representation. -/
theorem Co1.smul_def (g : Co1) (p : leechLattice.antipodalPairs 4) :
    g • p = Co1.antipodalPairsHom g p := (rfl)

/-- A quotient representative acts by its lattice-isometry permutation of minimal pairs. -/
@[simp]
theorem Co1.mk_smul (e : Co0) (p : leechLattice.antipodalPairs 4) :
    (e : Co1) • p = Isometry.antipodalPairsHom leechLattice 4 e p := by
  rw [Co1.smul_def, Co1.antipodalPairsHom_mk]

/-- The inverse of a quotient representative acts by the inverse pair permutation. -/
@[simp]
theorem Co1.mk_inv_smul (e : Co0) (p : leechLattice.antipodalPairs 4) :
    (e : Co1)⁻¹ • p = (Isometry.antipodalPairsHom leechLattice 4 e).symm p := by
  rw [Co1.smul_def, map_inv, Co1.antipodalPairsHom_mk, Equiv.Perm.inv_def]

/-- The action of the first Conway lattice group on minimal pairs is faithful. -/
instance Co1.instFaithfulSMul : FaithfulSMul Co1 (leechLattice.antipodalPairs 4) where
  eq_of_smul_eq_smul h := Co1.antipodalPairsHom_injective (Equiv.ext h)

/-! ### The action on the mod-two Leech module -/

/-- The first Conway lattice group's action on the mod-two Leech module $`\Lambda / 2\Lambda`,
induced by reduction of lattice isometries modulo two. -/
noncomputable def Co1.reductionHom : Co1 →* Module.End ℤ (QuotSMulTop (2 : ℤ) leechLattice) :=
  QuotientGroup.lift _ (Isometry.reductionHom leechLattice 2)
    ((Isometry.zpowers_neg_le_congruenceSubgroup_two leechLattice).trans_eq
      (Isometry.ker_reductionHom leechLattice 2).symm)

/-- On a quotient representative, the mod-two action is the reduction of the lattice isometry. -/
@[simp]
theorem Co1.reductionHom_mk (e : Co0) :
    Co1.reductionHom (e : Co1) = Isometry.reductionHom leechLattice 2 e :=
  QuotientGroup.lift_mk _ _ e

/-- The action of the first Conway lattice group on $`\Lambda / 2\Lambda` is faithful. -/
theorem Co1.reductionHom_injective : Function.Injective Co1.reductionHom :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr <|
    congruenceSubgroup_two_leechLattice.symm.trans (Isometry.ker_reductionHom leechLattice 2).symm

/-- The first Conway lattice group acts additively on the mod-two Leech module. -/
noncomputable instance Co1.instDistribMulActionModTwo :
    DistribMulAction Co1 (QuotSMulTop (2 : ℤ) leechLattice) :=
  DistribMulAction.compHom _ Co1.reductionHom

/-- The Conway action on $`\Lambda / 2\Lambda` is given by the mod-two representation. -/
theorem Co1.smul_modTwo_def (g : Co1) (c : QuotSMulTop (2 : ℤ) leechLattice) :
    g • c = Co1.reductionHom g c := (rfl)

/-- A quotient representative acts on $`\Lambda / 2\Lambda` by the reduction of its lattice
isometry. -/
@[simp]
theorem Co1.mk_smul_modTwo (e : Co0) (c : QuotSMulTop (2 : ℤ) leechLattice) :
    (e : Co1) • c = Isometry.reductionHom leechLattice 2 e c := by
  rw [Co1.smul_modTwo_def, Co1.reductionHom_mk]

/-- The action of the first Conway lattice group on $`\Lambda / 2\Lambda` preserves the type-2
classes. -/
@[simp]
theorem Co1.smul_mem_normClassesModTwo_four_iff (g : Co1) (c : QuotSMulTop (2 : ℤ) leechLattice) :
    g • c ∈ leechLattice.normClassesModTwo 4 ↔ c ∈ leechLattice.normClassesModTwo 4 := by
  induction g using QuotientGroup.induction_on with
  | H e => rw [Co1.mk_smul_modTwo, Isometry.reductionHom_mem_normClassesModTwo_iff]

/-- The action of the first Conway lattice group on $`\Lambda / 2\Lambda` is faithful. -/
instance Co1.instFaithfulSMulModTwo : FaithfulSMul Co1 (QuotSMulTop (2 : ℤ) leechLattice) where
  eq_of_smul_eq_smul h := Co1.reductionHom_injective (LinearMap.ext h)

/-! ### The action by isometries of the mod-two quadratic form -/

/-- The first Conway lattice group acts on $`\Lambda / 2\Lambda` by isometries of the quadratic form
$`Q_2(x \bmod 2\Lambda) = B(x, x) / 2 \bmod 2` over {lean}`ZMod 2`: the homomorphism from
{name}`Co1` to the orthogonal group of $`Q_2` induced by reduction of lattice isometries modulo two.
-/
noncomputable def Co1.reductionModTwoHom : Co1 →* QuadraticMap.orthogonalGroup
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo :=
  QuotientGroup.lift _ (Isometry.reductionModTwoHom isEven_leechLattice)
    ((Isometry.zpowers_neg_le_congruenceSubgroup_two leechLattice).trans_eq
      (Isometry.ker_reductionModTwoHom isEven_leechLattice).symm)

/-- On a quotient representative, the orthogonal action is the reduction of the lattice isometry
modulo two. -/
@[simp]
theorem Co1.reductionModTwoHom_mk (e : Co0) :
    Co1.reductionModTwoHom (e : Co1) = Isometry.reductionModTwoHom isEven_leechLattice e :=
  QuotientGroup.lift_mk _ _ e

/-- The orthogonal transformation of $`\Lambda / 2\Lambda` attached to an element of the first
Conway lattice group is its action on $`\Lambda / 2\Lambda`. -/
@[simp]
theorem Co1.coe_reductionModTwoHom_apply (g : Co1) (c : QuotSMulTop (2 : ℤ) leechLattice) :
    (Co1.reductionModTwoHom g :
      QuotSMulTop (2 : ℤ) leechLattice ≃ₗ[ZMod 2] QuotSMulTop (2 : ℤ) leechLattice) c = g • c := by
  induction g using QuotientGroup.induction_on with
  | H e =>
    rw [Co1.reductionModTwoHom_mk, Isometry.coe_reductionModTwoHom_apply, Co1.mk_smul_modTwo]

/-- *The first Conway lattice group embeds in the orthogonal group of $`\Lambda / 2\Lambda`.* Only
identity and negation act trivially on $`\Lambda / 2\Lambda`, so the action of {name}`Co1` by
isometries of the mod-two quadratic form is faithful. -/
theorem Co1.reductionModTwoHom_injective : Function.Injective Co1.reductionModTwoHom :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr <|
    congruenceSubgroup_two_leechLattice.symm.trans
      (Isometry.ker_reductionModTwoHom isEven_leechLattice).symm

/-- The action of the first Conway lattice group on $`\Lambda / 2\Lambda` preserves the quadratic
form $`B(x, x) / 2` modulo two. -/
@[simp]
theorem Co1.reduceModTwo_quadraticForm_smul (g : Co1) (c : QuotSMulTop (2 : ℤ) leechLattice) :
    (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo (g • c) =
      (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c := by
  rw [← Co1.coe_reductionModTwoHom_apply]
  exact QuadraticMap.mem_orthogonalGroup_iff.mp (Co1.reductionModTwoHom g).property c

/-- The action of the first Conway lattice group on $`\Lambda / 2\Lambda` preserves the polar form
of the quadratic form $`B(x, x) / 2` modulo two, which is the reduction of $`B`. -/
@[simp]
theorem Co1.polar_reduceModTwo_quadraticForm_smul_smul (g : Co1)
    (c d : QuotSMulTop (2 : ℤ) leechLattice) :
    QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo
        (g • c) (g • d) =
      QuadraticMap.polar (leechLattice.quadraticForm isEven_leechLattice).reduceModTwo c d := by
  rw [← Co1.coe_reductionModTwoHom_apply, ← Co1.coe_reductionModTwoHom_apply]
  exact QuadraticMap.polar_apply_of_mem_orthogonalGroup (Co1.reductionModTwoHom g).property c d

/-- The action of the first Conway lattice group on $`\Lambda / 2\Lambda` commutes with the scalars
of {lean}`ZMod 2`, so it is a linear representation over {lean}`ZMod 2`. -/
instance Co1.instSMulCommClassModTwo :
    SMulCommClass Co1 (ZMod 2) (QuotSMulTop (2 : ℤ) leechLattice) where
  smul_comm g a c := by
    rw [← Co1.coe_reductionModTwoHom_apply, ← Co1.coe_reductionModTwoHom_apply, map_smul]

/-- The identification of minimal pairs with type-2 classes intertwines the two actions of the
first Conway lattice group. -/
theorem Co1.coe_leechAntipodalPairsEquivModTwo_smul (g : Co1)
    (p : leechLattice.antipodalPairs 4) :
    (leechAntipodalPairsEquivModTwo (g • p) : QuotSMulTop (2 : ℤ) leechLattice) =
      g • (leechAntipodalPairsEquivModTwo p : QuotSMulTop (2 : ℤ) leechLattice) := by
  induction g using QuotientGroup.induction_on with
  | H e =>
    rw [Co1.mk_smul, Co1.mk_smul_modTwo, Isometry.antipodalPairsHom_apply]
    exact coe_leechAntipodalPairsEquivModTwo_antipodalPairsEquiv e p

/-- A minimal pair and its type-2 class in $`\Lambda / 2\Lambda` have the same stabilizer in the
first Conway lattice group. -/
theorem Co1.stabilizer_leechAntipodalPairsEquivModTwo (p : leechLattice.antipodalPairs 4) :
    MulAction.stabilizer Co1
        (leechAntipodalPairsEquivModTwo p : QuotSMulTop (2 : ℤ) leechLattice) =
      MulAction.stabilizer Co1 p := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    ← Co1.coe_leechAntipodalPairsEquivModTwo_smul, ← Subtype.ext_iff,
    leechAntipodalPairsEquivModTwo.apply_eq_iff_eq]

end TauCeti.Sporadic
