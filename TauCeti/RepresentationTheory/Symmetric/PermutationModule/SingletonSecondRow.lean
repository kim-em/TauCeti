/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Fintype.Fin
public import TauCeti.RepresentationTheory.Induction.PointStabilizer
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Young permutation module of the shape $`(n+1, 1)`

A tabloid of shape {forward_lean}`TauCeti.Nat.Partition.singletonSecondRow n` is determined by the
label in its second row. Indeed, {name}`TauCeti.youngSubgroup_singletonSecondRow` identifies the
Young subgroup with the stabilizer of {forward_lean}`Fin.last (n+1)`, and
{name}`TauCeti.quotientStabilizerEquiv` identifies its cosets equivariantly with
{forward_lean}`Fin (n+2)`. Thus over any commutative ring $`R`, the Young permutation module
$`M^{(n+1,1)}` is the natural permutation module $`R[\operatorname{Fin}(n+2)]`.

The standard representation is the kernel of the coefficient sum. The trivial quotient
contributes $`1` to the character over every commutative ring. By contrast, the constant vectors
complement the kernel exactly when $`n+2` is a unit in $`R`
({name}`TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`). On three points over
{lean}`ZMod 6`, $`3` is nonzero but not a unit: the nonzero constant vector $`(2, 2, 2)` lies in the
kernel. Over {lean}`ZMod 4` the decomposition holds since $`3` is a unit.

## Main definitions

* {forward}`TauCeti.singletonSecondRowTabloidEquiv`: the tabloids of $`(n+1, 1)` are the labels, the
  coset of $`g` naming $`g` applied to the last label.
* {forward}`TauCeti.permutationModuleSingletonSecondRowIso`: the induced isomorphism from
  $`M^{(n+1,1)}` to $`R[\operatorname{Fin}(n+2)]`.
* {forward}`TauCeti.permutationModuleSingletonSecondRowEquivProd`: when $`n+2` is a unit, the
  equivariant splitting of $`M^{(n+1,1)}` into the trivial and standard representations.

## Main results

* {forward}`TauCeti.finrank_permutationModule_singletonSecondRow`: over a nontrivial ring the rank
  is $`n+2`.
* {forward}`TauCeti.char_permutationModule_singletonSecondRow`: the character counts fixed points in
  $`R`.
* {forward}`TauCeti.char_permutationModule_singletonSecondRow_eq_one_add_char_standardRepresentation`:
  over any commutative ring the character is $`1` plus the standard character.

## References

* {cite "james1978"}[G. D. James, _The Representation Theory of the Symmetric Groups_], Chapter 4,
  where $`M^{(n-1,1)}` is the permutation module on the $`n` labels.
* {cite "fulton1997"}[W. Fulton, _Young Tableaux_], Section 7.2.
-/

public section

namespace TauCeti

/-! ### The permutation module of the shape $`(n+1, 1)` -/

/-- *The tabloids of the shape $`(n+1, 1)` are the points.*  The Young subgroup of $`(n+1, 1)` is
the stabilizer of the last label, so the coset of $`g` names the point $`g` sends that label to. -/
noncomputable def singletonSecondRowTabloidEquiv (n : ℕ) :
    (Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) ≃
      Fin (n + 2) :=
  (Subgroup.quotientEquivOfEq (youngSubgroup_singletonSecondRow n)).trans
    (quotientStabilizerEquiv (Equiv.Perm (Fin (n + 2))) (Fin.last (n + 1)))

/-- The tabloid named by {lean}`g` is the point {lean}`g` sends the last label to. -/
@[simp]
theorem singletonSecondRowTabloidEquiv_mk (n : ℕ) (g : Equiv.Perm (Fin (n + 2))) :
    singletonSecondRowTabloidEquiv n
        (g : Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) =
      g (Fin.last (n + 1)) := by
  rw [singletonSecondRowTabloidEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    quotientStabilizerEquiv_mk, Equiv.Perm.smul_def]

/-- The identification of the $`(n+1, 1)`-tabloids with the points is equivariant. -/
@[simp]
theorem singletonSecondRowTabloidEquiv_smul (n : ℕ) (σ : Equiv.Perm (Fin (n + 2)))
    (q : Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) :
    singletonSecondRowTabloidEquiv n (σ • q) = σ • singletonSecondRowTabloidEquiv n q := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, singletonSecondRowTabloidEquiv_mk,
      singletonSecondRowTabloidEquiv_mk, Equiv.Perm.smul_def, Equiv.Perm.mul_apply]

section CommRing

variable {R : Type*} [CommRing R]

/-- *The Young permutation module of $`(n+1, 1)` is the natural permutation module.* The symmetric
group permutes the standard basis of $`R[\operatorname{Fin}(n+2)]` as it permutes the tabloids. -/
noncomputable def permutationModuleSingletonSecondRowIso (n : ℕ) :
    permutationModule (R := R) (Nat.Partition.singletonSecondRow n) ≅
      Rep.ofMulAction R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2)) :=
  ofMulActionIsoCongr R (singletonSecondRowTabloidEquiv n) (singletonSecondRowTabloidEquiv_smul n)

/-- The isomorphism sends the tabloid named by {lean}`g` to the point {lean}`g` moves the last label
to. -/
@[simp]
theorem permutationModuleSingletonSecondRowIso_hom_hom_single (n : ℕ)
    (g : Equiv.Perm (Fin (n + 2))) (r : R) :
    (permutationModuleSingletonSecondRowIso (R := R) n).hom.hom
        (MonoidAlgebra.single
          (g : Equiv.Perm (Fin (n + 2)) ⧸ youngSubgroup (Nat.Partition.singletonSecondRow n)) r) =
      MonoidAlgebra.single (g (Fin.last (n + 1))) r := by
  rw [permutationModuleSingletonSecondRowIso, ofMulActionIsoCongr_hom_hom_single,
    singletonSecondRowTabloidEquiv_mk]

/-- The inverse isomorphism sends a point back to the tabloid naming it. -/
@[simp]
theorem permutationModuleSingletonSecondRowIso_inv_hom_single (n : ℕ) (x : Fin (n + 2)) (r : R) :
    (permutationModuleSingletonSecondRowIso (R := R) n).inv.hom (MonoidAlgebra.single x r) =
      MonoidAlgebra.single ((singletonSecondRowTabloidEquiv n).symm x) r := by
  rw [permutationModuleSingletonSecondRowIso, ofMulActionIsoCongr_inv_hom_single]

/-- Over a nontrivial commutative ring, $`M^{(n+1,1)}` has rank $`n+2`, the number of labels. -/
@[simp]
theorem finrank_permutationModule_singletonSecondRow [Nontrivial R] (n : ℕ) :
    Module.finrank R (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).V =
      n + 2 := by
  rw [finrank_permutationModule_eq_index, Subgroup.index_eq_card,
    Nat.card_congr (singletonSecondRowTabloidEquiv n), Nat.card_fin]

/-- The character of $`M^{(n+1,1)}` is the number of fixed points of {lean}`σ`, cast into {lean}`R`.
-/
theorem char_permutationModule_singletonSecondRow (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ.character σ =
      (Nat.card {x : Fin (n + 2) // σ x = x} : R) := by
  rw [Representation.char_iso
      (Representation.equivOfIso (permutationModuleSingletonSecondRowIso (R := R) n)),
    char_ofMulAction]
  simp only [Equiv.Perm.smul_def]

/-- Over any commutative ring the character of $`M^{(n+1,1)}` is $`1` plus the standard character.
This follows from the point-stabilizer character identity even when $`n+2` is not a unit. -/
theorem char_permutationModule_singletonSecondRow_eq_one_add_char_standardRepresentation
    (n : ℕ) (σ : Equiv.Perm (Fin (n + 2))) :
    (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ.character σ =
      1 + (standardRepresentation R (Fin (n + 2))).character σ := by
  rw [char_permutationModule_singletonSecondRow,
    ← char_ind_trivial_stabilizer R (Fin.last (n + 1))]
  exact char_ind_trivial_stabilizer_eq_one_add_char_standardRepresentation R _ σ

end CommRing

/-! ### Splitting off the trivial representation when $`n+2` is a unit -/

variable {R : Type*} [CommRing R] (n : ℕ) (h : IsUnit ((n + 2 : ℕ) : R))

/-- When $`n+2` is a unit in {lean}`R`, the constant vectors split off $`M^{(n+1,1)}` equivariantly,
leaving the standard representation on the vectors whose coefficients sum to zero. -/
noncomputable def permutationModuleSingletonSecondRowEquivProd :
    (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).ρ.Equiv
      ((Representation.trivial R (Equiv.Perm (Fin (n + 2))) R).prod
        (standardRepresentation R (Fin (n + 2)))) :=
  (Representation.equivOfIso (permutationModuleSingletonSecondRowIso (R := R) n)).trans
    ((ofMulActionEquivProdAugmentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
        (isUnit_card_fin_of_isUnit h)).trans
      (Representation.Equiv.mk (LinearEquiv.refl R _) fun g => by
        rw [toRepresentation_augmentationSubrepresentation]
        simp))

/-- Transport a tabloid vector to the labels, then split off its average coefficient by
{name}`TauCeti.ofMulActionEquivProdAugmentation`. -/
@[simp]
theorem permutationModuleSingletonSecondRowEquivProd_apply
    (v : (permutationModule (R := R) (Nat.Partition.singletonSecondRow n)).V) :
    permutationModuleSingletonSecondRowEquivProd n h v =
      ofMulActionEquivProdAugmentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
        (isUnit_card_fin_of_isUnit h)
        ((permutationModuleSingletonSecondRowIso (R := R) n).hom.hom v) :=
  -- `(rfl)`, not `rfl`: the body of `permutationModuleSingletonSecondRowEquivProd` is not
  -- `@[expose]`d, so this must not be inferred `@[defeq]`.
  (rfl)

/-- The inverse adds the constant vector to the sum-zero vector and transports the result back
to the tabloids. -/
@[simp]
theorem permutationModuleSingletonSecondRowEquivProd_symm_apply
    (v : R × (augmentationSubrepresentation R (Equiv.Perm (Fin (n + 2)))
      (Fin (n + 2))).toSubmodule) :
    (permutationModuleSingletonSecondRowEquivProd n h).symm v =
      (permutationModuleSingletonSecondRowIso (R := R) n).inv.hom
        (v.1 • permutationSum R (Fin (n + 2)) + (v.2 : MonoidAlgebra R (Fin (n + 2)))) := by
  -- The composite inverts the splitting before the transport. This reduction is definitional
  -- here, but the body of `permutationModuleSingletonSecondRowEquivProd` is not `@[expose]`d.
  have hcomp : (permutationModuleSingletonSecondRowEquivProd n h).symm v =
      (permutationModuleSingletonSecondRowIso (R := R) n).inv.hom
        ((ofMulActionEquivProdAugmentation R (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
          (isUnit_card_fin_of_isUnit h)).symm v) := (rfl)
  rw [hcomp, ofMulActionEquivProdAugmentation_symm_apply]

end TauCeti
