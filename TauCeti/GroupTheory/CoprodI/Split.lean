/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off one factor of a free product

For a family of monoids $`M : \iota \to \operatorname{Type}` and an index $`i`, the indexed free
product $`\ast_j M_j` is the free product of $`M_i` and of the indexed free product of the other
factors. Splitting off a chosen factor in this way reduces a question about an indexed free product,
asked at that factor, to one about a free product of two monoids, where the results on $`M * N`
apply.

The isomorphism $`\ast_j M_j \simeq_{*} M_i \ast (\ast_{j \ne i} M_j)` sends each factor $`M_j` to
the left or to the right according to whether $`j = i`, so it is defined when equality on $`\iota`
is decidable. Its inverse, and the fact that this inverse is bijective, need no such assumption.

## Main definitions

* {forward}`Monoid.CoprodI.ofCoprodNe`: the homomorphism from $`M_i \ast (\ast_{j \ne i} M_j)` to
  $`\ast_j M_j` induced by the inclusions of the factors, for any index type $`\iota`.
* {forward}`Monoid.CoprodI.equivCoprodNe`: the isomorphism
  $`\ast_j M_j \simeq_{*} M_i \ast (\ast_{j \ne i} M_j)`, whose inverse is
  {forward (full := Monoid.CoprodI.ofCoprodNe)}`ofCoprodNe`, for $`\iota` with decidable equality.

## Main results

* {forward}`Monoid.CoprodI.ofCoprodNe_bijective`:
  {forward (full := Monoid.CoprodI.ofCoprodNe)}`ofCoprodNe` is bijective, for any index type
  $`\iota`.
-/

public section

open Function
open scoped Monoid.Coprod

namespace Monoid.CoprodI

variable {ι : Type*} (M : ι → Type*) [∀ i, Monoid (M i)] (i : ι)

/-- The homomorphism from the free product of {lean}`M i` and of the indexed free product of the
other factors to the indexed free product of all the factors. -/
def ofCoprodNe : M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j) →* CoprodI M :=
  Coprod.lift of (lift fun j ↦ of (i := j.val))

theorem ofCoprodNe_def : ofCoprodNe M i = Coprod.lift of (lift fun j ↦ of (i := j.val)) :=
  (rfl)

@[simp]
theorem ofCoprodNe_comp_inl : (ofCoprodNe M i).comp Coprod.inl = of :=
  Coprod.lift_comp_inl _ _

@[simp]
theorem ofCoprodNe_comp_inr : (ofCoprodNe M i).comp Coprod.inr = lift fun j ↦ of (i := j.val) :=
  Coprod.lift_comp_inr _ _

@[simp]
theorem ofCoprodNe_inl (m : M i) : ofCoprodNe M i (Coprod.inl m) = of m :=
  Coprod.lift_apply_inl _ _ m

@[simp]
theorem ofCoprodNe_inr (x : CoprodI fun j : {j // j ≠ i} ↦ M j) :
    ofCoprodNe M i (Coprod.inr x) = lift (fun j ↦ of (i := j.val)) x :=
  Coprod.lift_apply_inr _ _ x

section DecidableEq

variable [DecidableEq ι]

/-- An indexed free product is the free product of any one of its factors and of the indexed free
product of the others: {lean}`M i` goes to the left factor and each $`M(j)`, $`j \ne i`, to the
right one. -/
def equivCoprodNe : CoprodI M ≃* M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j) :=
  MonoidHom.toMulEquiv
    (lift fun j ↦ if h : j = i then h ▸ Coprod.inl
      else Coprod.inr.comp (of (M := fun j : {j // j ≠ i} ↦ M j) (i := ⟨j, h⟩)))
    (ofCoprodNe M i)
    (ext_hom _ _ fun j ↦ by
      by_cases h : j = i
      · subst h; ext m; simp
      · ext m; simp [h])
    (Coprod.hom_ext (by ext m; simp) (ext_hom _ _ fun j ↦ by ext m; simp [j.property]))

@[simp]
theorem equivCoprodNe_of_self (m : M i) : equivCoprodNe M i (of m) = Coprod.inl m := by
  simp [equivCoprodNe]

@[simp]
theorem equivCoprodNe_of_of_ne {j : ι} (hj : j ≠ i) (m : M j) :
    equivCoprodNe M i (of m) = Coprod.inr (of (i := ⟨j, hj⟩) m) := by
  simp [equivCoprodNe, hj]

@[simp]
theorem coe_equivCoprodNe_symm : ⇑(equivCoprodNe M i).symm = ofCoprodNe M i :=
  (rfl)

@[simp]
theorem toMonoidHom_equivCoprodNe_symm :
    ((equivCoprodNe M i).symm : M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j) →* CoprodI M) =
      ofCoprodNe M i :=
  (rfl)

@[simp]
theorem equivCoprodNe_ofCoprodNe (x : M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j)) :
    equivCoprodNe M i (ofCoprodNe M i x) = x :=
  (equivCoprodNe M i).apply_symm_apply x

@[simp]
theorem ofCoprodNe_equivCoprodNe (x : CoprodI M) : ofCoprodNe M i (equivCoprodNe M i x) = x :=
  (equivCoprodNe M i).symm_apply_apply x

@[simp]
theorem equivCoprodNe_lift_of (x : CoprodI fun j : {j // j ≠ i} ↦ M j) :
    equivCoprodNe M i (lift (fun j ↦ of (i := j.val)) x) = Coprod.inr x := by
  rw [← ofCoprodNe_inr, equivCoprodNe_ofCoprodNe]

@[simp]
theorem coe_equivCoprodNe_comp_coe_ofCoprodNe : ⇑(equivCoprodNe M i) ∘ ofCoprodNe M i = id :=
  (equivCoprodNe M i).self_comp_symm

@[simp]
theorem coe_ofCoprodNe_comp_coe_equivCoprodNe : ⇑(ofCoprodNe M i) ∘ equivCoprodNe M i = id :=
  (equivCoprodNe M i).symm_comp_self

@[simp]
theorem toMonoidHom_equivCoprodNe_comp_ofCoprodNe :
    (equivCoprodNe M i : CoprodI M →* M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j)).comp
      (ofCoprodNe M i) = .id _ :=
  MonoidHom.ext <| equivCoprodNe_ofCoprodNe M i

@[simp]
theorem ofCoprodNe_comp_toMonoidHom_equivCoprodNe :
    (ofCoprodNe M i).comp
      (equivCoprodNe M i : CoprodI M →* M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j)) = .id _ :=
  MonoidHom.ext <| ofCoprodNe_equivCoprodNe M i

end DecidableEq

/-- An indexed free product is the free product of any one of its factors and of the indexed free
product of the others. -/
theorem ofCoprodNe_bijective : Bijective (ofCoprodNe M i) := by
  classical
  simpa using (equivCoprodNe M i).symm.bijective

@[simp]
theorem ofCoprodNe_inj {x y : M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j)} :
    ofCoprodNe M i x = ofCoprodNe M i y ↔ x = y :=
  (ofCoprodNe_bijective M i).1.eq_iff

@[simp]
theorem ofCoprodNe_eq_one {x : M i ∗ (CoprodI fun j : {j // j ≠ i} ↦ M j)} :
    ofCoprodNe M i x = 1 ↔ x = 1 :=
  map_eq_one_iff _ (ofCoprodNe_bijective M i).1

end Monoid.CoprodI
