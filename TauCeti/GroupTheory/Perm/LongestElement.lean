/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Perm.Coxeter
import scripts.DocRoles

set_option doc.verso true

/-!
# Order reversal as the longest element of the symmetric group

Reversing the order of {forward_lean}`Fin n` by {name}`Fin.revPerm` $`: i \mapsto n - 1 - i` inverts
every pair of letters, so its Coxeter length in {forward_lean}`TauCeti.permCoxeterSystem n` is
{forward_lean}`(n : ℕ).choose 2`. Right multiplication by {name}`Fin.revPerm` complements the
inversion set of any permutation $`\sigma`: a pair $`a < b` is inverted by
{forward_lean}`σ * Fin.revPerm` precisely when the reversed pair
{forward_lean}`(b : Fin n).rev < (a : Fin n).rev` is not inverted by $`\sigma`. Hence
$`\ell(\sigma \cdot \operatorname{revPerm}) + \ell(\sigma) = \ell(\operatorname{revPerm})`, making
{name}`Fin.revPerm` the unique longest element of {forward_lean}`TauCeti.permCoxeterSystem n`.

## Main results

* {forward}`TauCeti.permCoxeterSystem_length_revPerm`: the Coxeter length of {name}`Fin.revPerm` is
  {forward_lean}`(n : ℕ).choose 2`.
* {forward}`TauCeti.isLongest_permCoxeterSystem_revPerm`: {name}`Fin.revPerm` is the longest element
  of {forward_lean}`TauCeti.permCoxeterSystem n`.
* {forward}`TauCeti.permCoxeterSystem_bruhatLE_revPerm`: every permutation lies below
  {name}`Fin.revPerm` in the Bruhat order of {forward_lean}`TauCeti.permCoxeterSystem n`.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Sections 1.5 and 2.3.
-/

public section

namespace TauCeti

/-- The Coxeter length of the order-reversing permutation {name}`Fin.revPerm` is {lean}`n.choose 2`.
-/
@[simp]
theorem permCoxeterSystem_length_revPerm (n : ℕ) :
    (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) = n.choose 2 := by
  have h : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
    Finset.filter_congr fun p _ ↦ by simp
  rw [permCoxeterSystem_length_eq_card_inversion, h, Fintype.card_product_filter_lt,
    Fintype.card_fin]

/-- *Order reversal is the longest element of the symmetric group.* In the type-$`A` Coxeter system
{lean}`TauCeti.permCoxeterSystem n`, right multiplication by {name}`Fin.revPerm` complements Coxeter
lengths in {lean}`n.choose 2`. -/
theorem isLongest_permCoxeterSystem_revPerm (n : ℕ) :
    (permCoxeterSystem n).IsLongest (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [CoxeterSystem.isLongest_iff]
  intro σ
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_length_revPerm]
  set U := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let e : Fin n × Fin n ≃ Fin n × Fin n :=
    { toFun p := (p.2.rev, p.1.rev)
      invFun p := (p.2.rev, p.1.rev)
      left_inv p := by simp
      right_inv p := by simp }
  have hmap : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (σ * Fin.revPerm : Equiv.Perm (Fin n)) p.2 <
        (σ * Fin.revPerm : Equiv.Perm (Fin n)) p.1).map e.toEmbedding =
      U.filter fun q ↦ ¬ σ q.2 < σ q.1 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and, U, e,
      Equiv.coe_fn_symm_mk, Fin.rev_lt_rev, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
    exact and_congr_right fun hab ↦
      ⟨not_lt_of_gt, fun h ↦ lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hab.ne)⟩
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ (σ * Fin.revPerm : Equiv.Perm (Fin n)) p.2 <
        (σ * Fin.revPerm : Equiv.Perm (Fin n)) p.1).card =
      (U.filter fun q ↦ ¬ σ q.2 < σ q.1).card := by
    rw [← hmap, Finset.card_map]
  have hfilter : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1) =
      U.filter fun q ↦ σ q.2 < σ q.1 := by
    rw [Finset.filter_filter]
  rw [hcard, hfilter, add_comm, Finset.card_filter_add_card_filter_not,
    Fintype.card_product_filter_lt, Fintype.card_fin]

/-- Every permutation of {lean}`Fin n` lies below {name}`Fin.revPerm` in the Bruhat order of
{lean}`TauCeti.permCoxeterSystem n`. -/
theorem permCoxeterSystem_bruhatLE_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permCoxeterSystem n).BruhatLE σ Fin.revPerm :=
  (isLongest_permCoxeterSystem_revPerm n).bruhatLE σ

end TauCeti
