/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.Parabolic
import TauCeti.Data.Fin.Rev
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.GroupTheory.Perm.LongestElement
import TauCeti.Logic.Equiv.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The block exchange is the longest shuffle

Let $`W = S_{k+l}` be the symmetric group on {forward_lean}`Fin (k + l)`, the Coxeter group
{forward_lean}`TauCeti.permCoxeterSystem (k + l)`, and $`W_P = S_k \times S_l` the standard
parabolic subgroup preserving the first $`k` and the last $`l` letters
({forward_lean}`TauCeti.blockParabolicSet k l`). Its minimal coset representatives $`W^P` are the
$`(k, l)`-shuffles, the permutations increasing on both blocks
({name}`TauCeti.isMinimalCosetRep_blockParabolicSet_iff`).

The *block exchange* {lean}`finAddFlip.trans (finCongr _)` moves the first $`k` letters, in order,
to the last $`k` positions, and the last $`l` letters, in order, to the first $`l` positions. It is
the product $`w_0 \cdot w_0,P` of the longest element {forward_lean}`w₀ = Fin.revPerm` of $`W` and
the longest element $`w_{0,P}` =
{forward_lean (ns := TauCeti)}`(finSumPerm Fin.revPerm Fin.revPerm : Equiv.Perm (Fin (k + l)))` of
$`W_P`, reversing each block. As in any finite Coxeter group
({name}`CoxeterSystem.IsLongest.length_add_length_eq_iff_of_isMinimalCosetRep`), this product is the
unique longest element of $`W^P`. Its length is $`k \cdot l`: it inverts every pair of a letter of
the first block and a letter of the second, and no other pair. So every shuffle has at most
$`k \cdot l` inversions, and the block exchange is the only shuffle with $`k \cdot l` inversions.

For two blocks of the same size $`n`, as for the Siegel parabolic of $`\operatorname{GL}_{2n}` with
Levi $`\operatorname{GL}_n \times \operatorname{GL}_n`, the block exchange is {name}`finAddFlip`
itself. It is then an involution ({name}`TauCeti.finAddFlip_inv`), so it is also a minimal
representative of its right coset $`W_P \cdot \operatorname{finAddFlip}`: it is the longest element
of the minimal double coset representatives $`{}^P W^P`, and the products of the two longest
elements in either order agree with it.

## Main results

* {forward}`TauCeti.isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr`: the block
  exchange is a shuffle.
* {forward}`TauCeti.permCoxeterSystem_length_finAddFlip_trans_finCongr`: its length is $`k \cdot l`.
* {forward}`TauCeti.finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet` and
  {forward}`TauCeti.permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm`: reversing each
  block is the longest element $`w_0,P` of $`S_k \times S_l`.
* {forward}`TauCeti.permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm`:
  $`\mathcal{l}(w_0) = k \cdot l + \mathcal{l}(w_0),P`.
* {forward}`TauCeti.permCoxeterSystem_length_le_of_isMinimalCosetRep_blockParabolicSet`: every
  shuffle has length at most $`k \cdot l`.
* {forward}`TauCeti.permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet`: a
  shuffle has length $`k \cdot l` exactly when it is the block exchange.
* {forward}`TauCeti.revPerm_mul_finSumPerm_revPerm_revPerm`: the block exchange is
  $`w_0 \cdot w_0,P`.
* {forward}`TauCeti.isMinimalCosetRep_blockParabolicSet_finAddFlip_inv` and
  {forward}`TauCeti.finSumPerm_revPerm_revPerm_mul_revPerm`: for two blocks of the same size, the
  inverse of {name}`finAddFlip` is a shuffle, and {name}`finAddFlip` is also $`w_0,P \cdot w_0`.

## References

* A. Björner and F. Brenti, _Combinatorics of Coxeter Groups_, Springer GTM 231 (2005),
  Section 2.4 (the longest element $`w_0 w_0,J` of the minimal coset representatives $`W^J`).
* A. Caraiani and J. Newton, *On the modularity of elliptic curves over imaginary quadratic
  fields*, §2.1.11 (the Siegel block exchange $`w_0^P`, the product of the longest elements of
  the Weyl groups of $`\operatorname{GL}_n \times \operatorname{GL}_n` and of the unitary group).
-/

public section

open Equiv Equiv.Perm

namespace TauCeti

variable {k l : ℕ}

/-- The block exchange of {lean}`Fin (k + l)` is a $`(k, l)`-shuffle: it is increasing on the first
{lean}`k` letters and on the last {lean}`l` letters. -/
theorem isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr :
    (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l)
      (finAddFlip.trans (finCongr (add_comm l k))) := by
  rw [isMinimalCosetRep_blockParabolicSet_iff]
  constructor <;> intro i j hij <;> rw [Fin.lt_def] at hij ⊢ <;> simpa using hij

/-- The block exchange of {lean}`Fin (k + l)` has length $`k \cdot l`: it inverts every pair of a
letter of the first block and a letter of the second. -/
theorem permCoxeterSystem_length_finAddFlip_trans_finCongr :
    (permCoxeterSystem (k + l)).length (finAddFlip.trans (finCongr (add_comm l k))) = k * l := by
  rw [permCoxeterSystem_length_eq_card_inversion, card_inversion_finAddFlip_trans_finCongr]

/-- *The block exchange is $`w_0 \cdot w_0,P`.* Reversing each block and then reversing
{lean}`Fin (k + l)` is the block exchange. -/
theorem revPerm_mul_finSumPerm_revPerm_revPerm :
    Fin.revPerm * finSumPerm Fin.revPerm Fin.revPerm =
      finAddFlip.trans (finCongr (add_comm l k)) := by
  ext x
  induction x using Fin.addCases <;> simp [Fin.val_rev] <;> omega

/-- Reversing each block, $`w_{0,P}` =
{forward_lean (ns := TauCeti)}`(finSumPerm Fin.revPerm Fin.revPerm : Equiv.Perm (Fin (k + l)))`,
lies in the parabolic subgroup $`S_k \times S_l` of $`S_{k+l}`. -/
theorem finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet :
    finSumPerm Fin.revPerm Fin.revPerm ∈
      (permCoxeterSystem (k + l)).parabolic (blockParabolicSet k l) := by
  rw [permCoxeterSystem_parabolic_blockParabolicSet]
  exact ⟨(Fin.revPerm, Fin.revPerm), finSumPermHom_apply _⟩

/-- *Reversing each block is the longest element of $`S_k \times S_l`.* Every element of the
parabolic subgroup $`S_k \times S_l` of $`S_{k+l}` has length at most that of
{lean}`finSumPerm Fin.revPerm Fin.revPerm`. -/
theorem permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm {v : Perm (Fin (k + l))}
    (hv : v ∈ (permCoxeterSystem (k + l)).parabolic (blockParabolicSet k l)) :
    (permCoxeterSystem (k + l)).length v ≤
      (permCoxeterSystem (k + l)).length (finSumPerm Fin.revPerm Fin.revPerm) := by
  rw [permCoxeterSystem_parabolic_blockParabolicSet] at hv
  obtain ⟨⟨σ, τ⟩, rfl⟩ := hv
  rw [finSumPermHom_apply, permCoxeterSystem_length_finSumPerm,
    permCoxeterSystem_length_finSumPerm]
  exact add_le_add ((isLongest_permCoxeterSystem_revPerm k).length_le σ)
    ((isLongest_permCoxeterSystem_revPerm l).length_le τ)

/-- The length of the longest element of $`S_{k+l}` is $`k \cdot l` more than that of the longest
element {lean}`finSumPerm Fin.revPerm Fin.revPerm` of $`S_k \times S_l`. -/
theorem permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm :
    (permCoxeterSystem (k + l)).length Fin.revPerm =
      k * l + (permCoxeterSystem (k + l)).length (finSumPerm Fin.revPerm Fin.revPerm) := by
  rw [← permCoxeterSystem_length_finAddFlip_trans_finCongr,
    ((isLongest_permCoxeterSystem_revPerm (k + l)).length_add_length_eq_iff_of_isMinimalCosetRep
      finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet
      (fun _ ↦ permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm)
      isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr).mpr
      revPerm_mul_finSumPerm_revPerm_revPerm.symm]

/-- *Shuffles have length at most $`k \cdot l`.* A minimal coset representative of $`S_k \times S_l`
in $`S_{k+l}` has Coxeter length at most $`k \cdot l`. -/
theorem permCoxeterSystem_length_le_of_isMinimalCosetRep_blockParabolicSet
    {d : Perm (Fin (k + l))}
    (hd : (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) d) :
    (permCoxeterSystem (k + l)).length d ≤ k * l := by
  have h := (isLongest_permCoxeterSystem_revPerm (k + l)).length_add_length_le_of_isMinimalCosetRep
    finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet hd
  have h' :=
    permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm (k := k) (l := l)
  omega

/-- *The block exchange is the unique longest shuffle.* A minimal coset representative of
$`S_k \times S_l` in $`S_{k+l}` has Coxeter length $`k \cdot l` exactly when it is the block
exchange. -/
theorem permCoxeterSystem_length_eq_mul_iff_of_isMinimalCosetRep_blockParabolicSet
    {d : Perm (Fin (k + l))}
    (hd : (permCoxeterSystem (k + l)).IsMinimalCosetRep (blockParabolicSet k l) d) :
    (permCoxeterSystem (k + l)).length d = k * l ↔
      d = finAddFlip.trans (finCongr (add_comm l k)) := by
  rw [← revPerm_mul_finSumPerm_revPerm_revPerm,
    ← (isLongest_permCoxeterSystem_revPerm (k + l)).length_add_length_eq_iff_of_isMinimalCosetRep
      finSumPerm_revPerm_revPerm_mem_parabolic_blockParabolicSet
      (fun _ ↦ permCoxeterSystem_length_le_length_finSumPerm_revPerm_revPerm) hd,
    permCoxeterSystem_length_revPerm_eq_mul_add_length_finSumPerm_revPerm_revPerm]
  omega

/-! ### Two blocks of the same size -/

variable {n : ℕ}

/-- For two blocks of the same size, the block exchange {lean}`finAddFlip.trans (finCongr _)` is
{name}`finAddFlip`. -/
private theorem finAddFlip_trans_finCongr_self :
    (finAddFlip : Fin (n + n) ≃ Fin (n + n)).trans (finCongr (add_comm n n)) = finAddFlip := by
  rw [finCongr_refl, Equiv.trans_refl]

/-- For two blocks of the same size, {name}`finAddFlip` is also a minimal representative of its
right coset $`(S_n \times S_n) \cdot \operatorname{finAddFlip}`: it is a minimal double coset
representative. -/
theorem isMinimalCosetRep_blockParabolicSet_finAddFlip_inv :
    (permCoxeterSystem (n + n)).IsMinimalCosetRep (blockParabolicSet n n)
      (finAddFlip : Perm (Fin (n + n)))⁻¹ := by
  rw [finAddFlip_inv, ← finAddFlip_trans_finCongr_self]
  exact isMinimalCosetRep_blockParabolicSet_finAddFlip_trans_finCongr

/-- *The Siegel block exchange is $`w_0,P \cdot w_0`.* For two blocks of the same size, reversing
{lean}`Fin (n + n)` and then reversing each block is {name}`finAddFlip`. -/
theorem finSumPerm_revPerm_revPerm_mul_revPerm :
    finSumPerm Fin.revPerm Fin.revPerm * Fin.revPerm = (finAddFlip : Perm (Fin (n + n))) := by
  ext x
  induction x using Fin.addCases <;>
    simp [Fin.rev_castAdd_eq_cast_natAdd, Fin.rev_natAdd_eq_cast_castAdd, -Fin.natAdd_eq_addNat]

end TauCeti
