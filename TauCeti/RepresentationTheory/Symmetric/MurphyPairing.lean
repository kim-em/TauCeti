/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.SignedMurphy
import TauCeti.Combinatorics.Young.Dominance
import TauCeti.GroupTheory.Perm.Transporter
import scripts.DocRoles

set_option doc.verso true

/-!
# Murphy's pairing at parameter one

Let $`\mu` be a partition of $`n` and $`c, d` standard $`\mu`-tableaux, with Murphy's signed element
$`y_{cd} = d(c)^{-1} y_\mu d(d)` ({name}`TauCeti.signedMurphyElement`). For two words $`I, J` on the
labels $`1, \ldots, n`, consider the sum of the coefficients of $`y_{cd}` over the permutations
$`\sigma` carrying $`I` to $`J`, that is with $`J(\sigma(k)) = I(k)` for every $`k`:

$`\langle I, J\rangle_{cd} = \sum_{J \circ \sigma = I} y_{cd}(\sigma)`.

When $`I` and $`J` record the rows of the labels in two tableaux $`t` and $`s` of a common shape
$`\lambda`, the permutations carrying $`I` to $`J` are those carrying each row of $`t` onto the same
row of $`s`. They are the terms of Murphy's unsigned element $`x_{st} = d(s)^{-1} x_\lambda d(t)`,
each with coefficient $`1`, so $`\langle I, J\rangle_{cd}` is Murphy's pairing
$`\langle x_{st}, y_{cd}\rangle`, the coefficient of $`1` in $`x_{st} y_{cd}^*`. The same sum is the
coefficient of the basis tensor $`v_J` in $`y_{cd} v_I` for the place action of the symmetric group
on tensor space, which is how it enters Härterich's description of the kernel of that action.

The coefficients of $`y_{cd}` are the signs of the permutations carrying each row of $`d` onto the
same row of $`c`, up to a global sign ({name}`TauCeti.signedMurphyElement_coeff_permCongrHom`).
Hence $`\langle I, J\rangle_{cd}` is, up to sign, the signed count of the permutations carrying the
pair of labellings $`(I, \text{rows of } d)` to $`(J, \text{rows of } c)`. That count vanishes
unless both pairs are injective
({name}`TauCeti.injective_of_sum_sign_filter_forall_apply_eq_ne_zero`): two labels sharing a letter
of $`I` and a row of $`d` are interchanged by a transposition, which cancels the terms in pairs.

This gives *Murphy's pairing lemma* at $`q = 1`. Write $`c'` for the transpose of $`c`, whose rows
are the columns of $`c`, and $`s \trianglelefteq u` when, for every $`k`, the shape filled by the
labels below $`k` in $`u` dominates the row distribution of those labels in $`s`.

* If $`\langle x_{st}, y_{cd}\rangle \neq 0`, then $`s \trianglelefteq c'` and
  $`t \trianglelefteq d'`
  ({forward}`Nat.Partition.rowCount_le_of_sum_coeff_signedMurphyElement_ne_zero`). Here no row of
  $`s` meets a row of $`c`, that is a column of $`c'`, in two labels, and the dominance lemma
  applies to the initial segments of the labels.
* $`\langle x_{c'd'}, y_{cd}\rangle = 1`
  ({forward}`Nat.Partition.sum_coeff_signedMurphyElement_filter_colIndex_eq_one`). The only
  permutation carrying each row and each column of $`d` onto the same row and column of $`c` is the
  relabelling from $`d` to $`c`, and its sign cancels the global sign of $`y_{cd}`.

## Main results

* {forward}`Nat.Partition.injective_of_sum_coeff_signedMurphyElement_ne_zero`: a nonzero pairing
  forces the letters of $`I` to separate the labels in each row of $`d`, and those of $`J` the
  labels in each row of $`c`.
* {forward}`Nat.Partition.rowCount_le_of_sum_coeff_signedMurphyElement_ne_zero`: the dominance half
  of Murphy's pairing lemma.
* {forward}`Nat.Partition.sum_coeff_signedMurphyElement_filter_colIndex_eq_one`: the diagonal value
  of the pairing.

## References

* G. E. Murphy, _The representations of Hecke algebras of type $`A_n`_, J. Algebra 173 (1995),
  97–121, Lemma 4.16.
* S. Doty, _Schur–Weyl duality in positive characteristic_, Contemp. Math. 478 (2009), §6,
  Lemmas 9 and 10.
* M. Härterich, _Murphy bases of generalized Temperley–Lieb algebras_, Arch. Math. 72 (1999),
  Lemma 3.
-/

public section

namespace Nat.Partition

open TauCeti
open Equiv Finset StandardYoungTableau YoungTableau

variable {R : Type*} [CommRing R] {n : ℕ} {β : Type*} [DecidableEq β]

/-- The pairing of $`y_{cd}` with the permutations carrying {lean}`I` to {lean}`J` is, up to the
global sign of $`y_{cd}`, the signed count of the permutations of the labels of {lean}`μ` carrying
the labelling by {lean}`I` and the rows of {lean}`d` to the labelling by {lean}`J` and the rows of
{lean}`c`. -/
private theorem sum_coeff_signedMurphyElement_filter_eq (μ : n.Partition)
    (c d : StandardYoungTableau (YoungDiagram.ofPartition μ)) (I J : Fin n → β) :
    ∑ σ : Perm (Fin n) with (∀ k, J (σ k) = I k), (signedMurphyElement R μ c d).coeff σ =
      (((Perm.sign
          (relabelPerm c.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) *
        Perm.sign
          (relabelPerm d.toTableau (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) :
          ℤˣ) : ℤ) *
        ∑ τ : Perm (Fin (YoungDiagram.ofPartition μ).card) with
          (∀ j, (J (Fin.cast (YoungDiagram.card_ofPartition μ) (τ j)), rowIndex c.toTableau (τ j)) =
            (I (Fin.cast (YoungDiagram.card_ofPartition μ) j), rowIndex d.toTableau j)),
          (Perm.sign τ : ℤ) : ℤ) := by
  rw [Finset.sum_filter,
    ← (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.toEquiv.sum_comp, Int.cast_mul,
    Int.cast_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, signedMurphyElement_coeff_permCongrHom]
  -- The condition on `σ = e τ e⁻¹`, with `e` the identification of the labels, is the same
  -- condition on `τ`, read through `e`.
  have hJI : (∀ k, J ((finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom τ k) = I k) ↔
      ∀ j, J (Fin.cast (YoungDiagram.card_ofPartition μ) (τ j)) =
        I (Fin.cast (YoungDiagram.card_ofPartition μ) j) :=
    (finCongr (YoungDiagram.card_ofPartition μ)).symm.forall_congr fun {k} => by simp
  simp only [hJI, Prod.mk.injEq, forall_and]
  split_ifs <;> simp_all

/-- *A nonzero Murphy pairing separates the labels.* If the coefficients of $`y_{cd}` over the
permutations carrying the word {lean}`I` to the word {lean}`J` have a nonzero sum, then two distinct
labels in a common row of {lean}`d` carry distinct letters of {lean}`I`, and two distinct labels in
a common row of {lean}`c` carry distinct letters of {lean}`J`. The labels of the tableaux are read
in {lean}`Fin n` along {name}`YoungDiagram.card_ofPartition`. -/
theorem injective_of_sum_coeff_signedMurphyElement_ne_zero (μ : n.Partition)
    (c d : StandardYoungTableau (YoungDiagram.ofPartition μ)) (I J : Fin n → β)
    (h : ∑ σ : Perm (Fin n) with (∀ k, J (σ k) = I k),
      (signedMurphyElement R μ c d).coeff σ ≠ 0) :
    (∀ x y, J x = J y →
      rowIndex c.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm x) =
        rowIndex c.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm y) → x = y) ∧
    (∀ x y, I x = I y →
      rowIndex d.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm x) =
        rowIndex d.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm y) → x = y) := by
  rw [sum_coeff_signedMurphyElement_filter_eq] at h
  -- The signed count itself is nonzero, so both labellings of the places are injective.
  obtain ⟨hc, hd⟩ := injective_of_sum_sign_filter_forall_apply_eq_ne_zero
    (f := fun j => (J (Fin.cast (YoungDiagram.card_ofPartition μ) j), rowIndex c.toTableau j))
    (g := fun j => (I (Fin.cast (YoungDiagram.card_ofPartition μ) j), rowIndex d.toTableau j))
    fun h0 => h (by rw [h0, mul_zero, Int.cast_zero])
  refine ⟨fun x y hJ hr => ?_, fun x y hI hr => ?_⟩
  · exact Fin.cast_injective _ (hc (Prod.ext (by simpa using hJ) hr))
  · exact Fin.cast_injective _ (hd (Prod.ext (by simpa using hI) hr))

/-- *Murphy's pairing lemma, dominance half.* Let $`s, t` be tableaux of a common shape with
{lean}`n` cells. If Murphy's pairing $`\langle x_{st}, y_{cd}\rangle`, the sum of the coefficients
of $`y_{cd}` over the permutations carrying each row of {lean}`t` onto the same row of {lean}`s`, is
nonzero, then $`s \trianglelefteq c'` and $`t \trianglelefteq d'`: for every $`k` and $`i`, among
the labels below $`k`, the first $`i + 1` rows of the transpose $`c'` hold at least as many as those
of {lean}`s`, and likewise for $`d'` and {lean}`t`. -/
theorem rowCount_le_of_sum_coeff_signedMurphyElement_ne_zero (μ : n.Partition)
    (c d : StandardYoungTableau (YoungDiagram.ofPartition μ)) {lam : YoungDiagram}
    (s t : YoungTableau lam) (hlam : lam.card = n)
    (h : ∑ σ : Perm (Fin n) with
        (∀ k, rowIndex s (Fin.cast hlam.symm (σ k)) = rowIndex t (Fin.cast hlam.symm k)),
      (signedMurphyElement R μ c d).coeff σ ≠ 0) :
    (∀ k i, rowCount s k i ≤ rowCount c.transpose.toTableau k i) ∧
      ∀ k i, rowCount t k i ≤ rowCount d.transpose.toTableau k i := by
  obtain ⟨hc, hd⟩ := injective_of_sum_coeff_signedMurphyElement_ne_zero μ c d
    (fun k => rowIndex t (Fin.cast hlam.symm k)) (fun k => rowIndex s (Fin.cast hlam.symm k)) h
  have hcard : lam.card = (YoungDiagram.ofPartition μ).transpose.card := by
    rw [YoungDiagram.card_transpose, YoungDiagram.card_ofPartition, hlam]
  -- The columns of a transpose are the rows of the original tableau.
  refine ⟨rowCount_le_rowCount_of_injective c.transpose s hcard fun x y hr hcol => ?_,
    rowCount_le_rowCount_of_injective d.transpose t hcard fun x y hr hcol => ?_⟩
  · refine Fin.cast_injective hlam (hc _ _ (by simpa using hr) ?_)
    simpa using hcol
  · refine Fin.cast_injective hlam (hd _ _ (by simpa using hr) ?_)
    simpa using hcol

/-- *Murphy's pairing lemma, diagonal value*: $`\langle x_{c'd'}, y_{cd}\rangle = 1`. The
coefficients of $`y_{cd}` at the permutations carrying each row of the transpose $`d'`, that is each
column of {lean}`d`, onto the same column of {lean}`c` sum to $`1`. -/
theorem sum_coeff_signedMurphyElement_filter_colIndex_eq_one (μ : n.Partition)
    (c d : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    ∑ σ : Perm (Fin n) with
        (∀ k, colIndex c.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm (σ k)) =
          colIndex d.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm k)),
      (signedMurphyElement R μ c d).coeff σ = 1 := by
  set row := (rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau
  refine (sum_coeff_signedMurphyElement_filter_eq μ c d
    (fun k => colIndex d.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm k))
    (fun k => colIndex c.toTableau (Fin.cast (YoungDiagram.card_ofPartition μ).symm k))).trans ?_
  simp only [Fin.cast_cast, Fin.cast_eq_self]
  -- The relabelling from `d` to `c` is the only permutation keeping each label in its cell.
  have hinj : Function.Injective fun j => (colIndex c.toTableau j, rowIndex c.toTableau j) :=
    fun x y hxy => rowIndex_colIndex_injective c.toTableau (Prod.ext
      (congrArg Prod.snd hxy) (congrArg Prod.fst hxy))
  rw [sum_sign_filter_forall_apply_eq_of_injective hinj (τ₀ := relabelPerm d.toTableau c.toTableau)
    fun j => Prod.ext (by rw [relabelPerm_apply, colIndex_apply, colIndex_def])
      (rowIndex_relabelPerm _ _ j)]
  -- Its sign is `sgn(d(c)) sgn(d(d))`, which cancels the global sign of `y_cd`.
  have hτ₀ : relabelPerm d.toTableau c.toTableau =
      (relabelPerm c.toTableau row)⁻¹ * relabelPerm d.toTableau row :=
    Equiv.ext fun j => by simp [relabelPerm_apply]
  rw [hτ₀, Perm.sign_mul, Perm.sign_inv]
  simp [row, mul_mul_mul_comm, Int.units_coe_mul_self]

end Nat.Partition
