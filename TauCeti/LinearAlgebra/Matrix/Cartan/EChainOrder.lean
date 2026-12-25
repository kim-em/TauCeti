/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The type $`E` Cartan matrix in chain order

Mathlib's {forward_lean}`CartanMatrix.E n` numbers the nodes of the $`E_n` diagram as Bourbaki does:
the nodes $`1, 3, 4, \ldots, n` form a chain and node $`2` is attached to node $`4`. A common
alternative numbers the long chain first: for $`n \ge 4`, nodes $`1, 2, \ldots, n - 1` form a chain
and the extra node $`n` is attached to node $`3`. This file defines the Cartan matrix
{forward_lean}`CartanMatrix.eChain n` in this chain order and the relabelling
{forward_lean}`CartanMatrix.eChainEquiv n` that sends a chain label to its Bourbaki label,
$`(1, 2, 3, \ldots, n - 1, n) \mapsto (1, 3, 4, \ldots, n, 2)` for $`n \ge 2`, and proves that the
relabelling carries one Cartan matrix to the other. Indices are $`0`-based, so in
{forward_lean}`Fin n` the relabelling fixes $`0`, sends $`k` to $`k + 1` for $`1 \le k \le n - 2`,
and sends $`n - 1` to $`1` when $`n \ge 2`; for $`n = 1` it is the identity of {lean}`Fin 1`.

As for {name}`CartanMatrix.E`, the definition and the comparison are uniform in $`n`; the values
$`n = 6, 7, 8` are the finite types $`E_6`, $`E_7`, $`E_8`. The comparison lets coefficient vectors
computed in one numbering be read in the other: a vector $`c` indexed by Bourbaki labels is listed
in chain order as $`c` composed with {name}`CartanMatrix.eChainEquiv` at $`n`, so that the $`E_8`
marks $`(2, 3, 4, 6, 5, 4, 3, 2)` become $`(2, 4, 6, 5, 4, 3, 2, 3)`.

## Main definitions

* {forward}`CartanMatrix.eChain`: the Cartan matrix of the $`E_n` diagram in chain order.
* {forward}`CartanMatrix.eChainEquiv`: the relabelling of the nodes from chain order to Bourbaki
  order.

## Main results

* {forward}`CartanMatrix.E_eChainEquiv_apply`: relabelling the Bourbaki-numbered matrix
  {forward_lean}`CartanMatrix.E n` by {forward_lean}`CartanMatrix.eChainEquiv n` gives
  {forward_lean}`CartanMatrix.eChain n`, and {forward}`CartanMatrix.eChain_eChainEquiv_symm_apply`
  is the converse relabelling.
* {forward}`CartanMatrix.eChain_six_eq`, {forward}`CartanMatrix.eChain_seven_eq`,
  {forward}`CartanMatrix.eChain_eight_eq`: the three finite-type matrices, written out.

## References

Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Chapter VI §4, Plates V–VII.
-/

public section

open Matrix

namespace CartanMatrix

/-- The Cartan matrix of the $`E_n` diagram in *chain order*: for $`n \ge 4`, the nodes
$`0, 1, \ldots, n - 2` form a chain and the last node $`n - 1` is attached to node $`2`. With
$`1`-based labels this is the chain $`1 \text{ — } 2 \text{ — } \cdots \text{ — } (n - 1)` with the
extra node {lean}`n` attached to $`3`. It agrees with the Bourbaki-numbered {lean}`CartanMatrix.E n`
after the relabelling {lean}`CartanMatrix.eChainEquiv n`; see
{forward}`CartanMatrix.E_eChainEquiv_apply`. -/
def eChain (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j =>
    if i = j then 2
    else if (i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (j.val + 1 = i.val ∧ i.val + 1 < n) ∨
      (i.val = 2 ∧ j.val + 1 = n) ∨ (j.val = 2 ∧ i.val + 1 = n)
    then -1 else 0

-- `(rfl)`, not `rfl`: the body of `CartanMatrix.eChain` is not exposed, and the parenthesised form
-- keeps this equation out of the exported definitional-equality check.
/-- The entries of {lean}`CartanMatrix.eChain n`, spelled out. -/
@[grind =]
lemma eChain_apply (n : ℕ) (i j : Fin n) :
    eChain n i j =
      if i = j then 2
      else if (i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (j.val + 1 = i.val ∧ i.val + 1 < n) ∨
        (i.val = 2 ∧ j.val + 1 = n) ∨ (j.val = 2 ∧ i.val + 1 = n)
      then -1 else 0 := (rfl)

/-- The diagonal entries of the chain-order Cartan matrix are $`2`. -/
@[simp]
theorem eChain_diag (n : ℕ) (i : Fin n) : eChain n i i = 2 := by
  simp [eChain_apply]

/-- The chain-order Cartan matrix is symmetric: the $`E_n` diagram is simply laced. -/
@[simp]
theorem eChain_transpose (n : ℕ) : (eChain n)ᵀ = eChain n := by
  ext i j
  simp only [transpose_apply, eChain_apply, eq_comm (a := j)]
  split_ifs <;> omega

/-- The relabelling of the $`E_n` nodes *from chain order to Bourbaki order*. For $`n \ge 2` it
fixes $`0`, sends the last node $`n - 1` to $`1`, and sends every other node $`k` to $`k + 1`; with
$`1`-based labels it is $`(1, 2, 3, \ldots, n - 1, n) \mapsto (1, 3, 4, \ldots, n, 2)`. For $`n = 1`
it is the identity; see {forward}`CartanMatrix.eChainEquiv_apply_val` for the values in every rank.
-/
def eChainEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun c := ⟨if c.val = 0 then 0 else if c.val + 1 = n then 1 else c.val + 1, by
    split_ifs <;> omega⟩
  invFun b := ⟨if b.val = 0 then 0 else if b.val = 1 then n - 1 else b.val - 1, by
    split_ifs <;> omega⟩
  left_inv c := Fin.ext <| by grind
  right_inv b := Fin.ext <| by grind

/-- The value of {name}`CartanMatrix.eChainEquiv`: the Bourbaki label of a chain label. -/
@[simp, grind =]
lemma eChainEquiv_apply_val {n : ℕ} (c : Fin n) :
    (eChainEquiv n c : ℕ) = if c.val = 0 then 0 else if c.val + 1 = n then 1 else c.val + 1 :=
  (rfl)

/-- The value of the inverse of {name}`CartanMatrix.eChainEquiv`: the chain label of a Bourbaki
label. -/
@[simp, grind =]
lemma eChainEquiv_symm_apply_val {n : ℕ} (b : Fin n) :
    ((eChainEquiv n).symm b : ℕ) =
      if b.val = 0 then 0 else if b.val = 1 then n - 1 else b.val - 1 :=
  (rfl)

/-- The relabelling {name}`CartanMatrix.eChainEquiv` fixes the first node. -/
@[simp]
theorem eChainEquiv_zero (n : ℕ) [NeZero n] : eChainEquiv n 0 = 0 :=
  Fin.ext <| by simp

/-- The inverse of {name}`CartanMatrix.eChainEquiv` fixes the first node. -/
@[simp]
theorem eChainEquiv_symm_zero (n : ℕ) [NeZero n] : (eChainEquiv n).symm 0 = 0 :=
  Fin.ext <| by simp

/-- The relabelling {name}`CartanMatrix.eChainEquiv` sends the last chain node to the Bourbaki node
$`1` (the node $`2` with $`1`-based labels). -/
@[simp]
theorem eChainEquiv_last (n : ℕ) : eChainEquiv (n + 2) (Fin.last (n + 1)) = 1 :=
  Fin.ext <| by simp

/-- The inverse of {name}`CartanMatrix.eChainEquiv` sends the Bourbaki node $`1` (the node $`2` with
$`1`-based labels) to the last chain node. -/
@[simp]
theorem eChainEquiv_symm_one (n : ℕ) : (eChainEquiv (n + 2)).symm 1 = Fin.last (n + 1) := by
  rw [Equiv.symm_apply_eq, eChainEquiv_last]

/-- *Relabelling the Bourbaki-numbered $`E_n` Cartan matrix into chain order*, entrywise: the
Cartan integer of two chain labels is the Bourbaki Cartan integer of their Bourbaki labels. -/
@[simp]
theorem E_eChainEquiv_apply (n : ℕ) (i j : Fin n) :
    E n (eChainEquiv n i) (eChainEquiv n j) = eChain n i j := by
  have hi := eChainEquiv_apply_val i
  have hj := eChainEquiv_apply_val j
  simp only [E, of_apply, eChain_apply, Fin.ext_iff]
  generalize eChainEquiv n i = x at hi ⊢
  generalize eChainEquiv n j = y at hj ⊢
  have := i.isLt
  have := j.isLt
  split_ifs at hi hj ⊢ <;> omega

/-- *Relabelling the chain-order $`E_n` Cartan matrix into Bourbaki order*, entrywise: the
chain-order Cartan integer of the chain labels of two Bourbaki labels is their Bourbaki Cartan
integer. -/
@[simp]
theorem eChain_eChainEquiv_symm_apply (n : ℕ) (i j : Fin n) :
    eChain n ((eChainEquiv n).symm i) ((eChainEquiv n).symm j) = E n i j := by
  rw [← E_eChainEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The Cartan matrix of type $`E_6` in chain order: the chain
$`0 \text{ — } 1 \text{ — } 2 \text{ — } 3 \text{ — } 4` with node $`5` attached to node $`2`. -/
lemma eChain_six_eq :
    eChain 6 = !![ 2, -1,  0,  0,  0,  0;
                  -1,  2, -1,  0,  0,  0;
                   0, -1,  2, -1,  0, -1;
                   0,  0, -1,  2, -1,  0;
                   0,  0,  0, -1,  2,  0;
                   0,  0, -1,  0,  0,  2] := by decide

/-- The Cartan matrix of type $`E_7` in chain order: the chain
$`0 \text{ — } 1 \text{ — } \cdots \text{ — } 5` with node $`6` attached to node $`2`. -/
lemma eChain_seven_eq :
    eChain 7 = !![ 2, -1,  0,  0,  0,  0,  0;
                  -1,  2, -1,  0,  0,  0,  0;
                   0, -1,  2, -1,  0,  0, -1;
                   0,  0, -1,  2, -1,  0,  0;
                   0,  0,  0, -1,  2, -1,  0;
                   0,  0,  0,  0, -1,  2,  0;
                   0,  0, -1,  0,  0,  0,  2] := by decide

/-- The Cartan matrix of type $`E_8` in chain order: the chain
$`0 \text{ — } 1 \text{ — } \cdots \text{ — } 6` with node $`7` attached to node $`2`. -/
lemma eChain_eight_eq :
    eChain 8 = !![ 2, -1,  0,  0,  0,  0,  0,  0;
                  -1,  2, -1,  0,  0,  0,  0,  0;
                   0, -1,  2, -1,  0,  0,  0, -1;
                   0,  0, -1,  2, -1,  0,  0,  0;
                   0,  0,  0, -1,  2, -1,  0,  0;
                   0,  0,  0,  0, -1,  2, -1,  0;
                   0,  0,  0,  0,  0, -1,  2,  0;
                   0,  0, -1,  0,  0,  0,  0,  2] := by decide

end CartanMatrix
