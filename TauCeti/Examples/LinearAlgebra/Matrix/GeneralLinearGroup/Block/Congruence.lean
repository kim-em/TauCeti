/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Congruence

set_option doc.verso true

/-!
# Checks: two-block congruence subgroups

For two blocks, ranked by {name}`Sum.isRight`, $`P(J, K)` consists of the
$`\begin{pmatrix} A & B \\ C & D \end{pmatrix}` with $`C \equiv 0` modulo $`K` and $`A \equiv 1`,
$`D \equiv 1` modulo $`J`. With $`J = \top` the diagonal blocks and the upper-right block are
arbitrary. For $`\operatorname{GL}_2` over {lean}`ZMod 9` and the ideal $`(3)`, whose residue field
is $`\mathbb{F}_3`, the level $`P((3), (3))` contains the upper unipotent
$`\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}` but not the lower unipotent
$`\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}`, and the diagonal matrix
$`\operatorname{diag}(2, 1)` lies in $`P(\top, (3))` but not in $`P((3), (3))`, since
$`2 \not\equiv 1` modulo $`3`.
-/

public section

open Matrix

namespace TauCeti.Examples.BlockCongruenceSubgroup

/-- With `J = ⊤`, every invertible block upper triangular matrix lies in `P(⊤, K)`: its diagonal
blocks and its upper-right block are arbitrary. -/
example {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (K : Ideal R) (g : GL (m ⊕ n) R)
    (h : (g : Matrix (m ⊕ n) (m ⊕ n) R).toBlocks₂₁ = 0) :
    g ∈ blockCongruenceSubgroup Sum.isRight ⊤ K := by
  rw [mem_blockCongruenceSubgroup_isRight_iff le_top]
  simp [h]

/-- The upper unipotent `(1 1; 0 1)` lies in `P((3), (3))` over `ZMod 9`. -/
example : GeneralLinearGroup.mk'' (fromBlocks 1 1 0 1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (ZMod 9))
    (by simp) ∈
      blockCongruenceSubgroup Sum.isRight (Ideal.span {3}) (Ideal.span {3}) := by
  rw [mem_blockCongruenceSubgroup_isRight_iff le_rfl]
  simp

/-- The lower unipotent `(1 0; 1 1)` does not lie in `P((3), (3))` over `ZMod 9`. -/
example : GeneralLinearGroup.mk'' (fromBlocks 1 0 1 1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (ZMod 9))
    (by simp) ∉
      blockCongruenceSubgroup Sum.isRight (Ideal.span {3}) (Ideal.span {3}) := by
  rw [mem_blockCongruenceSubgroup_isRight_iff le_rfl]
  simpa [Ideal.mem_span_singleton'] using (by decide : ¬ ∃ a : ZMod 9, a * 3 = 1)

/-- `diag(2, 1)` lies in the Siegel parahoric `P(⊤, (3))` over `ZMod 9`. -/
example : GeneralLinearGroup.mk''
    (fromBlocks (diagonal fun _ ↦ 2) 0 0 1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (ZMod 9))
    (by simpa using (Units.mk (2 : ZMod 9) 5 (by decide) (by decide)).isUnit) ∈
      blockCongruenceSubgroup Sum.isRight ⊤ (Ideal.span {3}) := by
  rw [mem_blockCongruenceSubgroup_isRight_iff le_top]
  simp

/-- `diag(2, 1)` does not lie in `P((3), (3))` over `ZMod 9`, since `2 - 1 = 1 ∉ (3)`. -/
example : GeneralLinearGroup.mk''
    (fromBlocks (diagonal fun _ ↦ 2) 0 0 1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (ZMod 9))
    (by simpa using (Units.mk (2 : ZMod 9) 5 (by decide) (by decide)).isUnit) ∉
      blockCongruenceSubgroup Sum.isRight (Ideal.span {3}) (Ideal.span {3}) := by
  rw [mem_blockCongruenceSubgroup_isRight_iff le_rfl]
  simpa [Ideal.mem_span_singleton'] using (by decide : ¬ ∃ a : ZMod 9, a * 3 = 2 - 1)

end TauCeti.Examples.BlockCongruenceSubgroup
