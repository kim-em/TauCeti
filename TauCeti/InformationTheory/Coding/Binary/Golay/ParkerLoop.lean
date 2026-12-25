/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Binary.CodeLoop.DiagonalExtension.Basic
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Parker loop

The _Parker loop_ is the code loop of the extended binary Golay code: a Moufang loop of order
$`2^{13}` that is a central extension of the Golay code by the two signs $`\pm1`, in which an
element above the codeword $`d` squares to $`(-1)^{|d| / 4}`, two elements above $`d` and $`e`
commute up to $`(-1)^{|d \cap e| / 2}`, and three elements above $`d`, $`e` and $`f` associate up to
$`(-1)^{|d \cap e \cap f|}`. Conway's construction of the Monster starts from this loop, from which
the group $`2^{2 + 11 + 22} . (M_{24} \times S_3)` is built.

The Golay code is doubly even, so it has a factor set
({name}`TauCeti.BinaryCode.IsDoublyEven.nonempty_loopFactorSet`), and the loop is defined from a
chosen one. The choice does not matter: the code loops of any two factor sets are isomorphic over
the code ({name}`TauCeti.BinaryCode.CodeLoop.exists_mulEquiv_forall_word_eq`). The general theory of
{name}`TauCeti.BinaryCode.CodeLoop` applies to the Parker loop, in particular the Moufang
identities; this file adds the order of the loop and the facts that it is neither commutative nor
associative, stated for every factor set of the Golay code.

The elements of the loop and the linear forms on the Golay code together generate Conway's group
$`Q_x`, the diagonal extension of the Parker loop
({name}`TauCeti.BinaryCode.CodeLoop.DiagonalExtension`). It is an extraspecial group of order
$`2^{25}`, from which Conway builds the centralizer $`2^{1 + 24} . \operatorname{Co}_1` of an
involution of the Monster.

## Main definitions

* {forward}`TauCeti.BinaryGolay.parkerFactorSet`: a factor set of the extended binary Golay code.
* {forward}`TauCeti.BinaryGolay.ParkerLoop`: the Parker loop.

## Main results

* {forward}`TauCeti.BinaryGolay.natCard_codeLoop`: a code loop of the Golay code, in particular the
  Parker loop, has $`8192` elements.
* {forward}`TauCeti.BinaryGolay.exists_mul_ne_mul_swap`,
  {forward}`TauCeti.BinaryGolay.exists_mul_mul_ne_mul_mul`: a code loop of the Golay code is neither
  commutative nor associative.
* {forward}`TauCeti.BinaryGolay.natCard_diagonalExtension_codeLoop`,
  {forward}`TauCeti.BinaryGolay.isExtraspecial_diagonalExtension_codeLoop`: the diagonal extension
  of a code loop of the Golay code, in particular Conway's group $`Q_x`, is extraspecial of order
  $`2^{25}`.

## References

* J. H. Conway, _A simple construction for the Fischer–Griess monster group_, Invent. Math. 79
  (1985), 513–540.
* R. L. Griess, _Code loops_, J. Algebra 100 (1986), 224–234.
-/

public section

namespace TauCeti.BinaryGolay

open BinaryCode Finset Matrix

/-- A factor set of the extended binary Golay code. It is chosen, not constructed: any two factor
sets differ by a coboundary ({name}`TauCeti.BinaryCode.LoopFactorSet.exists_eq_add_coboundary`). -/
noncomputable def parkerFactorSet : LoopFactorSet code :=
  isDoublyEven_code.nonempty_loopFactorSet.some

/-- The *Parker loop*: the code loop of the extended binary Golay code, a Moufang loop of order
$`2^{13}`. It is defined from the chosen factor set {name}`TauCeti.BinaryGolay.parkerFactorSet`, and
is isomorphic to the code loop of every other factor set of the Golay code
({name}`TauCeti.BinaryCode.CodeLoop.exists_mulEquiv_forall_word_eq`). -/
abbrev ParkerLoop : Type := CodeLoop parkerFactorSet

/-- A code loop of the extended binary Golay code, in particular the Parker loop, has
$`2^{13} = 8192` elements. -/
theorem natCard_codeLoop (θ : LoopFactorSet code) : Nat.card (CodeLoop θ) = 8192 := by
  rw [CodeLoop.natCard, natCard_code]

/-- The generator of the Golay code with the entries of its block written out, in a form that
kernel evaluation can unfold. -/
private theorem generator_eq : generator = fun i ↦
    Fin.append ((1 : Matrix (Fin 12) (Fin 12) (ZMod 2)) i) fun j : Fin 12 ↦
      if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else
        if (i.val + j.val - 2) % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) then 1 else 0 := by
  rw [generator_def]
  exact funext fun i ↦ congrArg _ (funext fun j ↦ block_apply i j)

/-- A code loop of the extended binary Golay code is not commutative: the first two rows of the
generator meet in six coordinates, so elements above them anticommute. -/
theorem exists_mul_ne_mul_swap (θ : LoopFactorSet code) : ∃ x y : CodeLoop θ, x * y ≠ y * x := by
  have hmem (i : Fin 12) : generator i ∈ code := code_def ▸ generator.row_mem_generatedBy i
  have key : ((#{i | generator 0 i ≠ 0 ∧ generator 1 i ≠ 0} / 2 : ℕ) : ZMod 2) ≠ 0 := by
    rw [generator_eq]
    decide +kernel
  exact ⟨⟨0, generator 0, hmem 0⟩, ⟨0, generator 1, hmem 1⟩,
    fun h ↦ key (CodeLoop.mul_eq_mul_swap_iff.mp h)⟩

/-- A code loop of the extended binary Golay code is not associative: the first three rows of the
generator meet in three coordinates, so elements above them antiassociate. -/
theorem exists_mul_mul_ne_mul_mul (θ : LoopFactorSet code) :
    ∃ x y z : CodeLoop θ, x * y * z ≠ x * (y * z) := by
  have hmem (i : Fin 12) : generator i ∈ code := code_def ▸ generator.row_mem_generatedBy i
  have key : (generator 0 * generator 1) ⬝ᵥ generator 2 ≠ 0 := by
    rw [generator_eq]
    decide +kernel
  exact ⟨⟨0, generator 0, hmem 0⟩, ⟨0, generator 1, hmem 1⟩, ⟨0, generator 2, hmem 2⟩,
    fun h ↦ key (CodeLoop.mul_mul_eq_mul_mul_iff.mp h)⟩

/-- *Conway's group $`Q_x` has order $`2^{25}`*: the diagonal extension of a code loop of the
extended binary Golay code, in particular of the Parker loop, has {lean}`(33554432 : ℕ)` elements.
-/
theorem natCard_diagonalExtension_codeLoop (θ : LoopFactorSet code) :
    Nat.card (CodeLoop.DiagonalExtension θ) = 33554432 := by
  rw [CodeLoop.DiagonalExtension.natCard, natCard_code]
  norm_num

/-- *Conway's group $`Q_x` is extraspecial*: the diagonal extension of a code loop of the
extended binary Golay code, in particular of the Parker loop, is an extraspecial $`2`-group. Its
centre is generated by the sign $`x_{-1}`
({name}`TauCeti.BinaryCode.CodeLoop.DiagonalExtension.center_eq_zpowers`). -/
theorem isExtraspecial_diagonalExtension_codeLoop (θ : LoopFactorSet code) :
    IsExtraspecial 2 (CodeLoop.DiagonalExtension θ) :=
  CodeLoop.DiagonalExtension.isExtraspecial θ fun h ↦ by
    have hrank := finrank_code
    rw [h, finrank_bot] at hrank
    exact absurd hrank (by decide)

end TauCeti.BinaryGolay
