/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.Branching.Character
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Count
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import scripts.DocRoles

set_option doc.verso true

/-!
# Branching of rational Weyl-module characters

The rational Weyl module $`V_\lambda`, i.e. {name}`TauCeti.rationalWeylRep` applied to $`k`,
$`n + 1` and $`\lambda` of a dominant weight $`\lambda` of $`\operatorname{GL} (n + 1)` has, on the
diagonal torus $`(k^x)^n \times k^x`, the character

$`\chi_\lambda(\operatorname{diag}(t, z)) = \sum_{\mu \prec \lambda} z^{|\lambda| - |\mu|} \chi_\mu(\operatorname{diag}(t))`,

where $`\mu` runs over the dominant weights of $`\operatorname{GL} n` interlacing $`\lambda`
($`\lambda_i \ge \mu_i \ge \lambda_{i+1}`, {name}`TauCeti.interlacingWeights`) and
$`|\lambda| = \sum_i \lambda_i`. The exponent is an integer and may be negative: for $`n = 0` and
$`\lambda = (-1)` the module is $`\det^{-1}` and the identity reads $`z^{-1} = z^{-1}`. Setting
$`z = 1` gives the character identity for the upper-left block inclusion
$`\operatorname{GL} n \to \operatorname{GL} (n + 1)`, each interlacing weight occurring once, and
evaluating at the identity gives the dimension recursion
$`\dim V_\lambda = \sum_{\mu \prec \lambda} \dim V_\mu`.

This is the rational, {forward_lean (ns := TauCeti)}`DominantWeight`-indexed form of the
partition-indexed branching rule {name}`TauCeti.char_weylRepOfShape_diagonal_snoc`. The interlacing
now runs over integer sequences rather than Young diagrams, and the two are matched by the
determinant twist: writing $`\lambda = \nu_0 + c\cdot(1, \ldots, 1)` with $`c = \lambda_n` and
$`\nu_0` the polynomial part of $`\lambda`, the shapes interlacing $`\nu_0` with at most $`n` rows
correspond to the weights interlacing $`\lambda` by $`\nu \mapsto \nu + c\cdot(1, \ldots, 1)`, and
the twist $`\det^c` on $`\operatorname{GL} (n + 1)` restricts to $`\det^c` on $`\operatorname{GL} n`
times $`z^c`.

As for the partition form, these are identities of characters on the diagonal torus, not
isomorphisms of restricted representations.

## Main results

* {forward}`TauCeti.char_rationalWeylRep_diagonal_snoc` and its bundled form
  {forward}`TauCeti.char_rationalWeylFDRep_diagonal_snoc`: *the branching rule for rational Weyl
  characters* on the diagonal torus.
* {forward}`TauCeti.char_rationalWeylRep_glBlockSucc_diagGL` and its bundled form
  {forward}`TauCeti.char_rationalWeylFDRep_glBlockSucc_diagGL`: the character identity for
  restriction along the block inclusion.
* {forward}`TauCeti.finrank_rationalWeylFDRep_succ`: the dimension of $`V_\lambda` is the sum of the
  dimensions of the $`V_{\mu}` with $`\mu` interlacing $`\lambda`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15, where the
  rational representations of $`\operatorname{GL} n` are the determinant twists of the polynomial
  ones.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_ (2009), Section 8.1:
  the branching law from $`\operatorname{GL} n` to $`\operatorname{GL} (n - 1)`.
-/

public section

open Module

namespace TauCeti

universe u

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-! ### Interlacing shapes and interlacing weights -/

section Reindex

variable {n}

/-- A Young diagram interlacing the polynomial part of a dominant weight {lean}`l` of
$`\operatorname{GL} (n + 1)`, with at most {lean}`n` rows, becomes a dominant weight interlacing
{lean}`l` once shifted back by $`l_n`. -/
private theorem shift_weightOfShape_mem_interlacingWeights (l : DominantWeight (n + 1))
    {ν : YoungDiagram} (hν : ν ∈ YoungDiagram.interlacingShapes n l.detShiftShape) :
    (weightOfShape n ν).shift l.detShift ∈ interlacingWeights l := by
  obtain ⟨hint, -⟩ := YoungDiagram.mem_interlacingShapes.mp hν
  refine mem_interlacingWeights.mpr (interlaces_succ_iff.mpr fun i => ?_)
  have hcast := l.natCast_rowLen_detShiftShape_add_detShift i.castSucc
  have hsucc := l.natCast_rowLen_detShiftShape_add_detShift i.succ
  have h₁ := hint.rowLen_succ_le i
  have h₂ := hint.rowLen_le i
  simp only [Fin.val_castSucc, Fin.val_succ] at hcast hsucc
  simp only [DominantWeight.shift_apply, weightOfShape_apply]
  omega

/-- The Young diagram of a dominant weight interlacing {lean}`l`, shifted down by $`l_n`, interlaces
the polynomial part of {lean}`l` and has at most {lean}`n` rows. -/
private theorem shape_shift_mem_interlacingShapes (l : DominantWeight (n + 1))
    {m : DominantWeight n} (hm : m ∈ interlacingWeights l) :
    (m.shift (-l.detShift)).shape ∈ YoungDiagram.interlacingShapes n l.detShiftShape := by
  have hint := interlaces_succ_iff.mp (mem_interlacingWeights.mp hm)
  refine YoungDiagram.mem_interlacingShapes.mpr
    ⟨YoungDiagram.interlacedBy_iff.mpr fun i => ?_, DominantWeight.colLen_zero_shape_le _⟩
  rcases lt_or_ge i n with hi | hi
  · have h := hint ⟨i, hi⟩
    have hsucc := l.rowLen_detShiftShape ⟨i + 1, by omega⟩
    have hcast := l.rowLen_detShiftShape ⟨i, by omega⟩
    have hrow := (m.shift (-l.detShift)).rowLen_shape ⟨i, hi⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h
    simp only [DominantWeight.shift_apply] at hrow
    simp only at hsucc hcast hrow
    omega
  · rw [l.rowLen_detShiftShape_eq_zero_of_le (by omega : n + 1 ≤ i + 1),
      DominantWeight.rowLen_shape_eq_zero_of_le _ hi]
    exact ⟨le_rfl, Nat.zero_le _⟩

/-- A dominant weight interlacing {lean}`l` is at least $`l_n` everywhere, so subtracting $`l_n`
leaves a polynomial weight, which is recovered from its Young diagram. -/
private theorem weightOfShape_shape_shift_neg_detShift (l : DominantWeight (n + 1))
    {m : DominantWeight n} (hm : m ∈ interlacingWeights l) :
    weightOfShape n (m.shift (-l.detShift)).shape = m.shift (-l.detShift) := by
  refine weightOfShape_shape ((DominantWeight.isPolynomial_iff_zero_le_detShift _).mpr ?_)
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h := ((interlaces_succ_iff.mp (mem_interlacingWeights.mp hm)) (Fin.last n)).2
    have hle := l.detShift_le (Fin.last n).succ
    rw [DominantWeight.detShift_shift, DominantWeight.detShift_succ]
    omega

end Reindex

/-! ### The branching rule -/

/-- The determinant twist matches the two exponents of $`z`: for a shape {lean}`ν` with at most
{lean}`n` rows interlacing the polynomial part of {lean}`l`, the weight
$`\nu + l_n\cdot(1, \ldots, 1)` of $`\operatorname{GL} n` falls short of {lean}`l` by
$`|\nu_0| - |\nu| + l_n`, where $`\nu_0` is the polynomial part of {lean}`l`. -/
private theorem sum_sub_sum_shift_weightOfShape (l : DominantWeight (n + 1)) {ν : YoungDiagram}
    (hν : ν ∈ YoungDiagram.interlacingShapes n l.detShiftShape) :
    ∑ i, l.val i - ∑ i, ((weightOfShape n ν).shift l.detShift).val i =
      ((l.detShiftShape.card - ν.card : ℕ) : ℤ) + l.detShift := by
  obtain ⟨hint, hrows⟩ := YoungDiagram.mem_interlacingShapes.mp hν
  have hcard {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N) :
      (μ.card : ℤ) = ∑ i, (weightOfShape N μ).val i := by
    conv_lhs => rw [← shape_weightOfShape hμ]
    exact DominantWeight.natCast_card_shape (isPolynomial_weightOfShape N μ)
  rw [Nat.cast_sub (Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hint.le)),
    hcard l.colLen_zero_detShiftShape_le, hcard hrows, DominantWeight.weightOfShape_detShiftShape]
  simp only [DominantWeight.shift_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- *The branching rule for rational Weyl characters.* On diagonal matrices
$`\operatorname{diag}(t, z)` of $`\operatorname{GL} (n + 1)`, the character of the rational Weyl
module of a dominant weight {lean}`l` is the sum, over the dominant weights $`m` of
$`\operatorname{GL} n` interlacing {lean}`l`, of $`z^{|l| - |m|}` times the character of the
rational Weyl module of $`m` at $`\operatorname{diag}(t)`. Each interlacing weight occurs once, and
the exponent of {lean}`z` is an integer that may be negative. -/
theorem char_rationalWeylRep_diagonal_snoc (l : DominantWeight (n + 1)) (t : Fin n → kˣ)
    (z : kˣ) :
    Representation.character (V := ↥(weylModuleOfShape k (n + 1) l.detShiftShape).toSubmodule)
        (rationalWeylRep k (n + 1) l) (Matrix.GeneralLinearGroup.diagonal (Fin.snoc t z)) =
      ∑ m ∈ interlacingWeights l,
        (((z ^ (∑ i, l.val i - ∑ i, m.val i)) : kˣ) : k) *
          Representation.character (V := ↥(weylModuleOfShape k n m.detShiftShape).toSubmodule)
            (rationalWeylRep k n m) (Matrix.GeneralLinearGroup.diagonal t) := by
  rw [char_rationalWeylRep, det_diagGL, char_weylRepOfShape_diagonal_snoc, Finset.mul_sum]
  refine Finset.sum_nbij' (fun ν => (weightOfShape n ν).shift l.detShift)
    (fun m => (m.shift (-l.detShift)).shape)
    (fun ν hν => shift_weightOfShape_mem_interlacingWeights l hν)
    (fun m hm => shape_shift_mem_interlacingShapes l hm) (fun ν hν => ?_) (fun m hm => ?_)
    (fun ν hν => ?_)
  · rw [DominantWeight.shift_shift, add_neg_cancel, DominantWeight.shift_zero,
      shape_weightOfShape (YoungDiagram.mem_interlacingShapes.mp hν).2]
  · rw [weightOfShape_shape_shift_neg_detShift l hm, DominantWeight.shift_shift, neg_add_cancel,
      DominantWeight.shift_zero]
  · rw [char_rationalWeylRep_shift_diagonal,
      char_rationalWeylRep_weightOfShape_diagonal k n
        (YoungDiagram.mem_interlacingShapes.mp hν).2,
      sum_sub_sum_shift_weightOfShape n l hν, zpow_add, zpow_natCast, Fin.prod_snoc, mul_zpow]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]
    ring

/-- The branching rule for rational Weyl characters, for the bundled rational Weyl module. -/
theorem char_rationalWeylFDRep_diagonal_snoc (l : DominantWeight (n + 1)) (t : Fin n → kˣ)
    (z : kˣ) :
    (rationalWeylFDRep k (n + 1) l).character (Matrix.GeneralLinearGroup.diagonal (Fin.snoc t z)) =
      ∑ m ∈ interlacingWeights l,
        (((z ^ (∑ i, l.val i - ∑ i, m.val i)) : kˣ) : k) *
          (rationalWeylFDRep k n m).character (Matrix.GeneralLinearGroup.diagonal t) :=
  char_rationalWeylRep_diagonal_snoc k n l t z

/-- *Restriction of a rational Weyl character along the block inclusion.* On the diagonal torus of
$`\operatorname{GL} n`, restricting the character of the rational Weyl module of {lean}`l` along
$`\operatorname{GL} n \hookrightarrow \operatorname{GL} (n + 1)` gives the sum of the characters of
the rational Weyl modules of the dominant weights interlacing {lean}`l`, each occurring once. -/
theorem char_rationalWeylRep_glBlockSucc_diagGL (l : DominantWeight (n + 1)) (t : Fin n → kˣ) :
    Representation.character (V := ↥(weylModuleOfShape k (n + 1) l.detShiftShape).toSubmodule)
        (rationalWeylRep k (n + 1) l) (glBlockSucc k n (Matrix.GeneralLinearGroup.diagonal t)) =
      ∑ m ∈ interlacingWeights l,
        Representation.character (V := ↥(weylModuleOfShape k n m.detShiftShape).toSubmodule)
          (rationalWeylRep k n m) (Matrix.GeneralLinearGroup.diagonal t) := by
  rw [glBlockSucc_diagGL, char_rationalWeylRep_diagonal_snoc]
  simp

/-- Restriction of a rational Weyl character along the block inclusion, for the bundled rational
Weyl module. -/
theorem char_rationalWeylFDRep_glBlockSucc_diagGL (l : DominantWeight (n + 1))
    (t : Fin n → kˣ) :
    (rationalWeylFDRep k (n + 1) l).character (glBlockSucc k n
        (Matrix.GeneralLinearGroup.diagonal t)) =
      ∑ m ∈ interlacingWeights l, (rationalWeylFDRep k n m).character
          (Matrix.GeneralLinearGroup.diagonal t) :=
  char_rationalWeylRep_glBlockSucc_diagGL k n l t

/-- *The dimension recursion of branching*: the rational Weyl module of a dominant weight {lean}`l`
of $`\operatorname{GL} (n + 1)` has dimension the sum of the dimensions of the rational Weyl modules
of the dominant weights of $`\operatorname{GL} n` interlacing {lean}`l`. This is the branching rule
evaluated at the identity. -/
theorem finrank_rationalWeylFDRep_succ (l : DominantWeight (n + 1)) :
    finrank k (rationalWeylFDRep k (n + 1) l) =
      ∑ m ∈ interlacingWeights l, finrank k (rationalWeylFDRep k n m) := by
  have h := char_rationalWeylFDRep_glBlockSucc_diagGL k n l 1
  simp only [map_one, FDRep.char_one] at h
  exact_mod_cast h

end TauCeti
