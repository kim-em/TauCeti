/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.ClebschGordan.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The 6-j symbol of $`\operatorname{SU}(2)` by Racah's formula

The 6-j symbol $`\begin{Bmatrix} j_1 & j_2 & j_3 \\ l_1 & l_2 & l_3 \end{Bmatrix}` of Wigner
describes the recoupling of three angular momenta. This file defines it by Racah's closed formula
\[Edmonds, (6.3.7)\]; DLMF 34.4.2, together with the recoupling coefficient of three spins written
with four Clebsch–Gordan coefficients \[Edmonds, (6.1.4)\], and proves the classical symmetries of
the 6-j symbol and its value when one entry vanishes.

## Conventions

As in {name}`TauCeti.SU2.clebschGordan`, a spin $`j = d / 2` is given by its double
$`d : \mathbb{N}`; the 6-j symbol {forward_lean}`TauCeti.SU2.sixJ a b c d e f` has the doubled spins
$`(a, b, c, d, e, f) = 2(j_1, j_2, j_3, l_1, l_2, l_3)`. It is $`0` unless the four triples
$`(j_1 j_2 j_3)`, $`(j_1 l_2 l_3)`, $`(l_1 j_2 l_3)`, $`(l_1 l_2 j_3)` are admissible.

## Main definitions

* {forward}`TauCeti.SU2.sixJTerm`: the summand of Racah's formula.
* {forward}`TauCeti.SU2.sixJ`: the 6-j symbol
  $`\begin{Bmatrix} j_1 & j_2 & j_3 \\ l_1 & l_2 & l_3 \end{Bmatrix}`.
* {forward}`TauCeti.SU2.recouplingCoefficient`: the recoupling coefficient
  $`((j_1\, j_2)\, j_{12},\, j_3;\, J\, M \mid j_1,\, (j_2\, j_3)\, j_{23};\, J\, M)`, written in
  the product basis.

## Main results

* {forward}`TauCeti.SU2.sixJ_swap_columns`, {forward}`TauCeti.SU2.sixJ_cycle_columns`: the 6-j
  symbol is invariant under permutations of its columns \[Edmonds, (6.2.4)\].
* {forward}`TauCeti.SU2.sixJ_swap_rows`: it is invariant under the interchange of the upper and
  lower entries in two of its columns \[Edmonds, (6.2.5)\].
* {forward}`TauCeti.SU2.sixJ_zero`:
  $`\begin{Bmatrix} j_1 & j_2 & j_3 \\ 0 & j_3 & j_2 \end{Bmatrix} = (-1)^{j_1 + j_2 + j_3} / \sqrt{(2j_2 + 1)(2j_3 + 1)}`
  \[Edmonds, (6.3.2)\]; DLMF 34.5.1.
* {forward}`TauCeti.SU2.recouplingCoefficient_eq_zero_of_not_isTriad`: the selection rule of the
  recoupling coefficient.
* {forward}`TauCeti.SU2.racahSummand`, {forward}`TauCeti.SU2.ite_sixJTerm_eq_racahSummand`: a
  summand of Racah's form with seven bounds, of which the summand of the 6-j symbol is an instance,
  and its symmetries {forward}`TauCeti.SU2.racahSummand_swap`,
  {forward}`TauCeti.SU2.racahSummand_cycle` and {forward}`TauCeti.SU2.racahSummand_reverse` in the
  bounds.

## Implementation notes

Only the summation indices $`z` up to the three upper bounds $`(a + b + d + e) / 2`,
$`(b + c + e + f) / 2` and $`(c + a + f + d) / 2` contribute to Racah's sum. The first bound is the
range of the sum in {forward}`TauCeti.SU2.sixJ`, the other two are conditions of
{forward}`TauCeti.SU2.sixJTerm`. Imposing all three in the summand and summing over the range
$`z \le a + b + c + d + e + f`, which is symmetric in the six entries, makes each symmetry a
permutation of the four lower and of the three upper bounds in every summand.

The definitions follow the prior formalization lean-SFVK of B. J. Braams
({url}`https://github.com/bjbraams/lean-SFVK`, Apache-2.0), file
[SFVK/ClebschGordan/Basic/SixJ.lean](https://github.com/bjbraams/lean-SFVK/blob/HEAD/SFVK/ClebschGordan/Basic/SixJ.lean);
the proofs of the symmetries and of the special value, which there pass through the 6-j symbol of
lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`,
[DLMF/WignerSymbols/SixJValues.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/WignerSymbols/SixJValues.lean) and
[DLMF/WignerSymbols/SixJCoordinates.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/WignerSymbols/SixJCoordinates.lean)),
are written here directly from Racah's formula.

## References

* \[Edmonds\] A. R. Edmonds, _Angular Momentum in Quantum Mechanics_, Princeton University Press,
  1957, §§6.1–6.3. Equation numbers and pages refer to the 1957 printing.
* NIST Digital Library of Mathematical Functions, §§34.4–34.5, {url}`https://dlmf.nist.gov/34.4`.
-/

public section

noncomputable section

namespace TauCeti.SU2

open Finset

/-! ### Definitions -/

/-- The summand of Racah's formula for the 6-j symbol \[Edmonds, (6.3.7)\]; DLMF 34.4.2, at the
summation index {lean}`z`:
$`(-1)^z (z + 1)! / ((z - \alpha_1)! (z - \alpha_2)! (z - \alpha_3)! (z - \alpha_4)! (\beta_1 - z)! (\beta_2 - z)! (\beta_3 - z)!)`,
with the triangle sums $`\alpha_1 = j_1 + j_2 + j_3`, $`\alpha_2 = j_1 + l_2 + l_3`,
$`\alpha_3 = l_1 + j_2 + l_3`, $`\alpha_4 = l_1 + l_2 + j_3` and the sums
$`\beta_1 = j_1 + j_2 + l_1 + l_2`, $`\beta_2 = j_2 + j_3 + l_2 + l_3`,
$`\beta_3 = j_3 + j_1 + l_3 + l_1`. It is $`0` unless $`\alpha_r \le z \le \beta_2, \beta_3`; the
bound $`z \le \beta_1` is not checked here but is the range of the sum in
{forward}`TauCeti.SU2.sixJ`. -/
def sixJTerm (a b c d e f z : ℕ) : ℝ :=
  if (a + b + c) / 2 ≤ z ∧ (a + e + f) / 2 ≤ z ∧ (d + b + f) / 2 ≤ z ∧
      (d + e + c) / 2 ≤ z ∧ z ≤ (b + c + e + f) / 2 ∧ z ≤ (c + a + f + d) / 2 then
    (-1) ^ z * ((z + 1).factorial : ℝ) /
      (((z - (a + b + c) / 2).factorial * (z - (a + e + f) / 2).factorial *
        (z - (d + b + f) / 2).factorial * (z - (d + e + c) / 2).factorial *
        ((a + b + d + e) / 2 - z).factorial * ((b + c + e + f) / 2 - z).factorial *
        ((c + a + f + d) / 2 - z).factorial : ℕ) : ℝ)
  else 0

/-- *The 6-j symbol* $`\begin{Bmatrix} j_1 & j_2 & j_3 \\ l_1 & l_2 & l_3 \end{Bmatrix}` by Racah's
formula \[Edmonds, (6.3.7)\]; DLMF 34.4.2, for the doubled spins
$`(a, b, c, d, e, f) = 2(j_1, j_2, j_3, l_1, l_2, l_3)`: the product of the four triangle
coefficients $`\Delta(j_1 j_2 j_3) \Delta(j_1 l_2 l_3) \Delta(l_1 j_2 l_3) \Delta(l_1 l_2 j_3)` and
the sum of {name}`TauCeti.SU2.sixJTerm` over $`z \le j_1 + j_2 + l_1 + l_2`. It is $`0` unless the
four triples $`(j_1 j_2 j_3)`, $`(j_1 l_2 l_3)`, $`(l_1 j_2 l_3)`, $`(l_1 l_2 j_3)` are admissible.
-/
def sixJ (a b c d e f : ℕ) : ℝ :=
  if IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c then
    triangleCoefficient a b c * triangleCoefficient a e f * triangleCoefficient d b f *
      triangleCoefficient d e c *
      ∑ z ∈ range ((a + b + d + e) / 2 + 1), sixJTerm a b c d e f z
  else 0

/-- *The recoupling coefficient*
$`((j_1\, j_2)\, j_{12},\, j_3;\, J\, M \mid j_1,\, (j_2\, j_3)\, j_{23};\, J\, M)` of three spins
\[Edmonds, (6.1.4)\], with $`M = I - D / 2`: the inner product of the coupled vector in which $`j_1`
and $`j_2` are coupled first to $`j_{12}` with the one in which $`j_2` and $`j_3` are coupled first
to $`j_{23}`, both of total spin $`J` and weight $`M`, expanded in the product basis with four
Clebsch–Gordan coefficients. -/
def recouplingCoefficient (d₁ d₂ d₃ d₁₂ d₂₃ D I : ℕ) : ℝ :=
  ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1), ∑ i₃ ∈ range (d₃ + 1),
    ∑ i₁₂ ∈ range (d₁₂ + 1), ∑ i₂₃ ∈ range (d₂₃ + 1),
      clebschGordan d₁ d₂ d₁₂ i₁ i₂ i₁₂ * clebschGordan d₁₂ d₃ D i₁₂ i₃ I *
        clebschGordan d₂ d₃ d₂₃ i₂ i₃ i₂₃ * clebschGordan d₁ d₂₃ D i₁ i₂₃ I

/-- The summand of Racah's formula for the 6-j symbol, unfolded. -/
theorem sixJTerm_def (a b c d e f z : ℕ) :
    sixJTerm a b c d e f z =
      if (a + b + c) / 2 ≤ z ∧ (a + e + f) / 2 ≤ z ∧ (d + b + f) / 2 ≤ z ∧
          (d + e + c) / 2 ≤ z ∧ z ≤ (b + c + e + f) / 2 ∧ z ≤ (c + a + f + d) / 2 then
        (-1) ^ z * ((z + 1).factorial : ℝ) /
          (((z - (a + b + c) / 2).factorial * (z - (a + e + f) / 2).factorial *
            (z - (d + b + f) / 2).factorial * (z - (d + e + c) / 2).factorial *
            ((a + b + d + e) / 2 - z).factorial * ((b + c + e + f) / 2 - z).factorial *
            ((c + a + f + d) / 2 - z).factorial : ℕ) : ℝ)
      else 0 :=
  (rfl)

/-- The 6-j symbol, unfolded. -/
theorem sixJ_def (a b c d e f : ℕ) :
    sixJ a b c d e f =
      if IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c then
        triangleCoefficient a b c * triangleCoefficient a e f * triangleCoefficient d b f *
          triangleCoefficient d e c *
          ∑ z ∈ range ((a + b + d + e) / 2 + 1), sixJTerm a b c d e f z
      else 0 :=
  (rfl)

/-- The recoupling coefficient, unfolded. -/
theorem recouplingCoefficient_def (d₁ d₂ d₃ d₁₂ d₂₃ D I : ℕ) :
    recouplingCoefficient d₁ d₂ d₃ d₁₂ d₂₃ D I =
      ∑ i₁ ∈ range (d₁ + 1), ∑ i₂ ∈ range (d₂ + 1), ∑ i₃ ∈ range (d₃ + 1),
        ∑ i₁₂ ∈ range (d₁₂ + 1), ∑ i₂₃ ∈ range (d₂₃ + 1),
          clebschGordan d₁ d₂ d₁₂ i₁ i₂ i₁₂ * clebschGordan d₁₂ d₃ D i₁₂ i₃ I *
            clebschGordan d₂ d₃ d₂₃ i₂ i₃ i₂₃ * clebschGordan d₁ d₂₃ D i₁ i₂₃ I :=
  (rfl)

/-- *Selection rule*: the 6-j symbol vanishes unless its four triples are admissible. -/
theorem sixJ_eq_zero_of_not_isTriad {a b c d e f : ℕ}
    (h : ¬(IsTriad a b c ∧ IsTriad a e f ∧ IsTriad d b f ∧ IsTriad d e c)) :
    sixJ a b c d e f = 0 :=
  ite_eq_right h

/-- *Selection rule*: the recoupling coefficient vanishes unless its four triples are
admissible. -/
theorem recouplingCoefficient_eq_zero_of_not_isTriad {a b c e f D I : ℕ}
    (h : ¬(IsTriad a b e ∧ IsTriad e c D ∧ IsTriad b c f ∧ IsTriad a f D)) :
    recouplingCoefficient a b c e f D I = 0 := by
  simp only [not_and_or] at h
  rcases h with h | h | h | h <;>
    simp [recouplingCoefficient_def, clebschGordan_eq_zero_of_not_isTriad h]

/-! ### Racah's sum over a symmetric range -/

/-- A summand of Racah's form with lower bounds $`\alpha_1, \ldots, \alpha_4` and upper bounds
$`\beta_1, \beta_2, \beta_3`: $`(-1)^z (z + 1)! / (\Pi_r (z - \alpha_r)! \Pi_s (\beta_s - z)!)` when
$`\alpha_r \le z \le \beta_s` for all $`r`, $`s`, and $`0` otherwise. -/
def racahSummand (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) : ℝ :=
  if α₁ ≤ z ∧ α₂ ≤ z ∧ α₃ ≤ z ∧ α₄ ≤ z ∧ z ≤ β₁ ∧ z ≤ β₂ ∧ z ≤ β₃ then
    (-1) ^ z * ((z + 1).factorial : ℝ) /
      (((z - α₁).factorial * (z - α₂).factorial * (z - α₃).factorial * (z - α₄).factorial *
        (β₁ - z).factorial * (β₂ - z).factorial * (β₃ - z).factorial : ℕ) : ℝ)
  else 0

/-- A summand of Racah's form, unfolded. -/
theorem racahSummand_def (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z =
      if α₁ ≤ z ∧ α₂ ≤ z ∧ α₃ ≤ z ∧ α₄ ≤ z ∧ z ≤ β₁ ∧ z ≤ β₂ ∧ z ≤ β₃ then
        (-1) ^ z * ((z + 1).factorial : ℝ) /
          (((z - α₁).factorial * (z - α₂).factorial * (z - α₃).factorial * (z - α₄).factorial *
            (β₁ - z).factorial * (β₂ - z).factorial * (β₃ - z).factorial : ℕ) : ℝ)
      else 0 :=
  (rfl)

/-- {name}`racahSummand` is invariant under the exchange of its second and third lower bounds
together with the exchange of its second and third upper bounds. -/
theorem racahSummand_swap (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₃ α₂ α₄ β₁ β₃ β₂ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₁, h₃, h₂, h₄, h₅, h₇, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₃, h₂, h₄, h₅, h₇, h₆⟩⟩ ?_ rfl
  push_cast
  ring

/-- {name}`racahSummand` is invariant under a cyclic permutation of its last three lower bounds
together with a cyclic permutation of its upper bounds. -/
theorem racahSummand_cycle (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₁ α₃ α₄ α₂ β₂ β₃ β₁ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₁, h₃, h₄, h₂, h₆, h₇, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₃, h₄, h₂, h₆, h₇, h₅⟩⟩ ?_ rfl
  push_cast
  ring

/-- {name}`racahSummand` is invariant under the reversal of its lower bounds. -/
theorem racahSummand_reverse (α₁ α₂ α₃ α₄ β₁ β₂ β₃ z : ℕ) :
    racahSummand α₄ α₃ α₂ α₁ β₁ β₂ β₃ z = racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z := by
  unfold racahSummand
  refine if_congr ⟨fun ⟨h₄, h₃, h₂, h₁, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₄, h₃, h₂, h₁, h₅, h₆, h₇⟩⟩ ?_ rfl
  push_cast
  ring

/-- Two sums of {name}`racahSummand` over ranges agree when their lengths and their seven bounds
agree; used to identify bounds that are equal only up to reordering the entries of their sums. -/
private theorem sum_racahSummand_congr {n n' α₁ α₂ α₃ α₄ β₁ β₂ β₃ α₁' α₂' α₃' α₄' β₁' β₂' β₃' : ℕ}
    (hn : n = n') (h₁ : α₁ = α₁') (h₂ : α₂ = α₂') (h₃ : α₃ = α₃') (h₄ : α₄ = α₄')
    (h₅ : β₁ = β₁') (h₆ : β₂ = β₂') (h₇ : β₃ = β₃') :
    ∑ z ∈ range n, racahSummand α₁ α₂ α₃ α₄ β₁ β₂ β₃ z =
      ∑ z ∈ range n', racahSummand α₁' α₂' α₃' α₄' β₁' β₂' β₃' z := by
  subst_vars
  rfl

/-- Racah's summand for the 6-j symbol, with the bound $`z \le (a + b + d + e) / 2` of the range of
its sum imposed, is a {name}`racahSummand`. -/
theorem ite_sixJTerm_eq_racahSummand (a b c d e f z : ℕ) :
    (if z ≤ (a + b + d + e) / 2 then sixJTerm a b c d e f z else 0) =
      racahSummand ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2)
        ((a + b + d + e) / 2) ((b + c + e + f) / 2) ((c + a + f + d) / 2) z := by
  rw [sixJTerm, ← ite_and, racahSummand]
  exact if_congr ⟨fun ⟨h₅, h₁, h₂, h₃, h₄, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₅, h₁, h₂, h₃, h₄, h₆, h₇⟩⟩ rfl rfl

/-- Racah's sum for the 6-j symbol as a sum of {name}`racahSummand` over the range
$`z \le a + b + c + d + e + f`, which is symmetric in the six entries. -/
private theorem sum_sixJTerm_eq_sum_racahSummand (a b c d e f : ℕ) :
    ∑ z ∈ range ((a + b + d + e) / 2 + 1), sixJTerm a b c d e f z =
      ∑ z ∈ range (a + b + c + d + e + f + 1),
        racahSummand ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2)
          ((a + b + d + e) / 2) ((b + c + e + f) / 2) ((c + a + f + d) / 2) z := by
  simp only [← ite_sixJTerm_eq_racahSummand]
  rw [← sum_subset (range_subset_range.2 (by omega : (a + b + d + e) / 2 + 1 ≤
    a + b + c + d + e + f + 1)) fun z _ hz ↦ ite_eq_right (by simpa [Nat.lt_succ_iff] using hz)]
  exact sum_congr rfl fun z hz ↦ (ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hz))).symm

/-! ### Symmetries -/

/-- *Exchange of two columns* \[Edmonds, (6.2.4)\]; DLMF 34.5.8:
$`\begin{Bmatrix} j_1 & j_2 & j_3 \\ l_1 & l_2 & l_3 \end{Bmatrix} = \begin{Bmatrix} j_2 & j_1 & j_3 \\ l_2 & l_1 & l_3 \end{Bmatrix}`.
-/
theorem sixJ_swap_columns (a b c d e f : ℕ) : sixJ a b c d e f = sixJ b a c e d f := by
  rw [sixJ_def, sixJ_def, sum_sixJTerm_eq_sum_racahSummand, sum_sixJTerm_eq_sum_racahSummand]
  refine if_congr ?_ ?_ rfl
  · rw [isTriad_comm b a, isTriad_comm b d, isTriad_comm e a, isTriad_comm e d]
    tauto
  · rw [triangleCoefficient_comm b a, triangleCoefficient_comm b d, triangleCoefficient_comm e a,
      triangleCoefficient_comm e d]
    -- Permute the bounds of the right-hand sum into the order of the left-hand one; they then
    -- agree up to reordering the entries of each bound.
    conv_rhs => rw [sum_congr rfl fun z _ ↦ racahSummand_swap ..]
    rw [sum_racahSummand_congr (n' := a + b + c + d + e + f + 1) (by omega)
      (show (b + a + c) / 2 = (a + b + c) / 2 by omega)
      (show (e + a + f) / 2 = (a + e + f) / 2 by omega)
      (show (b + d + f) / 2 = (d + b + f) / 2 by omega)
      (show (e + d + c) / 2 = (d + e + c) / 2 by omega)
      (show (b + a + e + d) / 2 = (a + b + d + e) / 2 by omega)
      (show (c + b + f + e) / 2 = (b + c + e + f) / 2 by omega)
      (show (a + c + d + f) / 2 = (c + a + f + d) / 2 by omega)]
    ring

/-- *Cyclic permutation of the columns* \[Edmonds, (6.2.4)\]:
$`\begin{Bmatrix} j_1 & j_2 & j_3 \\ l_1 & l_2 & l_3 \end{Bmatrix} = \begin{Bmatrix} j_2 & j_3 & j_1 \\ l_2 & l_3 & l_1 \end{Bmatrix}`.
-/
theorem sixJ_cycle_columns (a b c d e f : ℕ) : sixJ a b c d e f = sixJ b c a e f d := by
  rw [sixJ_def, sixJ_def, sum_sixJTerm_eq_sum_racahSummand, sum_sixJTerm_eq_sum_racahSummand]
  refine if_congr ?_ ?_ rfl
  · rw [← isTriad_rotate a b c, ← isTriad_rotate d b f, ← isTriad_rotate d e c,
      ← isTriad_rotate a e f]
    tauto
  · rw [← triangleCoefficient_rotate a b c, ← triangleCoefficient_rotate d b f,
      ← triangleCoefficient_rotate d e c, ← triangleCoefficient_rotate a e f]
    -- Permute the bounds of the right-hand sum into the order of the left-hand one; they then
    -- agree up to reordering the entries of each bound.
    conv_rhs => rw [sum_congr rfl fun z _ ↦ racahSummand_cycle ..]
    rw [sum_racahSummand_congr (n' := a + b + c + d + e + f + 1) (by omega)
      (show (b + c + a) / 2 = (a + b + c) / 2 by omega)
      (show (e + f + a) / 2 = (a + e + f) / 2 by omega)
      (show (b + f + d) / 2 = (d + b + f) / 2 by omega)
      (show (e + c + d) / 2 = (d + e + c) / 2 by omega) rfl rfl rfl]
    ring

/-- *Interchange of upper and lower entries in two columns* \[Edmonds, (6.2.5)\]; DLMF 34.5.8:
$`\begin{Bmatrix} j_1 & j_2 & j_3 \\ l_1 & l_2 & l_3 \end{Bmatrix} = \begin{Bmatrix} l_1 & l_2 & j_3 \\ j_1 & j_2 & l_3 \end{Bmatrix}`.
-/
theorem sixJ_swap_rows (a b c d e f : ℕ) : sixJ a b c d e f = sixJ d e c a b f := by
  rw [sixJ_def, sixJ_def, sum_sixJTerm_eq_sum_racahSummand, sum_sixJTerm_eq_sum_racahSummand]
  refine if_congr (by tauto) ?_ rfl
  -- Reverse the lower bounds of the right-hand sum into the order of the left-hand one; the
  -- upper bounds then agree up to reordering their entries.
  conv_rhs => rw [sum_congr rfl fun z _ ↦ racahSummand_reverse ..]
  rw [sum_racahSummand_congr (n' := a + b + c + d + e + f + 1) (by omega) rfl rfl rfl rfl
    (show (d + e + a + b) / 2 = (a + b + d + e) / 2 by omega)
    (show (e + c + b + f) / 2 = (b + c + e + f) / 2 by omega)
    (show (c + d + f + a) / 2 = (c + a + f + d) / 2 by omega)]
  ring

/-! ### A vanishing entry -/

/-- With a zero entry, the lower and upper bounds force Racah's sum to have a single term. -/
private theorem sum_sixJTerm_zero (a b c : ℕ) :
    ∑ z ∈ range ((a + b + 0 + c) / 2 + 1), sixJTerm a b c 0 c b z =
      sixJTerm a b c 0 c b ((a + b + c) / 2) := by
  apply sum_eq_single
  · intro z _ hne
    rw [sixJTerm_def]
    exact ite_eq_right (by omega)
  · intro hz
    exact absurd (mem_range.2 (by omega)) hz

/-- *A vanishing entry* \[Edmonds, (6.3.2)\]; DLMF 34.5.1:
$`\begin{Bmatrix} j_1 & j_2 & j_3 \\ 0 & j_3 & j_2 \end{Bmatrix} = (-1)^{j_1 + j_2 + j_3} / \sqrt{(2j_2 + 1)(2j_3 + 1)}`
for an admissible triple $`(j_1 j_2 j_3)`. -/
theorem sixJ_zero {a b c : ℕ} (h : IsTriad a b c) :
    sixJ a b c 0 c b = (-1) ^ ((a + b + c) / 2) / Real.sqrt ((b + 1) * (c + 1)) := by
  obtain ⟨x, y, w, rfl, rfl, rfl⟩ : ∃ x y w, a = y + w ∧ b = x + w ∧ c = x + y := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := isTriad_iff.1 h
    rw [Nat.even_iff] at h₄
    exact ⟨(b + c - a) / 2, (a + c - b) / 2, (a + b - c) / 2, by omega, by omega, by omega⟩
  have hs : (y + w + (x + w) + (x + y)) / 2 = x + y + w := by omega
  -- Evaluate the sole summand in the triangle-difference coordinates.
  have ht : sixJTerm (y + w) (x + w) (x + y) 0 (x + y) (x + w) (x + y + w) =
      (-1) ^ (x + y + w) * ((x + y + w + 1).factorial : ℝ) /
        ((y.factorial * w.factorial * x.factorial : ℕ) : ℝ) := by
    rw [sixJTerm_def, ite_eq_left (by omega)]
    calc
      _ = (-1) ^ (x + y + w) * ((x + y + w + 1).factorial : ℝ) /
          ((Nat.factorial 0 * Nat.factorial 0 * y.factorial * w.factorial *
            Nat.factorial 0 * x.factorial * Nat.factorial 0 : ℕ) : ℝ) := by
        congr <;> omega
      _ = _ := by simp only [Nat.factorial_zero, one_mul, mul_one]
  -- The two equal triangle coefficients cancel the factorials of that summand.
  rw [sixJ_def, ite_eq_left ⟨h, by simp only [isTriad_iff, Nat.even_iff]; omega,
    isTriad_zero_left.2 rfl, isTriad_zero_left.2 rfl⟩, triangleCoefficient_zero_left,
    triangleCoefficient_zero_left, triangleCoefficient_swap_right (y + w) (x + y),
    sum_sixJTerm_zero, hs, ht]
  have hsq : triangleCoefficient (y + w) (x + w) (x + y) ^ 2 =
      ((w.factorial * y.factorial * x.factorial : ℕ) : ℝ) /
        ((x + y + w + 1).factorial : ℝ) := by
    rw [sq_triangleCoefficient]
    congr <;> omega
  rw [← sq, hsq, Real.sqrt_mul (by positivity)]
  push_cast
  field_simp

end TauCeti.SU2
