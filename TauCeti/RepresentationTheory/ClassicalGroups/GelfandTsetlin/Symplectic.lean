/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Count
import Mathlib.Basic.Finite.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic Gelfand-Tsetlin patterns

The restriction $`\operatorname{Sp}_{2r} \downarrow \operatorname{Sp}_{2(r-1)}` is *not*
multiplicity-free, so the symplectic analogue of a Gelfand-Tsetlin pattern carries more than a chain
of interlacing rows. Following Zhelobenko, a *symplectic pattern* of rank $`r` has, for each
$`k = r, r - 1, \ldots, 1`, an _unprimed_ row $`a^{(k)} = (a_{0,k}, \ldots, a_{k-1,k})` and an
_intermediate_ row $`b^{(k)} = (b_{0,k}, \ldots, b_{k-1,k})`, both of length $`k`, arranged as

```
        a⁽ʳ⁾
        b⁽ʳ⁾
      a⁽ʳ⁻¹⁾
      b⁽ʳ⁻¹⁾
         ⋮
        a⁽¹⁾
        b⁽¹⁾
```

subject to the betweenness inequalities

* $`a_{i,k} \ge b_{i,k} \ge a_{i+1,k}` for $`i < k - 1` and $`a_{k-1,k} \ge b_{k-1,k} \ge 0`, that
  is, $`b^{(k)}` interlaces the row $`a^{(k)}` padded by a final zero;
* $`b_{i,k} \ge a_{i,k-1} \ge b_{i+1,k}` for $`i < k - 1`, that is, $`a^{(k-1)}` interlaces
  $`b^{(k)}`.

The top row $`a^{(r)}` is the highest weight $`\lambda`, and the unprimed row $`a^{(r-1)}` is the
highest weight of a constituent of the restriction of $`V_\lambda` to $`\operatorname{Sp}_{2(r-1)}`.
The intermediate row $`b^{(r)}` is genuine multiplicity data: by Zhelobenko's branching rule the
multiplicity of $`V_{\mu}` in the restriction of $`V_\lambda` is the number of rows $`b` with
$`(\lambda, 0) \succ b \succ \mu`, and forgetting the intermediate rows loses vectors already in the
standard module of $`\operatorname{Sp}_4`. Iterating the rule, the patterns with top row $`\lambda`
index a basis of the irreducible representation $`V_\lambda`, so their count is its dimension; this
file develops the combinatorics only, not the representations.

As for {name}`TauCeti.GTPattern`, both arrays are carried by unrestricted functions
$`\mathbb{N} \to \mathbb{N} \to \mathbb{Z}` that vanish off the triangle $`i < k \le r`, so two
patterns agreeing on the informative cells are equal. No sign condition is imposed: every entry is
nonnegative and every row weakly decreasing as a consequence of the inequalities
({forward}`TauCeti.SymplecticGTPattern.entry_nonneg`,
{forward}`TauCeti.SymplecticGTPattern.entry_antitone`), so only nonnegative dominant top rows occur
({forward}`TauCeti.SymplecticGTPattern.nonempty_topRow_eq_iff`).

The engine is {forward}`TauCeti.SymplecticGTPattern.truncateEquiv`: deleting the two top rows
identifies the patterns of rank $`r + 1` over $`\lambda` with a choice of intermediate row $`b`
interlacing $`(\lambda, 0)` together with a pattern of rank $`r` whose top row interlaces $`b`. It
gives the branching recursion for the count
({forward}`TauCeti.SymplecticGTPattern.card_topRow_succ`), the count $`\lambda_0 + 1` in rank one,
and the worked $`\operatorname{Sp}_4` counts of the standard, the second fundamental and the adjoint
module.

## Main definitions

* {forward_lean}`TauCeti.SymplecticGTPattern r`: symplectic Gelfand-Tsetlin patterns of rank $`r`.
* {forward}`TauCeti.SymplecticGTPattern.topRow` and
  {forward}`TauCeti.SymplecticGTPattern.topMidRow`: the top unprimed row (the highest weight) and
  the intermediate row below it.
* {forward}`TauCeti.SymplecticGTPattern.truncate` and {forward}`TauCeti.SymplecticGTPattern.extend`:
  deleting and prepending the two top rows.
* {forward}`TauCeti.midInterlacingFinset`: the intermediate rows between $`(\lambda, 0)` and $`\mu`,
  as a {name}`Finset`.

## Main results

* {forward}`TauCeti.SymplecticGTPattern.entry_nonneg` and
  {forward}`TauCeti.SymplecticGTPattern.entry_antitone`: entries are nonnegative and rows weakly
  decreasing.
* {forward}`TauCeti.SymplecticGTPattern.truncateEquiv`: the patterns over $`\lambda`, split by their
  top intermediate row.
* {forward}`TauCeti.SymplecticGTPattern.truncateFiberEquiv`: the patterns over $`\lambda` whose
  second unprimed row is $`\mu` are the intermediate rows between $`(\lambda, 0)` and $`\mu` times
  the patterns over $`\mu`.
* {forward}`TauCeti.SymplecticGTPattern.card_topRow_succ`: the branching recursion for the count.
* {forward}`TauCeti.card_midInterlacingFinset`: how many intermediate rows lie between
  $`(\lambda, 0)` and $`\mu`, explicitly {forward}`TauCeti.card_midInterlacingFinset_two` in rank
  two.
* {forward}`TauCeti.SymplecticGTPattern.nonempty_topRow_eq_iff`: a sequence is a top row exactly
  when it is weakly decreasing and nonnegative.
* {forward}`TauCeti.SymplecticGTPattern.card_topRow_zero` and
  {forward}`TauCeti.SymplecticGTPattern.card_topRow_one`: the counts in rank zero and one.
* {forward}`TauCeti.SymplecticGTPattern.card_topRow_two`: the rank-two count as an explicit sum,
  with the worked examples $`(1, 0)`, $`(1, 1)` and $`(2, 0)` giving $`4`, $`5` and $`10`.

## References

* D. P. Zhelobenko, _Classical groups. Spectral analysis of finite-dimensional representations_,
  Uspekhi Mat. Nauk *17* (1962), 27-120.
* A. I. Molev, _Gelfand-Tsetlin bases for classical Lie algebras_, in _Handbook of Algebra_
  Vol. 4 (2006), §3 (arXiv:math/0211289).
-/

public section

namespace TauCeti

/-! ### The intermediate rows between two rows -/

section MidInterlacing

variable {r : ℕ}

/-- The sequences $`b` with $`(l, 0) \succ b \succ m`, that is, interlacing {lean}`l` padded by a
final zero and interlaced by {lean}`m`, collected into a {name}`Finset`.

Each of the two interlacings bounds $`b` coordinatewise, so these sequences are the points of an
interval of the pointwise order on {lean}`Fin (r + 1) → ℤ`: at index $`j`, below by
$`\max l_{j+1} m_j` (by $`0` at the last index) and above by $`\min l_j m_{j-1}` (by $`l_0` at the
first index); {forward}`TauCeti.mem_midInterlacingFinset` is that identification. They are the
possible intermediate rows of a symplectic pattern between the unprimed rows {lean}`l` and
{lean}`m`. -/
def midInterlacingFinset (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ) : Finset (Fin (r + 1) → ℤ) :=
  Finset.Icc (Fin.snoc (fun i => max (l i.succ) (m i)) 0)
    (Fin.cons (l 0) fun i => min (l i.succ) (m i))

/-- The members of {lean}`TauCeti.midInterlacingFinset l m` are exactly the sequences {lean}`b` with
$`(l, 0) \succ b \succ m`. -/
@[simp]
theorem mem_midInterlacingFinset {l : Fin (r + 1) → ℤ} {m : Fin r → ℤ} {b : Fin (r + 1) → ℤ} :
    b ∈ midInterlacingFinset l m ↔ Interlaces b (Fin.snoc l 0) ∧ Interlaces m b := by
  simp only [midInterlacingFinset, Finset.mem_Icc, Pi.le_def, interlaces_succ_iff, forall_and]
  rw [Fin.forall_fin_succ' (P := fun j => Fin.snoc (α := fun _ => ℤ) _ 0 j ≤ b j),
    Fin.forall_fin_succ (P := fun j => b j ≤ Fin.cons (α := fun _ => ℤ) _ _ j),
    Fin.forall_fin_succ (P := fun j => b j ≤ Fin.snoc (α := fun _ => ℤ) l 0 j.castSucc),
    Fin.forall_fin_succ' (P := fun j => Fin.snoc (α := fun _ => ℤ) l 0 j.succ ≤ b j)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, Fin.succ_last,
    Fin.succ_castSucc, Fin.castSucc_zero, max_le_iff, le_min_iff, forall_and]
  tauto

/-- *How many intermediate rows lie between $`(l, 0)` and {lean}`m`*: the coordinatewise bounds are
independent, so the count is a product of interval lengths. For nonnegative dominant {lean}`l` and
{lean}`m`, Zhelobenko's branching rule reads it as the multiplicity of $`V_m` in the restriction of
$`V_l` along $`\operatorname{Sp}_{2r} \subset \operatorname{Sp}_{2(r+1)}`. -/
theorem card_midInterlacingFinset (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ) :
    (midInterlacingFinset l m).card = ∏ j : Fin (r + 1),
      ((Fin.cons (l 0) fun i => min (l i.succ) (m i) : Fin (r + 1) → ℤ) j + 1 -
        (Fin.snoc (fun i => max (l i.succ) (m i)) 0 : Fin (r + 1) → ℤ) j).toNat := by
  rw [midInterlacingFinset, Pi.card_Icc]
  exact Finset.prod_congr rfl fun j _ => Int.card_Icc _ _

/-- *The intermediate rows in rank two.* The rows $`b = (b_0, b_1)` with
$`(\lambda_0, \lambda_1, 0) \succ b \succ (\mu)` are cut out by the independent bounds
$`\max(\lambda_1, \mu) \le b_0 \le \lambda_0` and $`0 \le b_1 \le \min(\lambda_1, \mu)`. For
nonnegative dominant $`\lambda` and $`\mu \ge 0`, Zhelobenko's branching rule reads this count as
the multiplicity of the irreducible representation of highest weight $`\mu` in the restriction of
$`V_\lambda` from $`\operatorname{Sp}_4` to $`\operatorname{Sp}_2`. -/
theorem card_midInterlacingFinset_two (l : Fin 2 → ℤ) (m : Fin 1 → ℤ) :
    (midInterlacingFinset l m).card
      = (l 0 + 1 - max (l 1) (m 0)).toNat * (min (l 1) (m 0) + 1).toNat := by
  rw [card_midInterlacingFinset, Fin.prod_univ_two]
  simp [Fin.snoc]

end MidInterlacing

/-- A *symplectic Gelfand-Tsetlin pattern* of rank {lean}`r`: for each $`k \le r` an unprimed row
{forward}`TauCeti.SymplecticGTPattern.entry` $`(\cdot, k)` and an intermediate row
{forward}`TauCeti.SymplecticGTPattern.midEntry` $`(\cdot, k)`, both of length $`k`, such that the
intermediate row $`k` interlaces the unprimed row $`k` padded by a final zero and the unprimed row
$`k - 1` interlaces the intermediate row $`k`.

As for {name}`TauCeti.GTPattern`, the arrays are unrestricted functions
$`\mathbb{N} \to \mathbb{N} \to \mathbb{Z}` required to vanish off the triangle $`i < k \le r`. With
these zeros, the condition at the last cell of row $`k`,
$`\operatorname{midEntry}(k - 1, k) \ge \operatorname{entry}(k, k) = 0`, is the nonnegativity of the
padded interlacing. -/
structure SymplecticGTPattern (r : ℕ) where
  /-- {forward_lean (ns := TauCeti.SymplecticGTPattern)}`entry i k` is the $`i`-th entry of the
  unprimed row $`k`; the informative cells are $`i < k \le r`. -/
  entry : ℕ → ℕ → ℤ
  /-- {forward_lean (ns := TauCeti.SymplecticGTPattern)}`midEntry i k` is the $`i`-th entry of the
  intermediate row $`k`, lying between the unprimed rows $`k` and $`k - 1`; the informative cells
  are $`i < k \le r`. -/
  midEntry : ℕ → ℕ → ℤ
  /-- Cells of an unprimed row outside the triangle $`i < k \le r` carry no data. -/
  zeros' : ∀ {i k : ℕ}, r < k ∨ k ≤ i → entry i k = 0
  /-- Cells of an intermediate row outside the triangle $`i < k \le r` carry no data. -/
  midZeros' : ∀ {i k : ℕ}, r < k ∨ k ≤ i → midEntry i k = 0
  /-- The intermediate row {lean}`k` interlaces the unprimed row {lean}`k` padded by a zero:
  $`a_{i,k} \ge b_{i,k} \ge a_{i+1,k}`, with $`a_{k,k} = 0`. -/
  midInterlacing' : ∀ {i k : ℕ}, i < k → k ≤ r →
    midEntry i k ≤ entry i k ∧ entry (i + 1) k ≤ midEntry i k
  /-- The unprimed row {lean}`k` interlaces the intermediate row $`k + 1`:
  $`b_{i,k+1} \ge a_{i,k} \ge b_{i+1,k+1}`. -/
  interlacing' : ∀ {i k : ℕ}, i < k → k < r →
    entry i k ≤ midEntry i (k + 1) ∧ midEntry (i + 1) (k + 1) ≤ entry i k

namespace SymplecticGTPattern

variable {r : ℕ}

@[ext]
theorem ext {P P' : SymplecticGTPattern r} (h : ∀ i k, P.entry i k = P'.entry i k)
    (h' : ∀ i k, P.midEntry i k = P'.midEntry i k) : P = P' := by
  obtain ⟨a, b, _, _, _, _⟩ := P
  obtain ⟨a', b', _, _, _, _⟩ := P'
  obtain rfl : a = a' := funext fun i => funext (h i)
  obtain rfl : b = b' := funext fun i => funext (h' i)
  rfl

theorem entry_eq_zero (P : SymplecticGTPattern r) {i k : ℕ} (h : r < k ∨ k ≤ i) :
    P.entry i k = 0 :=
  P.zeros' h

theorem midEntry_eq_zero (P : SymplecticGTPattern r) {i k : ℕ} (h : r < k ∨ k ≤ i) :
    P.midEntry i k = 0 :=
  P.midZeros' h

/-- An unprimed row past the top row is empty. -/
@[simp]
theorem entry_eq_zero_of_lt (P : SymplecticGTPattern r) {i k : ℕ} (h : r < k) :
    P.entry i k = 0 :=
  P.entry_eq_zero (Or.inl h)

/-- An unprimed row {lean}`k` has no cell past its length {lean}`k`. -/
@[simp]
theorem entry_eq_zero_of_le (P : SymplecticGTPattern r) {i k : ℕ} (h : k ≤ i) :
    P.entry i k = 0 :=
  P.entry_eq_zero (Or.inr h)

/-- An intermediate row past the top row is empty. -/
@[simp]
theorem midEntry_eq_zero_of_lt (P : SymplecticGTPattern r) {i k : ℕ} (h : r < k) :
    P.midEntry i k = 0 :=
  P.midEntry_eq_zero (Or.inl h)

/-- An intermediate row {lean}`k` has no cell past its length {lean}`k`. -/
@[simp]
theorem midEntry_eq_zero_of_le (P : SymplecticGTPattern r) {i k : ℕ} (h : k ≤ i) :
    P.midEntry i k = 0 :=
  P.midEntry_eq_zero (Or.inr h)

/-! ### Rows are nonnegative and weakly decreasing -/

/-- The first padded interlacing inequality $`b_{i,k} \le a_{i,k}`.  It holds at every cell: off the
triangle both sides vanish. -/
theorem midEntry_le_entry (P : SymplecticGTPattern r) (i k : ℕ) : P.midEntry i k ≤ P.entry i k := by
  by_cases h : i < k ∧ k ≤ r
  · exact (P.midInterlacing' h.1 h.2).1
  · rw [P.midEntry_eq_zero (by omega), P.entry_eq_zero (by omega)]

/-- The second padded interlacing inequality $`a_{i+1,k} \le b_{i,k}`. At the last cell of the row
it is $`0 \le b_{k-1,k}`; off the triangle both sides vanish. -/
theorem entry_succ_le_midEntry (P : SymplecticGTPattern r) (i k : ℕ) :
    P.entry (i + 1) k ≤ P.midEntry i k := by
  by_cases h : i < k ∧ k ≤ r
  · exact (P.midInterlacing' h.1 h.2).2
  · rw [P.midEntry_eq_zero (by omega), P.entry_eq_zero (by omega)]

/-- Unprimed rows decrease weakly, in adjacent form. -/
theorem entry_succ_le_entry (P : SymplecticGTPattern r) (i k : ℕ) :
    P.entry (i + 1) k ≤ P.entry i k :=
  (P.entry_succ_le_midEntry i k).trans (P.midEntry_le_entry i k)

/-- Intermediate rows decrease weakly, in adjacent form. -/
theorem midEntry_succ_le_midEntry (P : SymplecticGTPattern r) (i k : ℕ) :
    P.midEntry (i + 1) k ≤ P.midEntry i k :=
  (P.midEntry_le_entry (i + 1) k).trans (P.entry_succ_le_midEntry i k)

/-- *Unprimed rows decrease weakly.*  This is a consequence of the padded interlacing of each
intermediate row, not a separate hypothesis on a pattern. -/
theorem entry_antitone (P : SymplecticGTPattern r) (k : ℕ) : Antitone fun i => P.entry i k :=
  antitone_nat_of_succ_le fun i => P.entry_succ_le_entry i k

/-- *Intermediate rows decrease weakly.* -/
theorem midEntry_antitone (P : SymplecticGTPattern r) (k : ℕ) :
    Antitone fun i => P.midEntry i k :=
  antitone_nat_of_succ_le fun i => P.midEntry_succ_le_midEntry i k

/-- *Every entry of an unprimed row is nonnegative.*  Rows decrease weakly down to the empty
cell $`a_{k,k} = 0`, so no sign condition has to be imposed on a pattern. -/
theorem entry_nonneg (P : SymplecticGTPattern r) (i k : ℕ) : 0 ≤ P.entry i k := by
  rcases le_or_gt i k with h | h
  · simpa using P.entry_antitone k h
  · rw [P.entry_eq_zero_of_le h.le]

/-- *Every entry of an intermediate row is nonnegative.* -/
theorem midEntry_nonneg (P : SymplecticGTPattern r) (i k : ℕ) : 0 ≤ P.midEntry i k :=
  (P.entry_nonneg (i + 1) k).trans (P.entry_succ_le_midEntry i k)

/-- The first interlacing inequality between rows, $`a_{i,k} \le b_{i,k+1}`, below the top row. -/
theorem entry_le_midEntry_succ (P : SymplecticGTPattern r) {i k : ℕ} (hk : k < r) :
    P.entry i k ≤ P.midEntry i (k + 1) := by
  rcases lt_or_ge i k with h | h
  · exact (P.interlacing' h hk).1
  · rw [P.entry_eq_zero_of_le h]
    exact P.midEntry_nonneg _ _

/-- The second interlacing inequality between rows, $`b_{i+1,k+1} \le a_{i,k}`. It holds at every
cell: off the triangle the left side vanishes and the right side is nonnegative. -/
theorem midEntry_succ_succ_le_entry (P : SymplecticGTPattern r) (i k : ℕ) :
    P.midEntry (i + 1) (k + 1) ≤ P.entry i k := by
  by_cases h : i < k ∧ k < r
  · exact (P.interlacing' h.1 h.2).2
  · rw [P.midEntry_eq_zero (by omega)]
    exact P.entry_nonneg i k

/-! ### The top rows -/

/-- The *top row* $`(a_{0,r}, \ldots, a_{r-1,r})` of a symplectic pattern: the highest weight it
refines. -/
def topRow (P : SymplecticGTPattern r) : Fin r → ℤ := fun i => P.entry i r

@[simp]
theorem topRow_apply (P : SymplecticGTPattern r) (i : Fin r) : P.topRow i = P.entry i r := (rfl)

/-- The *top intermediate row* $`(b_{0,r}, \ldots, b_{r-1,r})`, between the top row and the second
unprimed row: the multiplicity datum of the branching
$`\operatorname{Sp}_{2r} \downarrow \operatorname{Sp}_{2(r-1)}`. -/
def topMidRow (P : SymplecticGTPattern r) : Fin r → ℤ := fun i => P.midEntry i r

@[simp]
theorem topMidRow_apply (P : SymplecticGTPattern r) (i : Fin r) :
    P.topMidRow i = P.midEntry i r :=
  (rfl)

/-- The top row decreases weakly. -/
theorem topRow_antitone (P : SymplecticGTPattern r) : Antitone P.topRow :=
  fun _ _ h => P.entry_antitone r h

/-- The top row is nonnegative. -/
theorem topRow_nonneg (P : SymplecticGTPattern r) (i : Fin r) : 0 ≤ P.topRow i :=
  P.entry_nonneg i r

/-- The top intermediate row decreases weakly. -/
theorem topMidRow_antitone (P : SymplecticGTPattern r) : Antitone P.topMidRow :=
  fun _ _ h => P.midEntry_antitone r h

/-- The top intermediate row is nonnegative. -/
theorem topMidRow_nonneg (P : SymplecticGTPattern r) (i : Fin r) : 0 ≤ P.topMidRow i :=
  P.midEntry_nonneg i r

/-- The top row padded by a final zero is read off the top row of the array, whose cell $`a_{r,r}`
is empty. -/
theorem snoc_topRow_apply (P : SymplecticGTPattern r) (i : Fin (r + 1)) :
    Fin.snoc (α := fun _ => ℤ) P.topRow 0 i = P.entry i r := by
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- The top intermediate row interlaces the top row padded by a final zero. -/
theorem interlaces_snoc_topRow_topMidRow (P : SymplecticGTPattern r) :
    Interlaces P.topMidRow (Fin.snoc P.topRow 0) :=
  interlaces_succ_iff.mpr fun i => by
    rw [snoc_topRow_apply, snoc_topRow_apply]
    exact ⟨P.midEntry_le_entry i r, P.entry_succ_le_midEntry i r⟩

/-! ### Deleting and prepending the two top rows -/

/-- Delete the top unprimed row and the top intermediate row of a pattern of rank $`r + 1`. -/
def truncate (P : SymplecticGTPattern (r + 1)) : SymplecticGTPattern r where
  entry i k := if k ≤ r then P.entry i k else 0
  midEntry i k := if k ≤ r then P.midEntry i k else 0
  zeros' := by
    intro i k h
    split_ifs with hk
    · exact P.entry_eq_zero (by omega)
    · rfl
  midZeros' := by
    intro i k h
    split_ifs with hk
    · exact P.midEntry_eq_zero (by omega)
    · rfl
  midInterlacing' := by
    intro i k hik hk
    simp only [hk, ↓reduceIte]
    exact P.midInterlacing' hik (by omega)
  interlacing' := by
    intro i k hik hk
    have hk' : k + 1 ≤ r := hk
    simp only [hk.le, hk', ↓reduceIte]
    exact P.interlacing' hik (by omega)

@[simp]
theorem truncate_entry (P : SymplecticGTPattern (r + 1)) (i k : ℕ) :
    P.truncate.entry i k = if k ≤ r then P.entry i k else 0 :=
  (rfl)

@[simp]
theorem truncate_midEntry (P : SymplecticGTPattern (r + 1)) (i k : ℕ) :
    P.truncate.midEntry i k = if k ≤ r then P.midEntry i k else 0 :=
  (rfl)

/-- The top row of a truncated pattern is the second unprimed row of the original. -/
theorem topRow_truncate (P : SymplecticGTPattern (r + 1)) (i : Fin r) :
    P.truncate.topRow i = P.entry i r := by
  simp

/-- The top intermediate row of a truncated pattern is the second intermediate row of the
original. -/
theorem topMidRow_truncate (P : SymplecticGTPattern (r + 1)) (i : Fin r) :
    P.truncate.topMidRow i = P.midEntry i r := by
  simp

/-- The second unprimed row interlaces the top intermediate row. -/
theorem interlaces_topMidRow_topRow_truncate (P : SymplecticGTPattern (r + 1)) :
    Interlaces P.truncate.topRow P.topMidRow :=
  interlaces_succ_iff.mpr fun i => by
    rw [topRow_truncate]
    exact ⟨P.entry_le_midEntry_succ (by omega), P.midEntry_succ_succ_le_entry _ _⟩

/-- Prepend the top row {lean}`l` and the intermediate row {lean}`b` on top of a pattern of rank
{lean}`r`, provided {lean}`b` interlaces {lean}`l` padded by a zero and the top row of the pattern
interlaces {lean}`b`. -/
def extend (Q : SymplecticGTPattern r) (l b : Fin (r + 1) → ℤ)
    (hb : Interlaces b (Fin.snoc l 0)) (hQ : Interlaces Q.topRow b) :
    SymplecticGTPattern (r + 1) where
  entry i k := if k = r + 1 then (if hi : i < r + 1 then l ⟨i, hi⟩ else 0) else Q.entry i k
  midEntry i k := if k = r + 1 then (if hi : i < r + 1 then b ⟨i, hi⟩ else 0) else Q.midEntry i k
  zeros' := by
    intro i k h
    split_ifs with hk hi
    · omega
    · rfl
    · exact Q.entry_eq_zero (by omega)
  midZeros' := by
    intro i k h
    split_ifs with hk hi
    · omega
    · rfl
    · exact Q.midEntry_eq_zero (by omega)
  midInterlacing' := by
    intro i k hik hk
    by_cases hkr : k = r + 1
    · subst hkr
      have h₁ := hb.le_castSucc ⟨i, hik⟩
      have h₂ := hb.succ_le ⟨i, hik⟩
      rw [Fin.snoc_castSucc] at h₁
      simp only [Fin.succ_mk, Fin.snoc, Fin.castLT_mk, cast_eq] at h₂
      simp only [↓reduceIte, dite_eq_left hik]
      exact ⟨h₁, h₂⟩
    · simp only [hkr, ↓reduceIte]
      exact Q.midInterlacing' hik (by omega)
  interlacing' := by
    intro i k hik hk
    by_cases hkr : k = r
    · subst k
      have h₁ := hQ.le_castSucc ⟨i, hik⟩
      have h₂ := hQ.succ_le ⟨i, hik⟩
      simp only [topRow_apply, Fin.castSucc_mk, Fin.succ_mk] at h₁ h₂
      have hr : r ≠ r + 1 := by omega
      simp only [hr, ↓reduceIte, dite_eq_left (by omega : i < r + 1),
        dite_eq_left (by omega : i + 1 < r + 1)]
      exact ⟨h₁, h₂⟩
    · have h₁ : k ≠ r + 1 := by omega
      have h₂ : k + 1 ≠ r + 1 := by omega
      simp only [h₁, h₂, ↓reduceIte]
      exact Q.interlacing' hik (by omega)

section Extend

variable (Q : SymplecticGTPattern r) (l b : Fin (r + 1) → ℤ) (hb : Interlaces b (Fin.snoc l 0))
  (hQ : Interlaces Q.topRow b)

@[simp]
theorem extend_entry_of_ne {i k : ℕ} (hk : k ≠ r + 1) :
    (Q.extend l b hb hQ).entry i k = Q.entry i k :=
  ite_eq_right hk

@[simp]
theorem extend_midEntry_of_ne {i k : ℕ} (hk : k ≠ r + 1) :
    (Q.extend l b hb hQ).midEntry i k = Q.midEntry i k :=
  ite_eq_right hk

@[simp]
theorem extend_entry_top {i : ℕ} (hi : i < r + 1) :
    (Q.extend l b hb hQ).entry i (r + 1) = l ⟨i, hi⟩ := by
  simp only [extend, ↓reduceIte, dite_eq_left hi]

@[simp]
theorem extend_midEntry_top {i : ℕ} (hi : i < r + 1) :
    (Q.extend l b hb hQ).midEntry i (r + 1) = b ⟨i, hi⟩ := by
  simp only [extend, ↓reduceIte, dite_eq_left hi]

@[simp]
theorem topRow_extend : (Q.extend l b hb hQ).topRow = l :=
  funext fun i => extend_entry_top Q l b hb hQ i.isLt

@[simp]
theorem topMidRow_extend : (Q.extend l b hb hQ).topMidRow = b :=
  funext fun i => extend_midEntry_top Q l b hb hQ i.isLt

@[simp]
theorem truncate_extend : (Q.extend l b hb hQ).truncate = Q := by
  ext i k
  · rw [truncate_entry]
    split_ifs with hk
    · exact extend_entry_of_ne Q l b hb hQ (by omega)
    · exact (Q.entry_eq_zero_of_lt (by omega)).symm
  · rw [truncate_midEntry]
    split_ifs with hk
    · exact extend_midEntry_of_ne Q l b hb hQ (by omega)
    · exact (Q.midEntry_eq_zero_of_lt (by omega)).symm

@[simp]
theorem extend_truncate (P : SymplecticGTPattern (r + 1)) :
    P.truncate.extend P.topRow P.topMidRow P.interlaces_snoc_topRow_topMidRow
      P.interlaces_topMidRow_topRow_truncate = P := by
  ext i k
  · by_cases hk : k = r + 1
    · subst hk
      by_cases hi : i < r + 1
      · rw [extend_entry_top _ _ _ _ _ hi, topRow_apply]
      · rw [P.entry_eq_zero_of_le (by omega)]
        simp only [extend, ↓reduceIte, dite_eq_right hi]
    · rw [extend_entry_of_ne _ _ _ _ _ hk, truncate_entry]
      split_ifs with hkr
      · rfl
      · exact (P.entry_eq_zero_of_lt (by omega)).symm
  · by_cases hk : k = r + 1
    · subst hk
      by_cases hi : i < r + 1
      · rw [extend_midEntry_top _ _ _ _ _ hi, topMidRow_apply]
      · rw [P.midEntry_eq_zero_of_le (by omega)]
        simp only [extend, ↓reduceIte, dite_eq_right hi]
    · rw [extend_midEntry_of_ne _ _ _ _ _ hk, truncate_midEntry]
      split_ifs with hkr
      · rfl
      · exact (P.midEntry_eq_zero_of_lt (by omega)).symm

end Extend

/-! ### The patterns over a top row, split by the intermediate row -/

/-- *Deleting the two top rows is a bijection.* The symplectic patterns of rank $`r + 1` and top row
{lean}`l` are exactly the choices of an intermediate row $`b` interlacing {lean}`l` padded by a
zero, together with a pattern of rank {lean}`r` whose top row interlaces $`b`.

For a nonnegative dominant {lean}`l` this is the combinatorial form of the branching
$`\operatorname{Sp}_{2(r+1)} \downarrow \operatorname{Sp}_{2r}`: the constituents of the restriction
of $`V_l` are indexed by the possible second unprimed rows, each appearing once for every
intermediate row $`b` between them and {lean}`l`. -/
def truncateEquiv (l : Fin (r + 1) → ℤ) :
    {P : SymplecticGTPattern (r + 1) // P.topRow = l} ≃
      Σ b : interlacingFinset (Fin.snoc l 0),
        {Q : SymplecticGTPattern r // Interlaces Q.topRow (b : Fin (r + 1) → ℤ)} where
  toFun P := ⟨⟨P.val.topMidRow, mem_interlacingFinset.mpr (by
      have h := P.val.interlaces_snoc_topRow_topMidRow
      rwa [P.property] at h)⟩,
    ⟨P.val.truncate, P.val.interlaces_topMidRow_topRow_truncate⟩⟩
  invFun x := ⟨x.2.val.extend l x.1 (mem_interlacingFinset.mp x.1.property) x.2.property, by simp⟩
  left_inv := by
    rintro ⟨P, rfl⟩
    exact Subtype.ext (extend_truncate P)
  right_inv x := Sigma.subtype_ext (Subtype.ext (by simp)) (by simp)

@[simp]
theorem truncateEquiv_apply_fst_coe (l : Fin (r + 1) → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l}) :
    ((truncateEquiv l P).1 : Fin (r + 1) → ℤ) = P.val.topMidRow :=
  (rfl)

@[simp]
theorem truncateEquiv_apply_snd_coe (l : Fin (r + 1) → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l}) :
    (truncateEquiv l P).2.val = P.val.truncate :=
  (rfl)

@[simp]
theorem truncateEquiv_symm_apply_coe (l : Fin (r + 1) → ℤ)
    (x : Σ b : interlacingFinset (Fin.snoc l 0),
      {Q : SymplecticGTPattern r // Interlaces Q.topRow (b : Fin (r + 1) → ℤ)}) :
    ((truncateEquiv l).symm x).val = x.2.val.extend l x.1 (mem_interlacingFinset.mp x.1.property)
        x.2.property :=
  (rfl)

/-- *The patterns over {lean}`l`, sorted by their top intermediate row and their second unprimed
row.* This is {name}`TauCeti.SymplecticGTPattern.truncateEquiv` with the pattern of rank {lean}`r`
further indexed by its own top row. -/
def truncateSigmaEquiv (l : Fin (r + 1) → ℤ) :
    {P : SymplecticGTPattern (r + 1) // P.topRow = l} ≃
      Σ b : interlacingFinset (Fin.snoc l 0), Σ m : interlacingFinset (b : Fin (r + 1) → ℤ),
        {Q : SymplecticGTPattern r // Q.topRow = (m : Fin r → ℤ)} :=
  (truncateEquiv l).trans
    (Equiv.sigmaCongrRight fun _ =>
      (Equiv.sigmaSubtypeFiberEquivSubtype topRow fun _ => mem_interlacingFinset.symm).symm)

@[simp]
theorem truncateSigmaEquiv_apply_fst_coe (l : Fin (r + 1) → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l}) :
    ((truncateSigmaEquiv l P).1 : Fin (r + 1) → ℤ) = P.val.topMidRow :=
  (rfl)

@[simp]
theorem truncateSigmaEquiv_apply_snd_fst_coe (l : Fin (r + 1) → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l}) :
    ((truncateSigmaEquiv l P).2.1 : Fin r → ℤ) = P.val.truncate.topRow :=
  (rfl)

@[simp]
theorem truncateSigmaEquiv_apply_snd_snd_coe (l : Fin (r + 1) → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l}) :
    (truncateSigmaEquiv l P).2.2.val = P.val.truncate :=
  (rfl)

@[simp]
theorem truncateSigmaEquiv_symm_apply_coe (l : Fin (r + 1) → ℤ)
    (x : Σ b : interlacingFinset (Fin.snoc l 0), Σ m : interlacingFinset (b : Fin (r + 1) → ℤ),
      {Q : SymplecticGTPattern r // Q.topRow = (m : Fin r → ℤ)}) :
    ((truncateSigmaEquiv l).symm x).val = x.2.2.val.extend l x.1
        (mem_interlacingFinset.mp x.1.property)
      (by rw [x.2.2.property]; exact mem_interlacingFinset.mp x.2.1.property) :=
  (rfl)

/-- *The multiplicity data of the branching.* The patterns of rank $`r + 1` with top row {lean}`l`
and second unprimed row {lean}`m` are the intermediate rows $`b` with $`(l, 0) \succ b \succ m`,
times the patterns of rank {lean}`r` with top row {lean}`m`. For nonnegative dominant {lean}`l` and
{lean}`m`, Zhelobenko's branching rule reads the first factor as the multiplicity of $`V_m` in the
restriction of $`V_l` along $`\operatorname{Sp}_{2r} \subset \operatorname{Sp}_{2(r+1)}`. -/
def truncateFiberEquiv (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ) :
    {P : SymplecticGTPattern (r + 1) // P.topRow = l ∧ P.truncate.topRow = m} ≃
      midInterlacingFinset l m × {Q : SymplecticGTPattern r // Q.topRow = m} where
  toFun P := (⟨P.val.topMidRow, mem_midInterlacingFinset.mpr
      ⟨by have h := P.val.interlaces_snoc_topRow_topMidRow; rwa [P.property.1] at h,
        by have h := P.val.interlaces_topMidRow_topRow_truncate; rwa [P.property.2] at h⟩⟩,
    ⟨P.val.truncate, P.property.2⟩)
  invFun x := ⟨x.2.val.extend l x.1 (mem_midInterlacingFinset.mp x.1.property).1
      (by rw [x.2.property]; exact (mem_midInterlacingFinset.mp x.1.property).2),
    by simp, by simpa using x.2.property⟩
  left_inv := by
    rintro ⟨P, rfl, rfl⟩
    exact Subtype.ext (extend_truncate P)
  right_inv x := Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp))

@[simp]
theorem truncateFiberEquiv_apply_fst_coe (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l ∧ P.truncate.topRow = m}) :
    ((truncateFiberEquiv l m P).1 : Fin (r + 1) → ℤ) = P.val.topMidRow :=
  (rfl)

@[simp]
theorem truncateFiberEquiv_apply_snd_coe (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ)
    (P : {P : SymplecticGTPattern (r + 1) // P.topRow = l ∧ P.truncate.topRow = m}) :
    (truncateFiberEquiv l m P).2.val = P.val.truncate :=
  (rfl)

@[simp]
theorem truncateFiberEquiv_symm_apply_coe (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ)
    (x : midInterlacingFinset l m × {Q : SymplecticGTPattern r // Q.topRow = m}) :
    ((truncateFiberEquiv l m).symm x).val = x.2.val.extend l x.1
        (mem_midInterlacingFinset.mp x.1.property).1
      (by rw [x.2.property]; exact (mem_midInterlacingFinset.mp x.1.property).2) :=
  (rfl)

/-! ### Finitely many patterns share a top row -/

/-- In rank zero there is exactly one pattern, the empty one. -/
instance : Unique (SymplecticGTPattern 0) where
  default :=
    { entry := fun _ _ => 0
      midEntry := fun _ _ => 0
      zeros' := fun _ => rfl
      midZeros' := fun _ => rfl
      midInterlacing' := fun _ hk => by omega
      interlacing' := fun _ hk => by omega }
  uniq P := by
    ext i k
    · exact P.entry_eq_zero (by omega)
    · exact P.midEntry_eq_zero (by omega)

/-- *Only finitely many patterns share a top row*, by induction on the rank through
{name}`TauCeti.SymplecticGTPattern.truncateSigmaEquiv`. -/
instance finite_topRow_eq (l : Fin r → ℤ) : Finite {P : SymplecticGTPattern r // P.topRow = l} := by
  induction r with
  | zero => infer_instance
  | succ r ih => exact Finite.of_equiv _ (truncateSigmaEquiv l).symm

/-- Only finitely many patterns share their two top unprimed rows. -/
instance finite_topRow_eq_and_topRow_truncate_eq (l : Fin (r + 1) → ℤ) (m : Fin r → ℤ) :
    Finite {P : SymplecticGTPattern (r + 1) // P.topRow = l ∧ P.truncate.topRow = m} :=
  Finite.of_equiv _ (truncateFiberEquiv l m).symm

/-- In rank zero the empty pattern is the only pattern over the empty top row. -/
instance uniqueTopRowZero (l : Fin 0 → ℤ) : Unique {P : SymplecticGTPattern 0 // P.topRow = l} where
  default := ⟨default, Subsingleton.elim _ _⟩
  uniq _ := Subtype.ext (Subsingleton.elim _ _)

/-! ### Counting the patterns over a top row -/

/-- *The branching recursion for the count.* The symplectic patterns of rank $`r + 1` and top row
{lean}`l` are counted by the patterns of rank {lean}`r`, summed over the intermediate rows $`b`
interlacing {lean}`l` padded by a zero and the rows $`m` interlacing $`b`.

For a nonnegative dominant {lean}`l` this is the combinatorial shadow of the restriction
$`\operatorname{Sp}_{2(r+1)} \downarrow \operatorname{Sp}_{2r}`; unlike the $`\operatorname{GL}`
recursion {name}`TauCeti.GTPattern.card_topRow_succ`, a row $`m` can be reached through several
intermediate rows $`b`, the multiplicity of $`V_m` in the restriction. -/
theorem card_topRow_succ (l : Fin (r + 1) → ℤ) :
    Nat.card {P : SymplecticGTPattern (r + 1) // P.topRow = l}
      = ∑ b ∈ interlacingFinset (Fin.snoc l 0), ∑ m ∈ interlacingFinset b,
          Nat.card {Q : SymplecticGTPattern r // Q.topRow = m} := by
  rw [Nat.card_congr (truncateSigmaEquiv l), Nat.card_sigma,
    ← Finset.sum_attach (interlacingFinset (Fin.snoc l 0))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.card_sigma]
  exact Finset.sum_attach (interlacingFinset (b : Fin (r + 1) → ℤ))
    fun m => Nat.card {Q : SymplecticGTPattern r // Q.topRow = m}

/-- *The count in rank zero*: the empty pattern, the trivial representation of
$`\operatorname{Sp}_0`. -/
theorem card_topRow_zero (l : Fin 0 → ℤ) :
    Nat.card {P : SymplecticGTPattern 0 // P.topRow = l} = 1 :=
  Nat.card_unique

/-- *The count in rank one.* A pattern of rank one with top row $`(\lambda_0)` is its single
intermediate entry $`\lambda_0 \ge b \ge 0`, so there are $`\operatorname{toNat}(\lambda_0 + 1)` of
them. For $`\lambda_0 \ge 0` this is the dimension $`\lambda_0 + 1` of the irreducible
representation of $`\operatorname{Sp}_2 = \operatorname{SL}_2` of highest weight $`\lambda_0`. -/
theorem card_topRow_one (l : Fin 1 → ℤ) :
    Nat.card {P : SymplecticGTPattern 1 // P.topRow = l} = (l 0 + 1).toNat := by
  simp only [card_topRow_succ, card_topRow_zero, Finset.sum_const, card_interlacingFinset,
    Finset.univ_eq_empty, Finset.prod_empty, smul_eq_mul, mul_one]
  simp [Fin.snoc]

/-- *The count in rank two*, as an explicit sum over the two entries $`b_0 \ge b_1` of the top
intermediate row and the entry $`m` of the second unprimed row, each contributing the $`m + 1`
patterns of rank one over $`m`. -/
theorem card_topRow_two (l : Fin 2 → ℤ) :
    Nat.card {P : SymplecticGTPattern 2 // P.topRow = l}
      = ∑ b₀ ∈ Finset.Icc (l 1) (l 0), ∑ b₁ ∈ Finset.Icc 0 (l 1), ∑ m ∈ Finset.Icc b₁ b₀,
          (m + 1).toNat := by
  rw [card_topRow_succ, ← Finset.sum_product']
  refine Finset.sum_equiv (piFinTwoEquiv fun _ => ℤ) (fun b => ?_) fun b _ => ?_
  · simp [Fin.forall_fin_two, Fin.snoc]
    tauto
  · refine Finset.sum_equiv (Equiv.funUnique (Fin 1) ℤ) (fun m => ?_) fun m _ => card_topRow_one m
    simp [mem_interlacingFinset, and_comm]

/-- *The standard representation of $`\operatorname{Sp}_4`.* The top row $`(1, 0)` carries $`4`
patterns. -/
theorem card_topRow_two_one_zero :
    Nat.card {P : SymplecticGTPattern 2 // P.topRow = ![1, 0]} = 4 := by
  rw [card_topRow_two]
  decide

/-- *The second fundamental representation of $`\operatorname{Sp}_4`.* The top row $`(1, 1)` carries
$`5` patterns, the dimension of the traceless part of $`\Lambda^2 \mathbb{C}^4`. -/
theorem card_topRow_two_one_one :
    Nat.card {P : SymplecticGTPattern 2 // P.topRow = ![1, 1]} = 5 := by
  rw [card_topRow_two]
  decide

/-- *The adjoint representation of $`\operatorname{Sp}_4`.* The top row $`(2, 0)` carries $`10`
patterns, the dimension of $`\operatorname{Sym}^2 \mathbb{C}^4 \cong \mathfrak{sp}_4`. -/
theorem card_topRow_two_two_zero :
    Nat.card {P : SymplecticGTPattern 2 // P.topRow = ![2, 0]} = 10 := by
  rw [card_topRow_two]
  decide

/-- *The intermediate row is multiplicity data.* Of the $`4` patterns over the standard
representation $`(1, 0)` of $`\operatorname{Sp}_4`, the $`2` whose second unprimed row is the
trivial weight $`(0)` of $`\operatorname{Sp}_2` differ only in their intermediate row, $`(1, 0)` or
$`(0, 0)`: the trivial representation occurs twice in the restriction. Forgetting the intermediate
rows would lose one of them. -/
theorem card_topRow_two_one_zero_truncate_zero :
    Nat.card {P : SymplecticGTPattern 2 // P.topRow = ![1, 0] ∧ P.truncate.topRow = ![0]} = 2 := by
  rw [Nat.card_congr (truncateFiberEquiv _ _), Nat.card_prod, Nat.card_eq_finsetCard,
    card_midInterlacingFinset_two, card_topRow_one]
  decide

/-- The other $`2` patterns over $`(1, 0)` have second unprimed row $`(1)`: a single intermediate
row $`(1, 0)`, over the $`2` patterns of the standard representation of $`\operatorname{Sp}_2`.
Together with {name}`TauCeti.SymplecticGTPattern.card_topRow_two_one_zero_truncate_zero` this is
$`4 = 1 + 1 + 2`.
-/
theorem card_topRow_two_one_zero_truncate_one :
    Nat.card {P : SymplecticGTPattern 2 // P.topRow = ![1, 0] ∧ P.truncate.topRow = ![1]} = 2 := by
  rw [Nat.card_congr (truncateFiberEquiv _ _), Nat.card_prod, Nat.card_eq_finsetCard,
    card_midInterlacingFinset_two, card_topRow_one]
  decide

/-! ### Which sequences are top rows -/

/-- *A sequence is the top row of a pattern exactly when it is weakly decreasing and nonnegative*,
that is, when it is a dominant weight of $`\operatorname{Sp}_{2r}` in the coordinates of the
standard torus. Conversely to {name}`TauCeti.SymplecticGTPattern.topRow_antitone` and
{name}`TauCeti.SymplecticGTPattern.topRow_nonneg`, such an {lean}`l` admits itself as intermediate
row and {forward_lean}`l ∘ Fin.castSucc` as second unprimed row, so a pattern over it is built
inductively. -/
theorem nonempty_topRow_eq_iff (l : Fin r → ℤ) :
    Nonempty {P : SymplecticGTPattern r // P.topRow = l} ↔ Antitone l ∧ ∀ i, 0 ≤ l i := by
  refine ⟨fun ⟨⟨P, hP⟩⟩ => hP ▸ ⟨P.topRow_antitone, P.topRow_nonneg⟩, ?_⟩
  induction r with
  | zero => exact fun _ => inferInstance
  | succ r ih =>
    rintro ⟨hl, hl₀⟩
    obtain ⟨⟨Q, hQ⟩⟩ := ih (fun i => l i.castSucc)
      ⟨fun _ _ hij => hl (Fin.castSucc_le_castSucc_iff.mpr hij), fun i => hl₀ _⟩
    have hb : Interlaces l (Fin.snoc l 0) := interlaces_succ_iff.mpr fun i => by
      rw [Fin.snoc_castSucc]
      refine ⟨le_rfl, ?_⟩
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last]; exact hl₀ _
      | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hl i.castSucc_le_succ
    have hQ' : Interlaces Q.topRow l :=
      interlaces_succ_iff.mpr fun i => by rw [hQ]; exact ⟨le_rfl, hl i.castSucc_le_succ⟩
    exact ⟨⟨Q.extend l l hb hQ', by simp⟩⟩

/-- *A top row is counted at least once exactly when it is weakly decreasing and nonnegative.* -/
theorem card_topRow_pos_iff (l : Fin r → ℤ) :
    0 < Nat.card {P : SymplecticGTPattern r // P.topRow = l} ↔ Antitone l ∧ ∀ i, 0 ≤ l i := by
  rw [Nat.card_pos_iff, and_iff_left (finite_topRow_eq l), nonempty_topRow_eq_iff]

end SymplecticGTPattern

end TauCeti
