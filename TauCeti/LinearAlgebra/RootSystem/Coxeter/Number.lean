/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Classical
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Eigen
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.NumberOfRoots
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
import TauCeti.RingTheory.Polynomial.Cyclotomic.Exponents
import TauCeti.RingTheory.Polynomial.Vieta
import TauCeti.RingTheory.RootsOfUnity.Complex.Exp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Coxeter number, exponents, root counts, and coprime-exponent Galois conjugacy

This file packages the Coxeter number {forward}`TauCeti.DynkinType.coxeterNumber`, the exponent list
{forward}`TauCeti.DynkinType.exponents`, and the fundamental degrees
{forward}`TauCeti.DynkinType.degrees` across all crystallographic
{forward_lean (ns := TauCeti.DynkinType)}`DynkinType`s, proves the combinatorial identities relating
{forward_lean (ns := TauCeti.DynkinType)}`numRoots`, $`\operatorname{rank}`,
{forward (full := TauCeti.DynkinType.coxeterNumber)}`coxeterNumber`,
{forward (full := TauCeti.DynkinType.exponents)}`exponents`, and
{forward (full := TauCeti.DynkinType.degrees)}`degrees`, and combines
{module}`TauCeti.LinearAlgebra.RootSystem.FiniteType.NumberOfRoots` and the Cartan–Killing
classification with the classical and exceptional Coxeter calculations into uniform theorems for
irreducible reduced crystallographic finite root systems:

* *Order of any Coxeter element*: $`\operatorname{orderOf}(\operatorname{wordProd}(P, b, l))` equals
  the Coxeter number of $`\operatorname{classifiedDynkinType}(b)`, independent of both the base $`b`
  and the ordering $`l` of its simple reflections.
* *Root-count and exponent-sum formulas*:
  $`|\iota| = |\operatorname{support}(b)| \cdot \operatorname{orderOf}(\operatorname{wordProd}(P, b, l))`
  ($`\operatorname{orderOf}(\operatorname{wordProd}(P, b, l)) = |\iota| / |\operatorname{support}(b)|`),
  $`2 \cdot |\operatorname{posRoots}(P, b)| = |\operatorname{support}(b)| \cdot \operatorname{orderOf}(\operatorname{wordProd}(P, b, l))`,
  and the exponents of $`\operatorname{classifiedDynkinType}(b)` sum to
  $`|\operatorname{posRoots}(P, b)|`.
* *Eigenvalues with multiplicity*: over $`\mathbb{C}`, the root multiset of
  $`\operatorname{charpoly}(\operatorname{weylGroupRootRep}_P(\operatorname{wordProd}(P, b, l)))`
  consists of $`\exp(2\pi i e / h)` as $`e` runs over the exponents of
  $`\operatorname{classifiedDynkinType}(b)`.
* *Galois conjugacy of coprime exponents*: for every valid Dynkin type, every natural number
  $`a < h` coprime to $`h` is an exponent ({forward}`TauCeti.DynkinType.mem_exponents_of_coprime`),
  so $`\exp(2\pi i a / h)` is always a Coxeter eigenvalue
  ({forward}`RootPairing.Base.mem_roots_charpoly_weylGroupRootRep_wordProd_of_coprime`).

## Main definitions

* {forward}`TauCeti.DynkinType.coxeterNumber`: the Coxeter number $`h` of a
  {forward_lean (ns := TauCeti.DynkinType)}`DynkinType`.
* {forward}`TauCeti.DynkinType.exponents`: the list of exponents $`m_1, \ldots, m_r` of a
  {forward_lean (ns := TauCeti.DynkinType)}`DynkinType`.
* {forward}`TauCeti.DynkinType.degrees`: the list of fundamental invariant degrees $`d_i = m_i + 1`.

## Main results

* {forward}`TauCeti.DynkinType.injOn_rank_coxeterNumber`: a valid simply-laced Dynkin type is
  determined by its rank and its Coxeter number.
* {forward}`TauCeti.DynkinType.numRoots_eq_rank_mul_coxeterNumber`,
  {forward}`TauCeti.DynkinType.coxeterNumber_eq_numRoots_div_rank`,
  {forward}`TauCeti.DynkinType.two_mul_sum_exponents_eq_numRoots`,
  {forward}`TauCeti.DynkinType.sum_exponents`, {forward}`TauCeti.DynkinType.sum_degrees`,
  {forward}`TauCeti.DynkinType.perm_map_sub_exponents`, and
  {forward}`TauCeti.DynkinType.coxeterNumber_sub_one_mem_exponents`: $`|\Phi| = r \cdot h`,
  $`h = |\Phi| / r`, $`2 \sum m_i = |\Phi|`, $`\sum d_i = |\Phi^+| + r`, the duality permutation
  $`m_i \mapsto h - m_i`, and $`h - 1 \in \operatorname{exponents}`.
* {forward}`TauCeti.HasCartanType.natCard_eq_card_support_mul_orderOf_wordProd`,
  {forward}`TauCeti.HasCartanType.orderOf_wordProd_eq_natCard_div_card_support`,
  {forward}`TauCeti.HasCartanType.sum_exponents_eq_ncard_posRoots`,
  {forward}`TauCeti.HasCartanType.sum_degrees_eq_ncard_posRoots_add_card_support`,
  {forward}`TauCeti.HasCartanType.natCard_eq_card_support_mul_coxeterNumber`, and
  {forward}`TauCeti.HasCartanType.coxeterNumber_eq_natCard_div_card_support`: root-count and
  degree-sum identities for any reduced crystallographic root pairing with a base of valid Cartan
  type $`t`.
* {forward}`TauCeti.DynkinType.mem_exponents_of_coprime`: every natural number $`a < h` coprime to
  $`h` is an exponent of a valid {forward_lean (ns := TauCeti.DynkinType)}`DynkinType`.
* {forward}`TauCeti.Coxeter.roots_charpoly_coxeterElement`,
  {forward}`TauCeti.Coxeter.map_charpoly_coxeterElement_eq_prod`,
  {forward}`TauCeti.Coxeter.mem_roots_charpoly_coxeterElement_of_coprime`, and
  {forward}`TauCeti.HasCartanType.mem_roots_charpoly_of_actsBy_of_coprime`: complex eigenvalue
  multisets, linear factorizations over rational domains, and primitive-root containment for
  canonical Cartan Coxeter matrices and {name (full := RootPairing.Base.ActsBy)}`ActsBy` matrices.
* {forward}`RootPairing.Base.orderOf_wordProd_eq_orderOf_wordProd`,
  {forward}`RootPairing.Base.two_le_orderOf_wordProd`,
  {forward}`RootPairing.Base.natCard_eq_card_support_mul_orderOf_wordProd`,
  {forward}`RootPairing.Base.orderOf_wordProd_eq_natCard_div_card_support`,
  {forward}`RootPairing.Base.sum_exponents_eq_ncard_posRoots`,
  {forward}`RootPairing.Base.sum_degrees_classifiedDynkinType_eq_ncard_posRoots_add_card_support`,
  {forward}`RootPairing.Base.coxeterNumber_classifiedDynkinType_eq_natCard_div_card_support`,
  {forward}`RootPairing.Base.roots_charpoly_of_actsBy`,
  {forward}`RootPairing.Base.mem_roots_charpoly_of_actsBy_of_coprime`,
  {forward}`RootPairing.Base.exp_two_pi_I_div_orderOf_mem_roots_charpoly_of_actsBy`, and
  {forward}`RootPairing.Base.roots_charpoly_weylGroupRootRep_wordProd`: unconditional theorems for
  any irreducible reduced crystallographic finite root system.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. V, §6.2, and Ch. VI, §1.11.
* J. E. Humphreys, _Reflection Groups and Coxeter Groups_, Cambridge University Press (1990),
  §§ 3.16–3.20.
-/

public section

open Function Matrix Polynomial RootPairing Set TauCeti

namespace TauCeti

namespace DynkinType

/-! ### The Coxeter number and exponents of a Dynkin type -/

/-- The *Coxeter number* $`h` of a {name}`DynkinType`: $`n + 1` for $`A_n`, $`2n` for $`B_n` and
$`C_n`, $`2(n - 1)` for $`D_n`, and $`12, 18, 30, 12, 6` for $`E_6, E_7, E_8, F_4, G_2`. -/
def coxeterNumber : DynkinType → ℕ
  | .A n => n + 1
  | .B n | .C n => 2 * n
  | .D n => 2 * (n - 1)
  | .E6 => 12
  | .E7 => 18
  | .E8 => 30
  | .F4 => 12
  | .G2 => 6

/-- The Coxeter number of $`A_n` is $`n + 1`. -/
@[simp] theorem coxeterNumber_A (n : ℕ) : (A n).coxeterNumber = n + 1 := (rfl)
/-- The Coxeter number of $`B_n` is $`2 \cdot n`. -/
@[simp] theorem coxeterNumber_B (n : ℕ) : (B n).coxeterNumber = 2 * n := (rfl)
/-- The Coxeter number of $`C_n` is $`2 \cdot n`. -/
@[simp] theorem coxeterNumber_C (n : ℕ) : (C n).coxeterNumber = 2 * n := (rfl)
/-- The Coxeter number of $`D_n` is $`2 \cdot (n - 1)`. -/
@[simp] theorem coxeterNumber_D (n : ℕ) : (D n).coxeterNumber = 2 * (n - 1) := (rfl)
/-- The Coxeter number of $`E_6` is $`12`. -/
@[simp] theorem coxeterNumber_E6 : E6.coxeterNumber = 12 := (rfl)
/-- The Coxeter number of $`E_7` is $`18`. -/
@[simp] theorem coxeterNumber_E7 : E7.coxeterNumber = 18 := (rfl)
/-- The Coxeter number of $`E_8` is $`30`. -/
@[simp] theorem coxeterNumber_E8 : E8.coxeterNumber = 30 := (rfl)
/-- The Coxeter number of $`F_4` is $`12`. -/
@[simp] theorem coxeterNumber_F4 : F4.coxeterNumber = 12 := (rfl)
/-- The Coxeter number of $`G_2` is $`6`. -/
@[simp] theorem coxeterNumber_G2 : G2.coxeterNumber = 6 := (rfl)

/-- Every valid Dynkin type has Coxeter number at least $`2`. -/
theorem two_le_coxeterNumber {t : DynkinType} (ht : t.Valid) : 2 ≤ t.coxeterNumber := by
  cases t <;> simp_all <;> omega

/-- Every valid Dynkin type has positive Coxeter number. -/
theorem coxeterNumber_pos {t : DynkinType} (ht : t.Valid) : 0 < t.coxeterNumber :=
  lt_of_lt_of_le zero_lt_two (two_le_coxeterNumber ht)

/-- *A valid simply-laced Dynkin type is determined by its rank and its Coxeter number*: at rank
$`n` the types $`A_n`, $`D_n`, $`E_6`, $`E_7`, $`E_8` have the Coxeter numbers $`n + 1`, $`2n - 2`,
$`12`, $`18`, $`30`, which are distinct on the valid ranges. Both hypotheses are needed: $`B_3` and
$`C_3` both have rank $`3` and Coxeter number $`6`, and so do the invalid $`D_3` and $`A_3`, with
Coxeter number $`4`. -/
theorem injOn_rank_coxeterNumber :
    {t : DynkinType | t.Valid ∧ t.IsSimplyLaced}.InjOn fun t ↦ (t.rank, t.coxeterNumber) := by
  rintro t ⟨ht, hs⟩ t' ⟨ht', hs'⟩ h
  cases t <;> cases t' <;> simp_all <;> omega

/-- *Combinatorial root-count identity*: {lean}`numRoots = rank * coxeterNumber` for every
{name}`DynkinType`. -/
theorem numRoots_eq_rank_mul_coxeterNumber (t : DynkinType) :
    t.numRoots = t.rank * t.coxeterNumber := by
  cases t with
  | A n => simp
  | B n | C n | D n => simp; ring
  | E6 | E7 | E8 | F4 | G2 => decide

/-- For a valid Dynkin type, {lean}`coxeterNumber = numRoots / rank` ($`h = |\Phi| / r`). -/
theorem coxeterNumber_eq_numRoots_div_rank {t : DynkinType} (ht : t.Valid) :
    t.coxeterNumber = t.numRoots / t.rank := by
  rw [numRoots_eq_rank_mul_coxeterNumber, Nat.mul_div_right _ (rank_pos ht)]

/-- The *exponents* $`m_1, \ldots, m_r` of a {name}`DynkinType`, with multiplicity (so $`n - 1`
appears twice in even type $`D_n`). -/
def exponents : DynkinType → List ℕ
  | .A n => Coxeter.aExponents n
  | .B n => Coxeter.bExponents n
  | .C n => Coxeter.cExponents n
  | .D n => Coxeter.dExponents n
  | .E6 => Coxeter.e6Exponents
  | .E7 => Coxeter.e7Exponents
  | .E8 => Coxeter.e8Exponents
  | .F4 => Coxeter.f4Exponents
  | .G2 => Coxeter.g2Exponents

/-- The exponents of $`A_n` are $`\operatorname{aExponents}(n) = [1, 2, \ldots, n]`. -/
@[simp] theorem exponents_A (n : ℕ) : (A n).exponents = Coxeter.aExponents n := (rfl)
/-- The exponents of $`B_n` are $`\operatorname{bExponents}(n) = [1, 3, \ldots, 2n - 1]`. -/
@[simp] theorem exponents_B (n : ℕ) : (B n).exponents = Coxeter.bExponents n := (rfl)
/-- The exponents of $`C_n` are $`\operatorname{cExponents}(n) = [1, 3, \ldots, 2n - 1]`. -/
@[simp] theorem exponents_C (n : ℕ) : (C n).exponents = Coxeter.cExponents n := (rfl)
/-- The exponents of $`D_n` are $`\operatorname{dExponents}(n) = [1, 3, \ldots, 2n - 3, n - 1]`. -/
@[simp] theorem exponents_D (n : ℕ) : (D n).exponents = Coxeter.dExponents n := (rfl)
/-- The exponents of $`E_6` are $`[1, 4, 5, 7, 8, 11]`. -/
@[simp] theorem exponents_E6 : E6.exponents = Coxeter.e6Exponents := (rfl)
/-- The exponents of $`E_7` are $`[1, 5, 7, 9, 11, 13, 17]`. -/
@[simp] theorem exponents_E7 : E7.exponents = Coxeter.e7Exponents := (rfl)
/-- The exponents of $`E_8` are $`[1, 7, 11, 13, 17, 19, 23, 29]`. -/
@[simp] theorem exponents_E8 : E8.exponents = Coxeter.e8Exponents := (rfl)
/-- The exponents of $`F_4` are $`[1, 5, 7, 11]`. -/
@[simp] theorem exponents_F4 : F4.exponents = Coxeter.f4Exponents := (rfl)
/-- The exponents of $`G_2` are $`[1, 5]`. -/
@[simp] theorem exponents_G2 : G2.exponents = Coxeter.g2Exponents := (rfl)

/-- The number of exponents (counted with multiplicity) equals the rank. -/
@[simp]
theorem length_exponents (t : DynkinType) : t.exponents.length = t.rank := by
  cases t with
  | A n | B n | C n | D n => simp
  | E6 | E7 | E8 | F4 | G2 => decide

/-- $`1` is an exponent of every valid Dynkin type. -/
theorem one_mem_exponents {t : DynkinType} (ht : t.Valid) : 1 ∈ t.exponents := by
  cases t with
  | A n | B n | C n | D n => simp at ht ⊢; omega
  | E6 | E7 | E8 | F4 | G2 => decide

/-- Every exponent of a valid Dynkin type is positive. -/
theorem pos_of_mem_exponents {t : DynkinType} (ht : t.Valid) {e : ℕ} (he : e ∈ t.exponents) :
    0 < e := by
  cases t with
  | A n => simp at he; omega
  | B n | C n =>
    simp only [exponents_B, exponents_C, Coxeter.mem_bExponents, Coxeter.mem_cExponents] at he
    obtain ⟨k, rfl⟩ := he.1; omega
  | D n =>
    have hn := valid_D.mp ht
    simp only [exponents_D, Coxeter.mem_dExponents] at he
    rcases he with ⟨⟨k, rfl⟩, -⟩ | ⟨-, rfl⟩ <;> omega
  | E6 | E7 | E8 | F4 | G2 => revert e; decide

/-- Every exponent of any Dynkin type is bounded above by its Coxeter number. -/
theorem le_coxeterNumber_of_mem_exponents {t : DynkinType} {e : ℕ} (he : e ∈ t.exponents) :
    e ≤ t.coxeterNumber := by
  cases t with
  | A n | B n | C n => simp at he ⊢; omega
  | D n =>
    simp only [exponents_D, coxeterNumber_D, Coxeter.mem_dExponents] at he ⊢
    rcases he with ⟨⟨k, rfl⟩, _⟩ | ⟨_, rfl⟩ <;> omega
  | E6 | E7 | E8 | F4 | G2 => revert e; decide

/-- Every exponent of a valid Dynkin type is strictly less than the Coxeter number. -/
theorem lt_coxeterNumber_of_mem_exponents {t : DynkinType} (ht : t.Valid) {e : ℕ}
    (he : e ∈ t.exponents) : e < t.coxeterNumber := by
  cases t with
  | A n | B n | C n | D n => simp at ht he ⊢; omega
  | E6 | E7 | E8 | F4 | G2 => revert e; decide

private theorem two_mul_sum_aExponents (n : ℕ) : 2 * (Coxeter.aExponents n).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Coxeter.aExponents_def, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton] at ih ⊢
    linarith

private theorem sum_bExponents (n : ℕ) : (Coxeter.bExponents n).sum = n ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [Coxeter.bExponents_def, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton] at ih ⊢
    nlinarith

/-- *Twice the sum of the exponents equals the number of roots* (so the sum of the exponents
equals the number of positive roots). -/
theorem two_mul_sum_exponents_eq_numRoots (t : DynkinType) :
    2 * t.exponents.sum = t.numRoots := by
  cases t with
  | A n => exact two_mul_sum_aExponents n
  | B n => simp [sum_bExponents]
  | C n => simp [Coxeter.cExponents_def, sum_bExponents]
  | D n =>
    rcases n with _ | m
    · simp
    · simp only [exponents_D, Coxeter.dExponents_succ, List.sum_append, List.sum_singleton,
        sum_bExponents, numRoots_D, Nat.add_sub_cancel]
      ring
  | E6 | E7 | E8 | F4 | G2 => decide

private theorem perm_map_two_mul_sub (m : ℕ) :
    ((Coxeter.bExponents m).map (2 * m - ·)).Perm (Coxeter.bExponents m) := by
  rw [Coxeter.bExponents_def]
  have hrev : ((List.range m).map fun k => 2 * k + 1).map (2 * m - ·) =
      ((List.range m).map fun k => 2 * k + 1).reverse := by
    rw [← List.map_reverse, List.map_map, List.range_eq_range' (n := m), List.reverse_range',
      List.map_map, ← List.range_eq_range']
    exact List.map_congr_left fun k hk => by rw [List.mem_range] at hk; simp; omega
  rw [hrev]
  exact List.reverse_perm _

/-- *Duality of exponents*: $`e \mapsto h - e` permutes {lean}`t.exponents` (preserving
multiplicities). -/
theorem perm_map_sub_exponents (t : DynkinType) :
    (t.exponents.map (t.coxeterNumber - ·)).Perm t.exponents := by
  cases t with
  | A n =>
    simp only [exponents_A, coxeterNumber_A, Coxeter.aExponents_def]
    have hrev : ((List.range n).map (· + 1)).map (n + 1 - ·) =
        ((List.range n).map (· + 1)).reverse := by
      rw [← List.map_reverse, List.map_map, List.range_eq_range' (n := n), List.reverse_range',
        List.map_map, ← List.range_eq_range']
      exact List.map_congr_left fun k hk => by rw [List.mem_range] at hk; simp; omega
    rw [hrev]
    exact List.reverse_perm _
  | B n => exact perm_map_two_mul_sub n
  | C n => simpa [Coxeter.cExponents_def] using perm_map_two_mul_sub n
  | D n =>
    rcases n with _ | m
    · simp
    · have hsub : 2 * m - m = m := by omega
      simp only [exponents_D, coxeterNumber_D, Coxeter.dExponents_succ, Nat.add_sub_cancel,
        List.map_append, List.map_singleton, hsub]
      exact (perm_map_two_mul_sub m).append_right [m]
  | E6 | E7 | E8 | F4 | G2 => decide

/-- *$`h - 1` is an exponent of every valid Dynkin type.* -/
theorem coxeterNumber_sub_one_mem_exponents {t : DynkinType} (ht : t.Valid) :
    t.coxeterNumber - 1 ∈ t.exponents :=
  (t.perm_map_sub_exponents).mem_iff.mp
    (List.mem_map_of_mem (f := (t.coxeterNumber - ·)) (t.one_mem_exponents ht))

/-- The *fundamental invariant degrees* $`d_i = m_i + 1` of a Dynkin type. -/
def degrees (t : DynkinType) : List ℕ :=
  t.exponents.map (· + 1)

/-- Unfolded characterization of {name}`TauCeti.DynkinType.degrees` as
{lean}`t.exponents.map (· + 1)`. -/
theorem degrees_def (t : DynkinType) : t.degrees = t.exponents.map (· + 1) := (rfl)

/-- Membership in {lean}`t.degrees` in terms of {lean}`t.exponents`. -/
@[simp] theorem mem_degrees_iff {t : DynkinType} {d : ℕ} :
    d ∈ t.degrees ↔ ∃ e ∈ t.exponents, e + 1 = d := by
  rw [degrees_def, List.mem_map]

/-- The number of fundamental invariant degrees (counted with multiplicity) equals the rank. -/
@[simp] theorem length_degrees (t : DynkinType) : t.degrees.length = t.rank := by
  simp [degrees_def]

/-- The sum of the exponents of any Dynkin type is half its number of roots ($`|\Phi| / 2`, equal to
$`|\Phi^+|` for valid types). -/
theorem sum_exponents (t : DynkinType) : t.exponents.sum = t.numRoots / 2 := by
  rw [← t.two_mul_sum_exponents_eq_numRoots, Nat.mul_div_right _ (by norm_num)]

/-- The sum of the fundamental degrees of any Dynkin type is $`|\Phi| / 2 + r` ($`|\Phi^+| + r` for
valid types). -/
theorem sum_degrees (t : DynkinType) : t.degrees.sum = t.numRoots / 2 + t.rank := by
  simp [degrees_def, List.sum_map_add, sum_exponents]

/-- Every fundamental degree of a valid Dynkin type is at least $`2`. -/
theorem two_le_of_mem_degrees {t : DynkinType} (ht : t.Valid) {d : ℕ} (hd : d ∈ t.degrees) :
    2 ≤ d := by
  obtain ⟨e, he, rfl⟩ := mem_degrees_iff.mp hd
  have := pos_of_mem_exponents ht he
  omega

/-- Every fundamental degree of a valid Dynkin type is at most its Coxeter number. -/
theorem le_coxeterNumber_of_mem_degrees {t : DynkinType} (ht : t.Valid) {d : ℕ}
    (hd : d ∈ t.degrees) : d ≤ t.coxeterNumber := by
  obtain ⟨e, he, rfl⟩ := mem_degrees_iff.mp hd
  exact lt_coxeterNumber_of_mem_exponents ht he

/-- $`2` is always a fundamental degree of a valid Dynkin type (corresponding to the invariant
quadratic form). -/
@[simp high] theorem two_mem_degrees {t : DynkinType} (ht : t.Valid) : 2 ∈ t.degrees :=
  mem_degrees_iff.mpr ⟨1, one_mem_exponents ht, rfl⟩

/-- The Coxeter number $`h` is always a fundamental degree of a valid Dynkin type. -/
@[simp high] theorem coxeterNumber_mem_degrees {t : DynkinType} (ht : t.Valid) :
    t.coxeterNumber ∈ t.degrees := by
  have h2 := two_le_coxeterNumber ht
  exact mem_degrees_iff.mpr ⟨t.coxeterNumber - 1, coxeterNumber_sub_one_mem_exponents ht, by omega⟩

end DynkinType

/-! ### Uniform theorems for a base of valid Cartan type -/

section HasCartanType

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N}

/-- *Every Coxeter element of a base of valid Cartan type {lean}`t` has order
{lean}`t.coxeterNumber`.* -/
theorem HasCartanType.orderOf_wordProd [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic]
    {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) : orderOf (wordProd P b l) = t.coxeterNumber := by
  cases t with
  | A n => exact Coxeter.orderOf_wordProd_of_hasCartanType_A (DynkinType.valid_A.mp ht) h hnd hall
  | B n =>
    exact Coxeter.orderOf_wordProd_of_hasCartanType_B (by have := DynkinType.valid_B.mp ht; omega)
      h hnd hall
  | C n =>
    exact Coxeter.orderOf_wordProd_of_hasCartanType_C (by have := DynkinType.valid_C.mp ht; omega)
      h hnd hall
  | D n =>
    exact Coxeter.orderOf_wordProd_of_hasCartanType_D (by have := DynkinType.valid_D.mp ht; omega)
      h hnd hall
  | E6 => exact Coxeter.orderOf_wordProd_of_hasCartanType_E6 h hnd hall
  | E7 => exact Coxeter.orderOf_wordProd_of_hasCartanType_E7 h hnd hall
  | E8 => exact Coxeter.orderOf_wordProd_of_hasCartanType_E8 h hnd hall
  | F4 => exact Coxeter.orderOf_wordProd_of_hasCartanType_F4 h hnd hall
  | G2 => exact Coxeter.orderOf_wordProd_of_hasCartanType_G2 h hnd hall

/-- *For a base {lean}`b` of valid Cartan type {lean}`t`, $`|\Phi| = r \cdot h`*, where $`r` =
{lean}`b.support.card` is the rank and $`h` = {lean}`t.coxeterNumber` is the Coxeter number. -/
theorem HasCartanType.natCard_eq_card_support_mul_coxeterNumber [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) :
    Nat.card ι = b.support.card * t.coxeterNumber := by
  rw [h.natCard_eq_numRoots ht, h.card_support, t.numRoots_eq_rank_mul_coxeterNumber]

/-- *For a base {lean}`b` of valid Cartan type {lean}`t`, $`h = |\Phi| / r`*, where
$`r` = {lean}`b.support.card`. -/
theorem HasCartanType.coxeterNumber_eq_natCard_div_card_support [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) :
    t.coxeterNumber = Nat.card ι / b.support.card := by
  rw [h.natCard_eq_numRoots ht, h.card_support]
  exact t.coxeterNumber_eq_numRoots_div_rank ht

/-- *Root-count formula $`|\Phi| = r \cdot h`* for a base of valid Cartan type {lean}`t`. -/
theorem HasCartanType.natCard_eq_card_support_mul_orderOf_wordProd [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    Nat.card ι = b.support.card * orderOf (wordProd P b l) := by
  rw [h.orderOf_wordProd ht hnd hall]
  exact h.natCard_eq_card_support_mul_coxeterNumber ht

/-- *The order of any Coxeter element of a base of valid Cartan type {lean}`t` equals
$`|\Phi| / r`.* -/
theorem HasCartanType.orderOf_wordProd_eq_natCard_div_card_support [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = Nat.card ι / b.support.card := by
  rw [h.orderOf_wordProd ht hnd hall]
  exact h.coxeterNumber_eq_natCard_div_card_support ht

/-- *Positive-root count $`2 \cdot |\Phi^+| = r \cdot h`* for a base of valid Cartan type {lean}`t`.
-/
theorem HasCartanType.two_mul_ncard_posRoots_eq_card_support_mul_orderOf_wordProd [Finite ι]
    [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    2 * (posRoots P b).ncard = b.support.card * orderOf (wordProd P b l) :=
  (two_mul_ncard_posRoots P b).trans (h.natCard_eq_card_support_mul_orderOf_wordProd ht hnd hall)

/-- *The exponents of a base of valid Cartan type {lean}`t` sum to its number of positive roots*:
$`\sum m_i = |\Phi^+|`. -/
theorem HasCartanType.sum_exponents_eq_ncard_posRoots [Finite ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType} (h : HasCartanType P b t)
    (ht : t.Valid) : t.exponents.sum = (posRoots P b).ncard := by
  have := t.two_mul_sum_exponents_eq_numRoots
  have := h.two_mul_ncard_posRoots_eq_numRoots ht
  omega

/-- *The sum of the fundamental degrees of {lean}`t` equals $`|\Phi^+| + r`* for any base {lean}`b`
of valid Cartan type {lean}`t`. -/
theorem HasCartanType.sum_degrees_eq_ncard_posRoots_add_card_support [Finite ι] [CharZero R]
    [IsDomain R] [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) :
    t.degrees.sum = (posRoots P b).ncard + b.support.card := by
  rw [t.sum_degrees, ← t.sum_exponents, h.sum_exponents_eq_ncard_posRoots ht, h.card_support]

/-- *Uniform complex eigenvalue multiset on the simple roots* for any base of valid Cartan type
{lean}`t`: $`\exp(2\pi i e / h)` as $`e` runs over {lean}`t.exponents`, retaining multiplicity. -/
theorem HasCartanType.roots_charpoly_of_actsBy [DecidableEq ι] [CharZero R] [IsDomain R]
    [P.IsCrystallographic] {b : P.Base} {t : DynkinType} (h : HasCartanType P b t) (ht : t.Valid)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (t.exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (t.coxeterNumber : ℂ)))) := by
  cases t with
  | A n => rw [Coxeter.roots_charpoly_of_hasCartanType_A_of_actsBy h hnd hall hW]; simp
  | B n =>
    rw [Coxeter.roots_charpoly_of_hasCartanType_B_of_actsBy
      (by have := DynkinType.valid_B.mp ht; omega) h hnd hall hW]; simp
  | C n =>
    rw [Coxeter.roots_charpoly_of_hasCartanType_C_of_actsBy
      (by have := DynkinType.valid_C.mp ht; omega) h hnd hall hW]; simp
  | D n =>
    have hn := DynkinType.valid_D.mp ht
    rw [Coxeter.roots_charpoly_of_hasCartanType_D_of_actsBy (by omega) h hnd hall hW]
    simp [Nat.cast_sub (by omega : 1 ≤ n)]
  | E6 => rw [Coxeter.roots_charpoly_of_hasCartanType_E6_of_actsBy h hnd hall hW]; simp
  | E7 => rw [Coxeter.roots_charpoly_of_hasCartanType_E7_of_actsBy h hnd hall hW]; simp
  | E8 => rw [Coxeter.roots_charpoly_of_hasCartanType_E8_of_actsBy h hnd hall hW]; simp
  | F4 => rw [Coxeter.roots_charpoly_of_hasCartanType_F4_of_actsBy h hnd hall hW]; simp
  | G2 => rw [Coxeter.roots_charpoly_of_hasCartanType_G2_of_actsBy h hnd hall hW]; simp

/-- *Uniform weight-space eigenvalue multiset* for any complex root system whose base has valid
Cartan type {lean}`t`. -/
theorem HasCartanType.roots_charpoly_weylGroupRootRep_wordProd {ι M N : Type*} [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N] {P : RootPairing ι ℂ M N} [P.IsRootSystem]
    [P.IsCrystallographic] [Module.Finite ℂ M] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    (P.weylGroupRootRep (wordProd P b l)).charpoly.roots =
      Multiset.ofList (t.exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (t.coxeterNumber : ℂ)))) := by
  classical
  rw [(b.actsBy_wordProd l).charpoly_weylGroupRootRep, ← Matrix.charpoly_map]
  exact h.roots_charpoly_of_actsBy ht hnd hall (b.actsBy_wordProd l)

end HasCartanType

/-! ### Galois conjugacy: every coprime residue $`< h` is an exponent -/

namespace Coxeter

/-- **Complex eigenvalue multiset of the canonical Coxeter matrix
{lean}`Matrix.coxeterElement t.cartanMatrix`** for any valid Dynkin type {lean}`t`: counted with
multiplicity, the eigenvalues are $`\exp(2\pi i e / h)` as $`e` runs over {lean}`t.exponents`, where
$`h` = {lean}`t.coxeterNumber`. -/
theorem roots_charpoly_coxeterElement {t : DynkinType} (ht : t.Valid) :
    ((coxeterElement t.cartanMatrix).map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList (t.exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (t.coxeterNumber : ℂ)))) := by
  let b₀ := t.simplyConnectedBase ht
  let l₀ : List b₀.support := Finset.univ.toList
  have hct := t.hasCartanType_simplyConnectedRootDatum ht
  have hcp := charpoly_of_hasCartanType_of_actsBy hct (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) (b₀.actsBy_wordProd l₀)
  have hroots := hct.roots_charpoly_of_actsBy ht (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) (b₀.actsBy_wordProd l₀)
  rw [Matrix.charpoly_map, ← hcp, ← Matrix.charpoly_map]
  exact hroots

/-- **Linear factorization of the characteristic polynomial of
{lean}`Matrix.coxeterElement t.cartanMatrix`** over any rational domain {lean}`K` containing a
primitive $`h`-th root of unity {lean}`ζ`. -/
theorem map_charpoly_coxeterElement_eq_prod {K : Type*} [CommRing K] [IsDomain K] [Algebra ℚ K]
    {t : DynkinType} (ht : t.Valid) {ζ : K} (hζ : IsPrimitiveRoot ζ t.coxeterNumber) :
    (coxeterElement t.cartanMatrix).charpoly.map (Int.castRingHom K) =
      ∏ i : Fin t.exponents.length, (X - Polynomial.C (ζ ^ t.exponents[i])) := by
  set h := t.coxeterNumber
  have hh : 0 < h := t.coxeterNumber_pos ht
  set ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (h : ℂ))
  have hζ₀ : IsPrimitiveRoot ζ₀ h := Complex.isPrimitiveRoot_exp h hh.ne'
  set p : ℚ[X] := (coxeterElement t.cartanMatrix).charpoly.map (Int.castRingHom ℚ)
  have hp_mapℂ : p.map (algebraMap ℚ ℂ) =
      ((coxeterElement t.cartanMatrix).map (Int.castRingHom ℂ)).charpoly := by
    rw [Matrix.charpoly_map]
    simpa [p, Polynomial.mapAlg_eq_map, algebraMap_int_eq] using
      (Polynomial.mapAlg_comp ℚ ℂ (coxeterElement t.cartanMatrix).charpoly).symm
  have hp_mapK : p.map (algebraMap ℚ K) =
      (coxeterElement t.cartanMatrix).charpoly.map (Int.castRingHom K) := by
    simpa [p, Polynomial.mapAlg_eq_map, algebraMap_int_eq] using
      (Polynomial.mapAlg_comp ℚ K (coxeterElement t.cartanMatrix).charpoly).symm
  have hprodℂ : p.map (algebraMap ℚ ℂ) =
      ∏ i : Fin t.exponents.length, (X - Polynomial.C (ζ₀ ^ t.exponents[i])) := by
    have hroots := roots_charpoly_coxeterElement ht
    simp_rw [← exp_two_pi_I_div_pow (t.coxeterNumber : ℂ)] at hroots
    rw [hp_mapℂ]
    refine Polynomial.eq_prod_X_sub_C_of_monic_of_roots_eq (Matrix.charpoly_monic _) ?_ ?_
    · simp [Matrix.charpoly_natDegree_eq_dim, t.length_exponents]
    · rw [hroots, Fin.univ_val_map]
      conv_lhs => rw [← List.ofFn_getElem (xs := t.exponents), List.map_ofFn]
      rfl
  rw [← hp_mapK]
  exact hζ₀.map_eq_prod_of_map_eq_prod hh hζ hprodℂ

end Coxeter

/-- *Every natural number $`a < h` coprime to the Coxeter number $`h` is an exponent* of a valid
{name}`DynkinType`. -/
theorem DynkinType.mem_exponents_of_coprime {t : DynkinType} (ht : t.Valid) {a : ℕ}
    (ha : a < t.coxeterNumber) (hcop : a.Coprime t.coxeterNumber) : a ∈ t.exponents := by
  set h := t.coxeterNumber
  have hh : 0 < h := t.coxeterNumber_pos ht
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (h : ℂ))
  have hζ : IsPrimitiveRoot ζ h := Complex.isPrimitiveRoot_exp h hh.ne'
  set p : ℚ[X] := (coxeterElement t.cartanMatrix).charpoly.map (Int.castRingHom ℚ)
  have hprod : p.map (algebraMap ℚ ℂ) =
      ∏ i : Fin t.exponents.length, (X - Polynomial.C (ζ ^ t.exponents[i])) := by
    simpa [p, Polynomial.mapAlg_eq_map, algebraMap_int_eq] using
      (Polynomial.mapAlg_comp ℚ ℂ (coxeterElement t.cartanMatrix).charpoly).symm.trans
        (Coxeter.map_charpoly_coxeterElement_eq_prod ht hζ)
  have hp1 : (p.map (algebraMap ℚ ℂ)).IsRoot ζ := by
    obtain ⟨i, hlt, hi⟩ := List.mem_iff_getElem.mp (t.one_mem_exponents ht)
    rw [hprod, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hlt⟩) (by simp [hi])
  obtain ⟨i, hi⟩ := IsPrimitiveRoot.exists_eq_of_isRoot_of_map_eq_prod hζ hζ hp1
    (fun i => t.lt_coxeterNumber_of_mem_exponents ht (List.getElem_mem _)) hprod ha hcop
  exact hi ▸ List.getElem_mem _

namespace Coxeter

/-- *Every primitive $`h`-th root of unity $`\exp(2\pi i e / h)` ($`e < h`, $`\gcd(e, h) = 1`) is an
eigenvalue of {lean}`Matrix.coxeterElement t.cartanMatrix`* for any valid Dynkin type {lean}`t`. -/
theorem mem_roots_charpoly_coxeterElement_of_coprime {t : DynkinType} (ht : t.Valid) {e : ℕ}
    (he : e < t.coxeterNumber) (hcop : e.Coprime t.coxeterNumber) :
    Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (t.coxeterNumber : ℂ))) ∈
      ((coxeterElement t.cartanMatrix).map (Int.castRingHom ℂ)).charpoly.roots := by
  rw [roots_charpoly_coxeterElement ht, Multiset.mem_coe, List.mem_map]
  exact ⟨e, t.mem_exponents_of_coprime ht he hcop, rfl⟩

end Coxeter

/-- *Every primitive {lean}`h`-th root of unity $`\exp(2\pi i e / h)` ($`e < h`, $`\gcd(e, h) = 1`)
is an eigenvalue of every Coxeter element of a base of valid Cartan type {lean}`t`.* -/
theorem HasCartanType.mem_roots_charpoly_of_actsBy_of_coprime {ι R M N : Type*} [DecidableEq ι]
    [CommRing R] [CharZero R] [IsDomain R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] {b : P.Base} {t : DynkinType}
    (h : HasCartanType P b t) (ht : t.Valid) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ} (hW : b.ActsBy (wordProd P b l) W)
    {e : ℕ} (he : e < t.coxeterNumber) (hcop : e.Coprime t.coxeterNumber) :
    Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (t.coxeterNumber : ℂ))) ∈
      (W.map (Int.castRingHom ℂ)).charpoly.roots := by
  rw [Matrix.charpoly_map, Coxeter.charpoly_of_hasCartanType_of_actsBy h hnd hall hW,
    ← Matrix.charpoly_map]
  exact Coxeter.mem_roots_charpoly_coxeterElement_of_coprime ht he hcop

end TauCeti

/-! ### Unconditional theorems for irreducible crystallographic finite root systems -/

namespace RootPairing.Base

section Irreducible

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [Finite ι] [CharZero R] [IsDomain R]
  [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-- *Every Coxeter element of an irreducible reduced crystallographic finite root system has order
the Coxeter number of its classified Dynkin type.* -/
theorem orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = (classifiedDynkinType b).coxeterNumber :=
  (hasCartanType_classifiedDynkinType b).orderOf_wordProd (valid_classifiedDynkinType b) hnd hall

/-- *Every Coxeter element of a finite irreducible reduced crystallographic root system has order
at least $`2`.* -/
theorem two_le_orderOf_wordProd (b : P.Base) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) : 2 ≤ orderOf (wordProd P b l) := by
  rw [b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hnd hall]
  exact (classifiedDynkinType b).two_le_coxeterNumber (valid_classifiedDynkinType b)

/-- *All Coxeter elements of an irreducible reduced crystallographic finite root system — across
all bases $`b, b'` and all orderings $`l, l'` of their simple reflections — have the same order.* -/
theorem orderOf_wordProd_eq_orderOf_wordProd (b b' : P.Base) {l : List b.support}
    {l' : List b'.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) (hnd' : l'.Nodup)
    (hall' : ∀ i, i ∈ l') : orderOf (wordProd P b l) = orderOf (wordProd P b' l') := by
  rw [orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType b hnd hall,
    orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType b' hnd' hall',
    b.classifiedDynkinType_eq_classifiedDynkinType b']

/-- *The root-count identity $`|\Phi| = r \cdot h`* for an irreducible reduced crystallographic
finite root system: the number of roots equals the rank times the order of any Coxeter element. -/
theorem natCard_eq_card_support_mul_orderOf_wordProd (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    Nat.card ι = b.support.card * orderOf (wordProd P b l) :=
  (hasCartanType_classifiedDynkinType b).natCard_eq_card_support_mul_orderOf_wordProd
    (valid_classifiedDynkinType b) hnd hall

/-- *The order of any Coxeter element of an irreducible reduced crystallographic finite root system
equals $`|\Phi| / r`.* -/
theorem orderOf_wordProd_eq_natCard_div_card_support (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    orderOf (wordProd P b l) = Nat.card ι / b.support.card :=
  (hasCartanType_classifiedDynkinType b).orderOf_wordProd_eq_natCard_div_card_support
    (valid_classifiedDynkinType b) hnd hall

/-- *The positive-root count $`2 \cdot |\Phi^+| = r \cdot h`* for an irreducible reduced
crystallographic finite root system. -/
theorem two_mul_ncard_posRoots_eq_card_support_mul_orderOf_wordProd (b : P.Base)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) :
    2 * (posRoots P b).ncard = b.support.card * orderOf (wordProd P b l) :=
  (hasCartanType_classifiedDynkinType b).two_mul_ncard_posRoots_eq_card_support_mul_orderOf_wordProd
    (valid_classifiedDynkinType b) hnd hall

/-- *The exponents of an irreducible reduced crystallographic finite root system sum to its number
of positive roots*: $`\sum m_i = |\Phi^+|`. -/
theorem sum_exponents_eq_ncard_posRoots (b : P.Base) :
    (classifiedDynkinType b).exponents.sum = (posRoots P b).ncard :=
  (hasCartanType_classifiedDynkinType b).sum_exponents_eq_ncard_posRoots
    (valid_classifiedDynkinType b)

/-- The sum of fundamental degrees of {lean}`classifiedDynkinType b` equals $`|\Phi^+| + r`. -/
theorem sum_degrees_classifiedDynkinType_eq_ncard_posRoots_add_card_support (b : P.Base) :
    (classifiedDynkinType b).degrees.sum = (posRoots P b).ncard + b.support.card :=
  (hasCartanType_classifiedDynkinType b).sum_degrees_eq_ncard_posRoots_add_card_support
    (valid_classifiedDynkinType b)

/-- The Coxeter number of {lean}`classifiedDynkinType b` is $`|\Phi| / r`. -/
theorem coxeterNumber_classifiedDynkinType_eq_natCard_div_card_support (b : P.Base) :
    (classifiedDynkinType b).coxeterNumber = Nat.card ι / b.support.card :=
  (hasCartanType_classifiedDynkinType b).coxeterNumber_eq_natCard_div_card_support
    (valid_classifiedDynkinType b)

/-- *Complex eigenvalue multiset of any Coxeter element on the simple roots* of a finite irreducible
reduced crystallographic root system: $`\exp(2\pi i e / h)` as $`e` runs over the exponents of
{lean}`classifiedDynkinType b`, where
$`h = \operatorname{orderOf}(\operatorname{wordProd}(P, b, l))`. -/
theorem roots_charpoly_of_actsBy [DecidableEq ι] (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    (W.map (Int.castRingHom ℂ)).charpoly.roots =
      Multiset.ofList ((classifiedDynkinType b).exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (orderOf (wordProd P b l) : ℂ)))) := by
  rw [b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hnd hall]
  exact (hasCartanType_classifiedDynkinType b).roots_charpoly_of_actsBy
    (valid_classifiedDynkinType b) hnd hall hW

/-- *Every primitive $`h`-th root of unity is an eigenvalue of every Coxeter element* of a finite
irreducible reduced crystallographic root system on the simple roots, where
$`h = \operatorname{orderOf}(\operatorname{wordProd}(P, b, l))`. -/
theorem mem_roots_charpoly_of_actsBy_of_coprime [DecidableEq ι] (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) {e : ℕ} (he : e < orderOf (wordProd P b l))
    (hcop : e.Coprime (orderOf (wordProd P b l))) :
    Complex.exp (2 * Real.pi * Complex.I * ((e : ℂ) / (orderOf (wordProd P b l) : ℂ))) ∈
      (W.map (Int.castRingHom ℂ)).charpoly.roots := by
  rw [b.orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType hnd hall] at he hcop ⊢
  exact (hasCartanType_classifiedDynkinType b).mem_roots_charpoly_of_actsBy_of_coprime
    (valid_classifiedDynkinType b) hnd hall hW he hcop

/-- *The primitive root $`\exp(2\pi i / h)` ($`e = 1`) is an eigenvalue of every Coxeter element* of
a finite irreducible reduced crystallographic root system on the simple roots. -/
theorem exp_two_pi_I_div_orderOf_mem_roots_charpoly_of_actsBy [DecidableEq ι] (b : P.Base)
    {l : List b.support} (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {W : Matrix b.support b.support ℤ}
    (hW : b.ActsBy (wordProd P b l) W) :
    Complex.exp (2 * Real.pi * Complex.I / (orderOf (wordProd P b l) : ℂ)) ∈
      (W.map (Int.castRingHom ℂ)).charpoly.roots := by
  have hmem := b.mem_roots_charpoly_of_actsBy_of_coprime hnd hall hW (e := 1)
    (b.two_le_orderOf_wordProd hnd hall) (Nat.coprime_one_left _)
  rw [Nat.cast_one, mul_one_div] at hmem
  exact hmem

end Irreducible

section ComplexIrreducible

variable {ι M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} [Finite ι] [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  [P.IsIrreducible] [Module.Finite ℂ M]

/-- *Eigenvalue multiset of any Coxeter element on the weight space* of an irreducible reduced
crystallographic finite root system over $`\mathbb{C}`, with multiplicity. -/
theorem roots_charpoly_weylGroupRootRep_wordProd (b : P.Base) {l : List b.support} (hnd : l.Nodup)
    (hall : ∀ i, i ∈ l) :
    (P.weylGroupRootRep (wordProd P b l)).charpoly.roots =
      Multiset.ofList ((classifiedDynkinType b).exponents.map fun e : ℕ =>
        Complex.exp (2 * Real.pi * Complex.I *
          ((e : ℂ) / (orderOf (wordProd P b l) : ℂ)))) := by
  rw [orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType b hnd hall]
  exact (hasCartanType_classifiedDynkinType b).roots_charpoly_weylGroupRootRep_wordProd
    (valid_classifiedDynkinType b) hnd hall

/-- *Every primitive-power $`\exp(2\pi i a / h)` with $`a < h` coprime to the Coxeter number $`h` is
a weight-space eigenvalue* of every Coxeter element of an irreducible reduced crystallographic
finite root system over $`\mathbb{C}`. -/
theorem mem_roots_charpoly_weylGroupRootRep_wordProd_of_coprime (b : P.Base) {l : List b.support}
    (hnd : l.Nodup) (hall : ∀ i, i ∈ l) {a : ℕ} (ha : a < orderOf (wordProd P b l))
    (hcop : a.Coprime (orderOf (wordProd P b l))) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (orderOf (wordProd P b l) : ℂ))) ∈
      (P.weylGroupRootRep (wordProd P b l)).charpoly.roots := by
  rw [roots_charpoly_weylGroupRootRep_wordProd b hnd hall, Multiset.mem_coe, List.mem_map]
  rw [orderOf_wordProd_eq_coxeterNumber_classifiedDynkinType b hnd hall] at ha hcop
  exact ⟨a, (classifiedDynkinType b).mem_exponents_of_coprime (valid_classifiedDynkinType b) ha
    hcop, rfl⟩

end ComplexIrreducible

end RootPairing.Base

end
