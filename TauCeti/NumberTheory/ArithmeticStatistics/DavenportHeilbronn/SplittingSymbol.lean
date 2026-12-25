/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic
public import TauCeti.Algebra.Polynomial.Cubic.SplittingSymbol
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import TauCeti.Algebra.Polynomial.Cubic.Basic
import TauCeti.Algebra.Polynomial.Cubic.ZMod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Coprime
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting symbols of integral binary cubic forms at a prime

For a prime $`p` and an integral binary cubic form $`f` that is nonzero modulo $`p`, the _splitting
symbol_ $`(f, p)` is the splitting symbol {name}`Cubic.splittingSymbol` of the reduction of $`f`
modulo $`p`: the degrees and multiplicities of the irreducible factors of $`f \bmod p` over
$`\mathbb{F}_p`. It takes one of the five values $`(111)`, $`(12)`, $`(3)`, $`(1^21)` and $`(1^3)`,
written here as the multisets {lean}`({(1, 1), (1, 1), (1, 1)} : Multiset (ℕ × ℕ))`,
{lean}`({(1, 1), (2, 1)} : Multiset (ℕ × ℕ))`, {lean}`({(3, 1)} : Multiset (ℕ × ℕ))`,
{lean}`({(1, 2), (1, 1)} : Multiset (ℕ × ℕ))` and {lean}`({(1, 3)} : Multiset (ℕ × ℕ))` of pairs
(degree, multiplicity).

Davenport and Heilbronn, and Bhargava, Shankar and Tsimerman, sieve for cubic fields with local sets
of integral forms. Their set $`U_p` is the existing Davenport–Heilbronn set
{forward_lean}`TauCeti.Cubic.davenportHeilbronnSet p` of
{module}`TauCeti.NumberTheory.ArithmeticStatistics.DavenportHeilbronn.Basic`, and its complement
$`W_p` is written {forward_lean (ns := TauCeti.Cubic)}`(davenportHeilbronnSet p)ᶜ`. This file
defines the other local sets:

* {forward}`TauCeti.Cubic.splittingSymbolSet` of $`p` and $`\sigma`, the set $`T_p(\sigma)` of
  forms nonzero modulo $`p` with splitting symbol $`\sigma` at $`p`;
* {forward}`TauCeti.Cubic.maximalNotTotallyRamifiedSet` of $`p`, the set
  $`V_p = U_p \setminus T_p(1^3)`;
* {forward}`TauCeti.Cubic.maximalTotallyRamifiedSet` of $`p`, the set $`Y_p = U_p \cap T_p(1^3)`.

By Davenport–Heilbronn (BST, Lemma 13), $`U_p` consists of the forms whose cubic ring is maximal
at $`p`, and $`T_p(1^3)` of those whose cubic ring is totally ramified at $`p`, which explains the
names; cubic rings are not formalised here, so this interpretation is not proved.

The complement $`Z_p` of $`V_p` is the disjoint union of $`W_p` and $`Y_p`
({forward}`TauCeti.Cubic.compl_maximalNotTotallyRamifiedSet`,
{forward}`TauCeti.Cubic.disjoint_compl_davenportHeilbronnSet_maximalTotallyRamifiedSet`). All these
sets are invariant under the twisted action of $`\operatorname{GL}_2(\mathbb{Z})`. Membership in
$`T_p(\sigma)` depends only on the reduction modulo $`p`, and membership in the others only on the
reduction modulo $`p^2`. The symbol alone does not decide membership in $`U_p`: $`v^3 + p u^3` and
$`v^3 + p^2 u^3` both have the symbol $`(1^3)`, but only the first lies in $`U_p`
({forward}`TauCeti.Cubic.mem_maximalTotallyRamifiedSet_v_cube_add_p_mul_u_cube`,
{forward}`TauCeti.Cubic.notMem_davenportHeilbronnSet_v_cube_add_p_sq_mul_u_cube`).

## References

* H. Davenport and H. Heilbronn, _On the density of discriminants of cubic fields. II_,
  Proc. Roy. Soc. London Ser. A *322* (1971), 405–420.
* M. Bhargava, A. Shankar and J. Tsimerman, *On the Davenport–Heilbronn theorems and second
  order terms*, Invent. Math. *193* (2013), 439–499, §4 and §8.2.
-/

public section

open Matrix
open scoped Pointwise

namespace TauCeti.Cubic

variable (p : ℕ) [Fact p.Prime]

/-- The set $`T_p(\sigma)` of integral binary cubic forms that are nonzero modulo {lean}`p` and
whose reduction modulo {lean}`p` has the splitting symbol {lean}`σ`. -/
def splittingSymbolSet (σ : Multiset (ℕ × ℕ)) : Set (Cubic ℤ) :=
  {P | P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    (P.map (Int.castRingHom (ZMod p))).splittingSymbol = σ}

/-- The set $`V_p = U_p \setminus T_p(1^3)` of integral binary cubic forms in the
Davenport–Heilbronn set $`U_p` whose splitting symbol at {lean}`p` is not $`(1^3)`. (By
Davenport–Heilbronn, these are the forms whose cubic ring is maximal and not totally ramified at
{lean}`p`; this is not formalised.) -/
def maximalNotTotallyRamifiedSet : Set (Cubic ℤ) :=
  davenportHeilbronnSet p \ splittingSymbolSet p {(1, 3)}

/-- The set $`Y_p = U_p \cap T_p(1^3)` of integral binary cubic forms in the Davenport–Heilbronn set
$`U_p` with splitting symbol $`(1^3)` at {lean}`p`. (By Davenport–Heilbronn, these are the forms
whose cubic ring is maximal and totally ramified at {lean}`p`; this is not formalised.) -/
def maximalTotallyRamifiedSet : Set (Cubic ℤ) :=
  davenportHeilbronnSet p ∩ splittingSymbolSet p {(1, 3)}

variable {p}

/-- Membership in $`T_p(\sigma)`: nonzero reduction modulo {lean}`p` with splitting symbol
{lean}`σ`. -/
theorem mem_splittingSymbolSet_iff {σ : Multiset (ℕ × ℕ)} {P : Cubic ℤ} :
    P ∈ splittingSymbolSet p σ ↔ P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      (P.map (Int.castRingHom (ZMod p))).splittingSymbol = σ :=
  Iff.rfl

/-- Membership in $`V_p = U_p \setminus T_p(1^3)`. -/
theorem mem_maximalNotTotallyRamifiedSet_iff {P : Cubic ℤ} :
    P ∈ maximalNotTotallyRamifiedSet p ↔
      P ∈ davenportHeilbronnSet p ∧ P ∉ splittingSymbolSet p {(1, 3)} :=
  Iff.rfl

/-- Membership in $`Y_p = U_p \cap T_p(1^3)`. -/
theorem mem_maximalTotallyRamifiedSet_iff {P : Cubic ℤ} :
    P ∈ maximalTotallyRamifiedSet p ↔
      P ∈ davenportHeilbronnSet p ∧ P ∈ splittingSymbolSet p {(1, 3)} :=
  Iff.rfl

/-- For a nonempty symbol {lean}`σ`, a form lies in $`T_p(\sigma)` exactly when its reduction modulo
{lean}`p` has the splitting symbol {lean}`σ`: only the zero form has the empty symbol. -/
theorem mem_splittingSymbolSet_iff_of_ne_zero {σ : Multiset (ℕ × ℕ)} (hσ : σ ≠ 0)
    {P : Cubic ℤ} :
    P ∈ splittingSymbolSet p σ ↔ (P.map (Int.castRingHom (ZMod p))).splittingSymbol = σ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun h0 ↦ hσ ?_, h⟩⟩
  rw [← h, h0, _root_.Cubic.splittingSymbol_zero]

/-! ### The splitting symbol takes five values -/

/-- A form in $`T_p(\sigma)` has one of the five splitting symbols $`(111)`, $`(12)`, $`(3)`,
$`(1^21)` and $`(1^3)`. -/
theorem eq_or_of_mem_splittingSymbolSet {σ : Multiset (ℕ × ℕ)} {P : Cubic ℤ}
    (h : P ∈ splittingSymbolSet p σ) :
    σ = {(1, 1), (1, 1), (1, 1)} ∨ σ = {(1, 1), (2, 1)} ∨ σ = {(3, 1)} ∨
      σ = {(1, 2), (1, 1)} ∨ σ = {(1, 3)} :=
  h.2 ▸ _root_.Cubic.splittingSymbol_eq_or h.1

/-- A form that is nonzero modulo {lean}`p` lies in $`T_p(\sigma)` for its splitting symbol
$`\sigma`. -/
theorem mem_splittingSymbolSet_splittingSymbol {P : Cubic ℤ}
    (hP : P.map (Int.castRingHom (ZMod p)) ≠ 0) :
    P ∈ splittingSymbolSet p (P.map (Int.castRingHom (ZMod p))).splittingSymbol :=
  ⟨hP, rfl⟩

/-- The zero form lies in no $`T_p(\sigma)`. -/
@[simp]
theorem zero_notMem_splittingSymbolSet (σ : Multiset (ℕ × ℕ)) :
    (0 : Cubic ℤ) ∉ splittingSymbolSet p σ := fun h ↦
  h.1 ((Cubic.map_intCast_zmod_eq_zero_iff 0 p).mpr
    ⟨dvd_zero _, dvd_zero _, dvd_zero _, dvd_zero _⟩)

/-! ### Dependence on residues -/

/-- Membership in $`T_p(\sigma)` depends only on the reduction modulo {lean}`p`. -/
theorem mem_splittingSymbolSet_iff_of_map_eq {σ : Multiset (ℕ × ℕ)} {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod p)) = Q.map (Int.castRingHom (ZMod p))) :
    P ∈ splittingSymbolSet p σ ↔ Q ∈ splittingSymbolSet p σ := by
  rw [mem_splittingSymbolSet_iff, mem_splittingSymbolSet_iff, h]

/-- Membership in $`V_p` depends only on the reduction modulo $`p^2`. -/
theorem mem_maximalNotTotallyRamifiedSet_iff_of_map_eq {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ maximalNotTotallyRamifiedSet p ↔ Q ∈ maximalNotTotallyRamifiedSet p := by
  exact and_congr (mem_davenportHeilbronnSet_iff_of_map_eq h) (not_congr
    (mem_splittingSymbolSet_iff_of_map_eq
      (Cubic.map_intCast_zmod_eq_of_dvd (dvd_pow_self p two_ne_zero) h)))

/-- Membership in $`Y_p` depends only on the reduction modulo $`p^2`. -/
theorem mem_maximalTotallyRamifiedSet_iff_of_map_eq {P Q : Cubic ℤ}
    (h : P.map (Int.castRingHom (ZMod (p ^ 2))) = Q.map (Int.castRingHom (ZMod (p ^ 2)))) :
    P ∈ maximalTotallyRamifiedSet p ↔ Q ∈ maximalTotallyRamifiedSet p := by
  exact and_congr (mem_davenportHeilbronnSet_iff_of_map_eq h)
    (mem_splittingSymbolSet_iff_of_map_eq
      (Cubic.map_intCast_zmod_eq_of_dvd (dvd_pow_self p two_ne_zero) h))

/-! ### Invariance under $`\operatorname{GL}_2(\mathbb{Z})` -/

/-- $`T_p(\sigma)` is invariant under the twisted action of $`\operatorname{GL}_2(\mathbb{Z})`. -/
@[simp]
theorem smul_mem_splittingSymbolSet_iff {σ : Multiset (ℕ × ℕ)} (g : GL (Fin 2) ℤ)
    {P : Cubic ℤ} : g • P ∈ splittingSymbolSet p σ ↔ P ∈ splittingSymbolSet p σ := by
  simp only [mem_splittingSymbolSet_iff, ← _root_.Cubic.smul_map, ne_eq,
    _root_.Cubic.smul_eq_zero_iff, _root_.Cubic.splittingSymbol_smul]

/-- $`V_p` is invariant under the twisted action of $`\operatorname{GL}_2(\mathbb{Z})`. -/
@[simp]
theorem smul_mem_maximalNotTotallyRamifiedSet_iff (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ maximalNotTotallyRamifiedSet p ↔ P ∈ maximalNotTotallyRamifiedSet p := by
  simp [mem_maximalNotTotallyRamifiedSet_iff]

/-- $`Y_p` is invariant under the twisted action of $`\operatorname{GL}_2(\mathbb{Z})`. -/
@[simp]
theorem smul_mem_maximalTotallyRamifiedSet_iff (g : GL (Fin 2) ℤ) {P : Cubic ℤ} :
    g • P ∈ maximalTotallyRamifiedSet p ↔ P ∈ maximalTotallyRamifiedSet p := by
  simp [mem_maximalTotallyRamifiedSet_iff]

/-- $`T_p(\sigma)` is fixed under the pointwise action of every integral $`\operatorname{GL}_2`
matrix. -/
@[simp]
theorem smul_splittingSymbolSet (σ : Multiset (ℕ × ℕ)) (g : GL (Fin 2) ℤ) :
    g • splittingSymbolSet p σ = splittingSymbolSet p σ := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_splittingSymbolSet_iff]

/-- $`V_p` is fixed under the pointwise action of every integral $`\operatorname{GL}_2` matrix. -/
@[simp]
theorem smul_maximalNotTotallyRamifiedSet (g : GL (Fin 2) ℤ) :
    g • maximalNotTotallyRamifiedSet p = maximalNotTotallyRamifiedSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_maximalNotTotallyRamifiedSet_iff]

/-- $`Y_p` is fixed under the pointwise action of every integral $`\operatorname{GL}_2` matrix. -/
@[simp]
theorem smul_maximalTotallyRamifiedSet (g : GL (Fin 2) ℤ) :
    g • maximalTotallyRamifiedSet p = maximalTotallyRamifiedSet p := by
  ext P
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_mem_maximalTotallyRamifiedSet_iff]

/-! ### The decomposition $`V_{\mathbb{Z}} = W_p \sqcup V_p \sqcup Y_p` -/

/-- $`U_p` is the disjoint union of $`V_p` and $`Y_p`. -/
theorem maximalNotTotallyRamifiedSet_union_maximalTotallyRamifiedSet :
    maximalNotTotallyRamifiedSet p ∪ maximalTotallyRamifiedSet p = davenportHeilbronnSet p :=
  Set.sdiff_union_inter _ _

/-- $`V_p` and $`Y_p` are disjoint. -/
theorem disjoint_maximalNotTotallyRamifiedSet_maximalTotallyRamifiedSet :
    Disjoint (maximalNotTotallyRamifiedSet p) (maximalTotallyRamifiedSet p) :=
  Set.disjoint_sdiff_inter

/-- The complement $`Z_p` of $`V_p` is the union of $`W_p`, the complement of $`U_p`, and $`Y_p`. -/
theorem compl_maximalNotTotallyRamifiedSet :
    (maximalNotTotallyRamifiedSet p)ᶜ =
      (davenportHeilbronnSet p)ᶜ ∪ maximalTotallyRamifiedSet p := by
  ext P
  simp only [Set.mem_compl_iff, mem_maximalNotTotallyRamifiedSet_iff, Set.mem_union,
    mem_maximalTotallyRamifiedSet_iff]
  tauto

/-- $`W_p` and $`Y_p` are disjoint, so $`Z_p = W_p \sqcup Y_p`. -/
theorem disjoint_compl_davenportHeilbronnSet_maximalTotallyRamifiedSet :
    Disjoint (davenportHeilbronnSet p)ᶜ (maximalTotallyRamifiedSet p) :=
  Set.disjoint_left.mpr fun _ hW hY ↦ hW hY.1

/-! ### Examples -/

/-- The form $`u v (u - v)` has the splitting symbol $`(111)` at every prime. -/
theorem mem_splittingSymbolSet_u_mul_v_mul_sub :
    (⟨0, 1, -1, 0⟩ : Cubic ℤ) ∈ splittingSymbolSet p {(1, 1), (1, 1), (1, 1)} := by
  rw [mem_splittingSymbolSet_iff_of_ne_zero (by simp)]
  simpa using _root_.Cubic.splittingSymbol_u_mul_v_mul_sub (K := ZMod p)

/-- The form $`u^2 v` has the splitting symbol $`(1^21)` at every prime. -/
theorem mem_splittingSymbolSet_u_sq_mul_v :
    (⟨0, 1, 0, 0⟩ : Cubic ℤ) ∈ splittingSymbolSet p {(1, 2), (1, 1)} := by
  rw [mem_splittingSymbolSet_iff_of_ne_zero (by simp)]
  simpa using _root_.Cubic.splittingSymbol_u_sq_mul_v (K := ZMod p)

/-- The form $`v^3 + p u^3` lies in $`Y_p`: it is in $`U_p` and has the splitting symbol $`(1^3)`.
-/
theorem mem_maximalTotallyRamifiedSet_v_cube_add_p_mul_u_cube :
    (⟨p, 0, 0, 1⟩ : Cubic ℤ) ∈ maximalTotallyRamifiedSet p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  refine ⟨?_, (mem_splittingSymbolSet_iff_of_ne_zero (by simp)).mpr ?_⟩
  · rw [mem_davenportHeilbronnSet_iff]
    refine ⟨fun h ↦ hp.not_dvd_one h.2.2.2, fun g ⟨ha, _⟩ ↦ ?_⟩
    -- From `p² ∣ p g₀₀³ + g₀₁³`, `p` divides `g₀₁` and then `g₀₀`, which are coprime.
    simp only [_root_.Cubic.smul_a, zero_mul, add_zero, one_mul, Units.dvd_mul_left] at ha
    have h01 : (p : ℤ) ∣ g 0 1 := hp.dvd_of_dvd_pow (n := 3) <|
      (dvd_add_right (dvd_mul_right _ _)).mp ((dvd_pow_self _ two_ne_zero).trans ha)
    have h00 : (p : ℤ) ∣ g 0 0 := by
      have h3 : (p : ℤ) ^ 2 ∣ g 0 1 ^ 3 :=
        (pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd h01 3)
      have h2 := (dvd_add_left h3).mp ha
      rw [pow_two, mul_dvd_mul_iff_left hp.ne_zero] at h2
      exact hp.dvd_of_dvd_pow h2
    exact hp.not_isUnit ((g.isCoprime_row 0).isUnit_of_dvd' h00 h01)
  · simpa using _root_.Cubic.splittingSymbol_v_cube (K := ZMod p)

/-- The form $`v^3 + p^2 u^3` has the splitting symbol $`(1^3)` at {lean}`p`. -/
theorem mem_splittingSymbolSet_v_cube_add_p_sq_mul_u_cube :
    (⟨p ^ 2, 0, 0, 1⟩ : Cubic ℤ) ∈ splittingSymbolSet p {(1, 3)} := by
  rw [mem_splittingSymbolSet_iff_of_ne_zero (by simp)]
  simpa using _root_.Cubic.splittingSymbol_v_cube (K := ZMod p)

omit [Fact p.Prime] in
/-- The form $`v^3 + p^2 u^3` does not lie in $`U_p`, although it has the splitting symbol $`(1^3)`
at {lean}`p`, like $`v^3 + p u^3 \in U_p`: the splitting symbol alone does not decide membership in
$`U_p`. -/
theorem notMem_davenportHeilbronnSet_v_cube_add_p_sq_mul_u_cube :
    (⟨p ^ 2, 0, 0, 1⟩ : Cubic ℤ) ∉ davenportHeilbronnSet p :=
  notMem_davenportHeilbronnSet_of_sq_dvd_a_of_dvd_b (by simp) (by simp)

end TauCeti.Cubic
