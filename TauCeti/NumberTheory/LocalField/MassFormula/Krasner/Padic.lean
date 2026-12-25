/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.MassFormula.Krasner.Basic
public import TauCeti.NumberTheory.LocalField.MassFormula.Ore.Padic
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed-form Krasner counts over $`\mathbb{Q}_p`

Over $`\mathbb{Q}_p` for a prime $`p`, every positive integer has finite $`p`-adic valuation
{forward_lean}`padicValNat p h`. Using {name}`TauCeti.isOreAdmissible_padic_iff`,
{name}`TauCeti.sum_oreCoefficientDepth_padic_of_mod_eq_zero`, and
{name}`TauCeti.sum_oreCoefficientDepth_padic_of_mod_pos` (all in
{module}`TauCeti.NumberTheory.LocalField.MassFormula.Ore.Padic`), substituting the closed-form depth
sums into {name}`TauCeti.ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_mul_pow` yields Pauli and
Roblot's closed-form $`\mathbb{N}` expression {forward_lean}`TauCeti.krasnerCountPadic p n j` for
the number of totally ramified degree-$`n` subextensions inside
$`\operatorname{SeparableClosure}(\mathbb{Q}_p)` of wild exponent $`j`, and sums to
$`\#\sigma_{\mathbb{Q}_p}(n)` — matching $`\#\sigma_{\mathbb{Q}_2}(2) = 2 + 4 = 6`
({name (scope := "TauCeti.NumberTheory.LocalField.MassFormula.Quadratic.PadicTwo")}`TauCeti.encard_totallyRamifiedOfDegree_two_padicTwo`)
and giving $`\#\sigma_{\mathbb{Q}_3}(3) = 21` and $`\#\sigma_{\mathbb{Q}_2}(4) = 92`.

## Main definitions

* {forward_lean}`TauCeti.krasnerCountPadic p n j`: executable $`\mathbb{N}` closed form which, when
  $`p` is prime, counts the totally ramified degree-$`n` subextensions inside
  $`\operatorname{SeparableClosure}(\mathbb{Q}_p)` with wild exponent $`j`.

## Main results

* {forward}`TauCeti.krasnerCountPadic_def`, {forward}`TauCeti.krasnerCountPadic_eq_zero_iff`,
  {forward}`TauCeti.natCast_krasnerCountPadic`: conditional formula, vanishing criterion, and
  comparison
  $`(\operatorname{krasnerCountPadic}(p, n, j) : \mathbb{Q}) = \operatorname{krasnerCount}(\mathbb{Q}_p, n, j)`
  for prime $`p`.
* {forward}`TauCeti.ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_eq_krasnerCountPadic`:
  closed-form $`\mathbb{N}` count of totally ramified degree-$`n` subextensions inside
  $`\operatorname{SeparableClosure}(\mathbb{Q}_p)` of wild exponent $`j` (Pauli–Roblot, Theorem
  6.1).
* {forward}`TauCeti.ncard_totallyRamifiedOfDegree_padic`: total count of totally ramified
  degree-$`n` subextensions inside $`\operatorname{SeparableClosure}(\mathbb{Q}_p)` as a finite sum
  of {forward_lean (ns := TauCeti)}`krasnerCountPadic p n j` over $`0 \le j \le n \cdot v_p(n)`.
* {forward}`TauCeti.ncard_totallyRamifiedOfDegree_three_padicThree`,
  {forward}`TauCeti.ncard_totallyRamifiedOfDegree_four_padicTwo`: $`\#\sigma_{\mathbb{Q}_3}(3) = 21`
  and $`\#\sigma_{\mathbb{Q}_2}(4) = 92`.

## References

* M. Krasner, _Nombre des extensions d'un degré donné d'un corps p-adique_, Colloques
  Internationaux du CNRS *143*, Paris, 1966, 143–169.
* S. Pauli and X.-F. Roblot, *On the computation of all extensions of a p-adic field of a given
  degree*, Math. Comp. *70* (2001), 1641–1659, Proposition 3.1, Theorem 6.1, and Table 1.
-/

public section

open ValuativeRel IsDiscreteValuationRing

namespace TauCeti

/-- *Krasner's count over $`\mathbb{Q}_p`* (Pauli–Roblot, Theorem 6.1): executable $`\mathbb{N}`
formula which, when {lean}`p` is prime, gives the number of totally ramified degree-{lean}`n`
subextensions inside $`\operatorname{SeparableClosure}(\mathbb{Q}_p)` with wild exponent {lean}`j`,
returning $`0` unless {lean}`IsOreAdmissiblePadic p n j` holds. -/
@[expose] def krasnerCountPadic (p n j : ℕ) : ℕ :=
  if IsOreAdmissiblePadic p n j then
    if j % n = 0 then n * p ^ (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i)
    else n * (p - 1) *
      p ^ (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i + (j % n) / p ^ (j / n + 1))
  else 0

/-- Unfolding {name}`TauCeti.krasnerCountPadic`. -/
theorem krasnerCountPadic_def (p n j : ℕ) :
    krasnerCountPadic p n j =
      if IsOreAdmissiblePadic p n j then
        if j % n = 0 then n * p ^ (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i)
        else n * (p - 1) *
          p ^ (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i + (j % n) / p ^ (j / n + 1))
      else 0 := by
  rw [krasnerCountPadic]

/-- For a {lean}`p`-adically Ore-admissible pair $`(n, j)`, {name}`krasnerCountPadic` evaluates to
Pauli and Roblot's closed form. -/
theorem krasnerCountPadic_of_isOreAdmissiblePadic {p n j : ℕ}
    (h : IsOreAdmissiblePadic p n j) :
    krasnerCountPadic p n j =
      if j % n = 0 then n * p ^ (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i)
      else n * (p - 1) *
        p ^ (∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i + (j % n) / p ^ (j / n + 1)) := by
  rw [krasnerCountPadic, ite_eq_left h]

/-- Outside {lean}`p`-adically Ore-admissible pairs $`(n, j)`, {name}`krasnerCountPadic` vanishes.
-/
theorem krasnerCountPadic_of_not_isOreAdmissiblePadic {p n j : ℕ}
    (h : ¬ IsOreAdmissiblePadic p n j) :
    krasnerCountPadic p n j = 0 := by
  rw [krasnerCountPadic, ite_eq_right h]

/-- For prime {lean}`p`, {lean}`krasnerCountPadic p n j` vanishes if and only if $`(n, j)` is not
{lean}`p`-adically Ore-admissible. -/
@[simp]
theorem krasnerCountPadic_eq_zero_iff {p : ℕ} [Fact p.Prime] {n j : ℕ} :
    krasnerCountPadic p n j = 0 ↔ ¬ IsOreAdmissiblePadic p n j := by
  by_cases hadm : IsOreAdmissiblePadic p n j
  · rw [iff_false_right (not_not.mpr hadm), krasnerCountPadic_of_isOreAdmissiblePadic hadm]
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
    split_ifs <;> simp [((isOreAdmissiblePadic_iff p n j).mp hadm).1.ne', hp0, hp1]
  · exact iff_of_true (krasnerCountPadic_of_not_isOreAdmissiblePadic hadm) hadm

noncomputable section

/-- *Krasner's count over $`\mathbb{Q}_p`, closed form* (Pauli–Roblot, Theorem 6.1): for prime
{lean}`p` and all $`n, j : \mathbb{N}`, the number of totally ramified degree-{lean}`n`
subextensions inside {lean}`SeparableClosure ℚ_[p]` with wild exponent {lean}`j` equals
{lean}`krasnerCountPadic p n j`. -/
theorem ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_eq_krasnerCountPadic (p : ℕ)
    [Fact p.Prime] (n j : ℕ) :
    {E ∈ totallyRamifiedOfDegree ℚ_[p] n | E.wildExponent = j}.ncard =
      krasnerCountPadic p n j := by
  rw [krasnerCountPadic_def]
  by_cases hadm : IsOreAdmissible 𝒪[ℚ_[p]] n j
  · rw [ite_eq_left ((isOreAdmissible_padic_iff p).mp hadm)]
    have hn := hadm.pos
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hnat := ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_mul_pow hadm
    rw [_root_.Padic.natCard_residueField p] at hnat
    set S := ∑ h ∈ Finset.Ico 1 n, oreCoefficientDepth 𝒪[ℚ_[p]] n j h
    rcases Nat.eq_zero_or_pos (j % n) with hmod | hmod
    · rw [ite_eq_left hmod] at hnat ⊢
      set E := ∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i
      have hSE : S + E = n + j - 1 := sum_oreCoefficientDepth_padic_of_mod_eq_zero p hadm hmod
      have hrhs : n * p ^ (n + j) * p = (n * p ^ E) * p ^ (2 + S) := by
        rw [mul_assoc, ← pow_succ, (by omega : (n + j) + 1 = E + (2 + S)), pow_add, ← mul_assoc]
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos (2 + S)) (hnat.trans hrhs)
    · rw [ite_eq_right hmod.ne'] at hnat ⊢
      set E := ∑ i ∈ Finset.Icc 1 (j / n), n / p ^ i + (j % n) / p ^ (j / n + 1)
      have hSE : S + E = n + j - 2 := sum_oreCoefficientDepth_padic_of_mod_pos p hadm hmod
      have := Nat.mod_lt j hn
      have hrhs : n * p ^ (n + j) * (p - 1) = (n * (p - 1) * p ^ E) * p ^ (2 + S) := by
        rw [(by omega : n + j = E + (2 + S)), pow_add]; ring
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos (2 + S)) (hnat.trans hrhs)
  · rw [setOf_mem_totallyRamifiedOfDegree_wildExponent_eq_eq_empty_iff.mpr hadm,
      Set.ncard_empty, ite_eq_right fun h ↦ hadm ((isOreAdmissible_padic_iff p).mpr h)]

/-- For prime {lean}`p`, the executable $`\mathbb{N}` closed form {lean}`krasnerCountPadic p n j`
agrees with {lean}`krasnerCount ℚ_[p] n j` in $`\mathbb{Q}`. -/
theorem natCast_krasnerCountPadic (p : ℕ) [Fact p.Prime] (n j : ℕ) :
    (krasnerCountPadic p n j : ℚ) = krasnerCount ℚ_[p] n j := by
  rw [← ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_eq_krasnerCountPadic p n j,
    natCast_ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_eq_krasnerCount]

/-- *Total number of totally ramified degree-{lean}`n` subextensions inside
{lean}`SeparableClosure ℚ_[p]`* (for prime {lean}`p`) as a finite sum of
{forward_lean}`krasnerCountPadic p n j` over $`0 \le j \le n \cdot v_p(n)`. -/
theorem ncard_totallyRamifiedOfDegree_padic (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (totallyRamifiedOfDegree ℚ_[p] n).ncard =
      ∑ j ∈ Finset.range (n * padicValNat p n + 1), krasnerCountPadic p n j := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [totallyRamifiedOfDegree_zero, krasnerCountPadic_def]
  rw [ncard_totallyRamifiedOfDegree_eq_sum (Nat.cast_ne_zero.mpr hn.ne'),
    _root_.Padic.natCastValuation_eq_padicValNat]
  exact Finset.sum_congr rfl fun j _ ↦
    ncard_mem_totallyRamifiedOfDegree_wildExponent_eq_eq_krasnerCountPadic p n j

/-- {lean}`ℚ_[3]` has $`21` totally ramified cubic extensions inside {lean}`SeparableClosure ℚ_[3]`
($`6` of wild exponent $`1`, $`6` of wild exponent $`2`, and $`9` of wild exponent $`3`). -/
theorem ncard_totallyRamifiedOfDegree_three_padicThree :
    (totallyRamifiedOfDegree ℚ_[3] 3).ncard = 21 := by
  rw [ncard_totallyRamifiedOfDegree_padic 3 3]
  simp only [krasnerCountPadic_def, isOreAdmissiblePadic_iff, Nat.padicValNat_def,
    Nat.multiplicity_self (by decide : 1 < 3), Finset.sum_range_succ, Finset.sum_range_zero,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 1),
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  norm_num

/-- {lean}`ℚ_[2]` has $`92` totally ramified quartic extensions inside
{lean}`SeparableClosure ℚ_[2]`. -/
theorem ncard_totallyRamifiedOfDegree_four_padicTwo :
    (totallyRamifiedOfDegree ℚ_[2] 4).ncard = 92 := by
  have hm4 : multiplicity 2 4 = 2 :=
    multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hIcc2 : (∑ i ∈ Finset.Icc 1 2, 4 / 2 ^ i) = 3 := by
    rw [Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self]
    norm_num
  rw [ncard_totallyRamifiedOfDegree_padic 2 4]
  simp only [krasnerCountPadic_def, isOreAdmissiblePadic_iff, Nat.padicValNat_def, hm4,
    Finset.sum_range_succ, Finset.sum_range_zero,
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1),
    Nat.multiplicity_self (by decide : 1 < 2),
    multiplicity_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), hIcc2]
  norm_num

end

end TauCeti
