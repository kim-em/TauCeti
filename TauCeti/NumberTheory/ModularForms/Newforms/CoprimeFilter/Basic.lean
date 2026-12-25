/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.QSupport
import TauCeti.Data.Nat.Factorization.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.MulChar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Coprime-index filters on $`M_k(\Gamma_1(N), \chi)`: Miyake's Lemma 4.6.5

For a modular form $`f \in M_k(\Gamma_1(N), \chi)` and a positive integer $`L`, keeping only the
coefficients of $`f` at the indices coprime to $`L` gives a modular form again:

$`g = \sum_{(n, L) = 1} a_n(f) q^n \in M_k(\Gamma_1(M), \chi)`, where
$`M = N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`,

and $`g` is a cusp form when $`f` is. This is Miyake's Lemma 4.6.5. In Lean the level is
$`N \cdot \left(\prod_{p \in \operatorname{primeFactors}(L),\, p \mid N} p\right) \cdot \prod_{p \in \operatorname{primeFactors}(L),\, p \nmid N} p^2`,
and the nebentypus of $`g` is $`\chi` read modulo that level. The statements here hold for every
weight $`k`.

A prime of $`L` that divides $`N` raises the level by a factor $`p`, and a prime that does not by a
factor $`p^2`. A single factor $`p` is not enough for the second kind: for $`N = 1`, $`L = 2` and
$`f = \Delta` the filter is $`\Delta(z) + 24 \Delta(2z) + 2048 \Delta(4z)`, which is not in
$`S_{12}(\Gamma_1(2))`, a space spanned by $`\Delta(z)` and $`\Delta(2z)`.

Miyake's level is the least common multiple of $`N \prod_{p \mid L} p` and $`\prod_{p \mid L} p^2`,
so the levels $`M` with $`N \cdot \prod_{p \in \operatorname{primeFactors}(L)} p \mid M` and
$`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right)^2 \mid M` are exactly its multiples.
The filter and the $`h`-form below are also stated at every such $`M` (the forms at every multiple
of Miyake's level listed under Main results), so a caller can land at a level of its choice, such
as $`N \cdot L^2`, without a further restriction.

Subtracting the filter from $`f` leaves the complementary _$`h`-form_
$`\sum_{(n, L) \ne 1} a_n(f) q^n`, again a modular form at the same level, and a cusp form when $`f`
is.

## Main results

* {forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime`: Miyake's Lemma
  4.6.5. For $`f \in M_k(\Gamma_1(N), \chi)` and a nonzero $`L`, the filter of $`f` at $`L` lies in
  $`M_k(\Gamma_1(M), \chi)` at Miyake's level $`M`, and it is a cusp form when $`f` is.
  {forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd` is the same
  statement at every multiple of Miyake's level.
* {forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_mul`: when
  {forward_lean}`(L : ℕ).primeFactors ⊆ (N : ℕ).primeFactors`, the filter read at level
  $`L \cdot N`. Miyake's level is then
  $`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right) \cdot N`, which divides
  $`L \cdot N`; for $`N \ne 0` the two are equal exactly when $`L` is squarefree.
* {forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero`, with its
  forms
  {forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd` at
  every multiple of Miyake's level and
  {forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_mul_sq` at
  level $`N \cdot L^2`: the $`h`-form.
* {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime` and its forms
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd`,
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_mul`,
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero`,
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd` and
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_mul_sq`: the
  same statements on $`S_k(\Gamma_1(N), \chi)`, landing in $`S_k(\Gamma_1(M), \chi)`.
* {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd`: for an $`f` vanishing at
  every index coprime to $`p \cdot L`, with
  {forward_lean}`(L : ℕ).primeFactors ⊆ (N : ℕ).primeFactors`, the filter at level
  $`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right) \cdot N` is also *supported on the
  multiples of $`p`*. This is the hypothesis the Atkin–Lehner descent consumes.
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd_mul` is the same result
  read at level $`L \cdot N`.

## Implementation notes

The filter is a twist. Write $`R = \prod_{p \in \operatorname{primeFactors}(L)} p`. The trivial
Dirichlet character $`1` modulo $`R` is $`1` at the $`n` coprime to $`R` and $`0` at the others
({name}`DirichletCharacter.one_natCast`), and $`n` is coprime to $`R` exactly when it is coprime to
$`L` ({name}`Nat.coprime_prod_primeFactors_right_iff`). The twist of $`f` by this character
({name}`ModularForm.twist`, {name}`CuspForm.twist`) has $`q`-expansion $`\sum 1(n)\, a_n(f)\, q^n`
({name}`ModularForm.qExpansion_twist_coeff`), which is the filter. The twist is defined at every
level $`M` with $`N R \mid M` and $`R^2 \mid M`, and its nebentypus is $`\chi \cdot 1^2 = \chi`
({name}`ModularForm.twist_mem_modFormCharSpace` and {name}`MulChar.equivToUnitHom_one`). Twisting
commutes with the inclusion of cusp forms into modular forms
({name}`ModularForm.twist_coe_cuspForm`), so the filter of a cusp form is a cusp form. The $`h`-form
is $`f` minus the filter, both read at the same level.

## Provenance

The statements adapt AINTLIB's
[StrongMultiplicityOne/LevelChangeCharSpace.lean][LevelChangeCharSpace] (see References): the filter
lemma iterating Lemma 4.6.5 over the primes of $`L` and the $`h`-form
[miyake\_h\_form\_general][LevelChangeCharSpace-542]. The source states these for cusp forms only.
Its filter assumes a squarefree $`L` whose primes divide $`N`, at level $`L \cdot N`. Its
$`h`-form assumes a squarefree $`L`, at level $`N \cdot L^2`.
Deliberate differences from the source:

* The statements cover $`M_k(\Gamma_1(N), \chi)` as well as cusp forms, and need no {name}`NeZero`
  instance for $`N`.
* The filter and the $`h`-form are stated for every nonzero $`L`, at Miyake's level and at every
  multiple of it. Squarefreeness is assumed nowhere.
* The proof is the twist by the trivial character modulo
  $`\prod_{p \in \operatorname{primeFactors}(L)} p`. The source instead peels one prime at a time
  through $`f - V_p(T_p(f))` (the source's single-prime case of Lemma 4.6.5 for $`p \mid N`, with
  its $`q`-expansion and {name}`ite`-composition helpers), and handles the primes of $`L` that do
  not divide $`N` by a second recursion (its single-prime case for $`p \nmid N` / its general
  iteration helper / its general iterated lemma) with {name}`Eq.ndrec` casts along equalities of
  levels.
* The $`h`-form at level $`N \cdot L^2` is the form at every multiple of Miyake's level
  ({forward}`TauCeti.exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd` and
  {forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd`) read
  at that level, where the source casts with {name}`Eq.ndrec`. The final $`q`-expansion computation
  uses {name}`ModularForm.qExpansion_sub` directly in place of the source's {name}`sub_eq_add_neg`
  rewriting through {name (full := ModularForm.qExpansion_add)}`qExpansion_add` and
  {name (full := ModularForm.qExpansion_neg)}`qExpansion_neg`.

{forward (full := TauCeti.exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd)}`exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd`
and its level-$`L \cdot N` form
{forward}`TauCeti.exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd_mul` state AINTLIB's
lemma that the filter $`g_p` is supported on the multiples of $`p`, which lives in
[StrongMultiplicityOne/DescentCosets.lean][DescentCosets] at the same pinned commit and license.
The source states it for a squarefree $`l'` and concludes
membership in its {forward_lean (ns := TauCeti)}`qSupportedOnDvdSubmodule`. Here the primary
statement holds for any $`L` with {forward_lean}`(L : ℕ).primeFactors ⊆ (N : ℕ).primeFactors`, and
the conclusion is the {forward_lean (ns := TauCeti)}`QExpansionSupportedOnDvd` predicate this
repository already uses. The level-$`L \cdot N` form is derived from it by
{name}`CuspForm.restrict` rather than proved separately; for squarefree $`L` the two levels agree.

## References

* {cite "miyake1989"}[Miyake, _Modular forms_], Lemma 4.6.5.
* [C. Birkbeck, _AINTLIB_](https://github.com/CBirkbeck/AINTLIB), Apache-2.0, commit
  [2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], files
  [StrongMultiplicityOne/LevelChangeCharSpace.lean][LevelChangeCharSpace] and
  [StrongMultiplicityOne/DescentCosets.lean][DescentCosets] of its LeanModularForms project.

[LevelChangeCharSpace]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/LevelChangeCharSpace.lean
[LevelChangeCharSpace-542]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/LevelChangeCharSpace.lean#L542
[DescentCosets]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/DescentCosets.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup

open scoped MatrixGroups ModularForm

namespace TauCeti

variable {N : ℕ} {k : ℤ}

/-- *The filter at a multiple of Miyake's level.* For $`f \in M_k(\Gamma_1(N), \chi)`, a positive
integer {lean}`L`, and a level {lean}`M` with {lean}`N * ∏ p ∈ L.primeFactors, p ∣ M` and
{lean}`(∏ p ∈ L.primeFactors, p) ^ 2 ∣ M`, there is a modular form $`g \in M_k(\Gamma_1(M), \chi)`,
with the nebentypus {lean}`χ` read modulo {lean}`M`, that is a cusp form when {lean}`f` is and whose
$`q`-expansion is that of {lean}`f` restricted to the indices coprime to {lean}`L`:

$`a_n(g) = \text{if } (n, L) = 1 \text{ then } a_n(f) \text{ else } 0`.

The two conditions on {lean}`M` say that {lean}`M` is a multiple of Miyake's level
$`N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`. The form $`g` is the twist of
{lean}`f` by the trivial Dirichlet character modulo
$`\prod_{p \in \operatorname{primeFactors}(L)} p`. -/
theorem exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd
    (χ : (ZMod N)ˣ →* ℂˣ) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) {L M : ℕ} [NeZero L]
    (hNM : N * ∏ p ∈ L.primeFactors, p ∣ M) (hLM : (∏ p ∈ L.primeFactors, p) ^ 2 ∣ M) :
    ∃ g : ModularForm ((Gamma1 M).map (mapGL ℝ)) k,
      g ∈ modFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNM))) ∧
      (f.IsCuspForm → g.IsCuspForm) ∧
      ∀ n, (qExpansion 1 g).coeff n = if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 := by
  have : NeZero (∏ p ∈ L.primeFactors, p) :=
    ⟨ne_zero_of_dvd_ne_zero (NeZero.ne L) (Nat.prod_primeFactors_dvd L)⟩
  have hRM : (∏ p ∈ L.primeFactors, p) * ∏ p ∈ L.primeFactors, p ∣ M := by rwa [← sq]
  refine ⟨ModularForm.twist (1 : DirichletCharacter ℂ _) hNM hRM f, ?_, ?_, fun n ↦ ?_⟩
  · simpa using ModularForm.twist_mem_modFormCharSpace 1 hNM hRM hf
  · -- the twist of the image of a cusp form `f'` is the image of the twist of `f'`
    rintro ⟨f', rfl⟩
    refine ⟨CuspForm.twist (1 : DirichletCharacter ℂ _) hNM hRM f', ?_⟩
    rw [CuspForm.toModularFormₗ_eq_coe, CuspForm.toModularFormₗ_eq_coe,
      ModularForm.twist_coe_cuspForm]
  · simp only [ModularForm.qExpansion_twist_coeff, DirichletCharacter.one_natCast,
      Nat.coprime_prod_primeFactors_right_iff (NeZero.ne L), ite_mul, one_mul, zero_mul]

/-- *The filter on cusp forms at a multiple of Miyake's level.* For $`f \in S_k(\Gamma_1(N), \chi)`,
a positive integer {lean}`L`, and a level {lean}`M` with {lean}`N * ∏ p ∈ L.primeFactors, p ∣ M` and
{lean}`(∏ p ∈ L.primeFactors, p) ^ 2 ∣ M`, there is a cusp form $`g \in S_k(\Gamma_1(M), \chi)`,
with the nebentypus {lean}`χ` read modulo {lean}`M`, whose $`q`-expansion is that of {lean}`f`
restricted to the indices coprime to {lean}`L`:

$`a_n(g) = \text{if } (n, L) = 1 \text{ then } a_n(f) \text{ else } 0`.

As for modular forms ({name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd`),
$`g` is the twist of {lean}`f` by the trivial Dirichlet character modulo
$`\prod_{p \in \operatorname{primeFactors}(L)} p`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {L M : ℕ} [NeZero L]
    (hNM : N * ∏ p ∈ L.primeFactors, p ∣ M) (hLM : (∏ p ∈ L.primeFactors, p) ^ 2 ∣ M) :
    ∃ g : CuspForm ((Gamma1 M).map (mapGL ℝ)) k,
      g ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNM))) ∧
      ∀ n, (qExpansion 1 g).coeff n = if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 := by
  have : NeZero (∏ p ∈ L.primeFactors, p) :=
    ⟨ne_zero_of_dvd_ne_zero (NeZero.ne L) (Nat.prod_primeFactors_dvd L)⟩
  have hRM : (∏ p ∈ L.primeFactors, p) * ∏ p ∈ L.primeFactors, p ∣ M := by rwa [← sq]
  refine ⟨CuspForm.twist (1 : DirichletCharacter ℂ _) hNM hRM f, ?_, fun n ↦ ?_⟩
  · simpa using CuspForm.twist_mem_cuspFormCharSpace 1 hNM hRM hf
  · simp only [CuspForm.qExpansion_twist_coeff, DirichletCharacter.one_natCast,
      Nat.coprime_prod_primeFactors_right_iff (NeZero.ne L), ite_mul, one_mul, zero_mul]

/-- *The $`h`-form at a multiple of Miyake's level.* For $`f \in M_k(\Gamma_1(N), \chi)`, a positive
integer {lean}`L`, and a level {lean}`M` with {lean}`N * ∏ p ∈ L.primeFactors, p ∣ M` and
{lean}`(∏ p ∈ L.primeFactors, p) ^ 2 ∣ M`, there is a modular form $`h \in M_k(\Gamma_1(M), \chi)`,
with the nebentypus {lean}`χ` read modulo {lean}`M`, that is a cusp form when {lean}`f` is and whose
$`q`-expansion is that of {lean}`f` restricted to the indices _not_ coprime to {lean}`L`:

$`a_n(h) = \text{if } (n, L) = 1 \text{ then } 0 \text{ else } a_n(f)`.

It is {lean}`f` minus the filter of
{name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd`, both read at level
{lean}`M`. -/
theorem exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd
    (χ : (ZMod N)ˣ →* ℂˣ) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) {L M : ℕ} [NeZero L]
    (hNM : N * ∏ p ∈ L.primeFactors, p ∣ M) (hLM : (∏ p ∈ L.primeFactors, p) ^ 2 ∣ M) :
    ∃ h : ModularForm ((Gamma1 M).map (mapGL ℝ)) k,
      h ∈ modFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNM))) ∧
      (f.IsCuspForm → h.IsCuspForm) ∧
      ∀ n, (qExpansion 1 h).coeff n = if Nat.Coprime n L then 0 else (qExpansion 1 f).coeff n := by
  have hNM' : N ∣ M := dvd_of_mul_right_dvd hNM
  obtain ⟨g, hg, hgc, hgq⟩ :=
    exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf hNM hLM
  refine ⟨_root_.ModularForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM') f - g,
    Submodule.sub_mem _ (ModularForm.restrict_mem_modFormCharSpace χ hNM' hf) hg,
    fun hfc ↦ Submodule.sub_mem _ (_root_.ModularForm.restrict_mem_cuspFormSubmodule _ hfc)
      (hgc hfc), fun n ↦ ?_⟩
  rw [FunLike.coe_sub, _root_.ModularForm.qExpansion_sub one_pos
    (one_mem_strictPeriods_Gamma1_map _), map_sub, _root_.ModularForm.coe_restrict, hgq n]
  split_ifs <;> simp

/-- *The $`h`-form of a cusp form at a multiple of Miyake's level.* For
$`f \in S_k(\Gamma_1(N), \chi)`, a positive integer {lean}`L`, and a level {lean}`M` with
{lean}`N * ∏ p ∈ L.primeFactors, p ∣ M` and {lean}`(∏ p ∈ L.primeFactors, p) ^ 2 ∣ M`, there is a
cusp form $`h \in S_k(\Gamma_1(M), \chi)`, with the nebentypus {lean}`χ` read modulo {lean}`M`,
whose $`q`-expansion is that of {lean}`f` restricted to the indices _not_ coprime to {lean}`L`:

$`a_n(h) = \text{if } (n, L) = 1 \text{ then } 0 \text{ else } a_n(f)`.

It is {lean}`f` minus the filter of
{name}`exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd`, both read at level
{lean}`M`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {L M : ℕ} [NeZero L]
    (hNM : N * ∏ p ∈ L.primeFactors, p ∣ M) (hLM : (∏ p ∈ L.primeFactors, p) ^ 2 ∣ M) :
    ∃ h : CuspForm ((Gamma1 M).map (mapGL ℝ)) k,
      h ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_of_mul_right_dvd hNM))) ∧
      ∀ n, (qExpansion 1 h).coeff n = if Nat.Coprime n L then 0 else (qExpansion 1 f).coeff n := by
  have hNM' : N ∣ M := dvd_of_mul_right_dvd hNM
  obtain ⟨g, hg, hgq⟩ :=
    exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf hNM hLM
  refine ⟨CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hNM') f - g,
    Submodule.sub_mem _ (CuspForm.restrict_mem_cuspFormCharSpace χ hNM' hf) hg, fun n ↦ ?_⟩
  rw [FunLike.coe_sub, _root_.ModularForm.qExpansion_sub one_pos
    (one_mem_strictPeriods_Gamma1_map _), map_sub, CuspForm.coe_restrict, hgq n]
  split_ifs <;> simp

/-- *Miyake's level admits the filter.*
$`N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2` is a multiple of
$`N \prod_{p \mid L} p` and of $`\prod_{p \mid L} p^2`. The first because the primes of {lean}`L`
not dividing {lean}`N` enter it squared; the second because the primes of {lean}`L` dividing
{lean}`N` already divide {lean}`N`. -/
private theorem mul_prod_primeFactors_dvd_and_sq_dvd (N L : ℕ) :
    N * ∏ p ∈ L.primeFactors, p ∣
        N * (∏ p ∈ L.primeFactors with p ∣ N, p) * ∏ p ∈ L.primeFactors with ¬p ∣ N, p ^ 2 ∧
      (∏ p ∈ L.primeFactors, p) ^ 2 ∣
        N * (∏ p ∈ L.primeFactors with p ∣ N, p) * ∏ p ∈ L.primeFactors with ¬p ∣ N, p ^ 2 := by
  have hA : ∏ p ∈ L.primeFactors with p ∣ N, p ∣ N := Finset.prod_primes_dvd N
    (fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  rw [← Finset.prod_filter_mul_prod_filter_not L.primeFactors (· ∣ N), Finset.prod_pow, mul_pow]
  refine ⟨?_, mul_dvd_mul_right ?_ _⟩
  · rw [← mul_assoc]
    exact mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  · rw [sq]
    exact mul_dvd_mul_right hA _

/-- *Miyake's Lemma 4.6.5.* For $`f \in M_k(\Gamma_1(N), \chi)` and a positive integer {lean}`L`,
the series $`\sum_{(n, L) = 1} a_n(f) q^n` is a modular form $`g \in M_k(\Gamma_1(M), \chi)` at
level $`M = N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`:

$`a_n(g) = \text{if } (n, L) = 1 \text{ then } a_n(f) \text{ else } 0`,

and $`g` is a cusp form when {lean}`f` is. The nebentypus of $`g` is {lean}`χ` read modulo $`M`. A
prime of {lean}`L` dividing {lean}`N` raises the level by a factor $`p`, and one not dividing
{lean}`N` by a factor $`p^2`. The same statement at every multiple of $`M` is
{name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd`, and on
$`S_k(\Gamma_1(N), \chi)` it is
{forward}`exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime`. -/
theorem exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime (χ : (ZMod N)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) {L : ℕ}
    [NeZero L] :
    ∃ g : ModularForm ((Gamma1 (N * (∏ p ∈ L.primeFactors with p ∣ N, p) *
        ∏ p ∈ L.primeFactors with ¬p ∣ N, p ^ 2)).map (mapGL ℝ)) k,
      g ∈ modFormCharSpace k (χ.comp (ZMod.unitsMap ((Nat.dvd_mul_right N _).mul_right _))) ∧
      (f.IsCuspForm → g.IsCuspForm) ∧
      ∀ n, (qExpansion 1 g).coeff n = if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 :=
  exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd N L).1 (mul_prod_primeFactors_dvd_and_sq_dvd N L).2

/-- *Miyake's Lemma 4.6.5 on cusp forms.* For $`f \in S_k(\Gamma_1(N), \chi)` and a positive integer
{lean}`L`, there is a cusp form $`g \in S_k(\Gamma_1(M), \chi)` at Miyake's level
$`M = N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`, with the nebentypus {lean}`χ`
read modulo $`M`, whose $`q`-expansion is that of {lean}`f` restricted to the indices coprime to
{lean}`L`:

$`a_n(g) = \text{if } (n, L) = 1 \text{ then } a_n(f) \text{ else } 0`.

The same statement at every multiple of $`M` is
{name}`exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime (χ : (ZMod N)ˣ →* ℂˣ)
    {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k} (hf : f ∈ cuspFormCharSpace k χ) {L : ℕ}
    [NeZero L] :
    ∃ g : CuspForm ((Gamma1 (N * (∏ p ∈ L.primeFactors with p ∣ N, p) *
        ∏ p ∈ L.primeFactors with ¬p ∣ N, p ^ 2)).map (mapGL ℝ)) k,
      g ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap ((Nat.dvd_mul_right N _).mul_right _))) ∧
      ∀ n, (qExpansion 1 g).coeff n = if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 :=
  exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd N L).1 (mul_prod_primeFactors_dvd_and_sq_dvd N L).2

/-- *$`L \cdot N` admits the filter when {lean}`L.primeFactors ⊆ N.primeFactors`.* Then
$`\prod_{p \in \operatorname{primeFactors}(L)} p` divides both {lean}`L` and {lean}`N`, so
$`L \cdot N` is a multiple of {lean}`N * ∏ p ∈ L.primeFactors, p` and of
{lean}`(∏ p ∈ L.primeFactors, p) ^ 2`. -/
private theorem mul_prod_primeFactors_dvd_and_sq_dvd_mul {N L : ℕ}
    (hLN : L.primeFactors ⊆ N.primeFactors) :
    N * ∏ p ∈ L.primeFactors, p ∣ L * N ∧ (∏ p ∈ L.primeFactors, p) ^ 2 ∣ L * N := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm]
    exact mul_dvd_mul_right (Nat.prod_primeFactors_dvd L) N
  · rw [sq]
    exact mul_dvd_mul (Nat.prod_primeFactors_dvd L) (Nat.prod_dvd_of_subset_primeFactors hLN)

/-- *The filter at level $`L \cdot N`, for {lean}`L.primeFactors ⊆ N.primeFactors`.* For
$`f \in M_k(\Gamma_1(N), \chi)` and a nonzero {lean}`L` with {lean}`L.primeFactors ⊆ N.primeFactors`
(for $`N \ne 0`: every prime of {lean}`L` divides {lean}`N`; for $`N = 0` this forces $`L = 1`),
there is a modular form $`g` of level $`L \cdot N`, with the nebentypus {lean}`χ` read at that
level, that is a cusp form when {lean}`f` is and whose $`q`-expansion is that of {lean}`f`
restricted to the indices coprime to {lean}`L`:

$`a_n(g) = \text{if } (n, L) = 1 \text{ then } a_n(f) \text{ else } 0`.

Under this hypothesis Miyake's level
$`N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2` is
$`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right) \cdot N`; it divides $`L \cdot N`, and
for $`N \ne 0` it equals $`L \cdot N` exactly when {lean}`L` is squarefree. The hypothesis on the
primes of {lean}`L` matters for this level: a prime $`p \nmid N` costs Miyake's level a factor
$`p^2`, more than $`L \cdot N` supplies when $`p^2 \nmid L`. For an arbitrary {lean}`L` see
{name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime`. -/
theorem exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_mul
    (χ : (ZMod N)ˣ →* ℂˣ) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) {L : ℕ} [NeZero L]
    (hLN : L.primeFactors ⊆ N.primeFactors) :
    ∃ g : ModularForm ((Gamma1 (L * N)).map (mapGL ℝ)) k,
      g ∈ modFormCharSpace k (χ.comp (ZMod.unitsMap (Nat.dvd_mul_left N L))) ∧
      (f.IsCuspForm → g.IsCuspForm) ∧
      ∀ n, (qExpansion 1 g).coeff n = if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 :=
  exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul hLN).1
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul hLN).2

/-- *The cusp-form filter at level $`L \cdot N`, for {lean}`L.primeFactors ⊆ N.primeFactors`.* For
$`f \in S_k(\Gamma_1(N), \chi)` and a nonzero {lean}`L` with
{lean}`L.primeFactors ⊆ N.primeFactors`, there is a cusp form $`g` of level $`L \cdot N`, with the
nebentypus {lean}`χ` read at that level, whose $`q`-expansion is that of {lean}`f` restricted to the
indices coprime to {lean}`L`:

$`a_n(g) = \text{if } (n, L) = 1 \text{ then } a_n(f) \text{ else } 0`.

As for modular forms ({name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_mul`),
Miyake's level is then $`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right) \cdot N`, which
divides $`L \cdot N`. For an arbitrary {lean}`L` see
{name}`exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_mul
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {L : ℕ} [NeZero L]
    (hLN : L.primeFactors ⊆ N.primeFactors) :
    ∃ g : CuspForm ((Gamma1 (L * N)).map (mapGL ℝ)) k,
      g ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap (Nat.dvd_mul_left N L))) ∧
      ∀ n, (qExpansion 1 g).coeff n = if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 :=
  exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul hLN).1
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul hLN).2

/-- *The $`h`-form at Miyake's level.* For $`f \in M_k(\Gamma_1(N), \chi)` and a positive integer
{lean}`L`, there is a modular form $`h` at Miyake's level
$`M = N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`, with the nebentypus {lean}`χ`
read modulo $`M`, that is a cusp form when {lean}`f` is and whose $`q`-expansion is that of
{lean}`f` restricted to the indices _not_ coprime to {lean}`L`:

$`a_n(h) = \text{if } (n, L) = 1 \text{ then } 0 \text{ else } a_n(f)`.

It is {lean}`f` minus the filter of
{name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime`, both read at level $`M`. -/
theorem exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero
    (χ : (ZMod N)ˣ →* ℂˣ) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) {L : ℕ} [NeZero L] :
    ∃ h : ModularForm ((Gamma1 (N * (∏ p ∈ L.primeFactors with p ∣ N, p) *
        ∏ p ∈ L.primeFactors with ¬p ∣ N, p ^ 2)).map (mapGL ℝ)) k,
      h ∈ modFormCharSpace k (χ.comp (ZMod.unitsMap ((Nat.dvd_mul_right N _).mul_right _))) ∧
      (f.IsCuspForm → h.IsCuspForm) ∧
      ∀ n, (qExpansion 1 h).coeff n = if Nat.Coprime n L then 0 else (qExpansion 1 f).coeff n :=
  exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd N L).1 (mul_prod_primeFactors_dvd_and_sq_dvd N L).2

/-- *The $`h`-form of a cusp form at Miyake's level.* For $`f \in S_k(\Gamma_1(N), \chi)` and a
positive integer {lean}`L`, there is a cusp form $`h` at Miyake's level
$`M = N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`, with the nebentypus {lean}`χ`
read modulo $`M`, whose $`q`-expansion is that of {lean}`f` restricted to the indices _not_ coprime
to {lean}`L`:

$`a_n(h) = \text{if } (n, L) = 1 \text{ then } 0 \text{ else } a_n(f)`.

It is {lean}`f` minus the filter of
{name}`exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime`, both read at level $`M`. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {L : ℕ} [NeZero L] :
    ∃ h : CuspForm ((Gamma1 (N * (∏ p ∈ L.primeFactors with p ∣ N, p) *
        ∏ p ∈ L.primeFactors with ¬p ∣ N, p ^ 2)).map (mapGL ℝ)) k,
      h ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap ((Nat.dvd_mul_right N _).mul_right _))) ∧
      ∀ n, (qExpansion 1 h).coeff n = if Nat.Coprime n L then 0 else (qExpansion 1 f).coeff n :=
  exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd N L).1 (mul_prod_primeFactors_dvd_and_sq_dvd N L).2

/-- *$`N \cdot L^2` admits the filter.* It is a multiple of {lean}`N * ∏ p ∈ L.primeFactors, p` and
of {lean}`(∏ p ∈ L.primeFactors, p) ^ 2`, since $`\prod_{p \in \operatorname{primeFactors}(L)} p`
divides {lean}`L`. -/
private theorem mul_prod_primeFactors_dvd_and_sq_dvd_mul_sq (N L : ℕ) :
    N * ∏ p ∈ L.primeFactors, p ∣ N * L ^ 2 ∧ (∏ p ∈ L.primeFactors, p) ^ 2 ∣ N * L ^ 2 :=
  ⟨mul_dvd_mul_left N ((Nat.prod_primeFactors_dvd L).trans (dvd_pow_self L two_ne_zero)),
    (pow_dvd_pow_of_dvd (Nat.prod_primeFactors_dvd L) 2).trans (dvd_mul_left _ N)⟩

/-- *The $`h`-form at level $`N \cdot L^2`.* For $`f \in M_k(\Gamma_1(N), \chi)` and any nonzero
{lean}`L`, there is a modular form $`h` of level $`N \cdot L^2`, with the nebentypus {lean}`χ` read
at that level, that is a cusp form when {lean}`f` is and whose $`q`-expansion is that of {lean}`f`
restricted to the indices _not_ coprime to {lean}`L`:

$`a_n(h) = \text{if } (n, L) = 1 \text{ then } 0 \text{ else } a_n(f)`.

$`N \cdot L^2` is the level at which the source this file adapts (AINTLIB's lemma on the general
$`h`-form) states the $`h`-form. It is a multiple of Miyake's level
$`N \prod_{p \mid L, p \mid N} p \prod_{p \mid L, p \nmid N} p^2`, and for $`N \ne 0` it is equal to
it exactly when {lean}`L` is squarefree and coprime to {lean}`N`. -/
theorem exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_mul_sq
    (χ : (ZMod N)ˣ →* ℂˣ) {f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ modFormCharSpace k χ) {L : ℕ} [NeZero L] :
    ∃ h : ModularForm ((Gamma1 (N * L ^ 2)).map (mapGL ℝ)) k,
      h ∈ modFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_mul_right N (L ^ 2)))) ∧
      (f.IsCuspForm → h.IsCuspForm) ∧
      ∀ n, (qExpansion 1 h).coeff n = if Nat.Coprime n L then 0 else (qExpansion 1 f).coeff n :=
  exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul_sq N L).1
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul_sq N L).2

/-- *The $`h`-form of a cusp form at level $`N \cdot L^2`.* For $`f \in S_k(\Gamma_1(N), \chi)` and
any nonzero {lean}`L`, there is a cusp form $`h` of level $`N \cdot L^2`, with the nebentypus
{lean}`χ` read at that level, whose $`q`-expansion is that of {lean}`f` restricted to the indices
_not_ coprime to {lean}`L`:

$`a_n(h) = \text{if } (n, L) = 1 \text{ then } 0 \text{ else } a_n(f)`.

As for modular forms
({name}`exists_mem_modFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_mul_sq`), $`N \cdot L^2` is
the source's level, a multiple of Miyake's. -/
theorem exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_mul_sq
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {L : ℕ} [NeZero L] :
    ∃ h : CuspForm ((Gamma1 (N * L ^ 2)).map (mapGL ℝ)) k,
      h ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap (dvd_mul_right N (L ^ 2)))) ∧
      ∀ n, (qExpansion 1 h).coeff n = if Nat.Coprime n L then 0 else (qExpansion 1 f).coeff n :=
  exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_zero_of_dvd χ hf
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul_sq N L).1
    (mul_prod_primeFactors_dvd_and_sq_dvd_mul_sq N L).2

/-- *The filter of a form vanishing off $`p \cdot L` is supported on the multiples of {lean}`p`.* If
$`f \in S_k(\Gamma_1(N), \chi)` has $`a_n(f) = 0` at every $`n` coprime to $`p \cdot L`, then its
coprime-to-{lean}`L` filter — a cusp form of level
$`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right) \cdot N` whose $`q`-expansion is
$`a_n(f)` at the $`n` coprime to {lean}`L` and $`0` elsewhere — satisfies
{lean}`QExpansionSupportedOnDvd p`.

{forward_lean}`QExpansionSupportedOnDvd p g` is the hypothesis of
{name (scope := "TauCeti.NumberTheory.ModularForms.Newforms.AtkinLehner")}`TauCeti.mem_cuspFormsOld_of_qExpansionSupportedOnDvd`,
so this is what carries the coprime filter into the level-lowering dichotomy. Here {lean}`L` may be
any natural number with {lean}`L.primeFactors ⊆ N.primeFactors`, including $`0`, where the witness
is the zero form; {lean}`p` need not divide {lean}`N`, and no relation between {lean}`p` and
{lean}`L` is assumed. -/
theorem exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {p L : ℕ} (hp : p.Prime)
    (hLN : L.primeFactors ⊆ N.primeFactors)
    (hvan : ∀ n, Nat.Coprime n (p * L) → (qExpansion 1 f).coeff n = 0) :
    ∃ g : CuspForm ((Gamma1 ((∏ q ∈ L.primeFactors, q) * N)).map (mapGL ℝ)) k,
      g ∈ cuspFormCharSpace k
          (χ.comp (ZMod.unitsMap (Nat.dvd_mul_left N (∏ q ∈ L.primeFactors, q)))) ∧
        QExpansionSupportedOnDvd p g ∧
        ∀ n, (qExpansion 1 g).coeff n =
          if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · -- at `L = 0` only `n = 1` is coprime to `L`, and `hvan` kills that coefficient
    have h0 {M : ℕ} (n : ℕ) :
        (qExpansion 1 ⇑(0 : CuspForm ((Gamma1 M).map (mapGL ℝ)) k)).coeff n = 0 := by
      simp [FunLike.coe_zero, UpperHalfPlane.qExpansion_zero]
    refine ⟨0, Submodule.zero_mem _, ?_, fun n ↦ ?_⟩
    · rw [qExpansionSupportedOnDvd_iff, PowerSeries.isSupportedOnDvd_iff]
      exact fun n _ ↦ h0 n
    · rcases eq_or_ne n 1 with rfl | hn
      · rw [h0]
        simp [hvan 1 (by simp)]
      · rw [h0]
        simp [Nat.coprime_zero_right, hn]
  have : NeZero L := ⟨hL.ne'⟩
  have hRN : (∏ q ∈ L.primeFactors, q) ^ 2 ∣ (∏ q ∈ L.primeFactors, q) * N := by
    rw [sq]
    exact mul_dvd_mul_left _ (Nat.prod_dvd_of_subset_primeFactors hLN)
  obtain ⟨g, hgχ, hgq⟩ := exists_mem_cuspFormCharSpace_qExpansion_coeff_eq_ite_coprime_of_dvd χ hf
    (dvd_of_eq (mul_comm _ _)) hRN
  refine ⟨g, hgχ, ?_, hgq⟩
  rw [qExpansionSupportedOnDvd_iff, PowerSeries.isSupportedOnDvd_iff]
  intro n hn
  -- at an `n` off the multiples of `p`, primality gives `(n, p) = 1`, so the filter's two cases
  -- are `hvan` and the filter's own zero
  rw [hgq n]
  split_ifs with hcop
  · exact hvan n (Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr hn).symm hcop)
  · rfl

/-- *The {lean}`p`-supported filter at level $`L \cdot N`.* This is
{name}`TauCeti.exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd` read at level $`L \cdot N`
instead of $`\left(\prod_{p \in \operatorname{primeFactors}(L)} p\right) \cdot N`: the latter
divides the former, and the form is restricted along that divisibility. For a squarefree {lean}`L`
the two levels agree. -/
theorem exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd_mul
    (χ : (ZMod N)ˣ →* ℂˣ) {f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k}
    (hf : f ∈ cuspFormCharSpace k χ) {p L : ℕ} (hp : p.Prime)
    (hLN : L.primeFactors ⊆ N.primeFactors)
    (hvan : ∀ n, Nat.Coprime n (p * L) → (qExpansion 1 f).coeff n = 0) :
    ∃ g : CuspForm ((Gamma1 (L * N)).map (mapGL ℝ)) k,
      g ∈ cuspFormCharSpace k (χ.comp (ZMod.unitsMap (Nat.dvd_mul_left N L))) ∧
        QExpansionSupportedOnDvd p g ∧
        ∀ n, (qExpansion 1 g).coeff n =
          if Nat.Coprime n L then (qExpansion 1 f).coeff n else 0 := by
  have hdvd : (∏ q ∈ L.primeFactors, q) * N ∣ L * N :=
    mul_dvd_mul_right (Nat.prod_primeFactors_dvd L) N
  obtain ⟨g, hgχ, hgsupp, hgq⟩ :=
    exists_mem_cuspFormCharSpace_qExpansionSupportedOnDvd χ hf hp hLN hvan
  refine ⟨CuspForm.restrict (Gamma1_map_le_Gamma1_map_of_dvd hdvd) g,
    CuspForm.restrict_mem_cuspFormCharSpace_comp χ _ hdvd hgχ, ?_, fun n ↦ ?_⟩
  · rwa [qExpansionSupportedOnDvd_iff, CuspForm.coe_restrict, ← qExpansionSupportedOnDvd_iff]
  · rw [CuspForm.coe_restrict]
    exact hgq n

end TauCeti
