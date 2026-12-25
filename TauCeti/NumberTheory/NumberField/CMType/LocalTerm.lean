/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import TauCeti.NumberTheory.NumberField.CMType.Basic
public import TauCeti.RingTheory.Polynomial.RootEnumeration

import TauCeti.Analysis.Complex.Polynomial.Conjugation
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie roots and local terms

Let $`E` be a number field, $`\Phi` a CM type of $`E` and $`\varphi_0 \in \Phi` a base embedding.
For $`\mu \in \mathbb{C}` and an embedding $`\sigma : E \to \mathbb{C}`, a root $`r` of $`\sigma(P)`
is a *Lie root* ({forward}`TauCeti.IsLieRoot`) if $`r = \mu` for $`\sigma = \varphi_0`,
$`r \ne \operatorname{star}(\mu)` for $`\sigma = \operatorname{star}(\varphi_0)`, always for
$`\sigma \in \Phi \setminus \{\varphi_0\}`, and never for the other embeddings
$`\sigma \notin \Phi`. The multiset $`R_{\sigma}` ({forward}`TauCeti.localTermRootPolynomials`)
lists the roots of $`\sigma(P)` as the polynomials $`r X` for the Lie roots and the constants $`r`
for the others.

The roots of $`\varphi_0(P)` are numbered by a finite index set $`n`
({name}`Polynomial.rootEnumeration`), as $`r_1, \ldots, r_n`. This lists every root, with
multiplicity, exactly when $`\operatorname{natDegree}(P) = \operatorname{card}(n)`; for an index set
of another size the $`r_j` are unspecified values that need not be roots. When $`P` is the
characteristic polynomial of $`y \in \operatorname{GL}_n(E)` and the same index set $`n` is used,
this is the numbering of $`\operatorname{markedReflection}(y, \varphi_0)`, so the mark $`j` of a
local term and of a marked reflection names the same root. For $`\alpha \in \mathcal{O}_E^{\iota}`
and $`j \in n` the *local term* ({forward}`TauCeti.localTerm`) is
$`p_{\alpha,P,j}(X) = L_j(r_j X) \cdot \prod_{i \in \iota} \prod_{\sigma} \prod_{\eta \in R_{\sigma}} (1 - \sigma(\alpha_i) \eta)`,
for $`L_j` the Lagrange basis polynomial {name}`Lagrange.basis` applied to {name}`Finset.univ`, $`r`
and $`j`. When the numbered roots are distinct, $`L_j` is $`1` at $`r_j` and $`0` at the other
$`r_i`, so the value of the local term at $`1` is the product of $`1 - \sigma(\alpha_i) r` over
$`i \in \iota`, the embeddings $`\sigma` and the roots $`r` of $`\sigma(P)` with multiplicity; when
$`r_j` is repeated, $`L_j` is $`0`.

## Main definitions

* {forward}`TauCeti.IsLieRoot` applied to Φ, φ₀, σ, μ, r: $`r` is a Lie root at $`\sigma` for the
  mark $`\mu`.
* {forward}`TauCeti.localTermRootPolynomials` applied to Φ, φ₀, P, μ, σ: the roots of $`\sigma(P)`,
  multiplied by $`X` when they are Lie roots.
* {forward}`TauCeti.localTerm` applied to Φ, φ₀, α, P, j: the local term $`p_{\alpha,P,j}`.

## Main results

* {forward}`TauCeti.isLieRoot_self_iff`, {forward}`TauCeti.isLieRoot_star_iff`,
  {forward}`TauCeti.isLieRoot_of_mem`, {forward}`TauCeti.not_isLieRoot_of_notMem`: the four cases of
  a Lie root.
* {forward}`TauCeti.localTermRootPolynomials_def`, {forward}`TauCeti.card_localTermRootPolynomials`,
  {forward}`TauCeti.map_eval_zero_localTermRootPolynomials`: $`R_{\sigma}` has
  one entry for each root of $`\sigma(P)`, and its constant terms are those roots or $`0`.
* {forward}`TauCeti.sum_card_filter_isLieRoot`: for every mark there are $`\deg P \cdot |\Phi|` Lie
  roots over all embeddings.
* {forward}`TauCeti.localTerm_def`: the local term written out with the numbered roots.
* {forward}`TauCeti.eval_localTerm`: the value of the local term at any point.
* {forward}`TauCeti.eval_one_localTerm`: for distinct numbered roots, the value of the local term at
  $`1`.
* {forward}`TauCeti.eval_zero_localTerm`: the constant term of the local term, a product over the
  roots that are not Lie roots.

## References

* https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a], file
  [src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData] (the source's numbering of roots, the
  source's Lie-root predicate, the source's list of Lie roots, the source's local term); Apache 2.0,
  descended from https://github.com/lsernau/grh-lean. The numbering of roots is Tau Ceti's
  {name}`Polynomial.rootEnumeration`, and the infinite places are replaced by the embeddings of a CM
  type.

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
-/

public section

open Polynomial Finset NumberField

namespace TauCeti

section LieRoot

variable {E : Type*} [CommRing E] (Φ : CMType E) (φ₀ : Φ)

open scoped Classical in
/-- A complex number {lean}`r` is a *Lie root* at the embedding $`\sigma : E \to \mathbb{C}` for the
mark $`\mu \in \mathbb{C}` if $`r = \mu` when $`\sigma = \varphi_0`, {lean}`r ≠ star μ` when
$`\sigma = \operatorname{star}(\varphi_0)`, and otherwise exactly when $`\sigma \in \Phi`. -/
def IsLieRoot (σ : E →+* ℂ) (μ r : ℂ) : Prop :=
  if σ = φ₀ then r = μ else if σ = star (φ₀ : E →+* ℂ) then r ≠ star μ else σ ∈ Φ

open scoped Classical in
/-- The roots $`r` of $`\sigma(P)`, with multiplicity, as the polynomials $`r X` for the Lie roots
for the mark {lean}`μ` ({name}`TauCeti.IsLieRoot`) and the constants $`r` for the others. -/
noncomputable def localTermRootPolynomials (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) : Multiset ℂ[X] :=
  (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then C r * X else C r

open scoped Classical in
/-- Unfolding {name}`TauCeti.localTermRootPolynomials`. -/
theorem localTermRootPolynomials_def (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) :
    localTermRootPolynomials Φ φ₀ P μ σ =
      (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then C r * X else C r := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

variable {Φ φ₀}

/-- At the base embedding {lean}`φ₀` the only Lie root is the mark. -/
@[simp]
theorem isLieRoot_self_iff {μ r : ℂ} : IsLieRoot Φ φ₀ φ₀ μ r ↔ r = μ := by
  simp [IsLieRoot]

/-- At the conjugate $`\operatorname{star}(\varphi_0)` of the base embedding the Lie roots are all
{lean}`r ≠ star μ`. -/
@[simp]
theorem isLieRoot_star_iff {μ r : ℂ} :
    IsLieRoot Φ φ₀ (star (φ₀ : E →+* ℂ)) μ r ↔ r ≠ star μ := by
  simp [IsLieRoot, Φ.ringHom_star_ne_self]

/-- At an embedding of {lean}`Φ` other than {lean}`φ₀` every complex number is a Lie root. -/
theorem isLieRoot_of_mem {σ : E →+* ℂ} (hσ : σ ∈ Φ) (hne : σ ≠ φ₀) (μ r : ℂ) :
    IsLieRoot Φ φ₀ σ μ r := by
  have hstar : σ ≠ star (φ₀ : E →+* ℂ) := by
    rintro rfl
    exact (Φ.star_mem_iff _).1 hσ φ₀.property
  simp [IsLieRoot, hne, hstar, hσ]

/-- At an embedding outside {lean}`Φ` other than $`\operatorname{star}(\varphi_0)` there are no Lie
roots. -/
theorem not_isLieRoot_of_notMem {σ : E →+* ℂ} (hσ : σ ∉ Φ) (hne : σ ≠ star (φ₀ : E →+* ℂ))
    (μ r : ℂ) : ¬ IsLieRoot Φ φ₀ σ μ r := by
  have hne₀ : σ ≠ φ₀ := by
    rintro rfl
    exact hσ φ₀.property
  simp [IsLieRoot, hne₀, hne, hσ]

/-- {name}`TauCeti.localTermRootPolynomials` has one entry for each root of $`\sigma(P)`, counted
with multiplicity. -/
@[simp]
theorem card_localTermRootPolynomials (P : E[X]) (μ : ℂ) (σ : E →+* ℂ) :
    Multiset.card (localTermRootPolynomials Φ φ₀ P μ σ) = Multiset.card (P.map σ).roots :=
  Multiset.card_map _ _

/-- The constant terms of the entries of {name}`TauCeti.localTermRootPolynomials` are $`0` at the
Lie roots and the root itself at the others. -/
theorem map_eval_zero_localTermRootPolynomials (P : E[X]) (μ : ℂ) (σ : E →+* ℂ)
    [DecidablePred (IsLieRoot Φ φ₀ σ μ)] :
    (localTermRootPolynomials Φ φ₀ P μ σ).map (eval 0) =
      (P.map σ).roots.map fun r ↦ if IsLieRoot Φ φ₀ σ μ r then 0 else r := by
  classical
  rw [localTermRootPolynomials, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ ↦ ?_
  by_cases h : IsLieRoot Φ φ₀ σ μ r <;> simp [h]

end LieRoot

section LocalTerm

variable {E : Type*} [Field E] (Φ : CMType E) (φ₀ : Φ)

/-- The *local term* $`p_{\alpha,P,j}` of $`\alpha \in \mathcal{O}_E^{\iota}`, $`P \in E[X]` and
$`j \in n`: with $`r` the numbered roots of $`\varphi_0(P)` and
$`L_j = \operatorname{basis}(\operatorname{univ}, r, j)` ({name}`Lagrange.basis`) (when the $`r_i`
are distinct, the Lagrange basis polynomial that is $`1` at $`r_j` and $`0` at the other $`r_i`), it
is $`L_j(r_j X)` times the product of $`1 - \sigma(\alpha_i) \eta` over $`i \in \iota`, the
embeddings $`\sigma : E \to \mathbb{C}` and the entries $`\eta` of
{name}`TauCeti.localTermRootPolynomials` at $`\sigma` for the mark $`r_j`.

The $`r_i` list the roots of $`\varphi_0(P)` with multiplicity only when
{lean}`P.natDegree = Fintype.card n`; for other index sets they are unspecified values. When
{lean}`P` is the characteristic polynomial of $`y \in \operatorname{GL}_n(E)`, the mark {lean}`j`
names the same root as $`\operatorname{markedReflection}(y, \varphi_0, j)`. -/
noncomputable def localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) : ℂ[X] :=
  let r := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n
  (Lagrange.basis univ r j).comp (C (r j) * X) *
    ∏ i, ∏ σ : E →+* ℂ,
      ((localTermRootPolynomials Φ φ₀ P (r j) σ).map fun η ↦ 1 - C (σ (α i)) * η).prod

/-- The local term written out with the numbered roots $`r` of $`\varphi_0(P)`
({name}`Polynomial.rootEnumeration`, which lists the roots with multiplicity when
{lean}`P.natDegree = Fintype.card n`). -/
theorem localTerm_def [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    localTerm Φ φ₀ α P j =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).comp
          (C ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) * X) *
        ∏ i, ∏ σ : E →+* ℂ, ((localTermRootPolynomials Φ φ₀ P
          ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) σ).map
            fun η ↦ 1 - C (σ (α i)) * η).prod := by
  -- the definition is not exposed, so it unfolds only inside a proof
  rfl

variable {Φ φ₀}

open scoped Classical in
/-- *The value of the local term*: with $`r` the numbered roots of $`\varphi_0(P)` and
$`L_j = \operatorname{basis}(\operatorname{univ}, r, j)` ({name}`Lagrange.basis`), the value of the
local term at {lean}`x` is $`L_j(r_j x)` times the product of $`1 - \sigma(\alpha_i) \eta` over
$`i \in \iota`, the embeddings $`\sigma : E \to \mathbb{C}` and the roots $`r` of $`\sigma(P)`, with
multiplicity, where $`\eta = r x` for the Lie roots for the mark $`r_j` and $`\eta = r` otherwise.
-/
theorem eval_localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) (x : ℂ) :
    (localTerm Φ φ₀ α P j).eval x =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).eval
          ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j * x) *
        ∏ i, ∏ σ : E →+* ℂ, ((P.map σ).roots.map fun r ↦ 1 - σ (α i) *
          if IsLieRoot Φ φ₀ σ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) r then r * x
          else r).prod := by
  rw [localTerm_def, eval_mul, eval_comp, eval_mul, eval_C, eval_X, eval_prod]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [eval_prod]
  refine prod_congr rfl fun σ _ ↦ ?_
  rw [eval_multiset_prod, localTermRootPolynomials_def, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun r _ ↦ ?_)
  split_ifs with h <;> simp [h]

/-- *The local term at $`1`*: when the numbered roots $`r` of $`\varphi_0(P)` are distinct, the
value of the local term at $`1` is the product of $`1 - \sigma(\alpha_i) r` over $`i \in \iota`, the
embeddings $`\sigma : E \to \mathbb{C}` and the roots $`r` of $`\sigma(P)` with multiplicity; the
mark {lean}`j` no longer appears. -/
theorem eval_one_localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n]
    (hr : Function.Injective ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n)) (j : n) :
    (localTerm Φ φ₀ α P j).eval 1 =
      ∏ i, ∏ σ : E →+* ℂ, ((P.map σ).roots.map fun r ↦ 1 - σ (α i) * r).prod := by
  rw [eval_localTerm, mul_one, Lagrange.eval_basis_self hr.injOn (mem_univ j), one_mul]
  simp only [mul_one, ite_self]

open scoped Classical in
/-- *The local term at $`0`*: with $`r` the numbered roots of $`\varphi_0(P)` and
$`L_j = \operatorname{basis}(\operatorname{univ}, r, j)` ({name}`Lagrange.basis`), the constant term
of the local term is $`L_j(0)` times the product of $`1 - \sigma(\alpha_i) r` over $`i \in \iota`,
the embeddings $`\sigma : E \to \mathbb{C}` and the roots $`r` of $`\sigma(P)`, with multiplicity,
that are not Lie roots for the mark $`r_j`; the factors at Lie roots are $`1` at $`0`.
-/
theorem eval_zero_localTerm [NumberField E] {ι : Type*} [Fintype ι] (α : ι → 𝓞 E) (P : E[X])
    {n : Type*} [Fintype n] [DecidableEq n] (j : n) :
    (localTerm Φ φ₀ α P j).eval 0 =
      (Lagrange.basis univ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n) j).eval 0 *
        ∏ i, ∏ σ : E →+* ℂ, (((P.map σ).roots.filter fun r ↦
          ¬ IsLieRoot Φ φ₀ σ ((P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j) r).map
            fun r ↦ 1 - σ (α i) * r).prod := by
  rw [eval_localTerm, mul_zero]
  congr 1
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun σ _ ↦ ?_
  set μ := (P.map (φ₀ : E →+* ℂ)).rootEnumeration ℂ n j
  -- split the roots of `σ(P)` into the Lie roots, whose factors are `1` at `0`, and the others
  conv_lhs => rw [← Multiset.filter_add_not (IsLieRoot Φ φ₀ σ μ) (P.map σ).roots]
  rw [Multiset.map_add, Multiset.prod_add, Multiset.prod_eq_one, one_mul]
  · refine congrArg _ (Multiset.map_congr rfl fun r hr ↦ ?_)
    simp [(Multiset.mem_filter.1 hr).2]
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    simp [(Multiset.mem_filter.1 hr).2]

open scoped Classical in
/-- *The number of Lie roots*: for every mark {lean}`μ`, the roots of $`\sigma(P)` that are Lie
roots, over all embeddings $`\sigma : E \to \mathbb{C}` and counted with multiplicity, number
$`\deg P \cdot |\Phi|`. The embeddings {lean}`φ₀` and $`\operatorname{star}(\varphi_0)` together
contribute $`\deg P`, as the roots of $`(\operatorname{star}(\varphi_0))(P)` are the conjugates of
those of $`\varphi_0(P)`, each other embedding of {lean}`Φ` contributes $`\deg P` and the remaining
ones none. -/
theorem sum_card_filter_isLieRoot [NumberField E] (P : E[X]) (μ : ℂ) :
    ∑ σ : E →+* ℂ, Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)) =
      P.natDegree * Nat.card Φ := by
  set d := P.natDegree
  set c := (P.map (φ₀ : E →+* ℂ)).roots.count μ
  have hcard (σ : E →+* ℂ) : Multiset.card (P.map σ).roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  have hval (σ : E →+* ℂ) :
      (Multiset.card ((P.map σ).roots.filter (IsLieRoot Φ φ₀ σ μ)) : ℤ) =
        (if σ ∈ Φ then (d : ℤ) else 0) + (if σ = φ₀ then (c : ℤ) - d else 0) +
          (if σ = star (φ₀ : E →+* ℂ) then (d : ℤ) - c else 0) := by
    by_cases h₀ : σ = φ₀
    · subst h₀
      have hfilter : (P.map (φ₀ : E →+* ℂ)).roots.filter (IsLieRoot Φ φ₀ φ₀ μ) =
          (P.map (φ₀ : E →+* ℂ)).roots.filter (· = μ) :=
        Multiset.filter_congr fun r _ ↦ isLieRoot_self_iff
      rw [hfilter, Multiset.filter_eq', Multiset.card_replicate]
      simp [c, -count_roots, φ₀.property, (Φ.ringHom_star_ne_self (φ₀ : E →+* ℂ)).symm]
    by_cases h₁ : σ = star (φ₀ : E →+* ℂ)
    · subst h₁
      have hfilter : (P.map (star (φ₀ : E →+* ℂ))).roots.filter
            (IsLieRoot Φ φ₀ (star (φ₀ : E →+* ℂ)) μ) =
          (P.map (star (φ₀ : E →+* ℂ))).roots.filter (· ≠ star μ) :=
        Multiset.filter_congr fun r _ ↦ isLieRoot_star_iff
      have hsum := congrArg Multiset.card
        (Multiset.filter_add_not (· ≠ star μ) (P.map (star (φ₀ : E →+* ℂ))).roots)
      have hcount : Multiset.card ((P.map (star (φ₀ : E →+* ℂ))).roots.filter
          fun r ↦ ¬ r ≠ star μ) = c := by
        simp only [ne_eq, not_not]
        rw [Multiset.filter_eq', Multiset.card_replicate, roots_map_star, ← starRingEnd_apply,
          Multiset.count_map_eq_count' _ _ (starRingEnd ℂ).injective]
      rw [Multiset.card_add, hcount, hcard] at hsum
      have hd : c ≤ d := by omega
      -- the roots of `(star φ₀)(P)` other than `star μ` are the `d` roots minus the `c` copies
      have hne : Multiset.card ((P.map (star (φ₀ : E →+* ℂ))).roots.filter (· ≠ star μ)) =
          d - c := by omega
      rw [hfilter, hne, Nat.cast_sub hd]
      simp [(Φ.star_mem_iff _).not.2 (not_not.2 φ₀.property), h₀]
    by_cases hΦ : σ ∈ Φ
    · rw [Multiset.filter_eq_self.2 fun r _ ↦ isLieRoot_of_mem hΦ h₀ μ r, hcard]
      simp [hΦ, h₀, h₁]
    · rw [Multiset.filter_eq_nil.2 fun r _ ↦ not_isLieRoot_of_notMem hΦ h₁ μ r]
      simp [hΦ, h₀, h₁]
  have hΦcard : Nat.card Φ = (univ.filter (· ∈ Φ) : Finset (E →+* ℂ)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  zify
  simp only [hval, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_filter, sum_const,
    nsmul_eq_mul, hΦcard]
  ring

end LocalTerm

end TauCeti
