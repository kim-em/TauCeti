/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.OperatorParametrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The right parametrix of an expansion as an operator, in the weakly parametric calculus

Let $`p` be a symbol of order $`d`, parameter-elliptic on an open set $`R` of reciprocal spectral
parameters $`r = 1 / \lambda`, and $`a_l` symbols of orders $`d - (l + 1)`, so that
$`p + a_0 + a_1 + \cdots` is an expansion such as that of a classical symbol with principal part
$`p`. Seeley's construction of the complex powers inverts only the leading term $`1 - r p` and takes
the lower-order terms into account through the recursion of the formal parametrix of the expansion
({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`). So only $`p` has to be
parameter-elliptic, which a positive model of the principal symbol is on a whole sector
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Classical")}`TauCeti.ClassicalSymbol.exists_isHomogeneousAbove_isParameterElliptic_eq_add`),
whereas the full symbol may fail to be at low frequencies, as $`\|\xi\|^2 - 5` does. The truncations
$`B_n = \sum_{j < N} q_j` of that parametrix satisfy the symbol identity
$`\sum_{k < K} \operatorname{sharpTerm}(c, B_n(r), k) = 1 + r \sigma(r)` for every symbol $`c` with
coefficient $`1 - r (p + a_0 + \cdots + a_{K-2} + e)`, where $`e` has order $`d - \min(N, K)`
({name (full := TauCeti.WeakParameterSymbol.exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add)}`exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add`,
in the namespace {name}`TauCeti.WeakParameterSymbol`). This file turns it into an identity of
operators.

Let $`\psi` and $`\psi_1` be smooth cutoffs in the position, $`\psi_1` compactly supported and equal
to $`1` near the support of $`\psi`. Then there are symbols $`\tau(r)` of order $`d - \min(N, K)`,
$`r \in R`, whose seminorms are bounded uniformly in $`r`, such that for every Schwartz function
$`u`, with $`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u`,

$`\psi \cdot \operatorname{Op}(c) w = \psi \cdot u + r \operatorname{Op}(\psi \tau(r)) u`

({forward (full := TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add)}`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`,
in the namespace {name}`TauCeti.WeakParameterSymbol`). If moreover $`\psi` has compact support, then
the operators $`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + \min N K - d}` are bounded
uniformly in $`r \in R`, for every $`s`
({forward (full := TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add)}`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add`,
in the same namespace). Since $`r = 1 / \lambda`, the localized parametrix of the expansion thus
inverts $`\operatorname{Op}(c) = 1 - r \operatorname{Op}(p + a_0 + \cdots + a_{K-2} + e)` near the
support of $`\psi` up to an error of size $`O(\|\lambda\|^{-1})` from $`H^s` to
$`H^{s + \min N K - d}`, at every $`\lambda` with $`1 / \lambda \in R`.

Both are instances of the operator identities for a weakly parametric symbol whose first $`K`
composition terms with $`1 - r X` add up to $`1 + r \sigma(r)`
({name}`TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq`,
{name}`TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq`),
applied to the symbol $`X = p + a_0 + \cdots + a_{K-2} + e` of order $`d`. The remainder is
$`\tau(r) = \sigma(r) - R_K(X, \psi_1 B_n(r))`, where $`R_K` is the remainder of the composition
expansion after $`K` terms. These are the counterparts for expansions of the operator identities of
the truncated right parametrix of $`1 - r p`
({name (full := TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add)}`exists_smul_quantizeSchwartzValue_rightNormalizedResolventParametrix_eq_add`
and
{name (full := TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add)}`exists_norm_quantizeSobolev_le_and_rightNormalizedResolventParametrix_eq_add`,
in the namespace {name}`TauCeti.WeakParameterSymbol`).

## Uniformity for large parameters

The remainder $`r \operatorname{Op}(\psi \tau(r))` above is small for small $`r`, but grows like
$`\|r\|` when $`R` is unbounded. Since only $`p` has to be parameter-elliptic, $`R` may contain all
large reciprocal parameters $`r`, that is all spectral parameters $`\lambda` near $`0`, as the whole
negative real axis $`\lambda = -t`, $`t > 0`, of Balakrishnan's formula
$`A^{-\sigma} = \frac{\sin(\pi \sigma)}{\pi} \int_0^\infty t^{-\sigma} (A + t)^{-1} \, dt` requires.
So this file also proves the operator identity with a remainder bounded *uniformly in all of $`R`*:
there are symbols $`\tau(r)` of order {forward_lean}`-min N K`, with every seminorm bounded
uniformly in $`r \in R`, such that

$`\psi \cdot \operatorname{Op}(c) w = \psi \cdot u + \operatorname{Op}(\psi \tau(r)) u`

({forward (full := TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_unscaled)}`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_unscaled`,
in the namespace {name}`TauCeti.WeakParameterSymbol`), and for compactly supported $`\psi` the
operators $`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + \min N K}` are bounded uniformly in
$`r \in R`
({forward (full := TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled)}`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled`,
in the same namespace).

Here the factor $`r` is absorbed by the decay of the parametrix in the parameter
({name}`TauCeti.WeakParameterSymbol.HasParameterDecay`), as for any decaying right parametrix
({name (full := TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled)}`exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled`,
in the namespace {name}`TauCeti.WeakParameterSymbol`). The remainder $`\sigma` of the symbol
identity decays, so $`r \sigma(r) = \rho(r)` for a weakly parameter-dependent $`\rho` of frequency
order {forward_lean}`-min N K`. The remainder of the composition expansion $`X \# (\psi_1 B_n(r))`
after $`K` terms, $`X = p + a_0 + \cdots + e`, enters multiplied by $`r`. It is linear in its right
factor, and $`r \psi_1 B_n(r)` is a weakly parameter-dependent symbol of frequency order $`-d`,
since $`B_n` decays. So $`r R_K(X, \psi_1 B_n(r)) = R_K(X, r \psi_1 B_n(r))` is a symbol of order
$`-K` whose seminorms are bounded uniformly in $`r \in R`
({name}`TauCeti.WeakParameterSymbol.bddAbove_seminorm_sharpRemainder_toSymbol_right`). The remainder
is $`\tau(r) = \rho(r) - R_K(X, r \psi_1 B_n(r))`. The Balakrishnan integral of the full right
parametrix of the expansion is a classical symbol of order $`-d \sigma`
({name (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight)}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight`,
in the namespace {name}`TauCeti.WeakParameterSymbol`).

## Main results

* {forward (full := TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add)}`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`:
  the right parametrix operator identity of an expansion, with uniformly bounded remainder symbols.
* {forward (full := TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add)}`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add`:
  for compactly supported $`\psi`, the remainder operators are bounded
  $`H^s \to H^{s + \min N K - d}` uniformly in $`r \in R`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_unscaled)}`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_unscaled`:
  the same operator identity with a remainder $`\operatorname{Op}(\psi \tau(r))` of order
  {forward_lean}`-min N K`, without the factor $`r`, bounded uniformly in all of $`R`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled)}`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled`:
  for compactly supported $`\psi`, these remainder operators are bounded $`H^s \to H^{s + \min N K}`
  uniformly in $`r \in R`.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open Finset Filter TopologicalSpace
open scoped ContDiff Topology SchwartzMap

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ} {d : ℝ}

/-- The symbol $`p + a_0 + \cdots + a_{K-2} + e` of order {lean}`d`. -/
private def expansionSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : Symbol n V V d) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (K : ℕ) {M : ℕ}
    (e : Symbol n V V (d - (M : ℝ))) : Symbol n V V d :=
  p + ∑ l ∈ range (K - 1), Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) (a l) +
    Symbol.inclusion (sub_le_self d (Nat.cast_nonneg _)) e

private theorem coefficient_expansionSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (p : Symbol n V V d) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (K : ℕ) {M : ℕ}
    (e : Symbol n V V (d - (M : ℝ))) (q : CoordinateSpace n × CoordinateSpace n) :
    (expansionSum p a K e).coefficient q =
      p.coefficient q + ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q := by
  simp [expansionSum, Symbol.coefficient_sum]

private theorem sub_le_sub_min {N K : ℕ} : d - (K : ℝ) ≤ d - ((min N K : ℕ) : ℝ) :=
  sub_le_sub_left (by exact_mod_cast Nat.min_le_right N K) d

section Parametrix

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {p : Symbol n V V d}

/-- The symbol identity of the truncated right parametrix of the expansion, for the symbols with
coefficient $`1 - r (p + a_0 + \cdots + a_{K-2} + e)` written through {name}`expansionSum`. -/
private theorem exists_sum_coefficient_sharpTerm_expansionSum_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ))) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)), σ.HasParameterDecay ∧
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - r • (expansionSum p a K e).coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (c.sharpTerm
              ((expansionRightNormalizedResolventParametrix p hp a N).toSymbol hr)
                k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  obtain ⟨σ, hσd, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_expansionRightNormalizedResolventParametrix_eq_add
      (hp := hp) (a := a) hN hK e
  refine ⟨σ, hσd, fun hr _ hc ↦ hσ hr ?_⟩
  simpa only [coefficient_expansionSum] using hc

/-- *The right parametrix of an expansion as an operator identity.* Let {lean}`p` be
parameter-elliptic on {lean}`R`, let $`a_l` be symbols of orders $`d - (l + 1)`, $`N, K \ge 1`, and
{lean}`e` a symbol of order {lean}`d - min N K`. Let {lean}`ψ`, {lean}`ψ₁` be smooth real functions
of the position, {lean}`ψ₁` compactly supported and equal to $`1` near the support of {lean}`ψ`.
There are symbols $`\tau(r)` of order {lean}`d - min N K`, $`r \in R`, each of whose seminorms is
bounded uniformly in $`r`, such that for every $`r \in R`, every symbol $`c` with coefficient
$`1 - r (p + a_0 + \cdots + a_{K-2} + e)` and every Schwartz function $`u`, with
$`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u`, where $`B_n = \sum_{j < N} q_j` is the truncated
right parametrix of the expansion,

$`\psi \cdot \operatorname{Op}(c) w = \psi \cdot u + r \operatorname{Op}(\psi \tau(r)) u`.

If moreover {lean}`ψ` has compact support, the operators $`\operatorname{Op}(\psi \tau(r))` are
bounded $`H^s \to H^{s + \min N K - d}` uniformly in $`r \in R`
({forward}`exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add`).
-/
theorem exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - ((min N K : ℕ) : ℝ)),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm L α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, -, hσ⟩ := exists_sum_coefficient_sharpTerm_expansionSum_eq_add hp a hN hK e
  obtain ⟨τ, hτ, hid⟩ := exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq hψ₁ _ hK
    sub_le_sub_min σ hσ hψ hψ₁c hψψ₁
  simp only [coefficient_expansionSum] at hid
  exact ⟨τ, hτ, hid⟩

/-- *The right parametrix of an expansion as an operator identity, uniformly in the parameter.* Let
{lean}`p` be parameter-elliptic on {lean}`R`, $`a_l` symbols of orders $`d - (l + 1)`, $`N, K \ge 1`
and {lean}`e` a symbol of order {lean}`d - min N K`. Let {lean}`ψ`, {lean}`ψ₁` be smooth real
functions of the position, {lean}`ψ₁` compactly supported and equal to $`1` near the support of
{lean}`ψ`. There are symbols $`\tau(r)` of order {forward_lean}`-min N K`, $`r \in R`, each of whose
seminorms is bounded uniformly in $`r`, such that for every $`r \in R`, every symbol $`c` with
coefficient $`1 - r (p + a_0 + \cdots + a_{K-2} + e)` and every Schwartz function $`u`, with
$`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u`, where $`B_n` is the truncated right parametrix of
the expansion ({name}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventParametrix`),

$`\psi \cdot \operatorname{Op}(c) w = \psi \cdot u + \operatorname{Op}(\psi \tau(r)) u`.

Unlike {name}`exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add`,
the remainder carries no factor $`r`, so it stays bounded for large $`r` when {lean}`R` is
unbounded. -/
theorem
exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_unscaled
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ContDiff ℝ ∞ ψ₁)
    (hψ₁c : HasCompactSupport ψ₁) (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (-((min N K : ℕ) : ℝ)),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        ∃ C, ∀ r, Symbol.seminorm L α β (τ r) ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, hσd, hσ⟩ := exists_sum_coefficient_sharpTerm_expansionSum_eq_add hp a hN hK e
  obtain ⟨τ, hτ, hid⟩ := exists_smul_quantizeSchwartzValue_eq_add_of_sum_sharpTerm_eq_unscaled hψ₁
    _ (hasParameterDecay_expansionRightNormalizedResolventParametrix N) hK sub_le_sub_min σ hσd hσ
    hψ hψ₁c hψψ₁
  -- `τ(r)` has order `d - min N K - d = -min N K`.
  have hord : d - ((min N K : ℕ) : ℝ) - d ≤ -((min N K : ℕ) : ℝ) := by linarith
  refine ⟨fun r ↦ Symbol.inclusion hord (τ r), fun L α β ↦ (hτ L α β).imp fun _ hC r ↦
    (Symbol.seminorm_inclusion_le _ L α β _).trans (hC r), fun r μ c hc u w hw x ↦ ?_⟩
  rw [Symbol.comp_inclusion, Symbol.coefficient_inclusion]
  simp only [coefficient_expansionSum] at hid
  exact hid r hc u w hw x

end Parametrix

section Sobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {p : Symbol n V V d}

/-- *The localized right parametrix of an expansion, with a uniformly bounded remainder.* Let
{lean}`p` be parameter-elliptic on {lean}`R`, let $`a_l` be symbols of orders $`d - (l + 1)`,
$`N, K \ge 1`, and {lean}`e` a symbol of order {lean}`d - min N K`. Let {lean}`ψ`, {lean}`ψ₁` be
compactly supported smooth real functions of the position, {lean}`ψ₁` equal to $`1` near the support
of {lean}`ψ`. There are symbols $`\tau(r)` of order {lean}`d - min N K`, $`r \in R`, such that the
operators $`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + \min N K - d}` are bounded uniformly in
$`r \in R`, for every $`s`, and such that for every $`r \in R`, every symbol $`c` with coefficient
$`1 - r (p + a_0 + \cdots + a_{K-2} + e)` and every Schwartz function $`u`, with
$`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u`, where $`B_n` is the truncated right parametrix of
the expansion,

$`\psi \cdot \operatorname{Op}(c) w = \psi \cdot u + r \operatorname{Op}(\psi \tau(r)) u`. -/
theorem exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (d - ((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + (r : ℂ) • quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨σ, -, hσ⟩ := exists_sum_coefficient_sharpTerm_expansionSum_eq_add hp a hN hK e
  obtain ⟨τ, hτ, hid⟩ := exists_norm_quantizeSobolev_le_and_eq_add_of_sum_sharpTerm_eq _ hK
    sub_le_sub_min σ hσ hψ hψc hψ₁ hψ₁c hψψ₁
  simp only [coefficient_expansionSum] at hid
  exact ⟨τ, hτ, hid⟩

/-- *The localized right parametrix of an expansion with a remainder bounded uniformly in the
parameter.* Let {lean}`p` be parameter-elliptic on {lean}`R`, $`a_l` symbols of orders
$`d - (l + 1)`, $`N, K \ge 1` and {lean}`e` a symbol of order {lean}`d - min N K`. Let {lean}`ψ`,
{lean}`ψ₁` be compactly supported smooth real functions of the position, {lean}`ψ₁` equal to $`1`
near the support of {lean}`ψ`. There are symbols $`\tau(r)` of order {forward_lean}`-min N K`,
$`r \in R`, such that the operators $`\operatorname{Op}(\psi \tau(r)) : H^s \to H^{s + \min N K}`
are bounded uniformly in $`r \in R`, for every $`s`, and such that for every $`r \in R`, every
symbol $`c` with coefficient $`1 - r (p + a_0 + \cdots + a_{K-2} + e)` and every Schwartz function
$`u`, with $`w = \psi_1 \cdot \operatorname{Op}(B_n(r)) u`, where $`B_n` is the truncated right
parametrix of the expansion,

$`\psi \cdot \operatorname{Op}(c) w = \psi \cdot u + \operatorname{Op}(\psi \tau(r)) u`. -/
theorem
exists_norm_quantizeSobolev_le_and_expansionRightNormalizedResolventParametrix_eq_add_unscaled
    (hp : p.IsParameterElliptic R) (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ)))
    {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (e : Symbol n V V (d - ((min N K : ℕ) : ℝ)))
    {ψ ψ₁ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ₁ : ContDiff ℝ ∞ ψ₁) (hψ₁c : HasCompactSupport ψ₁)
    (hψψ₁ : ∀ᶠ x in 𝓝ˢ (tsupport ψ), ψ₁ x = 1) :
    ∃ τ : R → Symbol n V V (-((min N K : ℕ) : ℝ)),
      (∀ s : ℝ, ∃ C, ∀ r, ∀ hc : ((Symbol.ofSpatial
        (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
          (τ r)).HasCompactSpatialSupport, ‖Symbol.quantizeSobolev _ hc s‖ ≤ C) ∧
      ∀ (r : R) {μ : ℝ} {c : Symbol n V V μ},
        c.coefficient = (fun q ↦ 1 - (r : ℂ) • (p.coefficient q +
          ∑ l ∈ range (K - 1), (a l).coefficient q + e.coefficient q)) →
        ∀ (u w : 𝓢(CoordinateSpace n, V)),
          ⇑w = quantizeSchwartzValue (((ofSymbol (Symbol.ofSpatial
            (fun x => ψ₁ x • ContinuousLinearMap.id ℂ V) (hψ₁.smul contDiff_const))).comp
              (expansionRightNormalizedResolventParametrix p hp a N)).toSymbol
                r.property).coefficient u →
          ∀ x, (ψ x : ℂ) • quantizeSchwartzValue c.coefficient w x =
            (ψ x : ℂ) • u x + quantizeSchwartzValue ((Symbol.ofSpatial
              (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)).comp
                (τ r)).coefficient u x := by
  obtain ⟨τ, hτ, hid⟩ :=
    exists_smul_quantizeSchwartzValue_expansionRightNormalizedResolventParametrix_eq_add_unscaled
      hp a hN hK e hψ hψ₁ hψ₁c hψψ₁
  exact ⟨τ, Symbol.exists_norm_quantizeSobolev_ofSpatial_comp_le hτ hψ hψc, hid⟩

end Sobolev

end WeakParameterSymbol

end TauCeti
