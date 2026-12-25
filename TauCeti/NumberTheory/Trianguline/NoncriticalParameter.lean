/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.CharacterWeight
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Unramified.Character
public import TauCeti.Topology.Algebra.Group.SmoothCharacter
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.RingTheory.Valuation.ZPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Numerically noncritical parameters of trianguline representations

Let $`K` be a finite extension of $`\mathbb{Q}_p` and $`E` a coefficient field containing the images
of the embeddings $`\tau : K \to E`, that is, receiving $`[K : \mathbb{Q}_p]` embeddings of $`K`.
Newton and Thorne measure weights with the opposite sign to the weights $`wt_{\tau}` of
{name}`MonoidHom.weight`: the Newton–Thorne weight of a character $`\delta : K^x \to E^x` at $`\tau`
is $`-wt_{\tau}(\delta)`, so that the cyclotomic character has weight $`-1` and the algebraic
character $`\prod_{\tau} \tau^{-k_{\tau}}` has weights $`k_{\tau}`.

An ordered tuple $`\delta = (\delta_1, \ldots, \delta_n)` of continuous characters, whose
Newton–Thorne weights $`k_{\tau,i} = -wt_{\tau}(\delta_i)` are integers strictly increasing in $`i`
for each $`\tau`, is *numerically noncritical* if for every embedding $`\tau` and every
$`1 \le i < n`

```
v_p((δ_1 ⋯ δ_i)(p)) < k_{τ,i+1} - k_{τ,i},
```

where $`p` is the rational prime viewed in $`K^x` and $`v_p(p) = 1`
({forward}`TauCeti.IsNumericallyNoncriticalTriangulineParameter`). Newton and Thorne show that a de
Rham representation with a full flag stable under its Weil–Deligne representation, of graded smooth
characters $`\chi_i`, has the noncritical triangulation of parameter
$`\delta_i = \chi_i \prod_{\tau} \tau^{-k_{\tau,i}}` when this parameter is numerically noncritical.

Since every embedding fixes $`p`, the value at $`p` of $`\prod_{\tau} \tau^{-k_{\tau,i}}` is
$`p^{-\sum_{\tau} k_{\tau,i}}`, so numerical noncriticality of
$`\delta_i = \chi_i \prod_{\tau} \tau^{-k_{\tau,i}}` is the system of Weil–Deligne valuation
inequalities of Newton and Thorne,

```
v_p((χ_1 ⋯ χ_i)(p)) < k_{τ,i+1} + ∑_{τ' ≠ τ} k_{τ',i} + ∑_{τ'} ∑_{j < i} k_{τ',j}
```

({forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_mul_algebraicCharacter_iff`). Over
$`\mathbb{Q}_p` the pair $`(\mu_a, x^{-k})`, with $`\mu_a` unramified and $`x` the identity
character, is numerically noncritical exactly when $`0 < k` and $`v_p(a) < k`
({forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_unramifiedCharacter_pair_iff`): with
weights $`(0, 3)`, slope $`2` passes and slope $`3` fails.

The parameters are indexed by a linearly ordered type $`\iota` with finite initial segments, in
practice {forward_lean}`Fin n`; the adjacent pairs $`(i, i + 1)` are the covering pairs
$`i \lessdot j`. The inequality $`v_p(a) < m` is stated as the comparison $`|p|^m < |a|` of
valuations, which needs no normalization of the valuation of $`E`.

## Main definitions

* {forward}`TauCeti.IsNumericallyNoncriticalTriangulineParameter` applied to p and δ: $`E` receives
  $`[K : \mathbb{Q}_p]` embeddings of $`K`, and the tuple $`\delta` of continuous characters has
  integral, strictly increasing Newton–Thorne weights and satisfies the prefix slope inequalities.

## Main results

* {forward}`TauCeti.IsNumericallyNoncriticalTriangulineParameter.continuous`,
  {forward}`TauCeti.IsNumericallyNoncriticalTriangulineParameter.strictMono`,
  {forward}`TauCeti.IsNumericallyNoncriticalTriangulineParameter.valuation_lt`: the conditions
  satisfied by a numerically noncritical tuple with prescribed weights.
* {forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_iff_of_weight_eq`: the condition
  for a tuple with prescribed integral weights.
* {forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_iff_of_subsingleton`: in rank at
  most one only the number of embeddings, the continuity of the characters and the integrality of
  the weights are tested.
* {forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_mul_algebraicCharacter_iff`: the
  condition for $`\delta_i = \chi_i \prod_{\tau} \tau^{-k_{\tau,i}}` with smooth $`\chi_i` is the
  system of Weil–Deligne valuation inequalities.
* {forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_unramifiedCharacter_pair_iff`: the
  condition for the pair $`(\mu_a, x^{-k})` over $`\mathbb{Q}_p`, with the examples
  {forward}`TauCeti.isNumericallyNoncriticalTriangulineParameter_slope_two_weight_three` and
  {forward}`TauCeti.not_isNumericallyNoncriticalTriangulineParameter_slope_three_weight_three`.

## References

* J. Newton and J. A. Thorne, _Symmetric power functoriality for holomorphic modular forms_,
  Publ. Math. IHÉS 134 (2021), Lemma 2.8, Definition 2.9 and the reformulation following it.
-/

public section

noncomputable section

open ValuativeRel

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]
  {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [FinitePadicExtension E p]
  {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- An ordered tuple $`\delta = (\delta_i)` of characters $`\delta_i : K^x \to E^x` is a
*numerically noncritical parameter*, in the sense of Newton and Thorne, if {lean}`E` contains the
images of all embeddings of {lean}`K` (there are $`[K : \mathbb{Q}_p]` embeddings $`K \to E`, so
that the weights are defined by {name}`MonoidHom.sum_weight_smul`), the $`\delta_i` are continuous,
their Newton–Thorne weights $`k_{\tau,i} = -wt_{\tau}(\delta_i)` are integers strictly increasing in
$`i` for every embedding $`\tau`, and for every $`\tau` and every adjacent pair $`i \lessdot j` of
indices $`v_p(\prod_{l \le i} \delta_l(p)) < k_{\tau,j} - k_{\tau,i}`, where {lean}`p` is the
rational prime viewed in $`K^x`. The inequality $`v_p(a) < m` is written $`|p|^m < |a|`. -/
def IsNumericallyNoncriticalTriangulineParameter (δ : ι → Kˣ →* Eˣ) : Prop :=
  Nat.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧ (∀ i, Continuous (δ i)) ∧
    ∃ k : ι → (K →ₐ[ℚ_[p]] E) → ℤ,
      (∀ i, (δ i).weight p = fun τ ↦ -(k i τ : E)) ∧ (∀ τ, StrictMono fun i ↦ k i τ) ∧
        ∀ τ ⦃i j : ι⦄, i ⋖ j → valuation E ((p : E) ^ (k j τ - k i τ)) <
          valuation E (∏ l ∈ Finset.Iic i, (δ l (Units.mk0 (p : K) (NeZero.ne _)) : E))

variable {p}

/-- Unfolds {name}`IsNumericallyNoncriticalTriangulineParameter`. -/
theorem isNumericallyNoncriticalTriangulineParameter_iff {δ : ι → Kˣ →* Eˣ} :
    IsNumericallyNoncriticalTriangulineParameter p δ ↔
      Nat.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧ (∀ i, Continuous (δ i)) ∧
        ∃ k : ι → (K →ₐ[ℚ_[p]] E) → ℤ,
          (∀ i, (δ i).weight p = fun τ ↦ -(k i τ : E)) ∧ (∀ τ, StrictMono fun i ↦ k i τ) ∧
            ∀ τ ⦃i j : ι⦄, i ⋖ j → valuation E ((p : E) ^ (k j τ - k i τ)) <
              valuation E (∏ l ∈ Finset.Iic i, (δ l (Units.mk0 (p : K) (NeZero.ne _)) : E)) :=
  Iff.rfl

/-- *Numerical noncriticality with prescribed weights.* If the characters $`\delta_i` have
Newton–Thorne weights $`k_{\tau,i}`, then {lean}`δ` is numerically noncritical exactly when
{lean}`E` receives $`[K : \mathbb{Q}_p]` embeddings of {lean}`K`, the $`\delta_i` are continuous,
the weights $`k_{\tau,i}` increase strictly in $`i`, and
$`v_p(\prod_{l \le i} \delta_l(p)) < k_{\tau,j} - k_{\tau,i}` for every $`\tau` and every adjacent
pair $`i \lessdot j`. -/
theorem isNumericallyNoncriticalTriangulineParameter_iff_of_weight_eq {δ : ι → Kˣ →* Eˣ}
    {k : ι → (K →ₐ[ℚ_[p]] E) → ℤ} (hk : ∀ i, (δ i).weight p = fun τ ↦ -(k i τ : E)) :
    IsNumericallyNoncriticalTriangulineParameter p δ ↔
      Nat.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧ (∀ i, Continuous (δ i)) ∧
        (∀ τ, StrictMono fun i ↦ k i τ) ∧
          ∀ τ ⦃i j : ι⦄, i ⋖ j → valuation E ((p : E) ^ (k j τ - k i τ)) <
            valuation E (∏ l ∈ Finset.Iic i, (δ l (Units.mk0 (p : K) (NeZero.ne _)) : E)) := by
  have := FinitePadicExtension.charZero E p
  refine ⟨fun ⟨hE, hδ, k', hk', h⟩ ↦ ?_, fun ⟨hE, hδ, h⟩ ↦ ⟨hE, hδ, k, hk, h⟩⟩
  -- The integral weights are determined by `δ`, since `ℤ → E` is injective.
  obtain rfl : k' = k := funext fun i ↦ funext fun τ ↦ by
    simpa using congrFun ((hk' i).symm.trans (hk i)) τ
  exact ⟨hE, hδ, h⟩

/-- The characters of a numerically noncritical tuple are continuous. -/
theorem IsNumericallyNoncriticalTriangulineParameter.continuous {δ : ι → Kˣ →* Eˣ}
    (h : IsNumericallyNoncriticalTriangulineParameter p δ) (i : ι) : Continuous (δ i) :=
  h.2.1 i

/-- The Newton–Thorne weights $`k_{\tau,i}` of a numerically noncritical tuple increase strictly in
$`i`. -/
theorem IsNumericallyNoncriticalTriangulineParameter.strictMono {δ : ι → Kˣ →* Eˣ}
    (h : IsNumericallyNoncriticalTriangulineParameter p δ) {k : ι → (K →ₐ[ℚ_[p]] E) → ℤ}
    (hk : ∀ i, (δ i).weight p = fun τ ↦ -(k i τ : E)) (τ : K →ₐ[ℚ_[p]] E) :
    StrictMono fun i ↦ k i τ :=
  ((isNumericallyNoncriticalTriangulineParameter_iff_of_weight_eq hk).1 h).2.2.1 τ

/-- *The slope inequality.* A numerically noncritical tuple of Newton–Thorne weights $`k_{\tau,i}`
satisfies $`v_p(\prod_{l \le i} \delta_l(p)) < k_{\tau,j} - k_{\tau,i}` for every {lean}`τ` and
every adjacent pair {lean}`i ⋖ j`. -/
theorem IsNumericallyNoncriticalTriangulineParameter.valuation_lt {δ : ι → Kˣ →* Eˣ}
    (h : IsNumericallyNoncriticalTriangulineParameter p δ) {k : ι → (K →ₐ[ℚ_[p]] E) → ℤ}
    (hk : ∀ i, (δ i).weight p = fun τ ↦ -(k i τ : E)) (τ : K →ₐ[ℚ_[p]] E) {i j : ι}
    (hij : i ⋖ j) : valuation E ((p : E) ^ (k j τ - k i τ)) <
      valuation E (∏ l ∈ Finset.Iic i, (δ l (Units.mk0 (p : K) (NeZero.ne _)) : E)) :=
  ((isNumericallyNoncriticalTriangulineParameter_iff_of_weight_eq hk).1 h).2.2.2 τ hij

/-- *Rank at most one.* A tuple indexed by a type with at most one element has no adjacent pairs, so
it is numerically noncritical exactly when {lean}`E` receives $`[K : \mathbb{Q}_p]` embeddings of
{lean}`K` and its characters are continuous with integral weights. -/
theorem isNumericallyNoncriticalTriangulineParameter_iff_of_subsingleton [Subsingleton ι]
    {δ : ι → Kˣ →* Eˣ} :
    IsNumericallyNoncriticalTriangulineParameter p δ ↔
      Nat.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧ (∀ i, Continuous (δ i)) ∧
        ∃ k : ι → (K →ₐ[ℚ_[p]] E) → ℤ, ∀ i, (δ i).weight p = fun τ ↦ -(k i τ : E) :=
  ⟨fun ⟨hE, hδ, k, hk, _⟩ ↦ ⟨hE, hδ, k, hk⟩, fun ⟨hE, hδ, k, hk⟩ ↦
    ⟨hE, hδ, k, hk, fun _ ↦ Subsingleton.strictMono _,
      fun _ _ _ hij ↦ absurd (Subsingleton.elim _ _) hij.lt.ne⟩⟩

section WeilDeligne

variable [Fintype (K →ₐ[ℚ_[p]] E)]

/-- *Numerical noncriticality as Weil–Deligne valuation inequalities.* Suppose that {lean}`E`
receives $`[K : \mathbb{Q}_p]` embeddings of {lean}`K`. Let $`\chi_i : K^x \to E^x` be smooth
characters and $`k_{\tau,i}` integers. The parameter
$`\delta_i = \chi_i \prod_{\tau} \tau^{-k_{\tau,i}}` is numerically noncritical exactly when the
$`k_{\tau,i}` increase strictly in $`i` for every $`\tau` and, for every $`\tau` and every adjacent
pair $`i \lessdot j`,
$`v_p(\prod_{l \le i} \chi_l(p)) < k_{\tau,j} + \sum_{\tau' \ne \tau} k_{\tau',i} + \sum_{\tau'} \sum_{l < i} k_{\tau',l}`.
-/
theorem isNumericallyNoncriticalTriangulineParameter_mul_algebraicCharacter_iff
    [DecidableEq (K →ₐ[ℚ_[p]] E)] (hE : Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K)
    {χ : ι → Kˣ →* Eˣ} (hχ : ∀ i, IsSmoothCharacter (χ i)) (k : ι → (K →ₐ[ℚ_[p]] E) → ℤ) :
    IsNumericallyNoncriticalTriangulineParameter p
        (fun i ↦ χ i * algebraicCharacter ℚ_[p] K E (-k i)) ↔
      (∀ τ, StrictMono fun i ↦ k i τ) ∧
        ∀ τ ⦃i j : ι⦄, i ⋖ j → valuation E ((p : E) ^ (k j τ + ∑ τ' ∈ Finset.univ.erase τ, k i τ' +
          ∑ l ∈ Finset.Iio i, ∑ τ', k l τ')) <
            valuation E (∏ l ∈ Finset.Iic i, (χ l (Units.mk0 (p : K) (NeZero.ne _)) : E)) := by
  have hχc (i : ι) : Continuous (χ i) :=
    (isSmoothCharacter_iff_isLocallyConstant.1 (hχ i)).continuous
  have hδc (i : ι) : Continuous (χ i * algebraicCharacter ℚ_[p] K E (-k i)) :=
    (hχc i).mul (MonoidHom.hasLogDeriv_algebraicCharacter (-k i)).continuous
  -- A smooth character has logarithmic derivative `0`, so `δ_i` has weights `-k_{τ,i}`.
  have hk (i : ι) : (χ i * algebraicCharacter ℚ_[p] K E (-k i)).weight p =
      fun τ ↦ -(k i τ : E) := by
    refine MonoidHom.weight_eq_of_logDeriv_eq ?_
    rw [MonoidHom.logDeriv_mul (hχc i) (MonoidHom.hasLogDeriv_algebraicCharacter (-k i)).continuous,
      (MonoidHom.logDeriv_eq_zero_iff (hχc i)).2 (isSmoothCharacter_iff.1 (hχ i)),
      MonoidHom.logDeriv_algebraicCharacter, zero_add]
    simp
  rw [isNumericallyNoncriticalTriangulineParameter_iff_of_weight_eq hk]
  simp only [Nat.card_eq_fintype_card, hE, hδc, implies_true, true_and]
  refine and_congr_right fun _ ↦ forall_congr' fun τ ↦ forall_congr' fun i ↦
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  -- The prefix product of `δ` at `p` is that of `χ` times `p ^ (-∑_{l ≤ i} ∑_τ k_{τ,l})`.
  have hpK : ((Units.mk0 (p : K) (NeZero.ne _) : Kˣ) : K) = algebraMap ℚ_[p] K p :=
    (map_natCast _ p).symm
  simp only [MonoidHom.mul_apply, Units.val_mul, Finset.prod_mul_distrib,
    coe_algebraicCharacter_apply_of_coe_eq_algebraMap _ hpK,
    map_natCast, Pi.neg_apply, Finset.sum_neg_distrib,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (NeZero.ne (p : E)).isUnit]
  rw [Valuation.map_zpow_lt_map_mul_zpow_neg_iff _ ((Valuation.ne_zero_iff _).2 (NeZero.ne _)),
    ← Finset.insert_Iio,
    Finset.sum_insert Finset.notMem_Iio_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ τ)]
  congr! 3
  ring

end WeilDeligne

section Padic

/-! ### Pairs over $`\mathbb{Q}_p`

Over $`K = \mathbb{Q}_p`, the pair $`(\mu_a, x^{-k})` of an unramified character and a power of the
identity character has Newton–Thorne weights $`(0, k)`, and its single prefix slope is $`v_p(a)`. -/

/-- *Numerically noncritical pairs over $`\mathbb{Q}_p`.* The pair $`(\mu_a, x^{-k})`, with $`\mu_a`
the unramified character sending {lean}`p` to {lean}`a` and $`x` the identity character of
$`\mathbb{Q}_p^x`, is numerically noncritical exactly when $`0 < k` and $`v_p(a) < k`. -/
theorem isNumericallyNoncriticalTriangulineParameter_unramifiedCharacter_pair_iff (a : Eˣ)
    (k : ℤ) :
    IsNumericallyNoncriticalTriangulineParameter p
        ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* Eˣ),
          algebraicCharacter ℚ_[p] ℚ_[p] E fun _ ↦ -k] ↔
      0 < k ∧ valuation E ((p : E) ^ k) < valuation E (a : E) := by
  have h : ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* Eˣ),
      algebraicCharacter ℚ_[p] ℚ_[p] E fun _ ↦ -k] =
      fun i ↦ ![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* Eˣ), 1] i *
        algebraicCharacter ℚ_[p] ℚ_[p] E (-![0, fun _ ↦ k] i) := by
    funext i
    fin_cases i
    · ext x
      simp
    · ext x
      simp [Pi.neg_def]
  have hχ : ∀ i, IsSmoothCharacter
      (![(unramifiedCharacter ℚ_[p] a : ℚ_[p]ˣ →* Eˣ), 1] i) := by
    intro i
    fin_cases i
    · exact isSmoothCharacter_unramifiedCharacter ℚ_[p] a
    · exact isSmoothCharacter_one
  rw [h, isNumericallyNoncriticalTriangulineParameter_mul_algebraicCharacter_iff (by simp) hχ]
  -- The unramified character `μ_a` sends the prime `p` to `a`.
  have hμ : unramifiedCharacter ℚ_[p] a (Units.mk0 (p : ℚ_[p]) (NeZero.ne _)) = a := by
    rw [← padicPrimeUnit_eq_mk0,
      unramifiedCharacter_apply_of_isUniformizer _ (isUniformizer_padicPrimeUnit p)]
  have hIio : Finset.Iio (0 : Fin 2) = ∅ := by decide
  refine and_congr ?_ ?_
  · refine ⟨fun h ↦ by simpa using h default (Fin.zero_lt_one), fun h _ ↦ ?_⟩
    refine Fin.strictMono_iff_lt_succ.2 fun i ↦ ?_
    fin_cases i
    simpa using h
  · refine ⟨fun h ↦ ?_, fun h τ i j hij ↦ ?_⟩
    · simpa [hμ, hIio]
        using h default (i := 0) (j := 1) (Fin.covBy_iff.2 (Order.covBy_add_one 0))
    · fin_cases i <;> fin_cases j <;> simp at hij
      simpa [hμ, hIio] using h

/-- Over $`\mathbb{Q}_p`, the pair $`(\mu_{p^2}, x^{-3})`, of Newton–Thorne weights $`(0, 3)` and
prefix slope $`2`, is numerically noncritical: $`2 < 3 - 0`. -/
theorem isNumericallyNoncriticalTriangulineParameter_slope_two_weight_three :
    IsNumericallyNoncriticalTriangulineParameter p
      ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p ^ 2) : ℚ_[p]ˣ →* ℚ_[p]ˣ),
        algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] fun _ ↦ -3] := by
  rw [isNumericallyNoncriticalTriangulineParameter_unramifiedCharacter_pair_iff]
  have h1 := valuation_residuePrime_lt_one ℚ_[p] p
  have h0 : 0 < valuation ℚ_[p] (p : ℚ_[p]) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (NeZero.ne _))
  refine ⟨by norm_num, ?_⟩
  simpa using pow_lt_pow_right_of_lt_one₀ h0 h1 (by norm_num : 2 < 3)

/-- Over $`\mathbb{Q}_p`, the pair $`(\mu_{p^3}, x^{-3})`, of Newton–Thorne weights $`(0, 3)` and
prefix slope $`3`, is not numerically noncritical: the inequality $`3 < 3 - 0` is strict. -/
theorem not_isNumericallyNoncriticalTriangulineParameter_slope_three_weight_three :
    ¬IsNumericallyNoncriticalTriangulineParameter p
      ![(unramifiedCharacter ℚ_[p] (padicPrimeUnit p ^ 3) : ℚ_[p]ˣ →* ℚ_[p]ˣ),
        algebraicCharacter ℚ_[p] ℚ_[p] ℚ_[p] fun _ ↦ -3] := by
  rw [isNumericallyNoncriticalTriangulineParameter_unramifiedCharacter_pair_iff]
  intro h
  simpa using h.2

end Padic

end TauCeti
