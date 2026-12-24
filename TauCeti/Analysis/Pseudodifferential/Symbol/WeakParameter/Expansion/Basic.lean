/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.NegativePower
import scripts.DocRoles

set_option doc.verso true

/-!
# The resolvent parametrix of an expansion in the weakly parametric calculus

Seeley's construction of the negative powers $`A^{-\sigma}`, $`0 < \sigma < 1`, of a positive
elliptic operator $`A` of order $`d` integrates a parametrix of the normalized resolvent
$`(1 - r A)^{-1}`, $`r = 1 / \lambda`, along the negative real axis of spectral parameters
({name}`TauCeti.WeakParameterSymbol.balakrishnanIntegral`). Read in a chart, the symbol of $`A` is
classical: it has an expansion $`p + a_0 + a_1 + \cdots` into a principal part $`p`, homogeneous of
degree $`d` at large frequencies, and terms $`a_l` homogeneous of degree $`d - (l + 1)`. The formal
parametrix of $`1 - r p'` for a single symbol $`p'`
({name}`TauCeti.WeakParameterSymbol.rightNormalizedResolventTerms`) has quasi-homogeneous terms, and
hence a classical Balakrishnan integral, only when $`p'` itself is homogeneous at large frequencies
({name}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_rightNormalizedResolventTerms`): the
lower-order terms of a classical symbol break this. Moreover $`p'` must be parameter-elliptic on all
of the negative real axis, which the lower-order terms can prevent at low frequencies, as for
$`\|\xi\|^2 - 5`.

As in Seeley's construction, this file builds instead the formal parametrices of the _expansion_
$`(1 - r p, -r a_0, -r a_1, \ldots)`
({forward}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`,
{forward}`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms`). Only the leading term
is inverted, by the normalized resolvent $`q_0 = (1 - r p)^{-1}`, so only $`p` has to be
parameter-elliptic, and the lower-order terms enter the recursion through their composition terms
with the earlier terms: on the right

$`q_{N+1} = r (1 - r p)^{-1} \circ \sum_{j \le N} (\operatorname{sharpTerm}(p, q_j, N + 1 - j) +`
$`\sum_{l \le N - j} \operatorname{sharpTerm}(a_l, q_j, N - j - l))`,

where the composition term of $`a_l` with $`q_j` of index $`k` has total degree $`j + (l + 1) + k`.
The terms $`q_j` are weakly parameter-dependent symbols of frequency order $`-j`, and:

* for $`a = 0` they are the terms of the parametrix of $`1 - r p`
  ({forward}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms_zero_right`);
* if $`p` and the $`a_l` are homogeneous of their degrees above a radius $`\rho`, then $`q_j` is
  quasi-homogeneous of degree $`-j` above every larger radius
  ({forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms`);
* they decay in the parameter
  ({forward}`TauCeti.WeakParameterSymbol.hasParameterDecay_expansionRightNormalizedResolventTerms`),
  so that they have asymptotic sums with decaying remainders
  ({forward (full := TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum_expansionRightNormalizedResolventTerms)}`exists_isDecayingAsymptoticSum_expansionRightNormalizedResolventTerms`);
* the Balakrishnan integral of such an asymptotic sum is a classical symbol of order $`-d \sigma`
  whose homogeneous terms are the integrals of the $`q_j` at large frequencies and whose principal
  symbol is the integral of the normalized resolvent of $`p`, which is $`p^{-\sigma}` where $`p` is
  strictly positive
  ({forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight)}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight`).

The left parametrix has the same properties, with the factors of the compositions exchanged. The
terms solve the formal composition equations of the expansion, and their truncations and asymptotic
sums are parametrices of the symbol $`1 - r (p + a_0 + a_1 + \cdots)`
({module -checked}`TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix`).
These are the weakly parametric counterparts of the formal inverses of expansions of the strongly
parametric calculus,
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Parametrix")}`TauCeti.ParameterSymbol.expansionRightInverseTerms`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Parametrix")}`TauCeti.ParameterSymbol.expansionLeftInverseTerms`.
The comparison of the quantized parametrices with the resolvent of an operator is not made here.

## Main declarations

* {forward}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`,
  {forward}`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms`: the terms of the
  formal right and left parametrices of the expansion $`1 - r (p + a_0 + a_1 + \cdots)`.
* {forward}`TauCeti.WeakParameterSymbol.expansionRightSharpTermSum`,
  {forward}`TauCeti.WeakParameterSymbol.expansionLeftSharpTermSum`: the composition terms of a given
  total degree of the expansion with the earlier terms, which the recursions compose with the
  resolvent.
* {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight)}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight`,
  {forward (full := TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionLeft)}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionLeft`:
  the Balakrishnan integrals of the full parametrices are classical.

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §§9 and 11.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}

/-! ### The formal right parametrix of an expansion -/

section Right

/-- The orders of the summands with $`p` in the recursion for the right parametrix. -/
private theorem expansionRight_order_le (N : ℕ) (j : Fin (N + 1)) :
    d + -(((j : ℕ) : ℝ)) - ((N + 1 - j : ℕ) : ℝ) ≤ d - ((N + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub j.isLt.le]
  push_cast
  linarith

/-- The orders of the summands with the lower-order terms $`a_l` in the recursion for the right
parametrix. -/
private theorem expansionRight_order_le' (N : ℕ) (j : Fin (N + 1)) (l : Fin (N + 1 - j)) :
    d - (((l : ℕ) + 1 : ℕ) : ℝ) + -(((j : ℕ) : ℝ)) - ((N - j - l : ℕ) : ℝ) ≤
      d - ((N + 1 : ℕ) : ℝ) := by
  have hl := l.isLt
  have hj := j.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- The composition terms of total degree $`N + 1` of the expansion $`(p, a_0, a_1, \ldots)`, of
orders $`d - (l + 1)` for $`p = a_{-1}` and $`a_l`, with symbols $`q_j` of frequency orders $`-j`,
$`j \le N`:

$`\sum_{j \le N} (\operatorname{sharpTerm}(p, q_j, N + 1 - j) + \sum_{l \le N - j} \operatorname{sharpTerm}(a_l, q_j, N - j - l))`,

a weakly parameter-dependent symbol of frequency order $`d - (N + 1)`. The recursion for the formal
right parametrix of an expansion composes it with the resolvent
({forward}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms`). -/
def expansionRightSharpTermSum (p : Symbol n V V d)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)
    (t : (j : Fin (N + 1)) → WeakParameterSymbol n R V V d (-((j : ℕ) : ℝ))) :
    WeakParameterSymbol n R V V d (d - ((N + 1 : ℕ) : ℝ)) :=
  ∑ j : Fin (N + 1), (inclusion (expansionRight_order_le N j) le_rfl
      ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm (t j) (N + 1 - j)) +
    ∑ l : Fin (N + 1 - j), inclusion (expansionRight_order_le' N j l) le_rfl
      ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm (t j) (N - j - l)))

/-- The coefficients of the composition terms of total degree $`N + 1` of an expansion with the
first $`N + 1` terms of a sequence of symbols $`q_j` of frequency orders $`-j`. -/
theorem coefficient_expansionRightSharpTermSum (p : Symbol n V V d)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)
    (t : (j : ℕ) → WeakParameterSymbol n R V V d (-(j : ℝ)))
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (expansionRightSharpTermSum p a N fun j ↦ t j).coefficient q r =
      ∑ j ∈ range (N + 1),
        (((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm (t j) (N + 1 - j)).coefficient
            q r +
          ∑ l ∈ range (N + 1 - j), ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm
            (t j) (N - j - l)).coefficient q r) := by
  simp only [expansionRightSharpTermSum, coefficient_inclusion, coefficient_sum, coefficient_add,
    Finset.sum_apply, Pi.add_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l ↦ ((ofSymbol (a l) :
    WeakParameterSymbol n R V V d _).sharpTerm (t j) (N - j - l)).coefficient q r) _

/-- The terms $`q_0, q_1, \ldots` of the formal right parametrix of
$`1 - r (p + a_0 + a_1 + \cdots)`, for a parameter-elliptic symbol {lean}`p` of order {lean}`d` and
symbols $`a_l` of orders $`d - (l + 1)`, with $`q_j` weakly parameter-dependent of frequency order
$`-j` and anisotropy {lean}`d`: $`q_0 = (1 - r p)^{-1}` is the normalized resolvent of the leading
term, and

$`q_{N+1} = r (1 - r p)^{-1} \circ \sum_{j \le N} (\operatorname{sharpTerm}(p, q_j, N + 1 - j) +`
$`\sum_{l \le N - j} \operatorname{sharpTerm}(a_l, q_j, N - j - l))`,

the first factor being the resolvent of frequency order $`-d`. They solve the formal composition
equations of the expansion $`(1 - r p, -r a_0, -r a_1, \ldots)`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix")}`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_expansionRightNormalizedResolventTerms`).
For $`a = 0` they are the terms of the formal right parametrix of $`1 - r p`
({forward}`TauCeti.WeakParameterSymbol.expansionRightNormalizedResolventTerms_zero_right`). -/
def expansionRightNormalizedResolventTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) :
    (N : ℕ) → WeakParameterSymbol n R V V d (-(N : ℝ))
  | 0 => inclusion (by simp) le_rfl (normalizedResolvent p hp)
  | N + 1 => inclusion (le_of_eq (by ring)) le_rfl
      ((resolvent p hp).comp (expansionRightSharpTermSum p a N fun j ↦
        expansionRightNormalizedResolventTerms p hp a j))
decreasing_by exact j.isLt

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-- The leading term of the right parametrix of an expansion is the normalized resolvent of its
leading term. -/
@[simp]
theorem coefficient_expansionRightNormalizedResolventTerms_zero
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (expansionRightNormalizedResolventTerms p hp a 0).coefficient q r =
      (normalizedResolvent p hp).coefficient q r := by
  simp [expansionRightNormalizedResolventTerms]

/-- The recursion for the right parametrix of an expansion. -/
theorem coefficient_expansionRightNormalizedResolventTerms_succ (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (expansionRightNormalizedResolventTerms p hp a (N + 1)).coefficient q r =
      (resolvent p hp).coefficient q r ∘L ∑ j ∈ range (N + 1),
        (((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
            (expansionRightNormalizedResolventTerms p hp a j) (N + 1 - j)).coefficient q r +
          ∑ l ∈ range (N + 1 - j), ((ofSymbol (a l) : WeakParameterSymbol n R V V d _).sharpTerm
            (expansionRightNormalizedResolventTerms p hp a j) (N - j - l)).coefficient q r) := by
  rw [expansionRightNormalizedResolventTerms]
  simp only [coefficient_inclusion, coefficient_comp, coefficient_expansionRightSharpTermSum]

/-- *The right parametrix of a one-term expansion.* Without lower-order terms, the formal right
parametrix of the expansion $`1 - r (p + 0 + 0 + \cdots)` is that of $`1 - r p`. -/
theorem expansionRightNormalizedResolventTerms_zero_right :
    expansionRightNormalizedResolventTerms p hp (fun _ ↦ 0) =
      rightNormalizedResolventTerms p hp := by
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  refine coefficient_injective (funext fun q ↦ funext fun r ↦ ?_)
  rcases N with _ | N
  · simp
  rw [coefficient_expansionRightNormalizedResolventTerms_succ,
    coefficient_rightNormalizedResolventTerms_succ]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [ih j (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- *Quasi-homogeneity of the right parametrix of an expansion.* If {lean}`p` is homogeneous of
degree {lean}`d` and each $`a_l` of degree $`d - (l + 1)` above the radius {lean}`ρ`, the term
$`q_k` of the formal right parametrix of $`1 - r (p + a_0 + a_1 + \cdots)` is quasi-homogeneous of
degree $`-k` above every larger radius {lean}`ρ'`. -/
theorem isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms {ρ ρ' : ℝ}
    (hpd : p.IsHomogeneousAbove d ρ) (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    (hρ : ρ < ρ') (k : ℕ) :
    (expansionRightNormalizedResolventTerms p hp a k).IsQuasiHomogeneousAbove (-k) ρ' := by
  induction k using Nat.strong_induction_on generalizing ρ' with
  | _ k ih =>
  rcases k with _ | k
  · rw [expansionRightNormalizedResolventTerms]
    exact (((isQuasiHomogeneousAbove_normalizedResolvent hpd).mono hρ.le).inclusion _).congr_degree
      (by simp)
  · rw [expansionRightNormalizedResolventTerms, expansionRightSharpTermSum]
    have hρ₁ : ρ < (ρ + ρ') / 2 := by linarith
    have hρ₂ : (ρ + ρ') / 2 < ρ' := by linarith
    refine ((IsQuasiHomogeneousAbove.comp (μ := d - (k + 1 : ℕ))
      ((isQuasiHomogeneousAbove_resolvent hpd).mono hρ.le)
      (IsQuasiHomogeneousAbove.sum fun j _ => ?_)).inclusion _).congr_degree (by ring)
    refine IsQuasiHomogeneousAbove.add ?_ (IsQuasiHomogeneousAbove.sum fun l _ => ?_)
    · exact ((((isQuasiHomogeneousAbove_ofSymbol hpd).mono hρ₁.le).sharpTerm (ih j j.isLt hρ₁) hρ₂
        _).inclusion _).congr_degree (by rw [Nat.cast_sub j.isLt.le]; ring)
    · have hl := l.isLt
      have hj := j.isLt
      exact ((((isQuasiHomogeneousAbove_ofSymbol (had l)).mono hρ₁.le).sharpTerm (ih j j.isLt hρ₁)
        hρ₂ _).inclusion _).congr_degree
          (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)

/-- The composition terms of total degree $`N + 1` of an expansion with symbols $`q_j` decay in the
parameter if the $`q_j` do. -/
theorem hasParameterDecay_expansionRightSharpTermSum (p : Symbol n V V d)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)
    {t : (j : Fin (N + 1)) → WeakParameterSymbol n R V V d (-((j : ℕ) : ℝ))}
    (ht : ∀ j, (t j).HasParameterDecay) :
    (expansionRightSharpTermSum p a N t).HasParameterDecay := by
  rw [expansionRightSharpTermSum]
  exact HasParameterDecay.sum _ fun j _ ↦ (((ht j).sharpTerm_right _ _).inclusion _).add
    (HasParameterDecay.sum _ fun l _ ↦ ((ht j).sharpTerm_right _ _).inclusion _)

variable (hp a) in
/-- *The terms of the right parametrix of an expansion decay in the parameter.* Every term $`q_j` of
the formal right parametrix of $`1 - r (p + a_0 + a_1 + \cdots)` decays in the parameter: $`r q_j`
is weakly parameter-dependent of order $`-j - d`. -/
theorem hasParameterDecay_expansionRightNormalizedResolventTerms (N : ℕ) :
    (expansionRightNormalizedResolventTerms p hp a N).HasParameterDecay := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · rw [expansionRightNormalizedResolventTerms]
    exact (hasParameterDecay_normalizedResolvent hp).inclusion _
  · rw [expansionRightNormalizedResolventTerms]
    exact ((hasParameterDecay_expansionRightSharpTermSum p a N fun j ↦ ih j j.isLt).comp_right
      (resolvent p hp)).inclusion _

/-- *The full right parametrix of an expansion.* The terms of the formal right parametrix of
$`1 - r (p + a_0 + a_1 + \cdots)` have an asymptotic sum $`b \sim \sum_j q_j` whose remainders decay
in the parameter, so that its Balakrishnan integral is defined. -/
theorem exists_isDecayingAsymptoticSum_expansionRightNormalizedResolventTerms :
    ∃ b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ)),
      b.IsDecayingAsymptoticSum (expansionRightNormalizedResolventTerms p hp a) :=
  exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a)

end Right

/-! ### The formal left parametrix of an expansion -/

section Left

/-- The orders of the summands with $`p` in the recursion for the left parametrix. -/
private theorem expansionLeft_order_le (N : ℕ) (j : Fin (N + 1)) :
    -(((j : ℕ) : ℝ)) + d - ((N + 1 - j : ℕ) : ℝ) ≤ d - ((N + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub j.isLt.le]
  push_cast
  linarith

/-- The orders of the summands with the lower-order terms $`a_l` in the recursion for the left
parametrix. -/
private theorem expansionLeft_order_le' (N : ℕ) (j : Fin (N + 1)) (l : Fin (N + 1 - j)) :
    -(((j : ℕ) : ℝ)) + (d - (((l : ℕ) + 1 : ℕ) : ℝ)) - ((N - j - l : ℕ) : ℝ) ≤
      d - ((N + 1 : ℕ) : ℝ) := by
  have hl := l.isLt
  have hj := j.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  linarith

/-- The composition terms of total degree $`N + 1` of symbols $`q_j` of frequency orders $`-j`,
$`j \le N`, with the expansion $`(p, a_0, a_1, \ldots)`, of orders $`d - (l + 1)` for $`p = a_{-1}`
and $`a_l`:

$`\sum_{j \le N} (\operatorname{sharpTerm}(q_j, p, N + 1 - j) + \sum_{l \le N - j} \operatorname{sharpTerm}(q_j, a_l, N - j - l))`,

a weakly parameter-dependent symbol of frequency order $`d - (N + 1)`. The recursion for the formal
left parametrix of an expansion composes it with the resolvent
({forward}`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms`). -/
def expansionLeftSharpTermSum (p : Symbol n V V d)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)
    (t : (j : Fin (N + 1)) → WeakParameterSymbol n R V V d (-((j : ℕ) : ℝ))) :
    WeakParameterSymbol n R V V d (d - ((N + 1 : ℕ) : ℝ)) :=
  ∑ j : Fin (N + 1), (inclusion (expansionLeft_order_le N j) le_rfl
      ((t j).sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)) +
    ∑ l : Fin (N + 1 - j), inclusion (expansionLeft_order_le' N j l) le_rfl
      ((t j).sharpTerm (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (N - j - l)))

/-- The coefficients of the composition terms of total degree $`N + 1` of the first $`N + 1` terms
of a sequence of symbols $`q_j` of frequency orders $`-j` with an expansion. -/
theorem coefficient_expansionLeftSharpTermSum (p : Symbol n V V d)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) (N : ℕ)
    (t : (j : ℕ) → WeakParameterSymbol n R V V d (-(j : ℝ)))
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (expansionLeftSharpTermSum p a N fun j ↦ t j).coefficient q r =
      ∑ j ∈ range (N + 1),
        (((t j).sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient
            q r +
          ∑ l ∈ range (N + 1 - j), ((t j).sharpTerm
            (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (N - j - l)).coefficient q r) := by
  simp only [expansionLeftSharpTermSum, coefficient_inclusion, coefficient_sum, coefficient_add,
    Finset.sum_apply, Pi.add_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun j ↦ ?_
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun l ↦ ((t j).sharpTerm
    (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (N - j - l)).coefficient q r) _

/-- The terms $`q_0, q_1, \ldots` of the formal left parametrix of
$`1 - r (p + a_0 + a_1 + \cdots)`, for a parameter-elliptic symbol {lean}`p` of order {lean}`d` and
symbols $`a_l` of orders $`d - (l + 1)`, with $`q_j` weakly parameter-dependent of frequency order
$`-j` and anisotropy {lean}`d`: $`q_0 = (1 - r p)^{-1}` is the normalized resolvent of the leading
term, and

$`q_{N+1} = (\sum_{j \le N} (\operatorname{sharpTerm}(q_j, p, N + 1 - j) +`
$`\sum_{l \le N - j} \operatorname{sharpTerm}(q_j, a_l, N - j - l))) \circ r (1 - r p)^{-1}`,

the last factor being the resolvent of frequency order $`-d`. They solve the formal composition
equations with the expansion $`(1 - r p, -r a_0, -r a_1, \ldots)`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Expansion.Parametrix")}`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_expansionLeftNormalizedResolventTerms`).
For $`a = 0` they are the terms of the formal left parametrix of $`1 - r p`
({forward}`TauCeti.WeakParameterSymbol.expansionLeftNormalizedResolventTerms_zero_right`). -/
def expansionLeftNormalizedResolventTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R)
    (a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))) :
    (N : ℕ) → WeakParameterSymbol n R V V d (-(N : ℝ))
  | 0 => inclusion (by simp) le_rfl (normalizedResolvent p hp)
  | N + 1 => inclusion (le_of_eq (by ring)) le_rfl
      ((expansionLeftSharpTermSum p a N fun j ↦
        expansionLeftNormalizedResolventTerms p hp a j).comp (resolvent p hp))
decreasing_by exact j.isLt

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))}

/-- The leading term of the left parametrix of an expansion is the normalized resolvent of its
leading term. -/
@[simp]
theorem coefficient_expansionLeftNormalizedResolventTerms_zero
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (expansionLeftNormalizedResolventTerms p hp a 0).coefficient q r =
      (normalizedResolvent p hp).coefficient q r := by
  simp [expansionLeftNormalizedResolventTerms]

/-- The recursion for the left parametrix of an expansion. -/
theorem coefficient_expansionLeftNormalizedResolventTerms_succ (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (expansionLeftNormalizedResolventTerms p hp a (N + 1)).coefficient q r =
      (∑ j ∈ range (N + 1),
        (((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
            (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient q r +
          ∑ l ∈ range (N + 1 - j), ((expansionLeftNormalizedResolventTerms p hp a j).sharpTerm
            (ofSymbol (a l) : WeakParameterSymbol n R V V d _) (N - j - l)).coefficient q r)) ∘L
        (resolvent p hp).coefficient q r := by
  rw [expansionLeftNormalizedResolventTerms]
  simp only [coefficient_inclusion, coefficient_comp, coefficient_expansionLeftSharpTermSum]

/-- *The left parametrix of a one-term expansion.* Without lower-order terms, the formal left
parametrix of the expansion $`1 - r (p + 0 + 0 + \cdots)` is that of $`1 - r p`. -/
theorem expansionLeftNormalizedResolventTerms_zero_right :
    expansionLeftNormalizedResolventTerms p hp (fun _ ↦ 0) =
      leftNormalizedResolventTerms p hp := by
  funext N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  refine coefficient_injective (funext fun q ↦ funext fun r ↦ ?_)
  rcases N with _ | N
  · simp
  rw [coefficient_expansionLeftNormalizedResolventTerms_succ,
    coefficient_leftNormalizedResolventTerms_succ]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [ih j (by simpa [Nat.lt_succ_iff] using hj)]
  simp

/-- *Quasi-homogeneity of the left parametrix of an expansion.* If {lean}`p` is homogeneous of
degree {lean}`d` and each $`a_l` of degree $`d - (l + 1)` above the radius {lean}`ρ`, the term
$`q_k` of the formal left parametrix of $`1 - r (p + a_0 + a_1 + \cdots)` is quasi-homogeneous of
degree $`-k` above every larger radius {lean}`ρ'`. -/
theorem isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms {ρ ρ' : ℝ}
    (hpd : p.IsHomogeneousAbove d ρ) (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    (hρ : ρ < ρ') (k : ℕ) :
    (expansionLeftNormalizedResolventTerms p hp a k).IsQuasiHomogeneousAbove (-k) ρ' := by
  induction k using Nat.strong_induction_on generalizing ρ' with
  | _ k ih =>
  rcases k with _ | k
  · rw [expansionLeftNormalizedResolventTerms]
    exact (((isQuasiHomogeneousAbove_normalizedResolvent hpd).mono hρ.le).inclusion _).congr_degree
      (by simp)
  · rw [expansionLeftNormalizedResolventTerms, expansionLeftSharpTermSum]
    have hρ₁ : ρ < (ρ + ρ') / 2 := by linarith
    have hρ₂ : (ρ + ρ') / 2 < ρ' := by linarith
    refine ((IsQuasiHomogeneousAbove.comp (μ' := d - (k + 1 : ℕ))
      (IsQuasiHomogeneousAbove.sum fun j _ => ?_)
      ((isQuasiHomogeneousAbove_resolvent hpd).mono hρ.le)).inclusion _).congr_degree (by ring)
    refine IsQuasiHomogeneousAbove.add ?_ (IsQuasiHomogeneousAbove.sum fun l _ => ?_)
    · exact (((ih j j.isLt hρ₁).sharpTerm ((isQuasiHomogeneousAbove_ofSymbol hpd).mono hρ₁.le) hρ₂
        _).inclusion _).congr_degree (by rw [Nat.cast_sub j.isLt.le]; ring)
    · have hl := l.isLt
      have hj := j.isLt
      exact (((ih j j.isLt hρ₁).sharpTerm ((isQuasiHomogeneousAbove_ofSymbol (had l)).mono hρ₁.le)
        hρ₂ _).inclusion _).congr_degree
          (by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)

variable (hp a) in
/-- *The terms of the left parametrix of an expansion decay in the parameter.* Every term $`q_j` of
the formal left parametrix of $`1 - r (p + a_0 + a_1 + \cdots)` decays in the parameter: $`r q_j` is
weakly parameter-dependent of order $`-j - d`. -/
theorem hasParameterDecay_expansionLeftNormalizedResolventTerms (N : ℕ) :
    (expansionLeftNormalizedResolventTerms p hp a N).HasParameterDecay := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases N with _ | N
  · rw [expansionLeftNormalizedResolventTerms]
    exact (hasParameterDecay_normalizedResolvent hp).inclusion _
  · rw [expansionLeftNormalizedResolventTerms, expansionLeftSharpTermSum]
    refine ((HasParameterDecay.sum _ fun j _ ↦ ?_).comp_left (resolvent p hp)).inclusion _
    exact (((ih j j.isLt).sharpTerm_left _ _).inclusion _).add
      (HasParameterDecay.sum _ fun l _ ↦ ((ih j j.isLt).sharpTerm_left _ _).inclusion _)

/-- *The full left parametrix of an expansion.* The terms of the formal left parametrix of
$`1 - r (p + a_0 + a_1 + \cdots)` have an asymptotic sum $`b \sim \sum_j q_j` whose remainders decay
in the parameter, so that its Balakrishnan integral is defined. -/
theorem exists_isDecayingAsymptoticSum_expansionLeftNormalizedResolventTerms :
    ∃ b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ)),
      b.IsDecayingAsymptoticSum (expansionLeftNormalizedResolventTerms p hp a) :=
  exists_isDecayingAsymptoticSum (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h))
    (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a)

end Left

/-! ### The classical symbol of the negative power -/

section Classical

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {σ : ℝ}
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
  {p : Symbol n V V d} {hp : p.IsParameterElliptic R}
  {a : (l : ℕ) → Symbol n V V (d - ((l + 1 : ℕ) : ℝ))} {ρ : ℝ}

/-- *Seeley's symbol of the negative power of an expansion is classical.* Let {lean}`p` be a symbol
of order {lean}`d` with values in the operators on a complex Hilbert space, parameter-elliptic on a
set of reciprocal parameters containing the open negative real axis and homogeneous of degree
{lean}`d` above the radius {lean}`ρ`, let $`a_l` be symbols of orders $`d - (l + 1)`, each
homogeneous of its degree above {lean}`ρ`, and let $`0 < \sigma < 1`. For every asymptotic sum
$`b \sim \sum_j q_j` of the terms of the formal right parametrix of
$`1 - r (p + a_0 + a_1 + \cdots)` whose remainders decay in the parameter (such sums exist,
{name}`exists_isDecayingAsymptoticSum_expansionRightNormalizedResolventTerms`), the Balakrishnan
integral of {lean}`b` is a classical symbol of order $`-d \sigma`:

* its homogeneous term of degree $`-d \sigma - j` is the Balakrishnan integral of $`q_j` at
  frequencies of norm at least any radius larger than {lean}`ρ`;
* its principal symbol at every nonzero frequency of norm at least {lean}`ρ` is the Balakrishnan
  integral of the normalized resolvent of {lean}`p`, which is $`p(x, \xi)^{-\sigma}` where
  $`p(x, \xi)` is strictly positive, and $`T A^{-\sigma} T^{-1}` where $`p(x, \xi) = T A T^{-1}` for
  a strictly positive $`A` read through an isomorphism $`T` of Hilbert spaces
  ({name}`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`).

This applies to a classical symbol $`p + a_0 + a_1 + \cdots` with principal part {lean}`p`, whose
lower-order terms make the terms of the formal parametrix of $`1 - r (p + a_0 + a_1 + \cdots)`
itself, read as a single symbol, fail to be quasi-homogeneous. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (expansionRightNormalizedResolventTerms p hp a)) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      c.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_expansionRightNormalizedResolventTerms hp a j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) :=
  exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp
    (hasParameterDecay_expansionRightNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionRightNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionRightNormalizedResolventTerms_zero q r)
    hpd hb

/-- *Seeley's symbol of the negative power of an expansion is classical (left parametrix).* The
counterpart of
{name}`exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionRight` for an
asymptotic sum $`b \sim \sum_j q_j`, with remainders decaying in the parameter, of the terms of the
formal left parametrix of $`1 - r (p + a_0 + a_1 + \cdots)`: the Balakrishnan integral of {lean}`b`
is a classical symbol of order $`-d \sigma`, with homogeneous terms the integrals of the $`q_j` at
large frequencies and principal symbol the integral of the normalized resolvent of {lean}`p`, which
is $`p(x, \xi)^{-\sigma}` where $`p(x, \xi)` is strictly positive. -/
theorem exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum_expansionLeft
    (hpd : p.IsHomogeneousAbove d ρ)
    (had : ∀ l, (a l).IsHomogeneousAbove (d - ((l + 1 : ℕ) : ℝ)) ρ)
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsDecayingAsymptoticSum (expansionLeftNormalizedResolventTerms p hp a)) :
    ∃ c : ClassicalSymbol n V V (0 - d * σ),
      c.toSymbol.coefficient = (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).coefficient ∧
      (∀ j ρ', ρ < ρ' → ∀ x ξ, ρ' ≤ ‖ξ‖ → ξ ≠ 0 →
        (c.term j).coefficient (x, ξ) = (balakrishnanIntegral hR hσ0 hσ1
          (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a j)).coefficient (x, ξ)) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        c.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) :=
  exists_classicalSymbol_balakrishnanIntegral_of_isDecayingAsymptoticSum hR hσ0 hσ1 hp
    (hasParameterDecay_expansionLeftNormalizedResolventTerms hp a)
    (fun j _ hρ' ↦ isQuasiHomogeneousAbove_expansionLeftNormalizedResolventTerms hpd had hρ' j)
    (funext fun q ↦ funext fun r ↦ coefficient_expansionLeftNormalizedResolventTerms_zero q r)
    hpd hb

end Classical

end WeakParameterSymbol

end TauCeti
