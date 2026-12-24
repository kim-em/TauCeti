/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.FormalComposition
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Homogeneous
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Resolvent
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.AsymptoticSum
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The parametrix of $`1 - r p` in the weakly parametric calculus

Let $`p` be a symbol of order $`d` with values in the endomorphisms of a Banach space $`V`, the
symbol of an operator $`A` whose resolvent $`(A - \lambda)^{-1}` is to be approximated, and suppose
that $`p` is parameter-elliptic on an open set $`R` of reciprocal spectral parameters
$`r = 1 / \lambda` ({name}`TauCeti.Symbol.IsParameterElliptic`). In the weakly parametric calculus
of Grubb and Seeley, the normalized resolvent $`-\lambda (A - \lambda)^{-1} = (1 - r A)^{-1}` is
approximated by pseudodifferential operators whose symbols are weakly parameter-dependent
({name}`TauCeti.WeakParameterSymbol`). This file constructs the terms of the formal parametrix of
the family of symbols $`1 - r p(x, \xi)`: weakly parameter-dependent symbols $`q_j` of frequency
order $`-j` and anisotropy $`d`, the first of which is the normalized resolvent
$`q_0 = (1 - r p)^{-1}` ({name}`TauCeti.WeakParameterSymbol.normalizedResolvent`), which solve the
formal composition equations

$`\sum_{j + k = N} \operatorname{sharpTerm}(q_j, 1 - r p, k) = \delta_{N,0}`

at every parameter $`r \in R`, and symmetrically on the right.

The symbol $`1 - r p` is not itself weakly parameter-dependent: it grows like $`\|r\|` as $`r` tends
to infinity. But the constant $`1` has no derivatives, so for $`k \ge 1` the term of the composition
expansion of $`q_j` with $`1 - r p` is $`-r \operatorname{sharpTerm}(q_j, p, k)`. The recursion
therefore reads

$`q_{N+1} (1 - r p) = r \sum_{j \le N} \operatorname{sharpTerm}(q_j, p, N + 1 - j)`,

and it is solved by composing on the right with the resolvent
$`r (1 - r p)^{-1} = (\lambda - p)^{-1}` ({name}`TauCeti.WeakParameterSymbol.resolvent`), a weakly
parameter-dependent symbol of frequency order $`-d`, which absorbs the factor $`r`. Each correction
term $`\operatorname{sharpTerm}(q_j, p, N + 1 - j)` has frequency order
$`-j + d - (N + 1 - j) = d - (N + 1)`, so $`q_{N+1}` has frequency order $`-(N + 1)`, uniformly in
the parameter.

## Main definitions and results

* {forward}`TauCeti.WeakParameterSymbol.leftNormalizedResolventTerms` applied to $`p` and $`hp`: the
  terms $`q_0, q_1, \ldots` of the formal left parametrix of $`1 - r p`, with
  $`q_0 = (1 - r p)^{-1}` and
  $`q_{N+1} = \left(\sum_{j \le N} \operatorname{sharpTerm}(q_j, p, N + 1 - j)\right) \circ r (1 - r p)^{-1}`
  ({forward}`TauCeti.WeakParameterSymbol.coefficient_leftNormalizedResolventTerms_succ`).
* {forward}`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_leftNormalizedResolventTerms`:
  they solve the formal composition equations
  $`\sum_{j + k = N} \operatorname{sharpTerm}(q_j, a, k) = \delta_{N,0}` at every $`r \in R`, for
  every symbol $`a` whose coefficient is $`1 - r p`.
* {forward}`TauCeti.WeakParameterSymbol.rightNormalizedResolventTerms` applied to $`p` and $`hp`,
  and
  {forward}`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_rightNormalizedResolventTerms`:
  the formal right parametrix, with
  $`q_{N+1} = r (1 - r p)^{-1} \circ \sum_{j \le N} \operatorname{sharpTerm}(p, q_j, N + 1 - j)`,
  solving $`\sum_{j + k = N} \operatorname{sharpTerm}(a, q_j, k) = \delta_{N,0}`.

The recursions adapt
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Parametrix")}`TauCeti.ParameterSymbol.leftInverseTerms`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Parametrix")}`TauCeti.ParameterSymbol.rightInverseTerms`
of the strongly parametric calculus to the weakly parametric one.

The formal equations turn into parametrix identities with remainders. For $`N, K \ge 1` the first
$`K` composition terms of the truncation $`B_n = \sum_{j < N} q_j` with $`1 - r p` add up to
$`1 + r \sigma(r)`, where $`\sigma` is weakly parameter-dependent of frequency order
$`d - \min(N, K)`: the terms with $`j + k < \min(N, K)` add up to the identity, and every other term
is $`r` times a symbol of frequency order $`d - (j + k)`, from the recursion when $`k = 0`. Since
the frequency orders $`-j` decrease to $`-\infty`, the terms can also be summed asymptotically
({name}`TauCeti.WeakParameterSymbol.exists_asymptoticSum`) to a weakly parameter-dependent symbol
$`b` of frequency order $`0`; then the first $`K` composition terms of $`b` with $`1 - r p` add up
to $`1 + \rho(r) + r \sigma(r)` with $`\rho` of frequency order $`-K` and $`\sigma` of frequency
order $`d - K`. In both identities the remainder is stated with the factor $`r` in front, as in the
recursion: the symbol $`1 - r p` itself grows like $`\|r\|`.

* {forward}`TauCeti.WeakParameterSymbol.leftNormalizedResolventParametrix` applied to $`p`, $`hp`
  and $`N`, {forward}`TauCeti.WeakParameterSymbol.rightNormalizedResolventParametrix` applied to
  $`p`, $`hp` and $`N`: the truncations $`B_n = \sum_{j < N} q_j` of the formal left and right
  parametrices.
* {forward}`TauCeti.WeakParameterSymbol.remainderTermSum` and
  {forward}`TauCeti.WeakParameterSymbol.sum_range_sum_range_eq_id_add_smul`: the bookkeeping shared
  by the truncated parametrices, with the remainder $`\sigma` given as the sum of the leftover
  terms.
* {forward (full := TauCeti.WeakParameterSymbol.exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add)}`exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add)}`exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`:
  $`\sum_{k < K} \operatorname{sharpTerm}(B_n(r), 1 - r p, k) = 1 + r \sigma(r)` and
  $`\sum_{k < K} \operatorname{sharpTerm}(1 - r p, B_n(r), k) = 1 + r \sigma'(r)`, with
  $`\sigma, \sigma'` of frequency order $`d - \min(N, K)`.
* {forward (full := TauCeti.WeakParameterSymbol.exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms)}`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms`
  and
  {forward (full := TauCeti.WeakParameterSymbol.exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_rightNormalizedResolventTerms)}`exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_rightNormalizedResolventTerms`,
  in the namespace {name}`TauCeti.WeakParameterSymbol`: the same for asymptotic sums $`b` of all the
  left, respectively right, terms, with remainders $`\rho(r) + r \sigma(r)`.

The truncated parametrices follow
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.TruncatedParametrix")}`TauCeti.ParameterSymbol.leftParametrix`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.TruncatedParametrix")}`TauCeti.ParameterSymbol.rightParametrix`.

If $`p` is homogeneous of degree $`d` at large frequencies, the terms are weakly homogeneous: $`q_k`
is quasi-homogeneous of degree $`-k` under $`(\xi, r) \mapsto (t \xi, t^{-d} r)` above every radius
larger than that of $`p`
({forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_leftNormalizedResolventTerms`,
{forward}`TauCeti.WeakParameterSymbol.isQuasiHomogeneousAbove_rightNormalizedResolventTerms`), since
the composition terms of quasi-homogeneous symbols are quasi-homogeneous
({forward}`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.sharpTerm`). This follows
{name (scope := "TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Parametrix")}`TauCeti.ParameterSymbol.isQuasiHomogeneousAbove_leftInverseTerms`.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1 (the parametrix of a
  parameter-elliptic family).
* G. Grubb and L. Hansen, _Complex powers of resolvents of pseudodifferential operators_,
  Comm. Partial Differential Equations 27 (2002), §2.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, Chapter II, §9 (the recursion
  for the parametrix of the resolvent).
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}

/-! ### Composition with $`1 - r p` -/

section OneSubSmul

omit [CompleteSpace V]

variable {p : Symbol n V V d} {r : ℂ} {μ μ' : ℝ}

/-- Splitting a symbol {lean}`a` with coefficient $`1 - r p` as $`\operatorname{const}(1) + (-r) p`.
-/
private theorem coefficient_eq_const_add_smul {a : Symbol n V V μ}
    (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) :
    a.coefficient = (Symbol.const (1 : V →L[ℂ] V)).coefficient + ((-r) • p).coefficient := by
  funext q
  simp [ha, Symbol.coefficient_const, sub_eq_add_neg]

/-- For $`k \ge 1`, the term of the composition expansion of {lean}`b` with a symbol {lean}`a` with
coefficient $`1 - r p` is $`-r` times that of {lean}`b` with {lean}`p`: the constant $`1` has no
position derivatives. -/
private theorem coefficient_sharpTerm_of_coefficient_eq_one_sub_smul {b : Symbol n V V μ'}
    {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {k : ℕ}
    (hk : k ≠ 0) : (b.sharpTerm a k).coefficient = (-r) • (b.sharpTerm p k).coefficient := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Symbol.coefficient_sharpTerm_eq_add_right (coefficient_eq_const_add_smul ha),
    Symbol.sharpTerm_const_succ, Symbol.coefficient_zero, zero_add,
    Symbol.coefficient_sharpTerm_eq_sum_right (univ : Finset Unit) (fun _ ↦ -r) (fun _ ↦ p)
      (by simp)]
  simp

/-- For $`k \ge 1`, the term of the composition expansion of a symbol {lean}`a` with coefficient
$`1 - r p` with {lean}`b` is $`-r` times that of {lean}`p` with {lean}`b`: the constant $`1` has no
frequency derivatives. -/
private theorem coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left {b : Symbol n V V μ'}
    {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {k : ℕ}
    (hk : k ≠ 0) : (a.sharpTerm b k).coefficient = (-r) • (p.sharpTerm b k).coefficient := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Symbol.coefficient_sharpTerm_eq_add_left (coefficient_eq_const_add_smul ha),
    Symbol.const_sharpTerm_succ, Symbol.coefficient_zero, zero_add,
    Symbol.coefficient_sharpTerm_eq_sum_left (univ : Finset Unit) (fun _ ↦ -r) (fun _ ↦ p)
      (by simp)]
  simp

end OneSubSmul

/-! ### The formal left parametrix -/

section Left

/-- The orders of the summands in the recursion for the left parametrix. -/
private theorem leftNormalizedResolventTerms_order_le (N : ℕ) (j : Fin (N + 1)) :
    -(((j : ℕ) : ℝ)) + d - ((N + 1 - j : ℕ) : ℝ) ≤ d - ((N + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub j.isLt.le]
  push_cast
  linarith

/-- The terms $`q_0, q_1, \ldots` of the formal left parametrix of $`1 - r p` for a
parameter-elliptic symbol {lean}`p` of order {lean}`d`, with $`q_j` weakly parameter-dependent of
frequency order $`-j` and anisotropy {lean}`d`: $`q_0 = (1 - r p)^{-1}` is the normalized resolvent
and
$`q_{N+1} = \left(\sum_{j \le N} \operatorname{sharpTerm}(q_j, p, N + 1 - j)\right) \circ r (1 - r p)^{-1}`,
the last factor being the resolvent of frequency order $`-d`. They solve the formal composition
equations $`\sum_{j + k = N} \operatorname{sharpTerm}(q_j, 1 - r p, k) = \delta_{N,0}`
({forward}`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_leftNormalizedResolventTerms`). -/
def leftNormalizedResolventTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R) :
    (N : ℕ) → WeakParameterSymbol n R V V d (-(N : ℝ))
  | 0 => inclusion (by simp) le_rfl (normalizedResolvent p hp)
  | N + 1 => inclusion (le_of_eq (by ring)) le_rfl
      ((∑ j : Fin (N + 1), inclusion (leftNormalizedResolventTerms_order_le N j) le_rfl
        ((leftNormalizedResolventTerms p hp j).sharpTerm
          (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j))).comp (resolvent p hp))
decreasing_by exact j.isLt

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}

/-- The leading term of the left parametrix is the normalized resolvent. -/
@[simp]
theorem coefficient_leftNormalizedResolventTerms_zero (q : CoordinateSpace n × CoordinateSpace n)
    (r : ℂ) :
    (leftNormalizedResolventTerms p hp 0).coefficient q r =
      (normalizedResolvent p hp).coefficient q r := by
  simp [leftNormalizedResolventTerms]

/-- The recursion for the left parametrix:
$`q_{N+1} = \left(\sum_{j \le N} \operatorname{sharpTerm}(q_j, p, N + 1 - j)\right) \circ r (1 - r p)^{-1}`.
-/
theorem coefficient_leftNormalizedResolventTerms_succ (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (leftNormalizedResolventTerms p hp (N + 1)).coefficient q r =
      (∑ j ∈ range (N + 1), ((leftNormalizedResolventTerms p hp j).sharpTerm
          (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient q r) ∘L
        (resolvent p hp).coefficient q r := by
  rw [leftNormalizedResolventTerms]
  simp [Fin.sum_univ_eq_sum_range (fun j => ((leftNormalizedResolventTerms p hp j).sharpTerm
    (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient q r)]

/-- *The formal left parametrix of $`1 - r p`.* For a parameter-elliptic symbol {lean}`p` and a
parameter $`r \in R`, the values $`q_j(r)` of the terms
$`q_j = \operatorname{leftNormalizedResolventTerms}(p, hp, j)` solve the formal composition
equations with $`1 - r p`: for every symbol {lean}`a`, of any order, with coefficient $`1 - r p`,
$`\sum_{j + k = N} \operatorname{sharpTerm}(q_j(r), a, k)` is the identity for $`N = 0` and vanishes
for $`N \ge 1`. -/
theorem sum_coefficient_sharpTerm_leftNormalizedResolventTerms {μ : ℝ} {r : ℂ} (hr : r ∈ R)
    {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    ∑ j ∈ range (N + 1),
        (((leftNormalizedResolventTerms p hp j).toSymbol hr).sharpTerm a (N - j)).coefficient q =
      if N = 0 then ContinuousLinearMap.id ℂ V else 0 := by
  rcases N with _ | N
  · simp [ha, coefficient_normalizedResolvent_comp q hr]
  rw [sum_range_succ, Nat.sub_self, Symbol.coefficient_sharpTerm_zero, ha,
    coefficient_toSymbol, coefficient_leftNormalizedResolventTerms_succ,
    ContinuousLinearMap.comp_assoc, coefficient_resolvent_comp q hr,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hterm : ∀ j ∈ range (N + 1),
      (((leftNormalizedResolventTerms p hp j).toSymbol hr).sharpTerm a (N + 1 - j)).coefficient q =
        (-r) • ((leftNormalizedResolventTerms p hp j).sharpTerm
          (ofSymbol p : WeakParameterSymbol n R V V d d) (N + 1 - j)).coefficient q r := by
    intro j hj
    rw [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul ha (by grind),
      Pi.smul_apply, ← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]
  rw [sum_congr rfl hterm, ← smul_sum, neg_smul, neg_add_cancel]
  simp

end Left

/-! ### The formal right parametrix -/

section Right

/-- The orders of the summands in the recursion for the right parametrix. -/
private theorem rightNormalizedResolventTerms_order_le (N : ℕ) (j : Fin (N + 1)) :
    d + -(((j : ℕ) : ℝ)) - ((N + 1 - j : ℕ) : ℝ) ≤ d - ((N + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_sub j.isLt.le]
  push_cast
  linarith

/-- The terms $`q_0, q_1, \ldots` of the formal right parametrix of $`1 - r p` for a
parameter-elliptic symbol {lean}`p` of order {lean}`d`, with $`q_j` weakly parameter-dependent of
frequency order $`-j` and anisotropy {lean}`d`: $`q_0 = (1 - r p)^{-1}` is the normalized resolvent
and $`q_{N+1} = r (1 - r p)^{-1} \circ \sum_{j \le N} \operatorname{sharpTerm}(p, q_j, N + 1 - j)`,
the first factor being the resolvent of frequency order $`-d`. They solve the formal composition
equations $`\sum_{j + k = N} \operatorname{sharpTerm}(1 - r p, q_j, k) = \delta_{N,0}`
({forward}`TauCeti.WeakParameterSymbol.sum_coefficient_sharpTerm_rightNormalizedResolventTerms`). -/
def rightNormalizedResolventTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R) :
    (N : ℕ) → WeakParameterSymbol n R V V d (-(N : ℝ))
  | 0 => inclusion (by simp) le_rfl (normalizedResolvent p hp)
  | N + 1 => inclusion (le_of_eq (by ring)) le_rfl
      ((resolvent p hp).comp (∑ j : Fin (N + 1),
        inclusion (rightNormalizedResolventTerms_order_le N j) le_rfl
          ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
            (rightNormalizedResolventTerms p hp j) (N + 1 - j))))
decreasing_by exact j.isLt

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}

/-- The leading term of the right parametrix is the normalized resolvent. -/
@[simp]
theorem coefficient_rightNormalizedResolventTerms_zero (q : CoordinateSpace n × CoordinateSpace n)
    (r : ℂ) :
    (rightNormalizedResolventTerms p hp 0).coefficient q r =
      (normalizedResolvent p hp).coefficient q r := by
  simp [rightNormalizedResolventTerms]

/-- The recursion for the right parametrix:
$`q_{N+1} = r (1 - r p)^{-1} \circ \sum_{j \le N} \operatorname{sharpTerm}(p, q_j, N + 1 - j)`. -/
theorem coefficient_rightNormalizedResolventTerms_succ (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (rightNormalizedResolventTerms p hp (N + 1)).coefficient q r =
      (resolvent p hp).coefficient q r ∘L
        ∑ j ∈ range (N + 1), ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
          (rightNormalizedResolventTerms p hp j) (N + 1 - j)).coefficient q r := by
  rw [rightNormalizedResolventTerms]
  simp [Fin.sum_univ_eq_sum_range (fun j =>
    ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
      (rightNormalizedResolventTerms p hp j) (N + 1 - j)).coefficient q r)]

/-- *The formal right parametrix of $`1 - r p`.* For a parameter-elliptic symbol {lean}`p` and a
parameter $`r \in R`, the values $`q_j(r)` of the terms
$`q_j = \operatorname{rightNormalizedResolventTerms}(p, hp, j)` solve the formal composition
equations with $`1 - r p`: for every symbol {lean}`a`, of any order, with coefficient $`1 - r p`,
$`\sum_{j + k = N} \operatorname{sharpTerm}(a, q_j(r), k)` is the identity for $`N = 0` and vanishes
for $`N \ge 1`. -/
theorem sum_coefficient_sharpTerm_rightNormalizedResolventTerms {μ : ℝ} {r : ℂ} (hr : r ∈ R)
    {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) (N : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    ∑ j ∈ range (N + 1),
        (a.sharpTerm ((rightNormalizedResolventTerms p hp j).toSymbol hr) (N - j)).coefficient q =
      if N = 0 then ContinuousLinearMap.id ℂ V else 0 := by
  rcases N with _ | N
  · simp [ha, comp_coefficient_normalizedResolvent q hr]
  rw [sum_range_succ, Nat.sub_self, Symbol.coefficient_sharpTerm_zero, ha,
    coefficient_toSymbol, coefficient_rightNormalizedResolventTerms_succ,
    ← ContinuousLinearMap.comp_assoc, comp_coefficient_resolvent q hr,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  have hterm : ∀ j ∈ range (N + 1),
      (a.sharpTerm ((rightNormalizedResolventTerms p hp j).toSymbol hr) (N + 1 - j)).coefficient q =
        (-r) • ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
          (rightNormalizedResolventTerms p hp j) (N + 1 - j)).coefficient q r := by
    intro j hj
    rw [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left ha (by grind),
      Pi.smul_apply, ← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]
  rw [sum_congr rfl hterm, ← smul_sum, neg_smul, neg_add_cancel]
  simp

end Right

/-! ### Quasi-homogeneity of the parametrix -/

section QuasiHomogeneous

omit [CompleteSpace V] in
/-- The terms of the composition expansion of symbols quasi-homogeneous of degrees {lean}`μ'` and
{lean}`μ` above the radius {lean}`ρ`: {lean}`sharpTerm b a k` is quasi-homogeneous of degree
$`\mu' + \mu - k` above every larger radius {lean}`ρ'`. The radius grows because frequency
derivatives are only quasi-homogeneous above larger radii. -/
theorem IsQuasiHomogeneousAbove.sharpTerm {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    {m m' μ μ' ρ ρ' : ℝ} {b : WeakParameterSymbol n R W U d m'}
    {a : WeakParameterSymbol n R V W d m} (hb : b.IsQuasiHomogeneousAbove μ' ρ)
    (ha : a.IsQuasiHomogeneousAbove μ ρ) (hρ : ρ < ρ') (k : ℕ) :
    (b.sharpTerm a k).IsQuasiHomogeneousAbove (μ' + μ - k) ρ' := by
  induction k generalizing m' μ' b μ a ρ with
  | zero =>
    rw [sharpTerm_zero]
    exact (((hb.comp ha).mono hρ.le).inclusion _).congr_degree (by simp)
  | succ k ih =>
    rw [sharpTerm_succ]
    refine (IsQuasiHomogeneousAbove.sum fun j _ => ?_).smul _
    have hρ₁ : ρ < (ρ + ρ') / 2 := by linarith
    have hρ₂ : (ρ + ρ') / 2 < ρ' := by linarith
    exact ((ih (hb.frequencyDeriv hρ₁ j) ((ha.spatialDeriv j).mono hρ₁.le) hρ₂).inclusion
      _).congr_degree (by push_cast; ring)

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R} {ρ ρ' : ℝ}

/-- *Quasi-homogeneity of the left parametrix.* If {lean}`p` is homogeneous of degree {lean}`d`
above the radius {lean}`ρ`, the term $`q_k` of the formal left parametrix of $`1 - r p` is
quasi-homogeneous of degree $`-k` above every larger radius {lean}`ρ'`. These are the weakly
homogeneous terms of Seeley's resolvent symbol. -/
theorem isQuasiHomogeneousAbove_leftNormalizedResolventTerms (hpd : p.IsHomogeneousAbove d ρ)
    (hρ : ρ < ρ') (k : ℕ) :
    (leftNormalizedResolventTerms p hp k).IsQuasiHomogeneousAbove (-k) ρ' := by
  induction k using Nat.strong_induction_on generalizing ρ' with
  | _ k ih =>
  rcases k with _ | k
  · rw [leftNormalizedResolventTerms]
    exact (((isQuasiHomogeneousAbove_normalizedResolvent hpd).mono hρ.le).inclusion _).congr_degree
      (by simp)
  · rw [leftNormalizedResolventTerms]
    have hρ₁ : ρ < (ρ + ρ') / 2 := by linarith
    have hρ₂ : (ρ + ρ') / 2 < ρ' := by linarith
    refine ((IsQuasiHomogeneousAbove.comp (μ' := d - (k + 1 : ℕ))
      (IsQuasiHomogeneousAbove.sum fun j _ => ?_)
      ((isQuasiHomogeneousAbove_resolvent hpd).mono hρ.le)).inclusion _).congr_degree (by ring)
    exact (((ih j j.isLt hρ₁).sharpTerm ((isQuasiHomogeneousAbove_ofSymbol hpd).mono hρ₁.le) hρ₂
      _).inclusion _).congr_degree (by rw [Nat.cast_sub j.isLt.le]; ring)

/-- *Quasi-homogeneity of the right parametrix.* If {lean}`p` is homogeneous of degree {lean}`d`
above the radius {lean}`ρ`, the term $`q_k` of the formal right parametrix of $`1 - r p` is
quasi-homogeneous of degree $`-k` above every larger radius {lean}`ρ'`. -/
theorem isQuasiHomogeneousAbove_rightNormalizedResolventTerms (hpd : p.IsHomogeneousAbove d ρ)
    (hρ : ρ < ρ') (k : ℕ) :
    (rightNormalizedResolventTerms p hp k).IsQuasiHomogeneousAbove (-k) ρ' := by
  induction k using Nat.strong_induction_on generalizing ρ' with
  | _ k ih =>
  rcases k with _ | k
  · rw [rightNormalizedResolventTerms]
    exact (((isQuasiHomogeneousAbove_normalizedResolvent hpd).mono hρ.le).inclusion _).congr_degree
      (by simp)
  · rw [rightNormalizedResolventTerms]
    have hρ₁ : ρ < (ρ + ρ') / 2 := by linarith
    have hρ₂ : (ρ + ρ') / 2 < ρ' := by linarith
    refine ((IsQuasiHomogeneousAbove.comp (μ := d - (k + 1 : ℕ))
      ((isQuasiHomogeneousAbove_resolvent hpd).mono hρ.le)
      (IsQuasiHomogeneousAbove.sum fun j _ => ?_)).inclusion _).congr_degree (by ring)
    exact ((((isQuasiHomogeneousAbove_ofSymbol hpd).mono hρ₁.le).sharpTerm (ih j j.isLt hρ₁) hρ₂
      _).inclusion _).congr_degree (by rw [Nat.cast_sub j.isLt.le]; ring)

end QuasiHomogeneous

/-! ### Truncated parametrices -/

section Truncated

variable {p : Symbol n V V d} {hp : p.IsParameterElliptic R}

/-- The first $`K \ge 1` composition terms of the value $`c(r)` of a weakly parameter-dependent
symbol with a symbol {lean}`a` with coefficient $`1 - r p` add up to $`c(r)` minus {lean}`r` times
those of {lean}`c` with {lean}`p`: the constant $`1` only contributes to the term without
derivatives. -/
theorem sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul {μ μ' : ℝ}
    (c : WeakParameterSymbol n R V V d μ') {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ}
    (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {K : ℕ} (hK : K ≠ 0)
    (q : CoordinateSpace n × CoordinateSpace n) :
    ∑ k ∈ range K, ((c.toSymbol hr).sharpTerm a k).coefficient q =
      c.coefficient q r - r • ∑ k ∈ range K,
        (c.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k).coefficient q r := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  simp only [← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]
  rw [sum_range_succ', sum_range_succ']
  simp [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul ha (Nat.succ_ne_zero _), ha,
    smul_sum, sub_eq_add_neg, ContinuousLinearMap.one_def]
  abel

/-- The first $`K \ge 1` composition terms of a symbol {lean}`a` with coefficient $`1 - r p` with
the value $`c(r)` of a weakly parameter-dependent symbol add up to $`c(r)` minus {lean}`r` times
those of {lean}`p` with {lean}`c`: the constant $`1` only contributes to the term without
derivatives. -/
theorem sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left {μ μ' : ℝ}
    (c : WeakParameterSymbol n R V V d μ') {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ}
    (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q) {K : ℕ} (hK : K ≠ 0)
    (q : CoordinateSpace n × CoordinateSpace n) :
    ∑ k ∈ range K, (a.sharpTerm (c.toSymbol hr) k).coefficient q =
      c.coefficient q r - r • ∑ k ∈ range K,
        ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm c k).coefficient q r := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  simp only [← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]
  rw [sum_range_succ', sum_range_succ']
  simp [coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left ha (Nat.succ_ne_zero _), ha,
    smul_sum, sub_eq_add_neg, ContinuousLinearMap.one_def]
  abel

/-- The remainder of the truncated parametrices: for weakly parameter-dependent symbols
$`\sigma_{jk}` of frequency order $`d - (j + k)`, the sum of the $`\sigma_{jk}` with $`j < N`,
$`k < K` and $`j + k \ge \min N K`, a weakly parameter-dependent symbol of frequency order
{lean}`d - min N K`. The composition terms of the truncated parametrices add up to $`1 + r` times it
({forward}`TauCeti.WeakParameterSymbol.sum_range_sum_range_eq_id_add_smul`). -/
def remainderTermSum (σ : (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ)))
    (N K : ℕ) : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)) :=
  ∑ j ∈ range N, ∑ l ∈ range (K - (min N K - j)),
    inclusion (sub_le_sub_left (Nat.cast_le.2 (by omega)) d) le_rfl (σ j (min N K - j + l))

omit [CompleteSpace V] in
/-- The remainder of the truncated parametrices is the sum of the $`\sigma_{jk}` with $`j < N`,
$`k < K` and $`j + k \ge \min N K`, included into frequency order {lean}`d - min N K`. -/
theorem remainderTermSum_def
    (σ : (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))) (N K : ℕ) :
    remainderTermSum σ N K = ∑ j ∈ range N, ∑ l ∈ range (K - (min N K - j)),
      inclusion (sub_le_sub_left (Nat.cast_le.2 (by omega)) d) le_rfl (σ j (min N K - j + l)) :=
  (rfl)

omit [CompleteSpace V] in
/-- The coefficient of the remainder of the truncated parametrices is the sum of those of the
$`\sigma_{jk}` with $`j < N`, $`k < K` and $`j + k \ge \min N K`. -/
@[simp]
theorem coefficient_remainderTermSum
    (σ : (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))) (N K : ℕ) :
    (remainderTermSum σ N K).coefficient =
      ∑ j ∈ range N, ∑ l ∈ range (K - (min N K - j)), (σ j (min N K - j + l)).coefficient := by
  simp [remainderTermSum, coefficient_sum]

omit [CompleteSpace V] in
/-- The bookkeeping shared by the truncated parametrices. Let $`\sigma_{jk}` be weakly
parameter-dependent symbols of frequency order $`d - (j + k)`. For any values $`g_{jk}` solving the
formal composition equations $`\sum_{j + k = L} g_{jk} = \delta_{L,0}`, with
$`g_{jk} = r \sigma_{jk}(r)` for $`j + k \ge 1`, the sum of the $`g_{jk}` over $`j < N`, $`k < K` is
$`1 + r \sigma(r)`, where {lean}`σ` is the sum of the $`\sigma_{jk}` with $`j + k \ge \min N K`
({name}`TauCeti.WeakParameterSymbol.remainderTermSum`). -/
theorem sum_range_sum_range_eq_id_add_smul {N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0)
    (σ : (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))) {r : ℂ}
    (q : CoordinateSpace n × CoordinateSpace n) {g : ℕ → ℕ → V →L[ℂ] V}
    (hg : ∀ L, ∑ j ∈ range (L + 1), g j (L - j) =
      if L = 0 then ContinuousLinearMap.id ℂ V else 0)
    (hσ : ∀ j k, j + k ≠ 0 → g j k = r • (σ j k).coefficient q r) :
    ∑ k ∈ range K, ∑ j ∈ range N, g j k =
      ContinuousLinearMap.id ℂ V + r • (remainderTermSum σ N K).coefficient q r := by
  -- The terms with `j + k ≥ min N K`, each `r` times a symbol of frequency order
  -- `d - (j + k) ≤ d - min N K`.
  rw [sum_comm, Nat.sum_range_sum_range_eq_add _ (min_le_left N K) (min_le_right N K),
    Nat.sum_range_sum_range_sub_eq hg (by omega),
    sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ hσ j _ (by omega)]
  simp [remainderTermSum, coefficient_sum, smul_sum]

omit [CompleteSpace V] in
/-- The bookkeeping shared by the parametrices obtained from asymptotic sums $`b = B_k + c`. If the
first {lean}`K` composition terms with $`B_k` add up to $`1 + r \sigma(r)`, and those with {lean}`c`
to $`c(r) - r \sum_{k < K} \tau_k(r)`, then the first {lean}`K` composition terms with $`b` add up
to $`1 + c(r) + r \sigma'(r)` for a weakly parameter-dependent symbol $`\sigma'` of frequency order
$`d - K`. -/
theorem exists_sum_add_eq_id_add_add_smul {K : ℕ} {μ : ℝ}
    (c : WeakParameterSymbol n R V V d μ)
    (σ : WeakParameterSymbol n R V V d (d - ((min K K : ℕ) : ℝ)))
    (τ : ℕ → WeakParameterSymbol n R V V d (d - (K : ℝ))) :
    ∃ σ' : WeakParameterSymbol n R V V d (d - (K : ℝ)),
      ∀ {r : ℂ} (q : CoordinateSpace n × CoordinateSpace n) {x y : ℕ → V →L[ℂ] V},
        ∑ k ∈ range K, x k = ContinuousLinearMap.id ℂ V + r • σ.coefficient q r →
        ∑ k ∈ range K, y k = c.coefficient q r - r • ∑ k ∈ range K, (τ k).coefficient q r →
        ∑ k ∈ range K, (x k + y k) =
          ContinuousLinearMap.id ℂ V + c.coefficient q r + r • σ'.coefficient q r := by
  refine ⟨inclusion (by simp) le_rfl σ - ∑ k ∈ range K, τ k, fun q x y hx hy ↦ ?_⟩
  rw [sum_add_distrib, hx, hy]
  simp [coefficient_sum, smul_sub]
  abel

/-- The weakly parameter-dependent symbols $`\sigma_{jk}` of frequency order $`d - (j + k)` with
$`\operatorname{sharpTerm}(q_j(r), 1 - r p, k) = r \sigma_{jk}(r)` for $`j + k \ge 1`, where $`q_j`
are the terms of the formal left parametrix: $`-\operatorname{sharpTerm}(q_j, p, k)` for $`k \ge 1`,
and for $`k = 0` the sum $`\sum_{i < j} \operatorname{sharpTerm}(q_i, p, j - i)` that the recursion
composes with the resolvent to obtain $`q_j`. -/
private def leftRemainderTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R) :
    (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))
  | j, k + 1 => inclusion (le_of_eq (by push_cast; ring)) le_rfl
      (-(leftNormalizedResolventTerms p hp j).sharpTerm
        (ofSymbol p : WeakParameterSymbol n R V V d d) (k + 1))
  | j + 1, 0 => inclusion (le_of_eq (by simp)) le_rfl
      (∑ i : Fin (j + 1), inclusion (leftNormalizedResolventTerms_order_le j i) le_rfl
        ((leftNormalizedResolventTerms p hp i).sharpTerm
          (ofSymbol p : WeakParameterSymbol n R V V d d) (j + 1 - i)))
  | 0, 0 => 0

/-- For $`j + k \ge 1`, the composition term of the value $`q_j(r)` of a term of the formal left
parametrix with a symbol with coefficient $`1 - r p` is $`r \sigma_{jk}(r)`. -/
private theorem coefficient_sharpTerm_leftNormalizedResolventTerms_eq_smul {μ : ℝ} {r : ℂ}
    (hr : r ∈ R) {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q)
    {j k : ℕ} (hjk : j + k ≠ 0) (q : CoordinateSpace n × CoordinateSpace n) :
    (((leftNormalizedResolventTerms p hp j).toSymbol hr).sharpTerm a k).coefficient q =
      r • (leftRemainderTerms p hp j k).coefficient q r := by
  rcases k with _ | k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hjk)
    simp only [Symbol.coefficient_sharpTerm_zero, ha, coefficient_toSymbol,
      coefficient_leftNormalizedResolventTerms_succ, ContinuousLinearMap.comp_assoc,
      coefficient_resolvent_comp q hr, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
    simp [leftRemainderTerms, coefficient_sum, Fin.sum_univ_eq_sum_range (fun i ↦
      ((leftNormalizedResolventTerms p hp i).sharpTerm
        (ofSymbol p : WeakParameterSymbol n R V V d d) (j + 1 - i)).coefficient q r)]
  · have hσ : (leftRemainderTerms p hp j (k + 1)).coefficient q r =
        -((leftNormalizedResolventTerms p hp j).sharpTerm
          (ofSymbol p : WeakParameterSymbol n R V V d d) (k + 1)).coefficient q r := by
      simp [leftRemainderTerms]
    rw [hσ, coefficient_sharpTerm_of_coefficient_eq_one_sub_smul ha k.succ_ne_zero]
    simp [← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]

variable (p hp) in
/-- The sum $`B_n = \sum_{j < N} q_j` of the first {lean}`N` terms of the formal left parametrix of
$`1 - r p`, a weakly parameter-dependent symbol of frequency order $`0`. -/
def leftNormalizedResolventParametrix (N : ℕ) : WeakParameterSymbol n R V V d 0 :=
  ∑ j ∈ range N,
    inclusion (neg_nonpos.2 (Nat.cast_nonneg j)) le_rfl (leftNormalizedResolventTerms p hp j)

@[simp]
theorem leftNormalizedResolventParametrix_zero : leftNormalizedResolventParametrix p hp 0 = 0 := by
  simp [leftNormalizedResolventParametrix]

theorem leftNormalizedResolventParametrix_succ (N : ℕ) :
    leftNormalizedResolventParametrix p hp (N + 1) = leftNormalizedResolventParametrix p hp N +
      inclusion (neg_nonpos.2 (Nat.cast_nonneg N)) le_rfl
        (leftNormalizedResolventTerms p hp N) := by
  simp [leftNormalizedResolventParametrix, sum_range_succ]

@[simp]
theorem coefficient_leftNormalizedResolventParametrix (N : ℕ) :
    (leftNormalizedResolventParametrix p hp N).coefficient =
      ∑ j ∈ range N, (leftNormalizedResolventTerms p hp j).coefficient := by
  simp [leftNormalizedResolventParametrix, coefficient_sum]

/-- The truncated left parametrix with at least one term is the normalized resolvent
$`(1 - r p)^{-1}` up to a weakly parameter-dependent symbol of frequency order $`-1`. -/
theorem exists_coefficient_leftNormalizedResolventParametrix_eq_normalizedResolvent_add (N : ℕ) :
    ∃ e : WeakParameterSymbol n R V V d (-1),
      (leftNormalizedResolventParametrix p hp (N + 1)).coefficient =
        (normalizedResolvent p hp).coefficient + e.coefficient := by
  refine ⟨∑ j ∈ range N, inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]) le_rfl
    (leftNormalizedResolventTerms p hp (j + 1)), ?_⟩
  funext q r
  simp [sum_range_succ', add_comm, coefficient_sum]

/-- At a parameter $`r \in R`, the composition terms of the value of the truncated left parametrix
with a symbol {lean}`a` are the sums of those of the values of its terms. -/
theorem coefficient_sharpTerm_leftNormalizedResolventParametrix {μ : ℝ} {r : ℂ} (hr : r ∈ R)
    (a : Symbol n V V μ) (N k : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    (((leftNormalizedResolventParametrix p hp N).toSymbol hr).sharpTerm a k).coefficient q =
      ∑ j ∈ range N,
        (((leftNormalizedResolventTerms p hp j).toSymbol hr).sharpTerm a k).coefficient q := by
  rw [Symbol.coefficient_sharpTerm_eq_sum_left (range N) (fun _ ↦ 1)
    (fun j ↦ (leftNormalizedResolventTerms p hp j).toSymbol hr)
    (funext fun q ↦ by simp) a k]
  simp

/-- *The truncated left parametrix of $`1 - r p`.* Let {lean}`p` be parameter-elliptic on {lean}`R`,
and $`N, K \ge 1`. There is a weakly parameter-dependent symbol $`\sigma` of frequency order
{lean}`d - min N K` such that at every parameter $`r \in R` the first {lean}`K` composition terms of
the value $`B_n(r)` of the sum $`B_n = \sum_{j < N} q_j` of the first {lean}`N` terms of the formal
left parametrix with any symbol $`a` with coefficient $`1 - r p` add up to the identity plus
$`r \sigma(r)`:

$`\sum_{k < K} \operatorname{sharpTerm}(B_n(r), a, k) = 1 + r \sigma(r)`.

The remainder is stated with the factor $`r` in front, since $`1 - r p` itself grows like
$`\|r\|`. -/
theorem exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add {N K : ℕ}
    (hN : N ≠ 0) (hK : K ≠ 0) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K,
            (((leftNormalizedResolventParametrix p hp N).toSymbol hr).sharpTerm a k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  refine ⟨remainderTermSum (leftRemainderTerms p hp) N K, fun {μ} {r} hr {a} ha q ↦ ?_⟩
  simp_rw [coefficient_sharpTerm_leftNormalizedResolventParametrix hr]
  exact sum_range_sum_range_eq_id_add_smul hN hK _ q
    (fun L ↦ sum_coefficient_sharpTerm_leftNormalizedResolventTerms hr ha L q)
    fun j k hjk ↦ coefficient_sharpTerm_leftNormalizedResolventTerms_eq_smul hr ha hjk q

/-- *A left parametrix of $`1 - r p` in the weakly parametric calculus.* Let {lean}`p` be
parameter-elliptic on {lean}`R`, and let {lean}`b` be an asymptotic sum of the terms $`q_j` of the
formal left parametrix of $`1 - r p` (which exists by
{name}`TauCeti.WeakParameterSymbol.exists_asymptoticSum`), a weakly parameter-dependent symbol of
frequency order $`0` equal to the normalized resolvent $`(1 - r p)^{-1}` up to order $`-1`. For
every $`K \ge 1` there are weakly parameter-dependent symbols $`\rho` of frequency order $`-K` and
$`\sigma` of frequency order $`d - K` such that at every parameter $`r \in R` the first {lean}`K`
composition terms of $`b(r)` with any symbol $`a` with coefficient $`1 - r p` add up to

$`\sum_{k < K} \operatorname{sharpTerm}(b(r), a, k) = 1 + \rho(r) + r \sigma(r)`. -/
theorem exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (leftNormalizedResolventTerms p hp)) {K : ℕ} (hK : K ≠ 0) :
    ∃ (ρ : WeakParameterSymbol n R V V d (-(K : ℝ)))
      (σ : WeakParameterSymbol n R V V d (d - (K : ℝ))),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, ((b.toSymbol hr).sharpTerm a k).coefficient q =
            ContinuousLinearMap.id ℂ V + ρ.coefficient q r + r • σ.coefficient q r := by
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 hb K
  obtain ⟨σ, hσ⟩ := exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add
    (hp := hp) hK hK
  obtain ⟨σ', hσ'⟩ := exists_sum_add_eq_id_add_add_smul c σ fun k ↦
    inclusion (by linarith [Nat.cast_nonneg (α := ℝ) k]) le_rfl
      (c.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k)
  refine ⟨c, σ', fun {μ} {r} hr {a} ha q ↦ ?_⟩
  have hbc : (b.toSymbol hr).coefficient =
      ((leftNormalizedResolventParametrix p hp K).toSymbol hr).coefficient +
        (c.toSymbol hr).coefficient := by
    funext q
    simp [← hc]
  simp_rw [Symbol.coefficient_sharpTerm_eq_add_left hbc, Pi.add_apply]
  exact hσ' q (hσ hr ha q) (by
    simpa using sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul c hr ha hK q)

/-! ### The truncated right parametrix -/

/-- The weakly parameter-dependent symbols $`\sigma_{jk}` of frequency order $`d - (j + k)` with
$`\operatorname{sharpTerm}(1 - r p, q_j(r), k) = r \sigma_{jk}(r)` for $`j + k \ge 1`, where $`q_j`
are the terms of the formal right parametrix: $`-\operatorname{sharpTerm}(p, q_j, k)` for
$`k \ge 1`, and for $`k = 0` the sum $`\sum_{i < j} \operatorname{sharpTerm}(p, q_i, j - i)` that
the recursion composes with the resolvent to obtain $`q_j`. -/
private def rightRemainderTerms (p : Symbol n V V d) (hp : p.IsParameterElliptic R) :
    (j k : ℕ) → WeakParameterSymbol n R V V d (d - ((j + k : ℕ) : ℝ))
  | j, k + 1 => inclusion (le_of_eq (by push_cast; ring)) le_rfl
      (-(ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
        (rightNormalizedResolventTerms p hp j) (k + 1))
  | j + 1, 0 => inclusion (le_of_eq (by simp)) le_rfl
      (∑ i : Fin (j + 1), inclusion (rightNormalizedResolventTerms_order_le j i) le_rfl
        ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
          (rightNormalizedResolventTerms p hp i) (j + 1 - i)))
  | 0, 0 => 0

/-- For $`j + k \ge 1`, the composition term of a symbol with coefficient $`1 - r p` with the value
$`q_j(r)` of a term of the formal right parametrix is $`r \sigma_{jk}(r)`. -/
private theorem coefficient_sharpTerm_rightNormalizedResolventTerms_eq_smul {μ : ℝ} {r : ℂ}
    (hr : r ∈ R) {a : Symbol n V V μ} (ha : a.coefficient = fun q ↦ 1 - r • p.coefficient q)
    {j k : ℕ} (hjk : j + k ≠ 0) (q : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm ((rightNormalizedResolventTerms p hp j).toSymbol hr) k).coefficient q =
      r • (rightRemainderTerms p hp j k).coefficient q r := by
  rcases k with _ | k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hjk)
    simp only [Symbol.coefficient_sharpTerm_zero, ha, coefficient_toSymbol,
      coefficient_rightNormalizedResolventTerms_succ, ← ContinuousLinearMap.comp_assoc,
      comp_coefficient_resolvent q hr, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
    simp [rightRemainderTerms, coefficient_sum, Fin.sum_univ_eq_sum_range (fun i ↦
      ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
        (rightNormalizedResolventTerms p hp i) (j + 1 - i)).coefficient q r)]
  · have hσ : (rightRemainderTerms p hp j (k + 1)).coefficient q r =
        -((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm
          (rightNormalizedResolventTerms p hp j) (k + 1)).coefficient q r := by
      simp [rightRemainderTerms]
    rw [hσ, coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left ha k.succ_ne_zero]
    simp [← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]

variable (p hp) in
/-- The sum $`B_n = \sum_{j < N} q_j` of the first {lean}`N` terms of the formal right parametrix of
$`1 - r p`, a weakly parameter-dependent symbol of frequency order $`0`. -/
def rightNormalizedResolventParametrix (N : ℕ) : WeakParameterSymbol n R V V d 0 :=
  ∑ j ∈ range N,
    inclusion (neg_nonpos.2 (Nat.cast_nonneg j)) le_rfl (rightNormalizedResolventTerms p hp j)

@[simp]
theorem rightNormalizedResolventParametrix_zero :
    rightNormalizedResolventParametrix p hp 0 = 0 := by
  simp [rightNormalizedResolventParametrix]

theorem rightNormalizedResolventParametrix_succ (N : ℕ) :
    rightNormalizedResolventParametrix p hp (N + 1) = rightNormalizedResolventParametrix p hp N +
      inclusion (neg_nonpos.2 (Nat.cast_nonneg N)) le_rfl
        (rightNormalizedResolventTerms p hp N) := by
  simp [rightNormalizedResolventParametrix, sum_range_succ]

@[simp]
theorem coefficient_rightNormalizedResolventParametrix (N : ℕ) :
    (rightNormalizedResolventParametrix p hp N).coefficient =
      ∑ j ∈ range N, (rightNormalizedResolventTerms p hp j).coefficient := by
  simp [rightNormalizedResolventParametrix, coefficient_sum]

/-- The truncated right parametrix with at least one term is the normalized resolvent
$`(1 - r p)^{-1}` up to a weakly parameter-dependent symbol of frequency order $`-1`. -/
theorem exists_coefficient_rightNormalizedResolventParametrix_eq_normalizedResolvent_add (N : ℕ) :
    ∃ e : WeakParameterSymbol n R V V d (-1),
      (rightNormalizedResolventParametrix p hp (N + 1)).coefficient =
        (normalizedResolvent p hp).coefficient + e.coefficient := by
  refine ⟨∑ j ∈ range N, inclusion (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]) le_rfl
    (rightNormalizedResolventTerms p hp (j + 1)), ?_⟩
  funext q r
  simp [sum_range_succ', add_comm, coefficient_sum]

/-- At a parameter $`r \in R`, the composition terms of a symbol {lean}`a` with the value of the
truncated right parametrix are the sums of those with the values of its terms. -/
theorem coefficient_sharpTerm_rightNormalizedResolventParametrix {μ : ℝ} {r : ℂ} (hr : r ∈ R)
    (a : Symbol n V V μ) (N k : ℕ) (q : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm ((rightNormalizedResolventParametrix p hp N).toSymbol hr) k).coefficient q =
      ∑ j ∈ range N,
        (a.sharpTerm ((rightNormalizedResolventTerms p hp j).toSymbol hr) k).coefficient q := by
  rw [Symbol.coefficient_sharpTerm_eq_sum_right (range N) (fun _ ↦ 1)
    (fun j ↦ (rightNormalizedResolventTerms p hp j).toSymbol hr)
    (funext fun q ↦ by simp) a k]
  simp

/-- *The truncated right parametrix of $`1 - r p`.* Let {lean}`p` be parameter-elliptic on
{lean}`R`, and $`N, K \ge 1`. There is a weakly parameter-dependent symbol $`\sigma` of frequency
order {lean}`d - min N K` such that at every parameter $`r \in R` the first {lean}`K` composition
terms of any symbol $`a` with coefficient $`1 - r p` with the value $`B_n(r)` of the sum
$`B_n = \sum_{j < N} q_j` of the first {lean}`N` terms of the formal right parametrix add up to the
identity plus $`r \sigma(r)`:

$`\sum_{k < K} \operatorname{sharpTerm}(a, B_n(r), k) = 1 + r \sigma(r)`. -/
theorem exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add {N K : ℕ}
    (hN : N ≠ 0) (hK : K ≠ 0) :
    ∃ σ : WeakParameterSymbol n R V V d (d - ((min N K : ℕ) : ℝ)),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (a.sharpTerm
              ((rightNormalizedResolventParametrix p hp N).toSymbol hr) k).coefficient q =
            ContinuousLinearMap.id ℂ V + r • σ.coefficient q r := by
  refine ⟨remainderTermSum (rightRemainderTerms p hp) N K, fun {μ} {r} hr {a} ha q ↦ ?_⟩
  simp_rw [coefficient_sharpTerm_rightNormalizedResolventParametrix hr]
  exact sum_range_sum_range_eq_id_add_smul hN hK _ q
    (fun L ↦ sum_coefficient_sharpTerm_rightNormalizedResolventTerms hr ha L q)
    fun j k hjk ↦ coefficient_sharpTerm_rightNormalizedResolventTerms_eq_smul hr ha hjk q

/-- *A right parametrix of $`1 - r p` in the weakly parametric calculus.* Let {lean}`p` be
parameter-elliptic on {lean}`R`, and let {lean}`b` be an asymptotic sum of the terms $`q_j` of the
formal right parametrix of $`1 - r p`, a weakly parameter-dependent symbol of frequency order $`0`
equal to the normalized resolvent $`(1 - r p)^{-1}` up to order $`-1`. For every $`K \ge 1` there
are weakly parameter-dependent symbols $`\rho` of frequency order $`-K` and $`\sigma` of frequency
order $`d - K` such that at every parameter $`r \in R` the first {lean}`K` composition terms of any
symbol $`a` with coefficient $`1 - r p` with $`b(r)` add up to

$`\sum_{k < K} \operatorname{sharpTerm}(a, b(r), k) = 1 + \rho(r) + r \sigma(r)`. -/
theorem exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_rightNormalizedResolventTerms
    {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (rightNormalizedResolventTerms p hp)) {K : ℕ} (hK : K ≠ 0) :
    ∃ (ρ : WeakParameterSymbol n R V V d (-(K : ℝ)))
      (σ : WeakParameterSymbol n R V V d (d - (K : ℝ))),
      ∀ {μ : ℝ} {r : ℂ} (hr : r ∈ R) {a : Symbol n V V μ},
        a.coefficient = (fun q ↦ 1 - r • p.coefficient q) →
        ∀ q : CoordinateSpace n × CoordinateSpace n,
          ∑ k ∈ range K, (a.sharpTerm (b.toSymbol hr) k).coefficient q =
            ContinuousLinearMap.id ℂ V + ρ.coefficient q r + r • σ.coefficient q r := by
  obtain ⟨c, hc⟩ := isAsymptoticSum_iff.1 hb K
  obtain ⟨σ, hσ⟩ := exists_sum_coefficient_sharpTerm_rightNormalizedResolventParametrix_eq_add
    (hp := hp) hK hK
  obtain ⟨σ', hσ'⟩ := exists_sum_add_eq_id_add_add_smul c σ fun k ↦
    inclusion (by linarith [Nat.cast_nonneg (α := ℝ) k]) le_rfl
      ((ofSymbol p : WeakParameterSymbol n R V V d d).sharpTerm c k)
  refine ⟨c, σ', fun {μ} {r} hr {a} ha q ↦ ?_⟩
  have hbc : (b.toSymbol hr).coefficient =
      ((rightNormalizedResolventParametrix p hp K).toSymbol hr).coefficient +
        (c.toSymbol hr).coefficient := by
    funext q
    simp [← hc]
  simp_rw [Symbol.coefficient_sharpTerm_eq_add_right hbc, Pi.add_apply]
  exact hσ' q (hσ hr ha q) (by
    simpa using sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul_left c hr ha hK q)

end Truncated

end WeakParameterSymbol

end TauCeti
