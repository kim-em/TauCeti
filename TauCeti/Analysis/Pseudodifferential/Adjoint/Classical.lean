/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Expansion
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.FormalAdjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The adjoint of a classical symbol

Let $`a` be a classical symbol of order $`m` with values in operators between complex Hilbert
spaces, $`a \sim \sum_j a_{m-j}` with homogeneous terms $`a_{m-j}`, and suppose that $`a` vanishes
for positions outside a compact set. Its adjoint symbol $`a^*` ({name}`TauCeti.Symbol.adjoint`),
whose quantization is the formal adjoint of the quantization of $`a`, has the asymptotic expansion
$`a^* \sim \sum_k \frac{(-i)^k}{k!} \sum_{|w| = k} (\partial_x^w \partial_\xi^w a)^\dagger`
({name}`TauCeti.Symbol.adjoint_eq_sum_adjointTerm_add_adjointRemainder`). This file shows that
$`a^*` is again a classical symbol of order $`m`, and computes its homogeneous terms. Expanding each
term of the adjoint expansion into the homogeneous terms of $`a`, the term of degree $`m - j` of
$`a^*` is

$`(a^*)_{m-j} = \sum_{k \le j} \frac{(-i)^k}{k!} \sum_{|w| = k} (\partial_x^w \partial_\xi^w a_{m-j+k})^\dagger`.

In particular the principal symbol of $`a^*` is the pointwise adjoint $`a_m^\dagger` of the
principal symbol of $`a`, so $`a^*` is elliptic exactly when $`a` is, and its next term is

$`(a^*)_{m-1} = a_{m-1}^\dagger - i \sum_j (\partial_{x_j} \partial_{\xi_j} a_m)^\dagger`.

The second summand cannot be dropped: in one dimension, for $`a(x, \xi) = \varphi(x) \xi` with
$`\varphi` compactly supported and $`\psi = \operatorname{conj} \circ \varphi`,
$`a^* = \psi(x) \xi - i \psi'(x)`, which is the symbol of $`u \mapsto D(\psi u)` for
$`D = -i \partial`.

## Main declarations

The homogeneous symbols $`\operatorname{adjointTerm}(k, a)` and the formal adjoint
{name}`TauCeti.ClassicalSymbol.adjointTerms` of an expansion are set up in
{module}`TauCeti.Analysis.Pseudodifferential.Symbol.FormalAdjoint`.

* {forward}`TauCeti.ClassicalSymbol.adjointTerm` of $`a` and $`k`: the term of order $`m - k` of the
  adjoint expansion of a classical symbol $`a`, again classical, with full symbol
  {name}`TauCeti.Symbol.adjointTerm` ({forward}`TauCeti.ClassicalSymbol.toSymbol_adjointTerm`).
* {forward}`TauCeti.ClassicalSymbol.exists_remainder_adjointTerms_of_isAsymptoticSum`: a symbol that
  is an asymptotic sum of the terms $`\operatorname{adjointTerm}(a, k)` has remainders of order
  $`m - N` after the first $`N` homogeneous terms
  $`\operatorname{adjointTerms}(\operatorname{term}(a))`.
* {forward}`TauCeti.ClassicalSymbol.adjoint`: *the adjoint of a classical symbol is classical*, with
  full symbol the adjoint symbol ({forward}`TauCeti.ClassicalSymbol.toSymbol_adjoint`) and
  homogeneous terms $`\operatorname{adjointTerms}(\operatorname{term}(a))`
  ({forward}`TauCeti.ClassicalSymbol.term_adjoint`).
* {forward}`TauCeti.ClassicalSymbol.principal_adjoint`: the principal symbol of $`a^*` is
  $`a_m^\dagger`.
* {forward}`TauCeti.ClassicalSymbol.coefficient_term_one_adjoint`: the term of degree $`m - 1` of
  $`a^*`.
* {forward}`TauCeti.ClassicalSymbol.isElliptic_adjoint_iff`: $`a^*` is elliptic exactly when $`a`
  is.
* {forward}`TauCeti.ClassicalSymbol.exists_inclusion_eq_adjoint_sub_pointwiseAdjoint`:
  $`a^* - a^\dagger` is a classical symbol of order $`m - 1` with principal symbol
  $`-i \sum_j (\partial_{x_j} \partial_{\xi_j} a_m)^\dagger`, where $`a^\dagger` is the pointwise
  adjoint {name}`TauCeti.ClassicalSymbol.pointwiseAdjoint`.
* {forward}`TauCeti.ClassicalSymbol.eq_adjoint_of_forall_integral_inner_eq`: if the quantization of
  $`b` is the formal adjoint of that of $`a` on compactly supported Schwartz functions, then
  $`b = a^*`, and
  {forward}`TauCeti.ClassicalSymbol.adjoint_principal_eq_of_forall_integral_inner_eq`: the principal
  symbol of $`b` is $`a_m^\dagger`. For $`b = a`, a formally self-adjoint quantization has
  $`a^* = a` and a pointwise self-adjoint principal symbol.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (2.3).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.7 and
  Definition 18.1.5.
-/

public section

noncomputable section

open Finset
open scoped SchwartzMap

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

open ContinuousLinearMap (adjointRealCLM adjointRealCLM_apply)

namespace ClassicalSymbol

open HomogeneousSymbol

/-! ### The terms of the adjoint expansion of a classical symbol -/

section AdjointTerm

/-- The remainder of the term {lean}`adjointTerm a k` of the adjoint expansion of a classical symbol
after {lean}`N` homogeneous terms has order $`m - k - N`. -/
private theorem exists_remainder_adjointTerm (χ : FrequencyCutoff (CoordinateSpace n)) (k : ℕ) :
    ∀ {m : ℝ} (a : ClassicalSymbol n V W m) (N : ℕ), ∃ r : Symbol n W V (m - k - N), ∀ p,
      r.coefficient p = (a.toSymbol.adjointTerm k).coefficient p -
        ∑ j ∈ range N, χ p.2 • (adjointTerm k (a.term j)).coefficient p := by
  induction k with
  | zero =>
    -- The pointwise adjoint of the remainder of `a`.
    intro m a N
    refine ⟨Symbol.inclusion (le_of_eq (by simp)) ((a.remainder χ N).map adjointRealCLM),
      fun p ↦ ?_⟩
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_map, coefficient_remainder,
      map_sub, map_sum, map_smul, adjointRealCLM_apply, Symbol.coefficient_adjointTerm_zero,
      coefficient_adjointTerm_zero]
  | succ k ih =>
    -- The recursion of the terms, applied to the remainders of `∂_{xⱼ} ∂_{ξⱼ} a`.
    intro m a N
    choose r hr using fun l : Fin n ↦ ih (spatialDeriv l (frequencyDeriv l a)) N
    refine ⟨Symbol.inclusion (le_of_eq (by push_cast; ring))
      ((-Complex.I / (k + 1)) • ∑ l, r l), fun p ↦ ?_⟩
    simp only [Symbol.coefficient_inclusion, Symbol.coefficient_smul, Symbol.coefficient_sum,
      Pi.smul_apply, Finset.sum_apply, hr, toSymbol_spatialDeriv, toSymbol_frequencyDeriv,
      term_spatialDeriv, term_frequencyDeriv, spatialDeriv_castDegree, adjointTerm_castDegree,
      coefficient_castDegree, Symbol.coefficient_adjointTerm_succ, adjointTerm_succ,
      HomogeneousSymbol.coefficient_smul, HomogeneousSymbol.coefficient_sum, Finset.sum_sub_distrib,
      smul_sub, Finset.smul_sum]
    rw [Finset.sum_comm (s := range N)]
    simp only [smul_comm (χ p.2)]

variable {m : ℝ}

/-- The term $`\frac{(-i)^k}{k!} \sum_{|w| = k} (\partial_x^w \partial_\xi^w a)^\dagger` of order
$`m - k` of the adjoint expansion of a classical symbol {lean}`a` of order {lean}`m`, as a classical
symbol: its full symbol is {name}`TauCeti.Symbol.adjointTerm`
({forward}`TauCeti.ClassicalSymbol.toSymbol_adjointTerm`) and its homogeneous terms are the terms
$`\operatorname{adjointTerm}(k, a_{m-j})` of the homogeneous terms of {lean}`a`
({forward}`TauCeti.ClassicalSymbol.term_adjointTerm`). -/
def adjointTerm (a : ClassicalSymbol n V W m) (k : ℕ) : ClassicalSymbol n W V (m - k) where
  toSymbol := a.toSymbol.adjointTerm k
  term j := (HomogeneousSymbol.adjointTerm k (a.term j)).castDegree (by ring)
  exists_remainder' := ⟨default, fun N ↦ by simpa using exists_remainder_adjointTerm default k a N⟩

variable (a : ClassicalSymbol n V W m)

@[simp]
theorem toSymbol_adjointTerm (k : ℕ) : (a.adjointTerm k).toSymbol = a.toSymbol.adjointTerm k :=
  (rfl)

@[simp]
theorem term_adjointTerm (k j : ℕ) :
    (a.adjointTerm k).term j =
      (HomogeneousSymbol.adjointTerm k (a.term j)).castDegree (by ring) :=
  (rfl)

end AdjointTerm

/-! ### The adjoint of a classical symbol -/

section Adjoint

variable {m : ℝ}

/-- *Classical remainders of the adjoint expansion.* If a symbol {lean}`c` of order {lean}`m` is an
asymptotic sum $`c \sim \sum_k \operatorname{adjointTerm}(a, k)` of the terms of the adjoint
expansion of a classical symbol {lean}`a`, then its remainder after the first {lean}`N` homogeneous
terms {lean}`adjointTerms a.term` has order $`m - N`: it is the remainder of the asymptotic sum
after {lean}`N` terms, plus the remainder after $`N - k` homogeneous terms of each term
$`\operatorname{adjointTerm}(a, k)`, $`k < N`. -/
theorem exists_remainder_adjointTerms_of_isAsymptoticSum (a : ClassicalSymbol n V W m)
    {c : Symbol n W V m}
    (hc : (Symbol.inclusion (by simp) c : Symbol n W V (m - ((0 : ℕ) : ℝ))).IsAsymptoticSum
      a.toSymbol.adjointTerm)
    (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    ∃ r : Symbol n W V (m - N), ∀ p, r.coefficient p =
      c.coefficient p - ∑ j ∈ range N, χ p.2 • (adjointTerms a.term j).coefficient p := by
  obtain ⟨r, hr⟩ := exists_remainder_of_isAsymptoticSum (fun k ↦ a.adjointTerm k) hc χ N
  exact ⟨r, fun p ↦ by simp [hr p, coefficient_adjointTerms]⟩

/-- *The adjoint of a classical symbol is classical.* For a classical symbol {lean}`a` of order
{lean}`m` between complex Hilbert spaces, with compact spatial support, the adjoint symbol $`a^*`,
whose quantization is the formal adjoint of the quantization of {lean}`a`, is a classical symbol of
order {lean}`m`. Its homogeneous terms are the formal adjoint {lean}`adjointTerms a.term` of the
expansion of {lean}`a`: the term of degree $`m - j` is
$`\sum_{k \le j} \frac{(-i)^k}{k!} \sum_{|w| = k} (\partial_x^w \partial_\xi^w a_{m-j+k})^\dagger`.
-/
def adjoint (a : ClassicalSymbol n V W m) (ha : a.toSymbol.HasCompactSpatialSupport) :
    ClassicalSymbol n W V m where
  toSymbol := a.toSymbol.adjoint ha
  term := adjointTerms a.term
  exists_remainder' := ⟨default,
    exists_remainder_adjointTerms_of_isAsymptoticSum a (Symbol.isAsymptoticSum_adjoint ha) default⟩

variable (a : ClassicalSymbol n V W m) (ha : a.toSymbol.HasCompactSpatialSupport)

@[simp]
theorem toSymbol_adjoint : (a.adjoint ha).toSymbol = a.toSymbol.adjoint ha :=
  (rfl)

@[simp]
theorem term_adjoint (j : ℕ) : (a.adjoint ha).term j = adjointTerms a.term j :=
  (rfl)

/-- *The principal symbol of the adjoint* is the pointwise adjoint $`a_m^\dagger` of the principal
symbol. -/
@[simp]
theorem principal_adjoint : (a.adjoint ha).principal = a.principal.adjoint := by
  ext1
  funext z
  simp

/-- The term of degree $`m - 1` of the adjoint symbol is
$`a_{m-1}^\dagger - i \sum_j (\partial_{x_j} \partial_{\xi_j} a_m)^\dagger`. -/
theorem coefficient_term_one_adjoint (z : CoordinateSpace n × CoordinateSpace n) :
    ((a.adjoint ha).term 1).coefficient z =
      ContinuousLinearMap.adjoint ((a.term 1).coefficient z) -
        Complex.I • ∑ j, ContinuousLinearMap.adjoint
          (((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
            (EuclideanSpace.single j 1)).coefficient z) := by
  rw [term_adjoint, coefficient_adjointTerms_one, principal_def]
  simp

/-- *The adjoint of an elliptic symbol is elliptic*, and conversely: the principal symbol of
$`a^*` is invertible exactly where that of {lean}`a` is. -/
@[simp]
theorem isElliptic_adjoint_iff : (a.adjoint ha).IsElliptic ↔ a.IsElliptic := by
  rw [isElliptic_def, isElliptic_def, principal_adjoint, HomogeneousSymbol.isElliptic_adjoint_iff]

/-- *The adjoint up to order $`m - 1`.* The adjoint symbol $`a^*` differs from the pointwise adjoint
$`a^\dagger` by a classical symbol of order $`m - 1`, whose principal symbol is
$`-i \sum_j (\partial_{x_j} \partial_{\xi_j} a_m)^\dagger`. -/
theorem exists_inclusion_eq_adjoint_sub_pointwiseAdjoint :
    ∃ c : ClassicalSymbol n W V (m - 1),
      inclusion 1 (by simp) c = a.adjoint ha - a.pointwiseAdjoint ∧
      ∀ z, c.principal.coefficient z =
        -Complex.I • ∑ j, ContinuousLinearMap.adjoint
          (((a.principal.frequencyDeriv (EuclideanSpace.single j 1)).spatialDeriv
            (EuclideanSpace.single j 1)).coefficient z) := by
  have h0 : (a.adjoint ha - a.pointwiseAdjoint).principal = 0 := by
    simp [principal_sub]
  obtain ⟨c, hc⟩ := (principal_eq_zero_iff_exists_inclusion _).1 h0
  refine ⟨c, hc, fun z => ?_⟩
  rw [coefficient_principal_of_inclusion_eq hc, term_sub, HomogeneousSymbol.coefficient_sub,
    Pi.sub_apply, coefficient_term_one_adjoint, term_pointwiseAdjoint, coefficient_adjoint,
    neg_smul]
  abel

end Adjoint

/-! ### Uniqueness of the adjoint -/

section FormalAdjoint

variable {m : ℝ} (a : ClassicalSymbol n V W m) (ha : a.toSymbol.HasCompactSpatialSupport)

/-- *Uniqueness of the adjoint.* Let {lean}`a` be a classical symbol with compact spatial support.
If the quantization of a classical symbol {lean}`b` is the formal adjoint of that of {lean}`a` on
compactly supported Schwartz functions,
$`\int \langle \operatorname{Op}(a) u, v \rangle = \int \langle u, \operatorname{Op}(b) v \rangle`,
then {lean}`b` is the adjoint symbol $`a^*`. For $`b = a` this says that a formally self-adjoint
quantization has $`a^* = a`. -/
theorem eq_adjoint_of_forall_integral_inner_eq {b : ClassicalSymbol n W V m}
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeSchwartzValue a.toSymbol.coefficient u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeSchwartzValue b.toSymbol.coefficient v x)) :
    b = a.adjoint ha := by
  ext1
  rw [toSymbol_adjoint]
  exact Symbol.ext (Symbol.coefficient_eq_adjoint_of_forall_integral_inner_eq ha h)

include ha in
/-- *The principal symbol of a formal adjoint.* Let {lean}`a` be a classical symbol with compact
spatial support. If the quantization of a classical symbol {lean}`b` is the formal adjoint of that
of {lean}`a` on compactly supported Schwartz functions, then the principal symbol of {lean}`b` is
the pointwise adjoint $`a_m(x, \xi)^\dagger` of that of {lean}`a`. For $`b = a`: the principal
symbol of a formally self-adjoint quantization is a self-adjoint operator at every position and
frequency. -/
theorem adjoint_principal_eq_of_forall_integral_inner_eq {b : ClassicalSymbol n W V m}
    (h : ∀ (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)), HasCompactSupport u →
      HasCompactSupport v →
        ∫ x, inner ℂ (quantizeSchwartzValue a.toSymbol.coefficient u x) (v x) =
          ∫ x, inner ℂ (u x) (quantizeSchwartzValue b.toSymbol.coefficient v x)) :
    a.principal.adjoint = b.principal := by
  rw [← principal_adjoint a ha, eq_adjoint_of_forall_integral_inner_eq a ha h]

end FormalAdjoint

end ClassicalSymbol

end TauCeti
