/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Specification
public import Mathlib.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# Positive homogeneous Markov specifications on $`\mathbb{Z}`

A specification $`\gamma` on the full shift $`\mathbb{Z} \to E` over a finite state space $`E` is
*positive homogeneous Markov* with determining function $`g : E \to E \to E \to \mathbb{R}` if
$`g > 0` and every single-site kernel is
$`\gamma_{\{i\}}(\sigma_i = y \mid \omega) = g(\omega_{i-1}, y, \omega_{i+1})` (Georgii, Definition
(3.1)). Georgii's Theorem (3.5) identifies the Gibbs measure of such a specification with a
stationary Markov chain whose transition matrix is built from $`g`, a reference state $`a` and a
positive eigenpair $`(q, r)` of $`Q(x, y) = g(a, x, y) / g(a, a, y)`:
$`P(x, y) = Q(x, y) r(y) / (q r(x))` (Georgii, (3.7)), {forward}`TauCeti.transitionOfDetermining`
applied to $`g`, $`a`, $`q` and $`r`.

This file contains the definitions, Georgii's Comment (3.2) and the algebra of (3.7), using the
general single-site uniqueness results of {module}`TauCeti.Probability.Gibbs.Specification`:

* a positive homogeneous Markov specification is determined by its determining function. More
  generally, over a finite spin space and a countable set of sites, a specification on the full
  shift is determined by its single-site kernels once these give positive mass to every spin:
  $`\gamma_{\Lambda} (\cdot | \omega)` is carried by the finitely many configurations $`x` that
  agree with $`\omega` off $`\Lambda`, and consistency gives
  $`\gamma_\Lambda(\{x\} \mid \omega) = \gamma_{\{i\}}(\sigma_i = x_i \mid x)\, \gamma_\Lambda(\sigma = x \text{ off } i \mid \omega)`
  for $`i \in \Lambda`; the ratio of two solutions of these equations does not change when one spin
  of $`x` is changed, so it is constant, and equal to $`1`;
* for positive $`g`, $`q` and $`r` the matrix $`P` has positive entries, and when $`Q r = q r` it is
  stochastic;
* conversely, a matrix $`P` equals (3.7) applied to the function
  $`g(x, y, z) = P(x, y) P(y, z) / P^2(x, z)` of Georgii (3.11), with
  $`q = 1 / P(a, a)` and $`r = P(a, \cdot)`, whenever the row of $`a` in
  $`P` and in $`P^2` has no zero entry; in particular for every matrix with positive entries. This
  identity uses $`q` and $`r` taken from $`P` and needs no stochasticity.

## Main definitions

* {forward}`TauCeti.IsPositiveHomogeneousMarkov` applied to $`\gamma` and $`g`: $`\gamma` is
  positive homogeneous Markov with determining function $`g`.
* {forward}`TauCeti.transitionOfDetermining` applied to $`g`, $`a`, $`q` and $`r`: the matrix
  $`Q(x, y) r(y) / (q r(x))` of (3.7).

## Main results

* {forward}`TauCeti.eq_of_isPositiveHomogeneousMarkov`: a positive homogeneous Markov specification
  is determined by its determining function (Georgii, Comment (3.2)).
* {forward}`TauCeti.transitionOfDetermining_pos`,
  {forward}`TauCeti.sum_transitionOfDetermining_apply_eq_one`: positivity and row normalization of
  the matrix of (3.7).
* {forward}`Matrix.transitionOfDetermining_eq_of_ne_zero`,
  {forward}`Matrix.transitionOfDetermining_eq`: the identity expressing $`P` by (3.7) using its
  function (3.11) and $`q`, $`r` taken from $`P`.

## References

* H.-O. Georgii, _Gibbs Measures and Phase Transitions_, 2nd edition, de Gruyter, 2011,
  Chapter 3, Definition (3.1), Comment (3.2), Theorem (3.5), (3.7) and (3.11), pp. 44–47, and
  the proof of Theorem (3.5), stage 2), pp. 47–48.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix

namespace TauCeti

variable {E : Type*}

section Specification

variable [TopologicalSpace E] [MeasurableSpace E]

/-- A specification {lean}`γ` on the full shift $`\mathbb{Z} \to E` is *positive homogeneous Markov*
with determining function {lean}`g` if {lean}`g` is positive and every single-site kernel is
$`\gamma_{\{i\}}(\sigma_i = y \mid \omega) = g(\omega_{i-1}, y, \omega_{i+1})` (Georgii, Definition
(3.1)). -/
def IsPositiveHomogeneousMarkov (γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E))
    (g : E → E → E → ℝ) : Prop :=
  (∀ x y z, 0 < g x y z) ∧ ∀ (i : ℤ) (y : E) (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)),
    γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1)))

/-- The definition of a positive homogeneous Markov specification, unfolded. -/
theorem isPositiveHomogeneousMarkov_iff {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)}
    {g : E → E → E → ℝ} :
    IsPositiveHomogeneousMarkov γ g ↔ (∀ x y z, 0 < g x y z) ∧
      ∀ (i : ℤ) (y : E) (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)),
        γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1))) :=
  Iff.rfl

/-- The determining function of a positive homogeneous Markov specification is positive. -/
theorem IsPositiveHomogeneousMarkov.pos
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (h : IsPositiveHomogeneousMarkov γ g) (x y z : E) : 0 < g x y z :=
  h.1 x y z

/-- The single-site kernels of a positive homogeneous Markov specification:
$`\gamma_{\{i\}}(\sigma_i = y \mid \omega) = g(\omega_{i-1}, y, \omega_{i+1})`. -/
theorem IsPositiveHomogeneousMarkov.kernel_singleton_apply
    {γ : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (h : IsPositiveHomogeneousMarkov γ g) (i : ℤ) (y : E)
    (ω : (⊤ : Subshift (Multiplicative ℤ) ℤ E)) :
    γ.kernel {i} ω {σ | σ.val i = y} = ENNReal.ofReal (g (ω.val (i - 1)) y (ω.val (i + 1))) :=
  h.2 i y ω

/-- *A positive homogeneous Markov specification is determined by its determining function*
(Georgii, Comment (3.2)): two positive homogeneous Markov specifications with the same
determining function {lean}`g` are equal. -/
theorem eq_of_isPositiveHomogeneousMarkov [Finite E] [DiscreteMeasurableSpace E]
    {γ γ' : Specification (⊤ : Subshift (Multiplicative ℤ) ℤ E)} {g : E → E → E → ℝ}
    (hγ : IsPositiveHomogeneousMarkov γ g) (hγ' : IsPositiveHomogeneousMarkov γ' g) :
    γ = γ' := by
  have := Fintype.ofFinite E
  refine Specification.eq_of_kernel_singleton_eq (fun i ↦ ?_) fun i ω s ↦ ?_
  · ext1 ω
    rw [γ.kernel_singleton_eq_sum i ω, γ'.kernel_singleton_eq_sum i ω]
    simp only [hγ.kernel_singleton_apply, hγ'.kernel_singleton_apply]
  · rw [hγ.kernel_singleton_apply]
    exact (ENNReal.ofReal_pos.2 (hγ.pos _ _ _)).ne'

end Specification

section Transition

variable {K : Type*} [Field K]

/-- The transition matrix $`P(x, y) = Q(x, y) r(y) / (q r(x))` of Georgii (3.7), with
$`Q(x, y) = g(a, x, y) / g(a, a, y)`, built from a determining function {lean}`g`, a reference state
{lean}`a`, a number {lean}`q` and a vector {lean}`r`. -/
def transitionOfDetermining (g : E → E → E → K) (a : E) (q : K) (r : E → K) : Matrix E E K :=
  Matrix.of fun x y ↦ g a x y / g a a y * r y / (q * r x)

/-- The entries of the transition matrix of (3.7). -/
@[simp]
theorem transitionOfDetermining_apply (g : E → E → E → K) (a : E) (q : K) (r : E → K) (x y : E) :
    transitionOfDetermining g a q r x y = g a x y / g a a y * r y / (q * r x) := by
  rw [transitionOfDetermining, Matrix.of_apply]

/-- The transition matrix of (3.7) has positive entries when $`g(a, \cdot, \cdot)`, {lean}`q` and
{lean}`r` are positive. -/
theorem transitionOfDetermining_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g : E → E → E → K} {a : E} (hg : ∀ x y, 0 < g a x y) {q : K} (hq : 0 < q) {r : E → K}
    (hr : ∀ x, 0 < r x) (x y : E) : 0 < transitionOfDetermining g a q r x y := by
  rw [transitionOfDetermining_apply]
  have := hg x y; have := hg a y; have := hr x; have := hr y
  positivity

/-- For an eigenpair $`Q r = q r` of $`Q(x, y) = g(a, x, y) / g(a, a, y)` with $`q \ne 0` and
{lean}`r` without zero entries, each row of the matrix of (3.7) sums to $`1`. -/
theorem sum_transitionOfDetermining_apply_eq_one [Fintype E] {g : E → E → E → K} {a : E} {q : K}
    (hq : q ≠ 0) {r : E → K} (hr : ∀ x, r x ≠ 0)
    (hQ : (Matrix.of fun x y ↦ g a x y / g a a y) *ᵥ r = q • r) (x : E) :
    ∑ y, transitionOfDetermining g a q r x y = 1 := by
  have hx := congrFun hQ x
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hx
  simp only [transitionOfDetermining_apply, div_eq_mul_inv _ (q * r x), ← Finset.sum_mul]
  rw [hx]
  exact mul_inv_cancel₀ (mul_ne_zero hq (hr x))

/-- *The matrix identity (3.7) with parameters taken from {lean}`P`.* Let {lean}`P` be a matrix over
a field whose row of the reference state {lean}`a` has no zero entry, in {lean}`P` and in $`P^2`.
Then (3.7) applied to the function $`g(x, y, z) = P(x, y) P(y, z) / P^2(x, z)` of Georgii (3.11),
with $`q = 1 / P(a, a)` and $`r = P(a, \cdot)`, returns {lean}`P`. -/
theorem _root_.Matrix.transitionOfDetermining_eq_of_ne_zero [Fintype E] (P : Matrix E E K) {a : E}
    (hP : ∀ y, P a y ≠ 0) (hP₂ : ∀ y, (P * P) a y ≠ 0) :
    transitionOfDetermining (fun x y z ↦ P x y * P y z / (P * P) x z) a (P a a)⁻¹ (P a) = P := by
  ext x y
  rw [transitionOfDetermining_apply]
  field_simp [hP a, hP x, hP y, hP₂ y]

/-- *The matrix identity (3.7) for positive matrices* (Georgii, proof of Theorem (3.5), stage 2)):
for a matrix {lean}`P` with positive entries over an ordered field, such as $`\mathbb{R}`, and any
reference state {lean}`a`, (3.7) applied to the function $`g(x, y, z) = P(x, y) P(y, z) / P^2(x, z)`
of (3.11), with $`q = 1 / P(a, a)` and $`r = P(a, \cdot)`, returns {lean}`P`. -/
theorem _root_.Matrix.transitionOfDetermining_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype E] (P : Matrix E E K) (hP : ∀ x y, 0 < P x y) (a : E) :
    transitionOfDetermining (fun x y z ↦ P x y * P y z / (P * P) x z) a (P a a)⁻¹ (P a) = P :=
  P.transitionOfDetermining_eq_of_ne_zero (fun y ↦ (hP a y).ne') fun y ↦ by
    rw [Matrix.mul_apply]
    exact (Finset.sum_pos (fun z _ ↦ mul_pos (hP a z) (hP z y)) ⟨a, Finset.mem_univ a⟩).ne'

end Transition

end TauCeti
