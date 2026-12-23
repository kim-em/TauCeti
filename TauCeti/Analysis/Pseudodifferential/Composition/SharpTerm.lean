/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Comp
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal terms of symbol composition

Let $`a` and $`b` be symbols of orders $`m'` and $`m` with composable operator values. Summing over
words $`w = [j_1, \ldots, j_k]` of coordinate indices absorbs the multinomial coefficients, so the
term of order $`m' + m - k` in their formal composition is

$`\operatorname{sharpTerm}(a, b, k) = \frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w b`

({forward}`TauCeti.Symbol.coefficient_sharpTerm`). It is defined for arbitrary symbols $`a`, $`b` by
the recursion
$`\operatorname{sharpTerm}(a, b, k + 1) = \frac{-i}{k + 1} \sum_j \operatorname{sharpTerm}(\partial_{\xi_j} a, \partial_{x_j} b, k)`,
starting from the pointwise composition $`\operatorname{sharpTerm}(a, b, 0) = a \circ b`, and it
satisfies the Leibniz rules in the position and the frequency.

When $`W` and $`U` are complete and $`b` has compact spatial support,
{module -checked}`TauCeti.Analysis.Pseudodifferential.Composition.Expansion` identifies the analytic
composition symbol as an asymptotic sum of these formal terms
({name (scope := "TauCeti.Analysis.Pseudodifferential.Composition.Expansion")}`TauCeti.Symbol.isAsymptoticSum_sharp`).

## Main results

* {forward}`TauCeti.Symbol.sharpTerm`: the formal composition terms, with their closed form
  {forward}`TauCeti.Symbol.coefficient_sharpTerm`, the first correction term
  {forward}`TauCeti.Symbol.coefficient_sharpTerm_one`
  ($`-i \sum_j \partial_{\xi_j} a \circ \partial_{x_j} b`) and the Leibniz rules
  {forward}`TauCeti.Symbol.spatialDeriv_sharpTerm` and
  {forward}`TauCeti.Symbol.coefficient_frequencyDeriv_sharpTerm`. Their coefficients depend only on
  the coefficient functions of the two symbols
  ({forward}`TauCeti.Symbol.coefficient_sharpTerm_congr`) and are linear in each factor, even for
  combinations of symbols of different orders
  ({forward}`TauCeti.Symbol.coefficient_sharpTerm_eq_sum_left` and its companions). At $`(x, \xi)`
  the left factor enters through frequency derivatives of the slice $`a(x, \cdot)` at $`\xi`, and
  the right factor through position derivatives of the germ of $`b(\cdot, \xi)` at $`x`
  ({forward}`TauCeti.Symbol.coefficient_sharpTerm_congr_left`,
  {forward}`TauCeti.Symbol.coefficient_sharpTerm_congr_of_eventually`). Multiplication of the left
  factor by a spatial cutoff localizes each term
  ({forward}`TauCeti.Symbol.coefficient_sharpTerm_of_eq_smul_of_eventuallyEq`). The terms of
  positive index vanish at $`(x, \xi)` when $`a(x, \cdot)` is constant near $`\xi` or
  $`b(\cdot, \xi)` is constant near $`x`
  ({forward}`TauCeti.Symbol.coefficient_sharpTerm_eq_zero_of_eventuallyEq`). For a constant symbol
  only the pointwise composition survives ({forward}`TauCeti.Symbol.const_sharpTerm_succ`,
  {forward}`TauCeti.Symbol.sharpTerm_const_succ`), and on the right this holds for every symbol that
  does not depend on the position
  ({forward}`TauCeti.Symbol.sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero`). For a multiplication
  symbol $`\Psi` on the right the terms are
  $`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w \Psi`
  ({forward}`TauCeti.Symbol.coefficient_sharpTerm_ofSpatial`).
* {forward}`TauCeti.Symbol.sharpTerm_eq_zero_of_mixedDeriv_nil_eq_zero`: if all frequency
  derivatives of $`a` of order $`N` vanish, then $`\operatorname{sharpTerm}(a, b, k) = 0` for every
  $`k \ge N`.
* {forward}`TauCeti.Symbol.IsUniform.sharpTerm`: if the estimates for both symbols are uniform in
  the position, then each formal term also satisfies uniform estimates.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.8.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (2.5)–(2.7).
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m m' : ℝ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The formal composition term of order $`m' + m - k` for symbols $`a` and $`b`. Its coefficient is
$`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w b`
({forward}`coefficient_sharpTerm`). The recursion starts with the pointwise composition
$`\operatorname{sharpTerm}(a, b, 0) = a \circ b` and differentiates $`a` in frequency and $`b` in
position at each step. See
{name (scope := "TauCeti.Analysis.Pseudodifferential.Composition.Expansion")}`TauCeti.Symbol.isAsymptoticSum_sharp`
in {module -checked}`TauCeti.Analysis.Pseudodifferential.Composition.Expansion` for the analytic
identification. -/
def sharpTerm : {m m' : ℝ} → Symbol n W U m' → Symbol n V W m → (k : ℕ) →
    Symbol n V U (m' + m - k)
  | _, _, a, b, 0 => inclusion (by simp) (a.comp b)
  | _, _, a, b, k + 1 => inclusion (by push_cast; linarith)
      ((-Complex.I / (k + 1)) • ∑ j, sharpTerm (frequencyDeriv j a) (spatialDeriv j b) k)

theorem sharpTerm_zero (a : Symbol n W U m') (b : Symbol n V W m) :
    a.sharpTerm b 0 = inclusion (by simp) (a.comp b) := by
  rw [sharpTerm]

theorem sharpTerm_succ (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ) :
    a.sharpTerm b (k + 1) = inclusion (by push_cast; linarith)
      ((-Complex.I / (k + 1)) • ∑ j, (frequencyDeriv j a).sharpTerm (spatialDeriv j b) k) := by
  rw [sharpTerm]

@[simp]
theorem coefficient_sharpTerm_zero (a : Symbol n W U m') (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b 0).coefficient p = (a.coefficient p).comp (b.coefficient p) := by
  rw [sharpTerm_zero, coefficient_inclusion, coefficient_comp]

theorem coefficient_sharpTerm_succ (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b (k + 1)).coefficient p = (-Complex.I / (k + 1)) •
      ∑ j, ((frequencyDeriv j a).sharpTerm (spatialDeriv j b) k).coefficient p := by
  simp [sharpTerm_succ]

/-- The first formal correction has coefficient
$`-i \sum_j \partial_{\xi_j} a \circ \partial_{x_j} b`. -/
theorem coefficient_sharpTerm_one (a : Symbol n W U m') (b : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (a.sharpTerm b 1).coefficient p = (-Complex.I) •
      ∑ j, ((frequencyDeriv j a).coefficient p).comp ((spatialDeriv j b).coefficient p) := by
  simp [coefficient_sharpTerm_succ]

/-- *The coefficients of the formal composition terms* are
$`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w b`, the sum running over the
words $`w` of coordinate indices of length {lean}`k`. Grouping the words by the multi-index they
determine gives the familiar form
$`\sum_{|\alpha| = k} \frac{1}{\alpha!} \partial_\xi^\alpha a \cdot D_x^\alpha b` with
$`D_x = -i \partial_x`. -/
theorem coefficient_sharpTerm (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ)
    (x ξ : CoordinateSpace n) :
    (a.sharpTerm b k).coefficient (x, ξ) = ((-Complex.I) ^ k / k.factorial) •
      ∑ w : Fin k → Fin n, (mixedDeriv [] (List.ofFn w) a.coefficient x ξ).comp
        (mixedDeriv (List.ofFn w) [] b.coefficient x ξ) := by
  induction k generalizing m m' with
  | zero => simp
  | succ k ih =>
    rw [coefficient_sharpTerm_succ, ← (Fin.snocEquiv fun _ ↦ Fin n).sum_comp,
      Fintype.sum_prod_type]
    simp only [ih, mixedDeriv_frequencyDeriv, mixedDeriv_spatialDeriv, Finset.smul_sum, smul_smul,
      Fin.snocEquiv_apply, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last,
      List.concat_eq_append]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- Every formal term vanishes at a point near which {lean}`a` vanishes, since its coefficient
uses only frequency derivatives of {lean}`a` there. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_left {a : Symbol n W U m'}
    {x ξ : CoordinateSpace n} (ha : a.coefficient =ᶠ[𝓝 (x, ξ)] 0) (b : Symbol n V W m) (k : ℕ) :
    (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [ha.mixedDeriv_eq, mixedDeriv_zero, ContinuousLinearMap.zero_comp]

/-- Every formal term vanishes at a point near which {lean}`b` vanishes, since its coefficient
uses only position derivatives of {lean}`b` there. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq_zero_right {b : Symbol n V W m}
    {x ξ : CoordinateSpace n} (hb : b.coefficient =ᶠ[𝓝 (x, ξ)] 0) (a : Symbol n W U m') (k : ℕ) :
    (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero, smul_zero]
  intro w _
  rw [hb.mixedDeriv_eq, mixedDeriv_zero, ContinuousLinearMap.comp_zero]

/-- Symbols with the same coefficient functions give the same formal coefficients at every
index, even when the symbols are assigned different orders. -/
theorem coefficient_sharpTerm_congr {μ μ' : ℝ} {a : Symbol n W U m'} {a' : Symbol n W U μ'}
    {b : Symbol n V W m} {b' : Symbol n V W μ} (ha : a.coefficient = a'.coefficient)
    (hb : b.coefficient = b'.coefficient) (k : ℕ) :
    (a.sharpTerm b k).coefficient = (a'.sharpTerm b' k).coefficient := by
  funext ⟨x, ξ⟩
  simp only [coefficient_sharpTerm, ha, hb]

/-- If the right factors agree at all frequencies for positions near {lean}`x`, their formal terms
with the same left factor agree at $`(x, \xi)` for every {lean}`ξ`. -/
theorem coefficient_sharpTerm_congr_of_eventually {μ : ℝ} {b : Symbol n V W m}
    {b' : Symbol n V W μ} {x : CoordinateSpace n}
    (hb : ∀ᶠ y in 𝓝 x, ∀ η, b'.coefficient (y, η) = b.coefficient (y, η))
    (a : Symbol n W U m') (k : ℕ) (ξ : CoordinateSpace n) :
    (a.sharpTerm b' k).coefficient (x, ξ) = (a.sharpTerm b k).coefficient (x, ξ) := by
  simp only [coefficient_sharpTerm, mixedDeriv_congr_of_eventually hb]

/-- If the frequency slices $`a'(x, \cdot)` and $`a(x, \cdot)` agree, their frequency derivatives
agree at every {lean}`ξ`. Thus the formal terms with the same right factor agree at every
$`(x, \xi)`. -/
theorem coefficient_sharpTerm_congr_left {μ : ℝ} {a : Symbol n W U m'} {a' : Symbol n W U μ}
    {x : CoordinateSpace n} (ha : ∀ η, a'.coefficient (x, η) = a.coefficient (x, η))
    (b : Symbol n V W m) (k : ℕ) (ξ : CoordinateSpace n) :
    (a'.sharpTerm b k).coefficient (x, ξ) = (a.sharpTerm b k).coefficient (x, ξ) := by
  have h : (fun η ↦ a'.coefficient (x, η)) = fun η ↦ a.coefficient (x, η) := funext ha
  simp only [coefficient_sharpTerm, mixedDeriv_def, coordinateDeriv_nil, h]

/-- Multiplying the left symbol by a spatial function {lean}`ψ` multiplies each formal coefficient
by $`\psi(x)`. The right symbol may also be replaced by one agreeing with it at all frequencies for
positions near the support of {lean}`ψ`. -/
theorem coefficient_sharpTerm_of_eq_smul_of_eventuallyEq {μ μ' : ℝ} {ψ : CoordinateSpace n → ℂ}
    {a : Symbol n W U m'} {a' : Symbol n W U μ'} {b : Symbol n V W m} {b' : Symbol n V W μ}
    (ha : ∀ x ξ, a'.coefficient (x, ξ) = ψ x • a.coefficient (x, ξ))
    (hb : ∀ᶠ x in nhdsSet (tsupport ψ), ∀ ξ, b'.coefficient (x, ξ) = b.coefficient (x, ξ))
    (k : ℕ) (x ξ : CoordinateSpace n) :
    (a'.sharpTerm b' k).coefficient (x, ξ) = ψ x • (a.sharpTerm b k).coefficient (x, ξ) := by
  -- The frequency derivatives of `a'` at `x` are `ψ x` times those of `a`.
  have hfreq (w : List (Fin n)) :
      mixedDeriv [] w a'.coefficient x ξ = ψ x • mixedDeriv [] w a.coefficient x ξ := by
    have h : (fun η ↦ a'.coefficient (x, η)) = ψ x • fun η ↦ a.coefficient (x, η) :=
      funext fun η ↦ ha x η
    simp only [mixedDeriv_def, coordinateDeriv_nil, h, coordinateDeriv_const_smul, Pi.smul_apply]
  simp only [coefficient_sharpTerm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hfreq, ContinuousLinearMap.smul_comp, smul_comm (ψ x)]
  by_cases hx : x ∈ tsupport ψ
  · rw [mixedDeriv_congr_of_eventually (nhds_le_nhdsSet hx hb)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- The formal terms are linear in the first symbol: a linear relation $`a_0 = \sum_i c_i a_i`
between the coefficients of symbols $`a_i` of possibly different orders gives the same relation
$`\operatorname{sharpTerm}(a_0, b, k) = \sum_i c_i \operatorname{sharpTerm}(a_i, b, k)` between the
coefficients of the terms. -/
theorem coefficient_sharpTerm_eq_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℂ) {μ : ι → ℝ}
    (a : (i : ι) → Symbol n W U (μ i)) {a₀ : Symbol n W U m'}
    (h : a₀.coefficient = ∑ i ∈ s, c i • (a i).coefficient) (b : Symbol n V W m) (k : ℕ) :
    (a₀.sharpTerm b k).coefficient = ∑ i ∈ s, c i • ((a i).sharpTerm b k).coefficient := by
  funext ⟨x, ξ⟩
  have hd (w : Fin k → Fin n) : mixedDeriv [] (List.ofFn w) a₀.coefficient x ξ =
      ∑ i ∈ s, c i • mixedDeriv [] (List.ofFn w) (a i).coefficient x ξ := by
    rw [h, mixedDeriv_sum (f := fun i ↦ c i • (a i).coefficient)
      fun i _ ↦ (a i).contDiff_coefficient.const_smul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ mixedDeriv_const_smul _ _ _ _ _
  simp only [Finset.sum_apply, Pi.smul_apply, coefficient_sharpTerm, hd,
    ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.smul_comp, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _

/-- The formal terms are linear in the second symbol: a linear relation $`b_0 = \sum_i c_i b_i`
between the coefficients of symbols $`b_i` of possibly different orders gives the same relation
$`\operatorname{sharpTerm}(a, b_0, k) = \sum_i c_i \operatorname{sharpTerm}(a, b_i, k)` between the
coefficients of the terms. -/
theorem coefficient_sharpTerm_eq_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℂ) {μ : ι → ℝ}
    (b : (i : ι) → Symbol n V W (μ i)) {b₀ : Symbol n V W m}
    (h : b₀.coefficient = ∑ i ∈ s, c i • (b i).coefficient) (a : Symbol n W U m') (k : ℕ) :
    (a.sharpTerm b₀ k).coefficient = ∑ i ∈ s, c i • (a.sharpTerm (b i) k).coefficient := by
  funext ⟨x, ξ⟩
  have hd (w : Fin k → Fin n) : mixedDeriv (List.ofFn w) [] b₀.coefficient x ξ =
      ∑ i ∈ s, c i • mixedDeriv (List.ofFn w) [] (b i).coefficient x ξ := by
    rw [h, mixedDeriv_sum (f := fun i ↦ c i • (b i).coefficient)
      fun i _ ↦ (b i).contDiff_coefficient.const_smul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ mixedDeriv_const_smul _ _ _ _ _
  simp only [Finset.sum_apply, Pi.smul_apply, coefficient_sharpTerm, hd,
    ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.comp_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ smul_comm _ _ _

/-- The formal terms are additive in the first symbol, for symbols of possibly different orders: if
$`a_0 = a_1 + a_2` coefficientwise, then
$`\operatorname{sharpTerm}(a_0, b, k) = \operatorname{sharpTerm}(a_1, b, k) + \operatorname{sharpTerm}(a_2, b, k)`
coefficientwise. -/
theorem coefficient_sharpTerm_eq_add_left {μ₁ μ₂ : ℝ} {a₀ : Symbol n W U m'}
    {a₁ : Symbol n W U μ₁} {a₂ : Symbol n W U μ₂}
    (h : a₀.coefficient = a₁.coefficient + a₂.coefficient) (b : Symbol n V W m) (k : ℕ) :
    (a₀.sharpTerm b k).coefficient =
      (a₁.sharpTerm b k).coefficient + (a₂.sharpTerm b k).coefficient := by
  funext ⟨x, ξ⟩
  simp only [Pi.add_apply, coefficient_sharpTerm, h,
    mixedDeriv_add a₁.contDiff_coefficient a₂.contDiff_coefficient,
    ContinuousLinearMap.add_comp, Finset.sum_add_distrib, smul_add]

/-- The formal terms are additive in the second symbol, for symbols of possibly different orders: if
$`b_0 = b_1 + b_2` coefficientwise, then
$`\operatorname{sharpTerm}(a, b_0, k) = \operatorname{sharpTerm}(a, b_1, k) + \operatorname{sharpTerm}(a, b_2, k)`
coefficientwise. -/
theorem coefficient_sharpTerm_eq_add_right {μ₁ μ₂ : ℝ} {b₀ : Symbol n V W m}
    {b₁ : Symbol n V W μ₁} {b₂ : Symbol n V W μ₂}
    (h : b₀.coefficient = b₁.coefficient + b₂.coefficient) (a : Symbol n W U m') (k : ℕ) :
    (a.sharpTerm b₀ k).coefficient =
      (a.sharpTerm b₁ k).coefficient + (a.sharpTerm b₂ k).coefficient := by
  funext ⟨x, ξ⟩
  simp only [Pi.add_apply, coefficient_sharpTerm, h,
    mixedDeriv_add b₁.contDiff_coefficient b₂.contDiff_coefficient,
    ContinuousLinearMap.comp_add, Finset.sum_add_distrib, smul_add]

/-- Every positive-index formal term vanishes when the left symbol is constant. -/
@[simp]
theorem const_sharpTerm_succ (T : W →L[ℂ] U) (b : Symbol n V W m) (k : ℕ) :
    (const T).sharpTerm b (k + 1) = 0 := by
  ext1
  funext ⟨x, ξ⟩
  have hT : (const T : Symbol n W U 0).coefficient = fun p ↦ (fun _ ↦ T) p.1 :=
    funext (coefficient_const T)
  have h (w : Fin (k + 1) → Fin n) :
      mixedDeriv [] (List.ofFn w) (const T : Symbol n W U 0).coefficient x ξ = 0 := by
    rw [hT]
    exact mixedDeriv_comp_fst (fun _ ↦ T) [] (β := List.ofFn w) (by simp) x ξ
  rw [coefficient_sharpTerm]
  simp only [h, ContinuousLinearMap.zero_comp, Finset.sum_const_zero, smul_zero, coefficient_zero,
    Pi.zero_apply]

/-- With the multiplication symbol of {lean}`Ψ` on the right, the formal term of index {lean}`k` has
coefficient $`\frac{(-i)^k}{k!} \sum_{|w| = k} \partial_\xi^w a \circ \partial_x^w \Psi`, summed
over words of length {lean}`k`. -/
theorem coefficient_sharpTerm_ofSpatial (a : Symbol n W U m')
    {Ψ : CoordinateSpace n → V →L[ℂ] W} (hΨ : ContDiff ℝ ∞ Ψ) (k : ℕ) (x ξ : CoordinateSpace n) :
    (a.sharpTerm (ofSpatial Ψ hΨ) k).coefficient (x, ξ) = ((-Complex.I) ^ k / k.factorial) •
      ∑ w : Fin k → Fin n,
        (mixedDeriv [] (List.ofFn w) a.coefficient x ξ).comp
          (coordinateDeriv (List.ofFn w) Ψ x) := by
  simp only [coefficient_sharpTerm, coefficient_ofSpatial_eq, mixedDeriv_nil_comp_fst]

/-- For constant symbols, each partial sum through index {lean}`N` equals {lean}`T ∘L S`, the
coefficient of the zeroth formal term. -/
theorem sum_coefficient_const_sharpTerm_const (T : W →L[ℂ] U) (S : V →L[ℂ] W) (N : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ∑ i ∈ Finset.range (N + 1),
      ((const T).sharpTerm (const S : Symbol n V W 0) i).coefficient p = T ∘L S := by
  rw [Finset.sum_range_succ']
  simp only [const_sharpTerm_succ, coefficient_zero, Pi.zero_apply, Finset.sum_const_zero,
    zero_add, coefficient_sharpTerm_zero, coefficient_const]

/-- If all first position derivatives of the right symbol vanish, every positive-index formal
term vanishes. -/
theorem sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero {b : Symbol n V W m}
    (hb : ∀ j, spatialDeriv j b = 0) (a : Symbol n W U m') (k : ℕ) :
    a.sharpTerm b (k + 1) = 0 := by
  ext1
  funext ⟨x, ξ⟩
  simp [coefficient_sharpTerm_succ, coefficient_sharpTerm, hb]

/-- Every positive-index formal term vanishes when the right symbol is constant. -/
@[simp]
theorem sharpTerm_const_succ (a : Symbol n W U m') (T : V →L[ℂ] W) (k : ℕ) :
    a.sharpTerm (const T) (k + 1) = 0 :=
  sharpTerm_succ_eq_zero_of_spatialDeriv_eq_zero (fun j ↦ by
    ext1
    funext ⟨x, ξ⟩
    simp [coefficient_const, coordinateDeriv_const _ (List.cons_ne_nil j [])]) a k

/-- If all frequency derivatives of the left symbol of order {lean}`N` vanish, every formal term of
index $`k \ge N` vanishes. -/
theorem sharpTerm_eq_zero_of_mixedDeriv_nil_eq_zero {a : Symbol n W U m'} {N : ℕ}
    (ha : ∀ β : List (Fin n), β.length = N → ∀ x ξ, mixedDeriv [] β a.coefficient x ξ = 0)
    (b : Symbol n V W m) {k : ℕ} (hk : N ≤ k) : a.sharpTerm b k = 0 := by
  ext1
  funext ⟨x, ξ⟩
  rw [coefficient_sharpTerm, coefficient_zero, Pi.zero_apply,
    Finset.sum_eq_zero fun w _ ↦ ?_, smul_zero]
  -- The frequency derivative along `w` is a derivative of one along the last `N` letters of `w`.
  set γ := (List.ofFn w).drop (k - N)
  have hγ : ∀ η, coordinateDeriv γ (fun η ↦ a.coefficient (x, η)) η = 0 := fun η ↦ by
    simpa [mixedDeriv_def] using ha γ (by simp [γ]; omega) x η
  have hw : coordinateDeriv (List.ofFn w) (fun η ↦ a.coefficient (x, η)) ξ = 0 := by
    rw [← List.take_append_drop (k - N) (List.ofFn w), coordinateDeriv_append, funext hγ,
      ← Pi.zero_def, coordinateDeriv_zero, Pi.zero_apply]
  rw [mixedDeriv_def, coordinateDeriv_nil, hw, ContinuousLinearMap.zero_comp]

/-- *Position Leibniz rule for formal composition terms.* -/
theorem spatialDeriv_sharpTerm (l : Fin n) (a : Symbol n W U m') (b : Symbol n V W m) (k : ℕ) :
    spatialDeriv l (a.sharpTerm b k) =
      (spatialDeriv l a).sharpTerm b k + a.sharpTerm (spatialDeriv l b) k := by
  induction k generalizing m m' with
  | zero => simp [sharpTerm_zero, spatialDeriv_comp]
  | succ k ih =>
    simp only [sharpTerm_succ, spatialDeriv_inclusion, map_smul, map_sum, ← map_add, ← smul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ih, spatialDeriv_frequencyDeriv_comm, spatialDeriv_comm]

/-- *Frequency Leibniz rule for formal composition terms.* All three symbols have order
$`m' + m - k - 1`. Differentiating the term or either factor gives different expressions for
this order in their type indices, so the identity is stated on coefficients. -/
theorem coefficient_frequencyDeriv_sharpTerm (l : Fin n) (a : Symbol n W U m')
    (b : Symbol n V W m) (k : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    (frequencyDeriv l (a.sharpTerm b k)).coefficient p =
      ((frequencyDeriv l a).sharpTerm b k).coefficient p +
        (a.sharpTerm (frequencyDeriv l b) k).coefficient p := by
  induction k generalizing m m' with
  | zero => simp [sharpTerm_zero, frequencyDeriv_comp]
  | succ k ih =>
    simp only [sharpTerm_succ, frequencyDeriv_inclusion, map_smul, map_sum, coefficient_inclusion,
      coefficient_smul, coefficient_sum, Pi.smul_apply, Finset.sum_apply, ← smul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ih, frequencyDeriv_comm, spatialDeriv_frequencyDeriv_comm]

/-- If both symbols satisfy estimates uniform in the position, so does each formal term. -/
theorem IsUniform.sharpTerm {a : Symbol n W U m'} {b : Symbol n V W m} (ha : a.IsUniform)
    (hb : b.IsUniform) (k : ℕ) : (a.sharpTerm b k).IsUniform := by
  induction k generalizing m m' with
  | zero => exact (ha.comp hb).inclusion _
  | succ k ih =>
    rw [sharpTerm_succ]
    refine ((IsUniform.sum fun j _ ↦ ?_).smul _).inclusion _
    exact ih (ha.frequencyDeriv j) (hb.spatialDeriv j)

/-- A positive-index formal term vanishes at $`(x, \xi)` if $`a(x, \cdot)` is constant near
{lean}`ξ` or $`b(\cdot, \xi)` is constant near {lean}`x`. Each summand contains a positive-order
frequency derivative of {lean}`a` and a positive-order position derivative of {lean}`b`. -/
theorem coefficient_sharpTerm_eq_zero_of_eventuallyEq {a : Symbol n W U m'} {b : Symbol n V W m}
    {x ξ : CoordinateSpace n}
    (h : (fun η ↦ a.coefficient (x, η)) =ᶠ[𝓝 ξ] (fun _ ↦ a.coefficient (x, ξ)) ∨
      (fun y ↦ b.coefficient (y, ξ)) =ᶠ[𝓝 x] fun _ ↦ b.coefficient (x, ξ))
    {k : ℕ} (hk : k ≠ 0) : (a.sharpTerm b k).coefficient (x, ξ) = 0 := by
  rw [coefficient_sharpTerm, Finset.sum_eq_zero fun w _ ↦ ?_, smul_zero]
  have hw : List.ofFn w ≠ [] := by simpa using hk
  rcases h with ha | hb
  · rw [mixedDeriv_def, coordinateDeriv_nil, (ha.coordinateDeriv _).eq_of_nhds,
      coordinateDeriv_const _ hw, Pi.zero_apply, ContinuousLinearMap.zero_comp]
  · simp only [mixedDeriv_def (List.ofFn w) [], coordinateDeriv_nil]
    rw [(hb.coordinateDeriv _).eq_of_nhds, coordinateDeriv_const _ hw, Pi.zero_apply,
      ContinuousLinearMap.comp_zero]


end Symbol

end TauCeti
