/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Analysis.PositiveDefinite.CircleMoment
import scripts.DocRoles

set_option doc.verso true

/-!
# Monic orthogonal polynomials on the unit circle

For a measure $`\mu` on the unit circle, two complex polynomials have the inner product
$`\operatorname{polyInner}(\mu, p, q) = \int \operatorname{conj}(p(z))\, q(z)\, d\mu(z)` of
$`L^2(\mu)`, antilinear in the first argument. Gram-Schmidt applied to the monomials
$`1, X, X^2, \ldots` gives the monic orthogonal polynomials
{forward_lean (ns := TauCeti.IsNontrivial)}`monicOP μ n`. With the convention $`x / 0 = 0` neither
the definition nor the orthogonality needs a hypothesis on $`\mu`. For a finite measure, a
polynomial {forward_lean (ns := TauCeti.IsNontrivial)}`monicOP μ k` of norm $`0` vanishes
$`\mu`-almost everywhere, so it is orthogonal to every polynomial. For a measure of infinite mass,
no monomial is square integrable, every Gram-Schmidt coefficient is $`0` and
$`\operatorname{monicOP}(\mu, n) = X^n`. A measure is nontrivial when no finite set carries it; for
a finite nontrivial measure the inner product is definite on polynomials, since a nonzero polynomial
has finitely many zeros.

## Main definitions

* {forward_lean}`TauCeti.polyInner μ p q`: the inner product
  $`\int \operatorname{conj}(p(z))\, q(z)\, d\mu(z)` of two polynomials.
* {forward_lean}`TauCeti.IsNontrivial μ`: no finite set carries $`\mu`.
* {forward_lean}`TauCeti.monicOP μ n`: the $`n`-th monic orthogonal polynomial,
  $`\operatorname{monicOP}(\mu, n) = X^n - \sum_{k<n} (\langle \Phi_k, X^n\rangle / \langle \Phi_k, \Phi_k\rangle)\, \Phi_k`
  with {forward_lean (ns := TauCeti.IsNontrivial)}`Φₖ = monicOP μ k`.

## Main statements

* {forward}`TauCeti.polyInner_self_eq_integral_norm_sq`:
  $`\operatorname{polyInner}(\mu, p, p) = \int \|p(z)\|^2\, d\mu(z)`.
* {forward}`TauCeti.IsNontrivial.polyInner_self_eq_zero_iff`: for a finite nontrivial measure, only
  the zero polynomial has norm $`0`.
* {forward}`TauCeti.polyInner_X_pow_X_pow`: $`\operatorname{polyInner}(\mu, X^j, X^k)` is the moment
  $`\operatorname{circleMoment}(\mu, k - j)`.
* {forward}`TauCeti.polyInner_eq_sum_sum_coeff`:
  $`\langle p, q\rangle = \sum_{j,k} \operatorname{conj}(p_j)\, q_k\, \operatorname{circleMoment}(\mu, k - j)`.
* {forward}`TauCeti.monicOP_monic_and_orthogonal`:
  {forward_lean (ns := TauCeti.IsNontrivial)}`monicOP μ n` is monic of degree $`n` and orthogonal to
  $`1, X, \ldots, X^{n-1}`.
* {forward}`TauCeti.polyInner_monicOP_le`: the extremal property,
  {forward_lean (ns := TauCeti.IsNontrivial)}`monicOP μ n` has the least norm in $`L^2(\mu)` among
  the monic polynomials of degree $`n`.

## References

* B. Simon, _OPUC on one foot_, Bull. Amer. Math. Soc. 42 (2005), §2 of the preprint
  arXiv:math/0502485v1 (orthogonality).
* L. Golinskii, _Orthogonal polynomials on the unit circle_, Chapter 9 of M. E. H. Ismail (ed.),
  with assistance by W. Van Assche, _Encyclopedia of Special Functions: The Askey-Bateman Project_,
  Vol. 1, Cambridge University Press, 2020, pp. 199-241; p. 200 (orthogonality) and
  Theorem 9.1.1, p. 201 (extremal property).
-/

public section

noncomputable section

open MeasureTheory Polynomial ComplexConjugate

namespace TauCeti

/-- The inner product $`\langle p, q\rangle = \int \operatorname{conj}(p(z))\, q(z)\, d\mu(z)` of
two complex polynomials in $`L^2(\mu)` for a measure {lean}`μ` on the unit circle. It is antilinear
in the first argument. -/
def polyInner (μ : Measure Circle) (p q : ℂ[X]) : ℂ :=
  ∫ z : Circle, conj (p.eval (z : ℂ)) * q.eval (z : ℂ) ∂μ

/-- The monic orthogonal polynomials of a measure {lean}`μ` on the unit circle, by Gram-Schmidt
applied to the monomials:
$`\operatorname{monicOP}(\mu, n) = X^n - \sum_{k<n} (\langle \Phi_k, X^n\rangle / \langle \Phi_k, \Phi_k\rangle)\, \Phi_k`
with {forward_lean}`Φₖ = monicOP μ k`. -/
def monicOP (μ : Measure Circle) : ℕ → ℂ[X]
  | n => X ^ n - ∑ k : Fin n,
      C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
        monicOP μ k
decreasing_by exact k.isLt

variable {μ : Measure Circle}

/-! ## The inner product -/

section PolyInner

theorem polyInner_def (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ p q = ∫ z : Circle, conj (p.eval (z : ℂ)) * q.eval (z : ℂ) ∂μ := (rfl)

/-- The inner product is conjugate symmetric:
$`\operatorname{conj}\langle q, p\rangle = \langle p, q\rangle`. -/
@[simp]
theorem polyInner_conj_symm (μ : Measure Circle) (p q : ℂ[X]) :
    conj (polyInner μ q p) = polyInner μ p q := by
  rw [polyInner_def, polyInner_def, ← integral_conj]
  simp only [map_mul, Complex.conj_conj, mul_comm]

@[simp]
theorem polyInner_zero_left (μ : Measure Circle) (q : ℂ[X]) : polyInner μ 0 q = 0 := by
  simp [polyInner_def]

@[simp]
theorem polyInner_zero_right (μ : Measure Circle) (p : ℂ[X]) : polyInner μ p 0 = 0 := by
  simp [polyInner_def]

/-- A constant factor in the first argument comes out conjugated. -/
@[simp]
theorem polyInner_C_mul_left (μ : Measure Circle) (c : ℂ) (p q : ℂ[X]) :
    polyInner μ (C c * p) q = conj c * polyInner μ p q := by
  simp only [polyInner_def, eval_mul, eval_C, map_mul, mul_assoc, integral_const_mul]

@[simp]
theorem polyInner_C_mul_right (μ : Measure Circle) (c : ℂ) (p q : ℂ[X]) :
    polyInner μ p (C c * q) = c * polyInner μ p q := by
  simp only [polyInner_def, eval_mul, eval_C, mul_left_comm _ c, integral_const_mul]

@[simp]
theorem polyInner_neg_left (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ (-p) q = -polyInner μ p q := by
  simp only [polyInner_def, eval_neg, map_neg, neg_mul, integral_neg]

@[simp]
theorem polyInner_neg_right (μ : Measure Circle) (p q : ℂ[X]) :
    polyInner μ p (-q) = -polyInner μ p q := by
  simp only [polyInner_def, eval_neg, mul_neg, integral_neg]

/-- The inner product of {lean}`p` with itself is the integral of $`\|p(z)\|^2`; in particular it is
real. -/
theorem polyInner_self_eq_integral_norm_sq (μ : Measure Circle) (p : ℂ[X]) :
    polyInner μ p p = ((∫ z : Circle, ‖p.eval (z : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [polyInner_def, Complex.conj_mul', ← integral_complex_ofReal, Complex.ofReal_pow]

theorem polyInner_self_nonneg (μ : Measure Circle) (p : ℂ[X]) : 0 ≤ (polyInner μ p p).re := by
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ by positivity

@[simp]
theorem polyInner_one_one (μ : Measure Circle) : polyInner μ 1 1 = μ.real Set.univ := by
  simp [polyInner_def]

/-- The inner product of two monomials is a moment of {lean}`μ`:
$`\langle X^j, X^k\rangle = \int z^{k-j}\, d\mu(z)`, since $`\operatorname{conj}(z) = z^{-1}` on the
circle. -/
theorem polyInner_X_pow_X_pow (μ : Measure Circle) (j k : ℕ) :
    polyInner μ (X ^ j) (X ^ k) = μ.circleMoment ((k : ℤ) - j) := by
  rw [polyInner_def, Measure.circleMoment_def]
  congr 1 with z
  have hz : conj (z : ℂ) = (z : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  rw [eval_pow, eval_pow, eval_X, map_pow, hz, zpow_sub₀ (Circle.coe_ne_zero z),
    zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv, mul_comm]

variable [IsFiniteMeasure μ]

/-- For a finite measure, the integrand of {lean}`polyInner μ p q` is integrable. -/
theorem integrable_conj_eval_mul_eval (p q : ℂ[X]) :
    Integrable (fun z : Circle ↦ conj (p.eval (z : ℂ)) * q.eval (z : ℂ)) μ :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem polyInner_add_left (p q r : ℂ[X]) :
    polyInner μ (p + q) r = polyInner μ p r + polyInner μ q r := by
  simp only [polyInner_def, eval_add, map_add, add_mul]
  exact integral_add (integrable_conj_eval_mul_eval p r) (integrable_conj_eval_mul_eval q r)

theorem polyInner_add_right (p q r : ℂ[X]) :
    polyInner μ p (q + r) = polyInner μ p q + polyInner μ p r := by
  simp only [polyInner_def, eval_add, mul_add]
  exact integral_add (integrable_conj_eval_mul_eval p q) (integrable_conj_eval_mul_eval p r)

theorem polyInner_sub_left (p q r : ℂ[X]) :
    polyInner μ (p - q) r = polyInner μ p r - polyInner μ q r := by
  simp only [polyInner_def, eval_sub, map_sub, sub_mul]
  exact integral_sub (integrable_conj_eval_mul_eval p r) (integrable_conj_eval_mul_eval q r)

theorem polyInner_sub_right (p q r : ℂ[X]) :
    polyInner μ p (q - r) = polyInner μ p q - polyInner μ p r := by
  simp only [polyInner_def, eval_sub, mul_sub]
  exact integral_sub (integrable_conj_eval_mul_eval p q) (integrable_conj_eval_mul_eval p r)

theorem polyInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (q : ℂ[X]) :
    polyInner μ (∑ i ∈ s, f i) q = ∑ i ∈ s, polyInner μ (f i) q := by
  simp only [polyInner_def, eval_finsetSum, map_sum, Finset.sum_mul]
  exact integral_finsetSum s fun i _ ↦ integrable_conj_eval_mul_eval (f i) q

theorem polyInner_sum_right {ι : Type*} (s : Finset ι) (p : ℂ[X]) (f : ι → ℂ[X]) :
    polyInner μ p (∑ i ∈ s, f i) = ∑ i ∈ s, polyInner μ p (f i) := by
  simp only [polyInner_def, eval_finsetSum, Finset.mul_sum]
  exact integral_finsetSum s fun i _ ↦ integrable_conj_eval_mul_eval p (f i)

/-- For a finite measure, a polynomial of norm $`0` vanishes {lean}`μ`-almost everywhere. -/
theorem ae_eval_eq_zero_of_polyInner_self_eq_zero {p : ℂ[X]} (h : polyInner μ p p = 0) :
    ∀ᵐ z : Circle ∂μ, p.eval (z : ℂ) = 0 := by
  have hcont : Continuous fun z : Circle ↦ ‖p.eval (z : ℂ)‖ ^ 2 := by fun_prop
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity)
      (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  filter_upwards [h] with z hz
  simpa using hz

/-- For a finite measure, a polynomial of norm $`0` is orthogonal to every polynomial: it vanishes
{lean}`μ`-almost everywhere. -/
theorem polyInner_eq_zero_of_polyInner_self_eq_zero {p : ℂ[X]} (h : polyInner μ p p = 0)
    (q : ℂ[X]) : polyInner μ p q = 0 := by
  rw [polyInner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_eval_eq_zero_of_polyInner_self_eq_zero h] with z hz
  rw [hz, map_zero, zero_mul, Pi.zero_apply]

/-- For a finite measure, a polynomial orthogonal to the monomials $`X^k` with $`k < n` is
orthogonal to every polynomial of degree less than {lean}`n`. -/
theorem polyInner_eq_zero_of_degree_lt {p q : ℂ[X]} {n : ℕ}
    (h : ∀ k < n, polyInner μ (X ^ k) p = 0) (hq : q.degree < n) : polyInner μ q p = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact polyInner_zero_left μ _
  rw [q.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt hq0).2 hq), polyInner_sum_left]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [polyInner_C_mul_left, h j (Finset.mem_range.1 hj), mul_zero]

/-- For a finite measure, the inner product of two polynomials of degree less than {lean}`n` is the
sesquilinear form of their coefficients with the moments:
$`\langle p, q\rangle = \sum_{j,k<n} \operatorname{conj}(p_j)\, q_k\, \operatorname{circleMoment}(\mu, k - j)`.
-/
theorem polyInner_eq_sum_sum_coeff {p q : ℂ[X]} {n : ℕ} (hp : p.natDegree < n)
    (hq : q.natDegree < n) :
    polyInner μ p q = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      conj (p.coeff j) * (q.coeff k * μ.circleMoment ((k : ℤ) - j)) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp, q.as_sum_range_C_mul_X_pow' hq]
  rw [polyInner_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [polyInner_C_mul_left, polyInner_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyInner_C_mul_right, polyInner_X_pow_X_pow]

end PolyInner

/-! ## Nontrivial measures -/

section IsNontrivial

/-- A measure on the unit circle is _nontrivial_ when no finite set carries it: $`\mu s^c \ne 0` for
every finite set $`s`. For a finite measure this says that the monomials $`1, X, X^2, \ldots` are
linearly independent in $`L^2(\mu)`, so that {lean}`polyInner μ` is definite on polynomials. -/
def IsNontrivial (μ : Measure Circle) : Prop :=
  ∀ s : Finset Circle, μ (↑s)ᶜ ≠ 0

theorem isNontrivial_iff : IsNontrivial μ ↔ ∀ s : Finset Circle, μ (↑s)ᶜ ≠ 0 := Iff.rfl

/-- A nonzero measure for which every point is a null set is nontrivial. -/
theorem IsNontrivial.of_nullSingletonClass [NullSingletonClass μ] [NeZero μ] :
    IsNontrivial μ := fun s hs ↦
  NeZero.ne μ <| Measure.measure_univ_eq_zero.1 <| measure_mono_null (by simp)
    (measure_union_null (s.finite_toSet.measure_zero μ) hs)

variable [IsFiniteMeasure μ]

/-- For a nontrivial finite measure, {lean}`polyInner μ` is definite: a polynomial of norm $`0`
is $`0`. -/
theorem IsNontrivial.polyInner_self_eq_zero_iff (hμ : IsNontrivial μ) {p : ℂ[X]} :
    polyInner μ p p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, polyInner_zero_left]⟩
  by_contra hp
  have hfin : {z : Circle | p.eval (z : ℂ) = 0}.Finite :=
    (finite_setOfPred_isRoot hp).preimage Circle.coe_injective.injOn
  refine hμ hfin.toFinset (measure_mono_null (fun z hz ↦ ?_)
    (ae_iff.1 (ae_eval_eq_zero_of_polyInner_self_eq_zero h)))
  simpa using hz

/-- For a nontrivial finite measure, a nonzero polynomial has positive norm. -/
theorem IsNontrivial.re_polyInner_self_pos (hμ : IsNontrivial μ) {p : ℂ[X]} (hp : p ≠ 0) :
    0 < (polyInner μ p p).re := by
  refine (polyInner_self_nonneg μ p).lt_of_ne fun h ↦ hp (hμ.polyInner_self_eq_zero_iff.1 ?_)
  rw [polyInner_self_eq_integral_norm_sq, Complex.ofReal_re] at h
  rw [polyInner_self_eq_integral_norm_sq, ← h, Complex.ofReal_zero]

end IsNontrivial

/-! ## The monic orthogonal polynomials -/

theorem monicOP_def (μ : Measure Circle) (n : ℕ) :
    monicOP μ n = X ^ n - ∑ k : Fin n,
      C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
        monicOP μ k := by
  rw [monicOP]

/-- The Gram-Schmidt recursion read backwards: $`X^n` is {lean}`monicOP μ n` plus a combination of
the {forward_lean}`monicOP μ k` with $`k < n`. -/
theorem X_pow_eq_monicOP_add_sum (μ : Measure Circle) (n : ℕ) :
    X ^ n = monicOP μ n + ∑ k : Fin n,
      C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
        monicOP μ k := by
  rw [monicOP_def, sub_add_cancel]

@[simp]
theorem monicOP_zero (μ : Measure Circle) : monicOP μ 0 = 1 := by
  rw [monicOP_def]
  simp

/-- {lean}`monicOP μ n` is monic of degree {lean}`n`. -/
private theorem monicOP_monic_and_natDegree (μ : Measure Circle) (n : ℕ) :
    (monicOP μ n).Monic ∧ (monicOP μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlt : (∑ k : Fin n,
        C (polyInner μ (monicOP μ k) (X ^ n) / polyInner μ (monicOP μ k) (monicOP μ k)) *
          monicOP μ k).degree < (X ^ n : ℂ[X]).degree := by
      rw [degree_X_pow, ← mem_degreeLT]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (mem_degreeLT.2 ?_)
      rw [degree_eq_natDegree (ih k k.isLt).1.ne_zero, (ih k k.isLt).2]
      exact_mod_cast k.isLt
    rw [monicOP_def]
    exact ⟨(monic_X_pow n).sub_of_left hlt, by
      rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩

/-- {lean}`monicOP μ n` is monic, for every measure {lean}`μ`. -/
@[simp]
theorem monicOP_monic (μ : Measure Circle) (n : ℕ) : (monicOP μ n).Monic :=
  (monicOP_monic_and_natDegree μ n).1

@[simp]
theorem natDegree_monicOP (μ : Measure Circle) (n : ℕ) : (monicOP μ n).natDegree = n :=
  (monicOP_monic_and_natDegree μ n).2

@[simp]
theorem degree_monicOP (μ : Measure Circle) (n : ℕ) : (monicOP μ n).degree = n := by
  rw [degree_eq_natDegree (monicOP_monic μ n).ne_zero, natDegree_monicOP]

/-- The coefficient of $`X^n` in {lean}`monicOP μ n` is $`1`. -/
@[simp]
theorem coeff_monicOP_self (μ : Measure Circle) (n : ℕ) : (monicOP μ n).coeff n = 1 := by
  simpa using (monicOP_monic μ n).coeff_natDegree

/-! ## Measures of infinite mass -/

/-- For a measure of infinite mass, the inner product of two monomials is $`0`: the integrand has
modulus $`1`, so it is not integrable. -/
theorem polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure (h : ¬IsFiniteMeasure μ)
    (j k : ℕ) : polyInner μ (X ^ j) (X ^ k) = 0 := by
  rw [polyInner_X_pow_X_pow, Measure.circleMoment_eq_zero_of_not_isFiniteMeasure h]

/-- For a measure of infinite mass, every Gram-Schmidt coefficient is $`0`, so {lean}`monicOP μ n`
is the monomial $`X^n`. -/
theorem monicOP_eq_X_pow_of_not_isFiniteMeasure (h : ¬IsFiniteMeasure μ) (n : ℕ) :
    monicOP μ n = X ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monicOP_def, sub_eq_self]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ih k k.isLt, polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure h, zero_div, C_0,
      zero_mul]

/-! ## Orthogonality -/

/-- The monic orthogonal polynomials are pairwise orthogonal:
$`\langle\operatorname{monicOP}(\mu, m), \operatorname{monicOP}(\mu, n)\rangle = 0` for $`m < n`. -/
theorem polyInner_monicOP_monicOP_eq_zero {m n : ℕ} (hmn : m < n) :
    polyInner μ (monicOP μ m) (monicOP μ n) = 0 := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ, monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ]
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    -- The lower polynomials `monicOP μ k`, `k < n`, are pairwise orthogonal by induction.
    have horth : ∀ k : Fin n, k.val ≠ m → polyInner μ (monicOP μ m) (monicOP μ k) = 0 := by
      intro k hkm
      rcases lt_or_gt_of_ne hkm with hk | hk
      · rw [← polyInner_conj_symm, ih m hmn hk, map_zero]
      · exact ih k k.isLt hk
    by_cases h0 : polyInner μ (monicOP μ m) (monicOP μ m) = 0
    · exact polyInner_eq_zero_of_polyInner_self_eq_zero h0 _
    rw [monicOP_def μ n, polyInner_sub_right, polyInner_sum_right,
      Finset.sum_eq_single ⟨m, hmn⟩ (fun k _ hk ↦ by
        rw [polyInner_C_mul_right, horth k fun h ↦ hk (Fin.ext h), mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      polyInner_C_mul_right, div_mul_cancel₀ _ h0, sub_self]

section Orthogonality

variable [IsFiniteMeasure μ]

/-- For a finite measure, {lean}`monicOP μ n` is orthogonal to every polynomial of degree less
than {lean}`n`. -/
theorem polyInner_monicOP_eq_zero_of_degree_lt {q : ℂ[X]} {n : ℕ} (hq : q.degree < n) :
    polyInner μ q (monicOP μ n) = 0 := by
  refine polyInner_eq_zero_of_degree_lt (fun j hjn ↦ ?_) hq
  rw [X_pow_eq_monicOP_add_sum μ j, polyInner_add_left, polyInner_sum_left,
    polyInner_monicOP_monicOP_eq_zero hjn, zero_add]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [polyInner_C_mul_left, polyInner_monicOP_monicOP_eq_zero (k.isLt.trans hjn), mul_zero]

end Orthogonality

/-- *Orthogonality.* {lean}`monicOP μ n` is monic of degree {lean}`n` and orthogonal to the
monomials $`X^k` with $`k < n`. -/
theorem monicOP_monic_and_orthogonal (μ : Measure Circle) (n : ℕ) :
    (monicOP μ n).Monic ∧ (monicOP μ n).natDegree = n ∧
      ∀ k < n, polyInner μ (X ^ k) (monicOP μ n) = 0 := by
  refine ⟨monicOP_monic μ n, natDegree_monicOP μ n, fun k hk ↦ ?_⟩
  by_cases hμ : IsFiniteMeasure μ
  · exact polyInner_monicOP_eq_zero_of_degree_lt (by rw [degree_X_pow]; exact_mod_cast hk)
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ]

/-- *The extremal property.* Among the monic polynomials of degree {lean}`n`, {lean}`monicOP μ n`
has the least norm in $`L^2(\mu)`. -/
theorem polyInner_monicOP_le (μ : Measure Circle) {n : ℕ} {P : ℂ[X]}
    (hP : P.Monic) (hn : P.natDegree = n) :
    (polyInner μ (monicOP μ n) (monicOP μ n)).re ≤ (polyInner μ P P).re := by
  by_cases hμ : IsFiniteMeasure μ
  swap
  · rw [monicOP_eq_X_pow_of_not_isFiniteMeasure hμ,
      polyInner_X_pow_X_pow_eq_zero_of_not_isFiniteMeasure hμ, Complex.zero_re]
    exact polyInner_self_nonneg μ P
  set R := P - monicOP μ n with hR
  have hdeg : P.degree = n := by rw [degree_eq_natDegree hP.ne_zero, hn]
  have hRlt : R.degree < n := by
    rw [← hdeg]
    exact degree_sub_lt_left (by rw [hdeg, degree_monicOP]) hP.ne_zero
      (by rw [hP.leadingCoeff, (monicOP_monic μ n).leadingCoeff])
  have h1 : polyInner μ R (monicOP μ n) = 0 := polyInner_monicOP_eq_zero_of_degree_lt hRlt
  have h2 : polyInner μ (monicOP μ n) R = 0 := by rw [← polyInner_conj_symm, h1, map_zero]
  have hPR : P = monicOP μ n + R := by rw [hR, add_sub_cancel]
  rw [hPR, polyInner_add_left, polyInner_add_right, polyInner_add_right, h1, h2, add_zero,
    zero_add, Complex.add_re]
  exact le_add_of_nonneg_right (polyInner_self_nonneg μ R)

end TauCeti
