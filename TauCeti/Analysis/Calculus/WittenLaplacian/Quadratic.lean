/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic
public import TauCeti.Analysis.Calculus.WittenLaplacian.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Oscillator
import scripts.DocRoles

set_option doc.verso true

/-!
# The harmonic-oscillator model of the Witten Laplacian

Near a nondegenerate critical point a Morse function is, in suitable coordinates, a diagonal
quadratic function, and the Witten Laplacian of a diagonal quadratic function is a sum of
harmonic oscillators. This file computes that local model exactly.

Let $`f = \sum_i a_i x_i^2 / 2` on $`\mathbb{R}^{\iota}` ({name}`TauCeti.diagonalQuadratic`), whose
Hessian is diagonal with eigenvalues $`a_i`. It has a nondegenerate critical point at the origin
exactly when every $`a_i` is nonzero, and then its Morse index is the number of negative $`a_i`
({name (scope := "TauCeti.Analysis.Calculus.Morse.Pi")}`TauCeti.isNondegenerateCriticalPoint_diagonalQuadratic_zero_iff`,
{name (scope := "TauCeti.Analysis.Calculus.Morse.Pi")}`TauCeti.morseIndex_diagonalQuadratic`). By
the frame formula {name}`TauCeti.euclideanWittenLaplacian_apply`, the Witten Laplacian acts on the
coefficient of $`dx^s` as the operator

$`\sum_i (-\partial_i^2 + t^2 a_i^2 x_i^2) + t \sum_i \pm a_i`,

with $`+a_i` when $`i \in s` and $`-a_i` otherwise
({forward}`TauCeti.euclideanWittenLaplacian_diagonalQuadratic_apply`): a sum of one-dimensional
harmonic oscillators of frequencies $`\omega_i = t |a_i|`, shifted by a constant that depends on the
degree of the form. For $`f = x^2` on the line ($`a = 2`) the coefficient of a function is acted on
by $`-\partial^2 + 4t^2 x^2 - 2t` and that of $`dx` by $`-\partial^2 + 4t^2 x^2 + 2t`.

For $`\omega \ge 0` the functions $`\psi_k(\sqrt{\omega} x)`, with $`\psi_k` the Hermite functions,
satisfy $`-g'' + \omega^2 x^2 g = \omega (2k + 1) g`; for $`\omega > 0` they are the eigenfunctions
of the oscillator $`-\partial^2 + \omega^2 x^2` on $`L^2(\mathbb{R})`. Hence for $`t \ge 0`, every
multi-index $`k : \iota \to \mathbb{N}` and every index set $`s`, the form

$`\Psi_{k,s}(x) = \prod_i \psi_{k_i}(\sqrt{t |a_i|} x_i) dx^s`

({forward}`TauCeti.diagonalQuadraticWittenEigenform`) satisfies the differential identity
$`\Delta_t \Psi_{k,s} = \mu(k, s) \Psi_{k,s}`
({forward}`TauCeti.euclideanWittenLaplacian_diagonalQuadraticWittenEigenform`), with

$`\mu(k, s) = t \sum_i (|a_i| (2k_i + 1) \pm a_i)`
({forward}`TauCeti.diagonalQuadraticWittenEigenvalue`).

When $`t > 0` and every $`a_i` is nonzero, $`\Psi_{k,s}` is a nonzero square-integrable form, so
this is a genuine $`L^2` eigenform with eigenvalue $`\mu(k, s)`. If $`t = 0` or some $`a_i = 0`, a
factor is the constant $`\psi_{k_i}(0)`, which vanishes for odd $`k_i` and is not square-integrable
otherwise, so the identity is then only a formal one.

Each summand $`|a_i| (2k_i + 1) \pm a_i` is $`0` or at least $`2 |a_i|`. So $`\mu \ge 0`, and when
every $`a_i` is nonzero and $`t > 0`, $`\mu(k, s) = 0` exactly when $`k = 0` and $`s` is the set of
indices with $`a_i < 0` ({forward}`TauCeti.diagonalQuadraticWittenEigenvalue_eq_zero_iff`): the
ground state is a multiple of the Gaussian $`e^{-t \sum_i |a_i| x_i^2 / 2} dx^s`
({forward}`TauCeti.diagonalQuadraticWittenEigenform_zero_apply`), a form whose degree is the Morse
index. Its pointwise squared norm is $`\pi^{-n/2} e^{-t \sum_i |a_i| x_i^2}`
({forward}`TauCeti.sum_sq_diagonalQuadraticWittenEigenform_zero_apply`), and translated to a point
$`p` it is annihilated by the Witten Laplacian of the translated model
$`y \mapsto b + \sum_i a_i (y_i - p_i)^2 / 2`
({forward}`TauCeti.euclideanWittenLaplacian_diagonalQuadraticWittenEigenform_zero_filter_neg_comp_sub`).
Every other Hermite eigenform has $`\mu(k, s)` at least $`2t \min_i |a_i|`
({forward}`TauCeti.two_mul_mul_le_diagonalQuadraticWittenEigenvalue`), a gap growing linearly in
$`t`. For the standard model $`f = -|x^-|^2 + |x^+|^2` all $`|a_i|` are $`2`, the ground state is a
multiple of $`e^{-t |x|^2} dx^{I^-}` and the gap is $`4t`.

When $`t > 0` and every $`a_i` is nonzero, in each degree $`s` the coefficients of the Hermite
eigenforms are, after the invertible dilation $`x_i \mapsto \sqrt{t |a_i|} x_i`, the multi-index
Hermite functions, which form the Hilbert basis
{name (scope := "TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis")}`TauCeti.hermiteFunctionPiBasis`
of $`L^2(\mathbb{R}^{\iota})`. This is the computation behind Witten's proof of the Morse
inequalities, in which the low-lying spectrum of $`\Delta_t` is modelled near each critical point by
the ground state of this oscillator. The diagonal quadratic function, the normal form of the Morse
lemma, and its derivatives are in {module}`TauCeti.Analysis.Calculus.FDeriv.DiagonalQuadratic`.

## Main definitions

* {forward}`TauCeti.diagonalQuadraticWittenEigenform`: the Hermite eigenforms $`\Psi_{k,s}` of its
  Witten Laplacian.
* {forward}`TauCeti.diagonalQuadraticWittenEigenvalue`: their eigenvalues $`\mu(k, s)`.

## Main results

* {forward}`TauCeti.euclideanWittenLaplacian_diagonalQuadratic_apply`: the Witten Laplacian of a
  diagonal quadratic function is a sum of shifted harmonic oscillators.
* {forward}`TauCeti.contDiff_diagonalQuadraticWittenEigenform`: the Hermite eigenforms are smooth.
* {forward}`TauCeti.euclideanWittenLaplacian_diagonalQuadraticWittenEigenform`: the Hermite
  eigenforms satisfy $`\Delta_t \Psi_{k,s} = \mu(k, s) \Psi_{k,s}`.
* {forward}`TauCeti.diagonalQuadraticWittenEigenvalue_zero`: the eigenvalue of the ground state in
  each degree.
* {forward}`TauCeti.diagonalQuadraticWittenEigenvalue_nonneg`,
  {forward}`TauCeti.diagonalQuadraticWittenEigenvalue_eq_zero_iff`,
  {forward}`TauCeti.two_mul_mul_le_diagonalQuadraticWittenEigenvalue`: the eigenvalues are
  nonnegative, vanish exactly at the Gaussian ground state in the degree of the Morse index, and are
  otherwise bounded below by $`2t \min_i |a_i|`.
* {forward}`TauCeti.diagonalQuadraticWittenEigenform_zero_apply`,
  {forward}`TauCeti.sum_sq_diagonalQuadraticWittenEigenform_zero_apply`: the ground state is a
  Gaussian, and its pointwise squared norm.
* {forward}`TauCeti.euclideanWittenLaplacian_diagonalQuadraticWittenEigenform_zero_filter_neg_comp_sub`:
  the translated model annihilates the translated ground state.

## References

* E. Witten, _Supersymmetry and Morse theory_, J. Differential Geom. *17* (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations *10* (1985), 245–340, §2.
-/

public section

noncomputable section

namespace TauCeti

open Function

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Model

variable {a : ι → ℝ} {φ : (ι → ℝ) → Finset ι → ℝ}

/-- *The Witten Laplacian of a diagonal quadratic function* acts on the coefficient of $`dx^s` as
the sum of harmonic oscillators $`\sum_i (-\partial_i^2 + t^2 a_i^2 x_i^2)` shifted by
$`t \sum_i \pm a_i`, with $`+a_i` when $`i \in s` and $`-a_i` otherwise. -/
theorem euclideanWittenLaplacian_diagonalQuadratic_apply {x : ι → ℝ} (hφ : ContDiffAt ℝ 2 φ x)
    (t : ℝ) (s : Finset ι) :
    euclideanWittenLaplacian (diagonalQuadratic a) t φ x s =
      ∑ i, (-fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single i 1) s +
          t ^ 2 * a i ^ 2 * x i ^ 2 * φ x s) +
        t * (∑ i, if i ∈ s then a i else -a i) * φ x s := by
  rw [euclideanWittenLaplacian_apply (contDiff_diagonalQuadratic a).contDiffAt hφ]
  simp only [fderiv_fderiv_diagonalQuadratic_apply, fderiv_diagonalQuadratic_apply_single,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ite_smul, zero_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.neg_apply, Module.Basis.lie_exteriorCreation_exteriorContraction_self_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring

/-- The *Hermite eigenforms* of the Witten Laplacian of $`\sum_i a_i x_i^2 / 2`: for a multi-index
$`k : \iota \to \mathbb{N}` and an index set {lean}`s`, the form
$`\prod_i \psi_{k_i}(\sqrt{t |a_i|} x_i) dx^s`, with $`\psi_k` the Hermite functions. For $`t \ge 0`
they satisfy the eigenform equation as a differential identity, and they are nonzero $`L^2`
eigenforms when moreover $`t > 0` and every $`a_i` is nonzero. -/
def diagonalQuadraticWittenEigenform (a : ι → ℝ) (t : ℝ) (k : ι → ℕ) (s : Finset ι) :
    (ι → ℝ) → Finset ι → ℝ :=
  fun x ↦ (∏ i, hermiteFunction (k i) (√(t * |a i|) * x i)) • Pi.single s 1

theorem diagonalQuadraticWittenEigenform_apply (a : ι → ℝ) (t : ℝ) (k : ι → ℕ) (s : Finset ι)
    (x : ι → ℝ) :
    diagonalQuadraticWittenEigenform a t k s x =
      (∏ i, hermiteFunction (k i) (√(t * |a i|) * x i)) • Pi.single s 1 :=
  (rfl)

/-- The eigenvalue $`t \sum_i (|a_i| (2k_i + 1) \pm a_i)` of the Hermite eigenform $`\Psi_{k,s}`,
with $`+a_i` when $`i \in s` and $`-a_i` otherwise. -/
def diagonalQuadraticWittenEigenvalue (a : ι → ℝ) (t : ℝ) (k : ι → ℕ) (s : Finset ι) : ℝ :=
  t * ∑ i, (|a i| * (2 * k i + 1) + if i ∈ s then a i else -a i)

theorem diagonalQuadraticWittenEigenvalue_def (a : ι → ℝ) (t : ℝ) (k : ι → ℕ) (s : Finset ι) :
    diagonalQuadraticWittenEigenvalue a t k s =
      t * ∑ i, (|a i| * (2 * k i + 1) + if i ∈ s then a i else -a i) :=
  (rfl)

/-- The Hermite eigenforms are smooth. -/
theorem contDiff_diagonalQuadraticWittenEigenform (a : ι → ℝ) (t : ℝ) (k : ι → ℕ) (s : Finset ι)
    {n : WithTop ℕ∞} : ContDiff ℝ n (diagonalQuadraticWittenEigenform a t k s) :=
  (contDiff_prod_hermiteFunction_comp_mul _ k).smul contDiff_const

/-- *The eigenform equation for the Hermite eigenforms.* For $`t \ge 0`, the Witten Laplacian of
$`\sum_i a_i x_i^2 / 2` maps the form $`\prod_i \psi_{k_i}(\sqrt{t |a_i|} x_i) dx^s` to its multiple
by $`t \sum_i (|a_i| (2k_i + 1) \pm a_i)`. This is an identity of differential operators; the form
is a nonzero $`L^2` eigenform when moreover $`t > 0` and every $`a_i` is nonzero. -/
theorem euclideanWittenLaplacian_diagonalQuadraticWittenEigenform (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (k : ι → ℕ) (s : Finset ι) :
    euclideanWittenLaplacian (diagonalQuadratic a) t (diagonalQuadraticWittenEigenform a t k s) =
      diagonalQuadraticWittenEigenvalue a t k s • diagonalQuadraticWittenEigenform a t k s := by
  set c : ι → ℝ := fun i ↦ √(t * |a i|)
  have hc : ∀ i, c i ^ 2 = t * |a i| := fun i ↦ Real.sq_sqrt (mul_nonneg ht (abs_nonneg _))
  set P : (ι → ℝ) → ℝ := fun x ↦ ∏ i, hermiteFunction (k i) (c i * x i) with hP_def
  have hP : ContDiff ℝ 2 P := contDiff_prod_hermiteFunction_comp_mul c k
  have hΨ : diagonalQuadraticWittenEigenform a t k s = fun x ↦ P x • Pi.single s 1 := rfl
  funext x r
  rw [euclideanWittenLaplacian_diagonalQuadratic_apply
    (contDiff_diagonalQuadraticWittenEigenform a t k s).contDiffAt, hΨ]
  simp only [fderiv_fderiv_smul_const_apply hP.contDiffAt, Pi.smul_apply, smul_eq_mul]
  simp only [hP_def, fderiv_fderiv_prod_hermiteFunction_comp_mul_apply_single_single]
  by_cases hrs : r = s
  · subst hrs
    simp only [Pi.single_eq_same, mul_one, diagonalQuadraticWittenEigenvalue_def, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have habs : |a i| ^ 2 = a i ^ 2 := sq_abs _
    rw [mul_pow, hc i]
    linear_combination (-(t ^ 2 * x i ^ 2 * ∏ j, hermiteFunction (k j) (c j * x j))) * habs
  · simp [Pi.single_eq_of_ne hrs]

section Eigenvalue

/-! ### The eigenvalues

Each summand $`|a_i| (2k_i + 1) \pm a_i` of an eigenvalue equals $`2k_i |a_i| + (|a_i| \pm a_i)`,
and $`|a_i| \pm a_i` is $`0` or $`2 |a_i|`. -/

omit [Fintype ι] [LinearOrder ι] in
private theorem hermiteSummand_eq (x : ℝ) (n : ℕ) (b : Prop) [Decidable b] :
    (|x| * (2 * n + 1) + if b then x else -x) =
      2 * |x| * n + if (b ↔ x < 0) then 0 else 2 * |x| := by
  rcases lt_or_ge x 0 with hx | hx
  · by_cases hb : b <;> simp [hb, hx, abs_of_neg hx] <;> ring
  · have : ¬x < 0 := not_lt.2 hx
    by_cases hb : b <;> simp [hb, this, abs_of_nonneg hx] <;> ring

omit [Fintype ι] [LinearOrder ι] in
private theorem hermiteSummand_nonneg (x : ℝ) (n : ℕ) (b : Prop) [Decidable b] :
    0 ≤ |x| * (2 * n + 1) + if b then x else -x := by
  rw [hermiteSummand_eq]
  split_ifs <;> positivity

omit [Fintype ι] [LinearOrder ι] in
private theorem hermiteSummand_eq_zero_iff {x : ℝ} (hx : x ≠ 0) (n : ℕ) (b : Prop)
    [Decidable b] : (|x| * (2 * n + 1) + if b then x else -x) = 0 ↔ n = 0 ∧ (b ↔ x < 0) := by
  have hx' : 0 < |x| := abs_pos.2 hx
  rw [hermiteSummand_eq]
  split_ifs with h
  · simp [h, hx'.ne']
  · simp only [h, and_false, iff_false]
    positivity

omit [Fintype ι] [LinearOrder ι] in
private theorem two_mul_abs_le_hermiteSummand {x : ℝ} {n : ℕ} {b : Prop} [Decidable b]
    (h : ¬(n = 0 ∧ (b ↔ x < 0))) : 2 * |x| ≤ |x| * (2 * n + 1) + if b then x else -x := by
  rw [hermiteSummand_eq]
  have h₀ : 0 ≤ 2 * |x| := by positivity
  split_ifs with hc
  · have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 fun hn ↦ h ⟨hn, hc⟩
    nlinarith
  · have : 0 ≤ 2 * |x| * n := by positivity
    linarith

/-- The eigenvalues of the Hermite eigenforms are nonnegative. -/
theorem diagonalQuadraticWittenEigenvalue_nonneg (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (k : ι → ℕ)
    (s : Finset ι) :
    0 ≤ diagonalQuadraticWittenEigenvalue a t k s :=
  mul_nonneg ht (Finset.sum_nonneg fun _ _ ↦ hermiteSummand_nonneg _ _ _)

/-- The eigenvalue of the ground state $`k = 0` in degree {lean}`s` is the ground state energy
$`t \sum_i |a_i|` of the oscillators plus the degree shift $`t \sum_i \pm a_i`. -/
theorem diagonalQuadraticWittenEigenvalue_zero (a : ι → ℝ) (t : ℝ) (s : Finset ι) :
    diagonalQuadraticWittenEigenvalue a t 0 s =
      ∑ i, t * |a i| + t * ∑ i, if i ∈ s then a i else -a i := by
  simp only [diagonalQuadraticWittenEigenvalue_def, Pi.zero_apply, CharP.cast_eq_zero, mul_zero,
    zero_add, mul_one, Finset.sum_add_distrib, mul_add, Finset.mul_sum]

/-- The ground state $`k = 0` in the degree {forward_lean}`s = {i | aᵢ < 0}` has eigenvalue zero. -/
@[simp]
theorem diagonalQuadraticWittenEigenvalue_zero_filter_neg (a : ι → ℝ) (t : ℝ) :
    diagonalQuadraticWittenEigenvalue a t 0 (Finset.univ.filter fun i ↦ a i < 0) = 0 := by
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  rcases lt_or_ge (a i) 0 with h | h
  · simp [h, abs_of_neg h]
  · simp [not_lt.2 h, abs_of_nonneg h]

/-- *The kernel of the harmonic-oscillator model.* If every $`a_i` is nonzero and $`t > 0`, the
eigenvalue of $`\Psi_{k,s}` vanishes exactly for the Gaussian ground state $`k = 0` in the degree
{forward_lean}`s = {i | aᵢ < 0}`, whose cardinality is the Morse index. -/
theorem diagonalQuadraticWittenEigenvalue_eq_zero_iff {a : ι → ℝ} (ha : ∀ i, a i ≠ 0) {t : ℝ}
    (ht : 0 < t) (k : ι → ℕ) (s : Finset ι) :
    diagonalQuadraticWittenEigenvalue a t k s = 0 ↔
      k = 0 ∧ s = Finset.univ.filter fun i ↦ a i < 0 := by
  rw [diagonalQuadraticWittenEigenvalue_def, mul_eq_zero, or_iff_right ht.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hermiteSummand_nonneg _ _ _]
  simp only [Finset.mem_univ, true_implies, hermiteSummand_eq_zero_iff (ha _), forall_and,
    funext_iff, Pi.zero_apply, Finset.ext_iff, Finset.mem_filter, true_and]

/-- *The spectral gap of the harmonic-oscillator model.* If $`c \le |a_i|` for every $`i`, every
Hermite eigenform other than the ground state has eigenvalue at least {lean}`2 * t * c`. -/
theorem two_mul_mul_le_diagonalQuadraticWittenEigenvalue {a : ι → ℝ} {t : ℝ} (ht : 0 ≤ t) {c : ℝ}
    (hc : ∀ i, c ≤ |a i|) {k : ι → ℕ} {s : Finset ι}
    (hks : ¬(k = 0 ∧ s = Finset.univ.filter fun i ↦ a i < 0)) :
    2 * t * c ≤ diagonalQuadraticWittenEigenvalue a t k s := by
  have : ∃ i, ¬(k i = 0 ∧ (i ∈ s ↔ a i < 0)) := by
    by_contra! h
    refine hks ⟨funext fun i ↦ (h i).1, Finset.ext fun i ↦ ?_⟩
    simpa using (h i).2
  obtain ⟨i, hi⟩ := this
  rw [diagonalQuadraticWittenEigenvalue_def]
  calc 2 * t * c ≤ t * (2 * |a i|) := by nlinarith [hc i]
    _ ≤ t * (|a i| * (2 * k i + 1) + if i ∈ s then a i else -a i) :=
        mul_le_mul_of_nonneg_left (two_mul_abs_le_hermiteSummand hi) ht
    _ ≤ t * ∑ j, (|a j| * (2 * k j + 1) + if j ∈ s then a j else -a j) :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hermiteSummand_nonneg _ _ _)
          (Finset.mem_univ i)) ht

/-- *The ground state is a Gaussian*: for $`t \ge 0`, the Hermite eigenform with $`k = 0` is
$`\pi^{-n/4} e^{-t \sum_i |a_i| x_i^2 / 2} dx^s`, with $`n` the dimension. -/
theorem diagonalQuadraticWittenEigenform_zero_apply (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) (s : Finset ι)
    (x : ι → ℝ) :
    diagonalQuadraticWittenEigenform a t 0 s x =
      (Real.exp (-(t * ∑ i, |a i| * x i ^ 2) / 2) / √(√Real.pi) ^ Fintype.card ι) •
        Pi.single s 1 := by
  rw [diagonalQuadraticWittenEigenform_apply]
  congr 1
  simp only [Pi.zero_apply, hermiteFunction_def, Polynomial.hermite_zero, map_one, one_mul,
    Nat.factorial_zero, Nat.cast_one, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum, mul_pow, Real.sq_sqrt (mul_nonneg ht (abs_nonneg _))]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The pointwise squared norm of the ground state is $`\pi^{-n/2} e^{-t \sum_i |a_i| x_i^2}`, for
$`t \ge 0` and $`n` the dimension. -/
theorem sum_sq_diagonalQuadraticWittenEigenform_zero_apply (a : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (s : Finset ι) (x : ι → ℝ) :
    ∑ s', diagonalQuadraticWittenEigenform a t 0 s x s' ^ 2 =
      Real.exp (-(t * ∑ i, |a i| * x i ^ 2)) / √Real.pi ^ Fintype.card ι := by
  -- The square of the Gaussian factor.
  have h : (Real.exp (-(t * ∑ i, |a i| * x i ^ 2) / 2) / √(√Real.pi) ^ Fintype.card ι) ^ 2 =
      Real.exp (-(t * ∑ i, |a i| * x i ^ 2)) / √Real.pi ^ Fintype.card ι := by
    rw [div_pow, ← Real.exp_natCast_mul, pow_right_comm, Real.sq_sqrt (Real.sqrt_nonneg _)]
    congr 2
    ring
  rw [diagonalQuadraticWittenEigenform_zero_apply a ht, ← h]
  simp [Pi.single_apply]

/-- *The translated ground state.* For $`t \ge 0`, the Witten Laplacian of the model
$`y \mapsto b + \sum_i a_i (y_i - p_i)^2 / 2` annihilates the translated ground state
$`\Psi_{0,s_0}(\cdot - p)` in the degree {forward_lean}`s₀ = {i | aᵢ < 0}`. -/
theorem euclideanWittenLaplacian_diagonalQuadraticWittenEigenform_zero_filter_neg_comp_sub
    (a p : ι → ℝ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    euclideanWittenLaplacian (fun y ↦ b + diagonalQuadratic a (y - p)) t
      (fun x ↦ diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)
        (x - p)) = 0 := by
  rw [euclideanWittenLaplacian_const_add]
  have h := euclideanWittenLaplacian_comp_add_right (diagonalQuadratic a) t
    (diagonalQuadraticWittenEigenform a t 0 (Finset.univ.filter fun i ↦ a i < 0)) (-p)
  simp only [← sub_eq_add_neg] at h
  rw [h, euclideanWittenLaplacian_diagonalQuadraticWittenEigenform a ht,
    diagonalQuadraticWittenEigenvalue_zero_filter_neg, zero_smul]
  funext _
  simp only [Pi.zero_apply]

end Eigenvalue

end Model

end TauCeti
