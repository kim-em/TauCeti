/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import Mathlib.Data.Finset.Sym
import TauCeti.Data.Sym.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.PowerSeries.Geometric.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating the complete homogeneous symmetric polynomial

The complete homogeneous symmetric polynomial $`h_d` in variables indexed by a finite type $`\sigma`
is the sum of all monomials of degree $`d`, one for each unordered $`d`-tuple of indices. Evaluating
it at a family $`f : \sigma \to R` therefore sums, over those unordered tuples, the product of the
values $`f` takes on the tuple: {forward}`TauCeti.eval_hsymm`.

In two variables the unordered $`d`-tuples are the $`d + 1` splittings counted by
{name}`TauCeti.symFinTwoEquiv`, and the evaluation reads $`h_d(x, y) = \sum_{i \le d} x^i y^{d-i}`:
{forward}`TauCeti.eval_hsymm_fin_two`.

Reading the unordered tuples as their multiplicity functions instead writes $`h_d` as the sum of the
monomials of degree $`d`, indexed by {name}`Finset.piAntidiag`:
{forward}`TauCeti.hsymm_eq_sum_piAntidiag`. Summed over all degrees, this is the generating function
$`\sum_n h_n t^n = \prod_i \sum_n x_i^n t^n`, the product over the variables of the geometric series
$`(1 - x_i t)^{-1}`: {forward}`TauCeti.mk_hsymm_eq_prod_mk_pow`, and
{forward}`TauCeti.mk_aeval_hsymm_eq_prod_mk_pow` at an arbitrary family of values. On the alphabet
$`\sigma \times \tau`, evaluated at products $`f_i g_j`, the factors with a fixed first index
multiply to $`\sum_m f_i^m h_m(g) t^m`, so $`h_n(f_i g_j)` is the sum of
$`\prod_i f_i^{l_i} h_{l_i}(g)` over the exponent vectors $`l` on $`\sigma` of total degree $`n`:
{forward}`TauCeti.aeval_hsymm_prod_eq_sum_finsuppAntidiag`. This is the first step of the Cauchy
identity for Schur polynomials.

Determinantal formulas such as Jacobi--Trudi index $`h` by integers, $`h_m` being $`0` for $`m < 0`;
reading a negative index as $`0` through a truncated subtraction of natural numbers would silently
give the wrong formula. {forward}`TauCeti.hsymmInt` is this integer-indexed complete homogeneous
symmetric polynomial.

## Main results

* {forward}`TauCeti.eval_hsymm` evaluates the complete homogeneous symmetric polynomial as a sum
  over the unordered $`d`-tuples of indices.
* {forward}`TauCeti.eval_hsymm_fin_two` reads that off in two variables:
  $`h_d(x, y) = \sum_{i \le d} x^i y^{d-i}`.
* {forward}`TauCeti.hsymm_eq_sum_piAntidiag` writes $`h_d` as the sum of the monomials of degree
  $`d`.
* {forward}`TauCeti.hsymm_eq_sum_monotone` writes $`h_d`, over a linearly ordered alphabet, as the
  sum of the monomials of the weakly increasing words of length $`d`.
* {forward}`TauCeti.mk_hsymm_eq_prod_mk_pow`: the generating function of the $`h_d`, and
  {forward}`TauCeti.mk_aeval_hsymm_eq_prod_mk_pow`, the same evaluated at an arbitrary family.
* {forward}`TauCeti.mk_aeval_hsymm_mul_prod_one_sub_C_mul_X`: over a commutative ring, the
  generating function of the values of the $`h_d` at a family $`\psi` is the inverse of
  $`\prod_i (1 - \psi_i t)`.
* {forward}`TauCeti.aeval_hsymm_prod_eq_sum_finsuppAntidiag`:
  $`h_n(f_i g_j) = \sum_l \prod_i f_i^{l_i} h_{l_i}(g)`.
* {forward}`TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule`: a product $`h_{\nu}` of complete
  homogeneous symmetric polynomials is symmetric and homogeneous of degree $`n` for a partition
  $`\nu` of $`n`.
* {forward}`TauCeti.hsymmInt`: the complete homogeneous symmetric polynomial $`h_m` of an integer
  degree $`m`, which is $`0` for $`m < 0`.
* {forward}`TauCeti.symmetricHsymm`: $`h_k` as an element of
  {name}`MvPolynomial.symmetricSubalgebra`.
-/

public section

namespace TauCeti

/-- *The complete homogeneous symmetric polynomial evaluated*: $`h_d(f)` is the sum, over the
unordered {lean}`d`-tuples of indices, of the product of the values {lean}`f` takes on the tuple. -/
theorem eval_hsymm {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring R] (f : σ → R)
    (d : ℕ) : MvPolynomial.eval f (MvPolynomial.hsymm σ R d)
      = ∑ s : Sym σ d, ((s : Multiset σ).map f).prod := by
  rw [MvPolynomial.hsymm, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_multiset_prod, Multiset.map_map]
  simp [Function.comp_def]

/-- *The complete homogeneous symmetric polynomial in two variables*: $`h_d(x, y)` is the sum of
all $`d + 1` monomials $`x^i y^{d-i}` of degree {lean}`d`. -/
theorem eval_hsymm_fin_two {R : Type*} [CommSemiring R] (f : Fin 2 → R) (d : ℕ) :
    MvPolynomial.eval f (MvPolynomial.hsymm (Fin 2) R d)
      = ∑ i ∈ Finset.range (d + 1), f 0 ^ i * f 1 ^ (d - i) := by
  rw [eval_hsymm, ← Fin.sum_univ_eq_sum_range _ (d + 1),
    ← Equiv.sum_comp (symFinTwoEquiv d).symm]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [coe_symFinTwoEquiv_symm_apply]
  simp

/-- *The monomial expansion of the complete homogeneous symmetric polynomial*: $`h_d` is the sum of
the monomials $`\prod_i X_i ^ {\gamma_i}` over the exponent vectors $`\gamma` of total degree
{lean}`d`. This is the multiplicity-function form of {name}`MvPolynomial.hsymm`, whose summands are
indexed by the unordered {lean}`d`-tuples of variables. -/
theorem hsymm_eq_sum_piAntidiag {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] (d : ℕ) :
    MvPolynomial.hsymm σ R d =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset σ) d,
        ∏ i, (MvPolynomial.X i : MvPolynomial σ R) ^ γ i := by
  rw [← Finset.map_sym_eq_piAntidiag, Finset.sum_map, Finset.sym_univ, MvPolynomial.hsymm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_multiset_map_count]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]

/-- *$`h_d` as a sum over weakly increasing words*: over a linearly ordered alphabet, $`h_d` is the
sum of the monomials $`x_{f 0} \cdots x_{f (d-1)}` over the weakly increasing words
$`f : \operatorname{Fin}(d) \to \sigma`, which list the unordered {lean}`d`-tuples of variables in
sorted order ({name}`Sym.monotoneEquiv`).
-/
theorem hsymm_eq_sum_monotone (σ : Type*) [Fintype σ] [LinearOrder σ] (R : Type*)
    [CommSemiring R] (d : ℕ) [DecidablePred (Monotone : (Fin d → σ) → Prop)] :
    MvPolynomial.hsymm σ R d = ∑ f : Fin d → σ with Monotone f, ∏ i, MvPolynomial.X (f i) := by
  rw [MvPolynomial.hsymm, Finset.sum_subtype _ (p := Monotone) (F := inferInstance)
      fun f => by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ f)],
    ← (Sym.monotoneEquiv σ d).sum_comp]
  simp only [Sym.monotoneEquiv_apply, Sym.val_eq_coe, Sym.coe_ofFn, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

/-- *The generating function of the complete homogeneous symmetric polynomials*:
$`\sum_n h_n t^n = \prod_i \sum_n x_i^n t^n`, as power series over {lean}`MvPolynomial σ R`. Each
factor is the geometric series $`(1 - x_i t)^{-1}`, so the coefficient of $`t^n` collects one
monomial of degree $`n` for every exponent vector. -/
theorem mk_hsymm_eq_prod_mk_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] :
    PowerSeries.mk (fun n => MvPolynomial.hsymm σ R n) =
      ∏ i, PowerSeries.mk fun n => (MvPolynomial.X i : MvPolynomial σ R) ^ n := by
  ext d
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_prod, hsymm_eq_sum_piAntidiag, Finset.finsuppAntidiag,
    Finset.sum_map, ← Finset.sum_attach (Finset.piAntidiag Finset.univ d)]
  simp

/-- *The generating function of the complete homogeneous symmetric polynomials, evaluated*:
$`\sum_n h_n(\psi) t^n = \prod_i \sum_n \psi_i^n t^n` for a family {lean}`ψ` in a commutative
{lean}`R`-algebra {lean}`S`, as power series over {lean}`S`. This is
{name}`TauCeti.mk_hsymm_eq_prod_mk_pow` with the variables evaluated at {lean}`ψ`. -/
theorem mk_aeval_hsymm_eq_prod_mk_pow {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun n => MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R n)) =
      ∏ i, PowerSeries.mk fun n => ψ i ^ n := by
  ext d
  have h := congrArg (fun F => MvPolynomial.aeval ψ (PowerSeries.coeff d F))
    (mk_hsymm_eq_prod_mk_pow (σ := σ) R)
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod, map_sum, map_prod, map_pow,
    MvPolynomial.aeval_X] using h

/-- *The generating function of the $`h_n` at a family of values is the inverse of
$`\prod_i (1 - \psi_i t)`*, for a family {lean}`ψ` in a commutative ring {lean}`S`. -/
theorem mk_aeval_hsymm_mul_prod_one_sub_C_mul_X {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommRing S] [Algebra R S] (ψ : σ → S) :
    PowerSeries.mk (fun n => MvPolynomial.aeval ψ (MvPolynomial.hsymm σ R n)) *
      ∏ i, (1 - PowerSeries.C (ψ i) * PowerSeries.X) = 1 := by
  rw [mk_aeval_hsymm_eq_prod_mk_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ψ i)

/-- *$`h_n` of the products $`f_i g_j`, grouped by the first index*: substituting $`f_i g_j` for the
variable indexed by $`(i, j)` in $`h_n` on the alphabet $`\sigma \times \tau` gives
$`\sum_l \prod_i f_i^{l_i} h_{l_i}(g)`, the sum running over the exponent vectors $`l` on {lean}`σ`
of total degree {lean}`n`. In generating-function form, the product of the geometric series
$`(1 - f_i g_j t)^{-1}` over all pairs is computed one $`i` at a time, the factors with a fixed $`i`
multiplying to $`\sum_m f_i^m h_m(g) t^m`. -/
theorem aeval_hsymm_prod_eq_sum_finsuppAntidiag {σ τ R S : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] [CommSemiring R] [CommSemiring S] [Algebra R S] (f : σ → S)
    (g : τ → S) (n : ℕ) :
    MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2) (MvPolynomial.hsymm (σ × τ) R n) =
      ∑ l ∈ Finset.finsuppAntidiag Finset.univ n,
        ∏ i, f i ^ l i * MvPolynomial.aeval g (MvPolynomial.hsymm τ R (l i)) := by
  have hscale (i : σ) (m : ℕ) : f i ^ m * MvPolynomial.aeval g (MvPolynomial.hsymm τ R m) =
      MvPolynomial.aeval (fun j => f i * g j) (MvPolynomial.hsymm τ R m) := by
    simpa only [MvPolynomial.aeval_def] using
      ((MvPolynomial.isHomogeneous_hsymm m).eval₂_const_mul (algebraMap R S) g (f i)).symm
  have h : PowerSeries.mk (fun m => MvPolynomial.aeval (fun p : σ × τ => f p.1 * g p.2)
      (MvPolynomial.hsymm (σ × τ) R m)) =
      ∏ i, PowerSeries.mk fun m => f i ^ m * MvPolynomial.aeval g (MvPolynomial.hsymm τ R m) := by
    simp only [hscale, mk_aeval_hsymm_eq_prod_mk_pow, Fintype.prod_prod_type]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_prod] using
    congrArg (PowerSeries.coeff n) h

/-- *A product of complete homogeneous symmetric polynomials is symmetric and homogeneous*: for a
partition {lean}`ν` of {lean}`n`, $`h_{\nu} = \prod_i h_{\nu_i}` lies in
{lean}`TauCeti.symmetricHomogeneousSubmodule σ R n`, each factor $`h_{\nu_i}` being symmetric and
homogeneous of degree $`\nu_i`. -/
theorem hsymmPart_mem_symmetricHomogeneousSubmodule {σ R : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] {n : ℕ} (ν : n.Partition) :
    MvPolynomial.hsymmPart σ R ν ∈ symmetricHomogeneousSubmodule σ R n := by
  rw [MvPolynomial.hsymmPart]
  simpa only [Multiset.map_id, ν.parts_sum] using
    ν.parts.prod_map_mem_symmetricHomogeneousSubmodule id (MvPolynomial.hsymm σ R)
      fun k _ => mem_symmetricHomogeneousSubmodule.mpr
        ⟨MvPolynomial.hsymm_isSymmetric σ R k, MvPolynomial.isHomogeneous_hsymm k⟩

section hsymmInt

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The *complete homogeneous symmetric polynomial of integer degree* {lean}`m`: $`h_m` for
$`m \ge 0` and $`0` for $`m < 0`. This is the indexing determinantal formulas such as Jacobi--Trudi
use. -/
noncomputable def hsymmInt (m : ℤ) : MvPolynomial σ R :=
  if 0 ≤ m then MvPolynomial.hsymm σ R m.toNat else 0

variable {σ R}

/-- In a nonnegative degree, {name}`TauCeti.hsymmInt` is {name}`MvPolynomial.hsymm`. -/
@[simp]
theorem hsymmInt_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    hsymmInt σ R m = MvPolynomial.hsymm σ R m.toNat := by
  simp [hsymmInt, hm]

/-- In a negative degree, {name}`TauCeti.hsymmInt` vanishes. -/
@[simp]
theorem hsymmInt_of_neg {m : ℤ} (hm : m < 0) : hsymmInt σ R m = 0 := by
  simp [hsymmInt, not_le.mpr hm]

/-- In a natural-number degree, {name}`TauCeti.hsymmInt` is {name}`MvPolynomial.hsymm`. -/
theorem hsymmInt_natCast (n : ℕ) : hsymmInt σ R n = MvPolynomial.hsymm σ R n := by
  simp [hsymmInt]

/-- $`h_0 = 1`. -/
theorem hsymmInt_zero : hsymmInt σ R 0 = 1 := by
  simp

/-- Changing the coefficients along a ring homomorphism preserves {name}`TauCeti.hsymmInt`. -/
@[simp]
theorem map_hsymmInt {S : Type*} [CommSemiring S] (m : ℤ) (f : R →+* S) :
    MvPolynomial.map f (hsymmInt σ R m) = hsymmInt σ S m := by
  unfold hsymmInt
  split_ifs <;> simp [MvPolynomial.map_hsymm]

/-- Renaming the variables along a bijection preserves {name}`TauCeti.hsymmInt`. -/
@[simp]
theorem rename_hsymmInt {τ : Type*} [Fintype τ] [DecidableEq τ] (m : ℤ) (e : σ ≃ τ) :
    MvPolynomial.rename e (hsymmInt σ R m) = hsymmInt τ R m := by
  unfold hsymmInt
  split_ifs <;> simp [MvPolynomial.rename_hsymm]

/-- {name}`TauCeti.hsymmInt` is symmetric in every degree. -/
theorem hsymmInt_isSymmetric (m : ℤ) : (hsymmInt σ R m).IsSymmetric := by
  unfold hsymmInt
  split_ifs
  · exact MvPolynomial.hsymm_isSymmetric σ R _
  · exact MvPolynomial.IsSymmetric.zero

end hsymmInt

section symmetricHsymm

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommSemiring R]

/-- The complete homogeneous symmetric polynomial {lean}`MvPolynomial.hsymm σ R k`, as an element of
{name}`MvPolynomial.symmetricSubalgebra`. -/
noncomputable def symmetricHsymm (k : ℕ) : MvPolynomial.symmetricSubalgebra σ R :=
  ⟨MvPolynomial.hsymm σ R k, MvPolynomial.hsymm_isSymmetric σ R k⟩

variable {σ R}

@[simp, norm_cast]
theorem coe_symmetricHsymm (k : ℕ) :
    (symmetricHsymm σ R k : MvPolynomial σ R) = MvPolynomial.hsymm σ R k :=
  (rfl)

end symmetricHsymm

end TauCeti
