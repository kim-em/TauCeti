/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.Analysis.Calculus.BumpFunction.Normed
public import TauCeti.Analysis.Calculus.IteratedFDeriv.IntegrationByParts
public import TauCeti.Analysis.Calculus.Taylor.Pairing.Basic
public import TauCeti.Analysis.Calculus.Taylor.Polynomial
public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.MeasureTheory.Function.Lp.Restriction
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.LinearAlgebra.Multilinear.Basis
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The averaged Taylor polynomial on $`L^1` and $`L^p`

Classically, $`\operatorname{taylorPolynomial}(m, u, y, x)` requires $`m` derivatives of $`u` at
$`y` (in Lean the definition uses Mathlib's totalized {name}`iteratedFDeriv`, where higher-order
derivatives default to $`0` at non-differentiable steps while its constant term remains $`u(y)`, and
integration by parts assumes ambient $`\operatorname{ContDiffAt}(\mathbb{R}, m, u, y)` at every
$`y \in \operatorname{tsupport}(\varphi)`). Following Sobolev and Brenner–Scott (Chapter 4, §4.1),
averaging against a $`C^m` compactly supported cutoff $`\varphi` and integrating every
$`y`-derivative onto $`z \mapsto \Bigl(\prod_l (x(I(l)) - z(I(l)))\Bigr) \cdot \varphi(z)` yields
the *averaged Taylor kernel* $`\operatorname{averagedTaylorKernel}(\varphi, m, x, y)`:

$`\Psi_m(x, y) = \sum_{j = 0}^m \frac{(-1)^j}{j!} \sum_{I : \operatorname{Fin} j \to \iota} D_{e_{I(0)}, \ldots, e_{I(j - 1)}} \Bigl(z \mapsto \Bigl(\prod_l (x(I(l)) - z(I(l)))\Bigr) \cdot \varphi(z)\Bigr)(y)`.

Because the derivatives act on the kernel rather than the input $`f`, whenever $`\varphi` is $`C^m`
with compact support:

1. $`x \mapsto \Psi_m(x, y)` lies in {forward_lean}`TauCeti.polynomialsDegLE ι m`.
2. Pairing against $`\Psi_m` defines {forward}`TauCeti.averagedTaylorPolynomial`, a continuous
   linear map
   {forward_lean}`MeasureTheory.Lp ℝ 1 (μ : MeasureTheory.Measure (EuclideanSpace ℝ ι)) →L[ℝ] TauCeti.polynomialsDegLE ι m`
   for any Borel measure $`\mu`, and {forward}`TauCeti.averagedTaylorPolynomialLp`, a continuous
   linear map
   {forward_lean}`MeasureTheory.Lp ℝ p (μ : MeasureTheory.Measure (EuclideanSpace ℝ ι)) →L[ℝ] TauCeti.polynomialsDegLE ι m`
   ({forward_lean}`MeasureTheory.IsFiniteMeasureOnCompacts (μ : MeasureTheory.Measure (EuclideanSpace ℝ ι))`,
   $`1 \le p`, agreeing with
   {forward (full := TauCeti.averagedTaylorPolynomial)}`averagedTaylorPolynomial` at $`p = 1`). Both
   factor through restriction to any superset of $`\operatorname{tsupport}(\varphi)`
   ({forward}`TauCeti.averagedTaylorPolynomial_eq_comp_LpToLpRestrictCLM` and
   {forward}`TauCeti.averagedTaylorPolynomialLp_eq_comp_LpToL1RestrictCLM`).
3. Both operators expand into the weighted {name}`iteratedFDeriv` pairing form matching
   {name (scope := "TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor")}`TauCeti.Wkp.iteratedFDeriv_sum_setIntegral_iteratedFDeriv`,
   using only $`L^1`/$`L^p` membership and cutoff regularity.
4. On an additive Haar measure $`\mu`, when $`u` is ambient $`C^m` at every point of
   $`\operatorname{tsupport}(\varphi)`, integration by parts gives
   $`Q^m f(x) = \int \operatorname{taylorPolynomial}(m, u, y, x) \, \varphi(y) \, d\mu(y)`,
   reproducing every {forward_lean (ns := TauCeti)}`q ∈ polynomialsDegLE ι m` in $`L^1` of the
   restriction of $`\mu` to $`\Omega` / $`L^p` of the restriction of $`\mu` to $`\Omega` whenever
   $`\operatorname{tsupport}(\varphi) \subseteq \Omega` and $`\int \varphi(y) \, d\mu(y) = 1`.

Limit of polynomial reproduction: on {forward_lean}`EuclideanSpace ℝ ι` with an additive Haar
measure $`\mu` and an even $`C^1` compactly supported cutoff $`\varphi` supported in $`B`, the
order-$`1` operator {forward}`TauCeti.averagedTaylorPolynomial` for the restriction of $`\mu` to
$`B` and the cutoff $`\varphi` sends $`x \mapsto (x i)^2` (when $`L^1` on $`B`) to
$`-\int (y(i))^2 \, \varphi(y) \, d\mu(y)`
({forward}`TauCeti.averagedTaylorPolynomial_sq_one_of_even`), so order-$`1` averaging with the bump
{name}`TauCeti.ballBump` at $`0` of radius $`\rho` (from hρ), normalized against $`\mu` fails to
reproduce $`x \mapsto (x i)^2`
({forward}`TauCeti.averagedTaylorPolynomial_normed_ballBump_sq_one_ne_self`), whereas
{forward (full := TauCeti.averagedTaylorPolynomial_toLp_eq_self)}`averagedTaylorPolynomial_toLp_eq_self`
reproduces any $`L^1`-admissible quadratic at order $`2` whenever $`\int \varphi(y) \, d\mu(y) = 1`
(in particular for the bump {name}`TauCeti.ballBump` at $`0` of radius $`\rho` (from hρ), normalized
against $`\mu`).

## Main definitions

* {forward}`TauCeti.averagedTaylorKernelTerm`, {forward}`TauCeti.averagedTaylorKernel`: order-$`j`
  summand (specializing {name}`TauCeti.taylorKernelTerm` to {name}`EuclideanSpace.basisFun`) and
  total kernel $`\Psi_m`.
* {forward}`TauCeti.averagedTaylorPolynomial`, {forward}`TauCeti.averagedTaylorPolynomialLp`:
  continuous linear operators into {forward_lean (ns := TauCeti)}`polynomialsDegLE ι m` on
  $`L^1(\mu)` and $`L^p(\mu)` ($`1 \le p`).

## Main results

* {forward}`TauCeti.averagedTaylorKernelTerm_zero`, {forward}`TauCeti.averagedTaylorKernel_one`,
  {forward}`TauCeti.averagedTaylorKernel_mem_polynomialsDegLE`: order-$`0` simp normal form,
  explicit $`m = 1` formula, and polynomial-degree membership in $`x`.
* {forward}`TauCeti.averagedTaylorPolynomial_eq_comp_LpToLpRestrictCLM`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_eq_comp_LpToL1RestrictCLM`: factorization through
  restriction to any superset of $`\operatorname{tsupport}(\varphi)`.
* {forward}`TauCeti.setIntegral_mul_averagedTaylorKernel_eq_sum_setIntegral_iteratedFDeriv`,
  {forward}`TauCeti.averagedTaylorPolynomial_eq_sum_integral_iteratedFDeriv`,
  {forward}`TauCeti.averagedTaylorPolynomial_restrict_eq_sum_setIntegral_iteratedFDeriv`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_eq_sum_integral_iteratedFDeriv`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_one`: weighted {name}`iteratedFDeriv` pairing
  identities and $`p = 1` specialization.
* {forward}`TauCeti.averagedTaylorPolynomialLp_ofExponentLEL`: lowering the exponent does not change
  the averaged Taylor polynomial.
* {forward}`TauCeti.integral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial`,
  {forward}`TauCeti.averagedTaylorPolynomial_eq_integral_taylorPolynomial`,
  {forward}`TauCeti.averagedTaylorPolynomial_restrict_eq_integral_taylorPolynomial`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_eq_integral_taylorPolynomial`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial`,
  {forward}`TauCeti.averagedTaylorPolynomial_toLp_eq_self`,
  {forward}`TauCeti.averagedTaylorPolynomialLp_toLp_eq_self`:
  Haar-measure integration by parts and polynomial reproduction.
* {forward}`TauCeti.sub_setIntegral_smul_taylorPolynomial_eq_setIntegral_smul_sub`: the error of
  averaging Taylor polynomials against a weight of integral one is the average of the Taylor
  remainders.
* {forward}`TauCeti.averagedTaylorPolynomial_sq_one_of_even`,
  {forward}`TauCeti.averagedTaylorPolynomial_normed_ballBump_sq_one_ne_self`,
  {forward}`TauCeti.averagedTaylorPolynomial_zero_halfBall_eq_half`: coordinate-quadratic and
  half-ball examples.

## References

* Susanne C. Brenner and L. Ridgway Scott, _The Mathematical Theory of Finite Element Methods_,
  3rd ed., Springer (2008), Chapter 4, §§4.1–4.2 (Definition 4.1.3 and Proposition 4.1.9).
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace TauCeti

section Kernel

variable {ι : Type*} [Fintype ι]

/-- List of coordinate basis directions $`[e_{I 0}, \ldots, e_{I (j - 1)}]` in
{lean}`EuclideanSpace ℝ ι`. -/
private def coordDirections {j : ℕ} (I : Fin j → ι) : List (EuclideanSpace ℝ ι) :=
  List.ofFn fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)

/-- Single-multi-index test function
$`z \mapsto \Bigl(\prod_l (x(I(l)) - z(I(l)))\Bigr) \cdot \varphi(z)` differentiated in
{forward}`averagedTaylorKernel`. -/
private def kernelTestTerm (φ : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    {j : ℕ} (I : Fin j → ι) (z : EuclideanSpace ℝ ι) : ℝ :=
  (∏ l : Fin j, (x (I l) - z (I l))) * φ z

private theorem contDiff_kernelTestTerm {φ : EuclideanSpace ℝ ι → ℝ} {n : ℕ∞ω}
    (hφ : ContDiff ℝ n φ) (x : EuclideanSpace ℝ ι) {j : ℕ} (I : Fin j → ι) :
    ContDiff ℝ n (kernelTestTerm φ x I) :=
  (contDiff_prod fun l _ ↦ contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (I l)).contDiff).mul hφ

/-- Order-{lean}`j` weighted summand of {forward}`averagedTaylorKernel`, specializing
{name}`TauCeti.taylorKernelTerm` to the standard coordinate orthonormal basis
{lean}`EuclideanSpace.basisFun ι ℝ`. -/
def averagedTaylorKernelTerm (φ : EuclideanSpace ℝ ι → ℝ) (j : ℕ)
    (x y : EuclideanSpace ℝ ι) : ℝ :=
  taylorKernelTerm (EuclideanSpace.basisFun ι ℝ) φ j x y

/-- Explicit coordinate formula for {name}`averagedTaylorKernelTerm`. -/
theorem averagedTaylorKernelTerm_def (φ : EuclideanSpace ℝ ι → ℝ) (j : ℕ)
    (x y : EuclideanSpace ℝ ι) :
    averagedTaylorKernelTerm φ j x y =
      ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι,
          iteratedFDerivAlong ℝ (List.ofFn fun l ↦ EuclideanSpace.basisFun ι ℝ (I l))
            (fun z ↦ (∏ l : Fin j, (x (I l) - z (I l))) * φ z) y := by
  simp [averagedTaylorKernelTerm, taylorKernelTerm_def, EuclideanSpace.basisFun_inner,
    Function.comp_def]

/-- At order $`0`, {name}`averagedTaylorKernelTerm` reduces to {lean}`φ y`. -/
@[simp]
theorem averagedTaylorKernelTerm_zero (φ : EuclideanSpace ℝ ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    averagedTaylorKernelTerm φ 0 x y = φ y :=
  taylorKernelTerm_zero (EuclideanSpace.basisFun ι ℝ) φ x y

/-- *Averaged Taylor kernel.* For a cutoff {lean}`φ : EuclideanSpace ℝ ι → ℝ`, order
$`m : \mathbb{N}`, target point {lean}`x`, and integration variable {lean}`y`,
{lean}`fun y ↦ averagedTaylorKernel φ m x y` is the formal adjoint of
$`u \mapsto (y \mapsto \operatorname{taylorPolynomial}(m, u, y, x))` applied to {lean}`φ`. -/
def averagedTaylorKernel (φ : EuclideanSpace ℝ ι → ℝ) (m : ℕ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), averagedTaylorKernelTerm φ j x y

theorem averagedTaylorKernel_def (φ : EuclideanSpace ℝ ι → ℝ) (m : ℕ)
    (x y : EuclideanSpace ℝ ι) :
    averagedTaylorKernel φ m x y =
      ∑ j ∈ Finset.range (m + 1), averagedTaylorKernelTerm φ j x y := by rfl

/-- At order $`0`, the averaged Taylor kernel is simply {lean}`φ y` (independent of {lean}`x`). -/
@[simp]
theorem averagedTaylorKernel_zero (φ : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    averagedTaylorKernel φ 0 x y = φ y := by
  simp [averagedTaylorKernel_def]

/-- Recurrence separating the top-order derivative sum of {name}`averagedTaylorKernel`. -/
theorem averagedTaylorKernel_succ (φ : EuclideanSpace ℝ ι → ℝ) (m : ℕ)
    (x y : EuclideanSpace ℝ ι) :
    averagedTaylorKernel φ (m + 1) x y =
      averagedTaylorKernel φ m x y + averagedTaylorKernelTerm φ (m + 1) x y := by
  simp only [averagedTaylorKernel_def, Finset.sum_range_succ]

/-- Explicit first-order formula: when {lean}`φ` is differentiable at {lean}`y`,
{lean}`averagedTaylorKernel φ 1 x y = (1 + Fintype.card ι : ℝ) * φ y - fderiv ℝ φ y (x - y)`. -/
theorem averagedTaylorKernel_one {φ : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hφ : DifferentiableAt ℝ φ y) (x : EuclideanSpace ℝ ι) :
    averagedTaylorKernel φ 1 x y =
      (1 + Fintype.card ι : ℝ) * φ y - fderiv ℝ φ y (x - y) := by
  classical
  set b := EuclideanSpace.basisFun ι ℝ
  have hsum : (∑ I : Fin 1 → ι,
      iteratedFDerivAlong ℝ (List.ofFn fun l ↦ b (I l))
        (fun z ↦ (∏ l : Fin 1, (x (I l) - z (I l))) * φ z) y) =
      ∑ i : ι, ((x i - y i) * fderiv ℝ φ y (b i) - φ y) := by
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hderiv := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).const_sub (x i)).fun_mul hφ.hasFDerivAt
    simp [hderiv.fderiv, b, EuclideanSpace.basisFun_apply]; ring
  have hlin : ∑ i : ι, (x i - y i) * fderiv ℝ φ y (b i) = fderiv ℝ φ y (x - y) := by
    conv_rhs => rw [← b.sum_repr (x - y), map_sum]
    simp [b]
  rw [averagedTaylorKernel_succ, averagedTaylorKernel_zero, averagedTaylorKernelTerm_def,
    hsum, Finset.sum_sub_distrib, hlin]
  simp; ring

/-- For every target point {lean}`x`, the support in $`y` of {lean}`averagedTaylorKernel φ m x` is
contained in {lean}`tsupport φ`. -/
theorem tsupport_averagedTaylorKernel_subset (φ : EuclideanSpace ℝ ι → ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ ι) :
    tsupport (averagedTaylorKernel φ m x) ⊆ tsupport φ := by
  refine closure_minimal (fun y hy ↦ by_contra fun hyφ ↦ Function.mem_support.mp hy ?_)
    (isClosed_tsupport φ)
  rw [averagedTaylorKernel_def]
  exact Finset.sum_eq_zero fun j _ ↦ image_eq_zero_of_notMem_tsupport fun h ↦
    hyφ (tsupport_taylorKernelTerm_subset (EuclideanSpace.basisFun ι ℝ) φ j x h)

/-- Compact support of {lean}`φ` passes to {lean}`fun y ↦ averagedTaylorKernel φ m x y` for every
{lean}`x`.
-/
theorem hasCompactSupport_averagedTaylorKernel {φ : EuclideanSpace ℝ ι → ℝ}
    (hsupp : HasCompactSupport φ) (m : ℕ) (x : EuclideanSpace ℝ ι) :
    HasCompactSupport (averagedTaylorKernel φ m x) :=
  hsupp.of_isClosed_subset (isClosed_tsupport _) (tsupport_averagedTaylorKernel_subset φ m x)

/-- If {lean}`φ` is $`C^n` and $`k + m \le n`, then {lean}`fun y ↦ averagedTaylorKernel φ m x y` is
$`C^k`. -/
theorem contDiff_averagedTaylorKernel_right {φ : EuclideanSpace ℝ ι → ℝ} {n k : ℕ∞ω} {m : ℕ}
    (hφ : ContDiff ℝ n φ) (hkm : k + m ≤ n) (x : EuclideanSpace ℝ ι) :
    ContDiff ℝ k (averagedTaylorKernel φ m x) := by
  unfold averagedTaylorKernel averagedTaylorKernelTerm
  exact ContDiff.sum fun j hj ↦ contDiff_taylorKernelTerm_right (EuclideanSpace.basisFun ι ℝ) hφ
    ((add_le_add_right (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k).trans
      hkm) x

/-- If {lean}`φ` is $`C^m`, then {lean}`fun y ↦ averagedTaylorKernel φ m x y` is continuous for
every {lean}`x`. -/
theorem continuous_averagedTaylorKernel_right {φ : EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    (hφ : ContDiff ℝ m φ) (x : EuclideanSpace ℝ ι) :
    Continuous (averagedTaylorKernel φ m x) :=
  (contDiff_averagedTaylorKernel_right (k := 0) hφ (by simp) x).continuous

/-- Undifferentiated $`x`-independent factor in the monomial expansion of {name}`taylorKernelTerm`.
-/
private def kernelMonomialTerm (φ : EuclideanSpace ℝ ι → ℝ) {j : ℕ} (I : Fin j → ι)
    (S : Finset (Fin j)) (z : EuclideanSpace ℝ ι) : ℝ :=
  (∏ l ∈ Finset.univ \ S, -⟪EuclideanSpace.basisFun ι ℝ (I l), z⟫_ℝ) * φ z

private theorem contDiff_kernelMonomialTerm {φ : EuclideanSpace ℝ ι → ℝ} {n : ℕ∞ω}
    (hφ : ContDiff ℝ n φ) {j : ℕ} (I : Fin j → ι) (S : Finset (Fin j)) :
    ContDiff ℝ n (kernelMonomialTerm φ I S) :=
  ((contDiff_prod fun l _ ↦
    (innerSL ℝ (EuclideanSpace.basisFun ι ℝ (I l))).contDiff.neg).of_le le_top).mul hφ

/-- Auxiliary $`x`-independent weight appearing when $`\prod_l (x(I(l)) - z(I(l)))` is expanded into
monomials in $`x`. -/
private def kernelMonomialWeight (φ : EuclideanSpace ℝ ι → ℝ) {j : ℕ} (I : Fin j → ι)
    (S : Finset (Fin j)) (y : EuclideanSpace ℝ ι) : ℝ :=
  iteratedFDerivAlong ℝ (List.ofFn (EuclideanSpace.basisFun ι ℝ ∘ I))
    (kernelMonomialTerm φ I S) y

private theorem contDiff_kernelMonomialWeight {φ : EuclideanSpace ℝ ι → ℝ} {m j : ℕ}
    (hφ : ContDiff ℝ m φ) (hj : j ≤ m) (I : Fin j → ι) (S : Finset (Fin j)) :
    ContDiff ℝ 0 (kernelMonomialWeight φ I S) :=
  (contDiff_kernelMonomialTerm hφ I S).iteratedFDerivAlong _ (by simp [hj])

private theorem hasCompactSupport_kernelMonomialWeight {φ : EuclideanSpace ℝ ι → ℝ}
    (hsupp : HasCompactSupport φ) {j : ℕ} (I : Fin j → ι) (S : Finset (Fin j)) :
    HasCompactSupport (kernelMonomialWeight φ I S) :=
  (hsupp.mul_left).iteratedFDerivAlong ℝ _

/-- Monomial expansion of {lean}`averagedTaylorKernel φ m x y` separating the {lean}`x`-monomials
from the {lean}`y`-weights, reusing {name}`TauCeti.iteratedFDerivAlong_prod_inner_sub_mul_eq_sum`.
-/
private theorem averagedTaylorKernel_eq_sum_monomial {φ : EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    (hφ : ContDiff ℝ m φ) (x y : EuclideanSpace ℝ ι) :
    averagedTaylorKernel φ m x y =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
          (∏ l ∈ S, x (I l)) * kernelMonomialWeight φ I S y := by
  simp_rw [averagedTaylorKernel, averagedTaylorKernelTerm, taylorKernelTerm_def]
  refine Finset.sum_congr rfl fun j hj ↦ congrArg _ (Finset.sum_congr rfl fun I _ ↦ ?_)
  have hlen : (List.ofFn (EuclideanSpace.basisFun ι ℝ ∘ I)).length ≤ (m : ℕ∞ω) := by
    simp only [List.length_ofFn, Nat.cast_le]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [iteratedFDerivAlong_prod_inner_sub_mul_eq_sum (𝕜 := ℝ) Finset.univ
      (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) hφ
      (List.ofFn (EuclideanSpace.basisFun ι ℝ ∘ I)) hlen x y]
  refine Finset.sum_congr rfl fun S _ ↦ congrArg (· * kernelMonomialWeight φ I S y) ?_
  simp [EuclideanSpace.basisFun_inner]

/-- Monomial basis function {lean}`fun x : EuclideanSpace ℝ ι ↦ ∏ l ∈ S, x (I l)` packaged in
{lean}`polynomialsDegLE ι m` for $`j \le m`. -/
private def kernelMonomialElem (m : ℕ) {j : ℕ} (hj : j ≤ m) (I : Fin j → ι)
    (S : Finset (Fin j)) : polynomialsDegLE ι m :=
  ⟨fun x ↦ ∏ l ∈ S, x (I l),
    polynomialsDegLE_mono ι ((Finset.card_le_univ S).trans (by simpa using hj))
      (prod_coord_mem_polynomialsDegLE S I)⟩

/-- Shared weighted $`(j, I, S)` monomial assembler for both scalar coefficients (into
{lean}`polynomialsDegLE ι m`) and continuous-linear coefficients (into
continuous $`\mathbb{R}`-linear maps from $`F` to {lean}`polynomialsDegLE ι m`). -/
private def assembleKernelMonomial {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (m : ℕ) (term : ∀ j : Fin (m + 1), (Fin j → ι) → Finset (Fin j) → M) : M :=
  ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) •
    ∑ I : Fin j → ι, ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset, term j I S

/-- Pointwise evaluation of the scalar monomial assembler. -/
private theorem assembleKernelMonomial_apply (m : ℕ)
    (coeff : ∀ j : Fin (m + 1), (Fin j → ι) → Finset (Fin j) → ℝ) (x : EuclideanSpace ℝ ι) :
    ((assembleKernelMonomial (M := polynomialsDegLE ι m) m (fun j I S ↦
        coeff j I S • kernelMonomialElem m (Nat.le_of_lt_succ j.isLt) I S) :
      polynomialsDegLE ι m) : EuclideanSpace ℝ ι → ℝ) x =
      ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) / ((j : ℕ).factorial : ℝ)) *
        ∑ I : Fin j → ι, ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
          (∏ l ∈ S, x (I l)) * coeff j I S := by
  simp only [assembleKernelMonomial, Submodule.coe_sum, Finset.sum_apply,
    SetLike.val_smul, Pi.smul_apply, smul_eq_mul, kernelMonomialElem, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦
    Finset.sum_congr rfl fun S _ ↦ by ring

/-- Pointwise evaluation of the continuous-linear-map monomial assembler via
{name (full := ContinuousLinearMap.smulRight)}`smulRight`. -/
private theorem assembleKernelMonomial_clm_apply {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ)
    (coeff : ∀ j : Fin (m + 1), (Fin j → ι) → Finset (Fin j) → (F →L[ℝ] ℝ))
    (f : F) (x : EuclideanSpace ℝ ι) :
    ((assembleKernelMonomial m (fun j I S ↦
        (coeff j I S).smulRight (kernelMonomialElem m (Nat.le_of_lt_succ j.isLt) I S)) f :
      polynomialsDegLE ι m) : EuclideanSpace ℝ ι → ℝ) x =
      ((assembleKernelMonomial (M := polynomialsDegLE ι m) m (fun j I S ↦
        (coeff j I S f) • kernelMonomialElem m (Nat.le_of_lt_succ j.isLt) I S) :
        polynomialsDegLE ι m) : EuclideanSpace ℝ ι → ℝ) x := by
  simp [assembleKernelMonomial]

/-- For every fixed {lean}`y`, if {lean}`φ` is $`C^m`, the map
{lean}`fun x ↦ averagedTaylorKernel φ m x y` is a polynomial of total degree at most {lean}`m`. -/
theorem averagedTaylorKernel_mem_polynomialsDegLE {φ : EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    (hφ : ContDiff ℝ m φ) (y : EuclideanSpace ℝ ι) :
    (fun x ↦ averagedTaylorKernel φ m x y) ∈ polynomialsDegLE ι m := by
  let P : polynomialsDegLE ι m := assembleKernelMonomial m fun j I S ↦
    kernelMonomialWeight φ I S y • kernelMonomialElem m (Nat.le_of_lt_succ j.isLt) I S
  convert P.property using 1
  ext x; dsimp only [P]
  rw [averagedTaylorKernel_eq_sum_monomial hφ, ← Fin.sum_univ_eq_sum_range,
    assembleKernelMonomial_apply]

end Kernel

section Operator

variable {ι : Type*} [Fintype ι]

private theorem memLp_top_kernelMonomialWeight (μ : Measure (EuclideanSpace ℝ ι)) {m j : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hj : j ≤ m) (I : Fin j → ι) (S : Finset (Fin j)) :
    MemLp (kernelMonomialWeight φ I S) ∞ μ :=
  (contDiff_kernelMonomialWeight hφ hj I S).continuous.memLp_top_of_hasCompactSupport
    (hasCompactSupport_kernelMonomialWeight hsupp I S) μ

/-- Monomial expansion of
$`x \mapsto \int f(y) \, \operatorname{averagedTaylorKernel}(\varphi, m, x, y) \, d\mu(y)`,
integrating {name}`TauCeti.averagedTaylorKernel_eq_sum_monomial` termwise. -/
private theorem integral_mul_averagedTaylorKernel_eq_sum_monomial
    {μ : Measure (EuclideanSpace ℝ ι)} {m : ℕ} {φ f : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hf : Integrable f μ) :
    (fun x ↦ ∫ y, f y * averagedTaylorKernel φ m x y ∂μ) =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) •
        ∑ I : Fin j → ι, ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
          (∫ y, f y * kernelMonomialWeight φ I S y ∂μ) •
            fun x : EuclideanSpace ℝ ι ↦ ∏ l ∈ S, x (I l) := by
  ext x
  have hint_w {j : ℕ} (hj : j ≤ m) (I : Fin j → ι) (S : Finset (Fin j)) :
      Integrable (fun y ↦ f y * kernelMonomialWeight φ I S y) μ :=
    (hf.mul_of_top_right (memLp_top_kernelMonomialWeight μ hφ hsupp hj I S)).congr
      (.of_forall fun _ ↦ mul_comm _ _)
  have hint_S {j : ℕ} (hj : j ≤ m) (I : Fin j → ι) (S : Finset (Fin j)) :
      Integrable (fun y ↦ (∏ l ∈ S, x (I l)) * (f y * kernelMonomialWeight φ I S y)) μ :=
    (hint_w hj I S).const_mul _
  have hint_j (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      Integrable (fun y ↦ ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
          (∏ l ∈ S, x (I l)) * (f y * kernelMonomialWeight φ I S y)) μ := by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (integrable_finsetSum _ fun I _ ↦ integrable_finsetSum _ fun S _ ↦
      hint_S hjm I S).const_mul _
  have hpt (y : EuclideanSpace ℝ ι) : f y * averagedTaylorKernel φ m x y =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∑ S ∈ (Finset.univ : Finset (Fin j)).powerset,
          (∏ l ∈ S, x (I l)) * (f y * kernelMonomialWeight φ I S y) := by
    rw [averagedTaylorKernel_eq_sum_monomial hφ x y]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦
      Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ hint_j]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_const_mul, integral_finsetSum _ fun I _ ↦
    integrable_finsetSum _ fun S _ ↦ hint_S hjm I S]
  refine congrArg _ (Finset.sum_congr rfl fun I _ ↦ ?_)
  rw [integral_finsetSum _ fun S _ ↦ hint_S hjm I S]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [integral_const_mul, mul_comm]

/-- Since {lean}`fun y ↦ averagedTaylorKernel φ m x y` is supported in {lean}`tsupport φ`,
integrating $`f(y) \cdot \operatorname{averagedTaylorKernel}(\varphi, m, x, y)` over any superset
{lean}`s` of {lean}`tsupport φ` equals the full-space integral. -/
theorem setIntegral_mul_averagedTaylorKernel_eq_integral
    {μ : Measure (EuclideanSpace ℝ ι)} {s : Set (EuclideanSpace ℝ ι)}
    {m : ℕ} {φ f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hs : tsupport φ ⊆ s) :
    ∫ y in s, f y * averagedTaylorKernel φ m x y ∂μ =
      ∫ y, f y * averagedTaylorKernel φ m x y ∂μ :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    simp [image_eq_zero_of_notMem_tsupport
      fun h ↦ hy (hs (tsupport_averagedTaylorKernel_subset φ m x h))]

/-- Express pairing against {name}`averagedTaylorKernel` on a set {lean}`s` containing
{lean}`tsupport φ` in the weighted {name}`iteratedFDeriv` pairing form matching
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor")}`TauCeti.Wkp.iteratedFDeriv_sum_setIntegral_iteratedFDeriv`,
assuming only local integrability of {lean}`f` on {lean}`s` and $`C^m` compact support of {lean}`φ`.
-/
theorem setIntegral_mul_averagedTaylorKernel_eq_sum_setIntegral_iteratedFDeriv
    {μ : Measure (EuclideanSpace ℝ ι)} {s : Set (EuclideanSpace ℝ ι)}
    {m : ℕ} {φ f : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hs : tsupport φ ⊆ s)
    (hf : LocallyIntegrableOn f s μ) (x : EuclideanSpace ℝ ι) :
    ∫ y in s, f y * averagedTaylorKernel φ m x y ∂μ =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y in s,
          iteratedFDeriv ℝ j (fun z ↦
            (∏ l : Fin j, ⟪EuclideanSpace.basisFun ι ℝ (I l), x - z⟫_ℝ) * φ z)
            y (EuclideanSpace.basisFun ι ℝ ∘ I) * f y ∂μ := by
  have hint (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      IntegrableOn (fun y ↦ averagedTaylorKernelTerm φ j x y * f y) s μ := by
    have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (hf.integrable_smul_left_of_hasCompactSupport
      (contDiff_taylorKernelTerm_right (EuclideanSpace.basisFun ι ℝ) hφ
        (by rw [zero_add]; exact hjm) x).continuous.continuousOn
      (hasCompactSupport_taylorKernelTerm (EuclideanSpace.basisFun ι ℝ) hsupp j x)
      ((tsupport_taylorKernelTerm_subset (EuclideanSpace.basisFun ι ℝ) φ j x).trans
        hs)).integrableOn
  have hpt : (fun y ↦ f y * averagedTaylorKernel φ m x y) = fun y ↦
      ∑ j ∈ Finset.range (m + 1), averagedTaylorKernelTerm φ j x y * f y := funext fun y ↦ by
    rw [mul_comm, averagedTaylorKernel_def, Finset.sum_mul]
  rw [hpt, integral_finsetSum _ fun j hj ↦ hint j hj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : (j : ℕ∞ω) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact setIntegral_taylorKernelTerm_mul_eq (EuclideanSpace.basisFun ι ℝ) (hφ.of_le hjm) hsupp hs
    hf x

/-- Scalar continuous linear functional
{lean}`fun f : EuclideanSpace ℝ ι → ℝ ↦ ∫ y, f y * kernelMonomialWeight φ I S y ∂μ` via Mathlib's
$`L^1`–$`L^{\infty}` Hölder pairing {name}`ContinuousLinearMap.lpPairing`. -/
private def kernelMonomialPairing (μ : Measure (EuclideanSpace ℝ ι)) (m : ℕ)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    {j : ℕ} (hj : j ≤ m) (I : Fin j → ι) (S : Finset (Fin j)) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 1 (∞ : ℝ≥0∞)).flip
    ((memLp_top_kernelMonomialWeight μ hφ hsupp hj I S).toLp (kernelMonomialWeight φ I S))

private theorem kernelMonomialPairing_apply (μ : Measure (EuclideanSpace ℝ ι)) (m : ℕ)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    {j : ℕ} (hj : j ≤ m) (I : Fin j → ι) (S : Finset (Fin j)) (f : Lp ℝ 1 μ) :
    kernelMonomialPairing μ m hφ hsupp hj I S f =
      ∫ y, f y * kernelMonomialWeight φ I S y ∂μ := by
  rw [kernelMonomialPairing, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae
    ((memLp_top_kernelMonomialWeight μ hφ hsupp hj I S).coeFn_toLp.mono fun y hy ↦ by
      simp [hy])

/-- *The averaged Taylor polynomial on $`L^1`.* For any Borel measure {lean}`μ` on
{lean}`EuclideanSpace ℝ ι` and any $`C^m` compactly supported cutoff {lean}`φ`, this continuous
linear map into {lean}`polynomialsDegLE ι m` sends {forward_lean}`f ∈ Lp ℝ 1 μ` to the polynomial
whose value at $`x` is
$`\int f(y) \, \operatorname{averagedTaylorKernel}(\varphi, m, x, y) \, d\mu(y)`
({forward}`TauCeti.averagedTaylorPolynomial_apply`), constructed by pairing $`f` against each
{name}`kernelMonomialWeight` and lifting via {name}`ContinuousLinearMap.smulRight`. -/
def averagedTaylorPolynomial (μ : Measure (EuclideanSpace ℝ ι)) (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) :
    Lp ℝ 1 μ →L[ℝ] polynomialsDegLE ι m :=
  assembleKernelMonomial m fun j I S ↦
    (kernelMonomialPairing μ m hφ hsupp (Nat.le_of_lt_succ j.isLt) I S).smulRight
      (kernelMonomialElem m (Nat.le_of_lt_succ j.isLt) I S)

/-- Pointwise evaluation formula for {name}`averagedTaylorPolynomial`. -/
@[simp]
theorem averagedTaylorPolynomial_apply (μ : Measure (EuclideanSpace ℝ ι)) (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ 1 μ) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial μ m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, f y * averagedTaylorKernel φ m x y ∂μ := by
  have hexp := congrFun (integral_mul_averagedTaylorKernel_eq_sum_monomial hφ hsupp
    (L1.integrable_coeFn f)) x
  rw [averagedTaylorPolynomial, assembleKernelMonomial_clm_apply, assembleKernelMonomial_apply,
    hexp, ← Fin.sum_univ_eq_sum_range]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kernelMonomialPairing_apply]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (Finset.sum_congr rfl fun I _ ↦
    Finset.sum_congr rfl fun S _ ↦ mul_comm _ _)

/-- Factoring {name}`averagedTaylorPolynomial` on $`L^1(\mu)` through {name}`LpToLpRestrictCLM` onto
any set {lean}`s` containing {lean}`tsupport φ`. -/
theorem averagedTaylorPolynomial_eq_comp_LpToLpRestrictCLM
    {μ : Measure (EuclideanSpace ℝ ι)} {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : tsupport φ ⊆ s) :
    averagedTaylorPolynomial μ m φ hφ hsupp =
      (averagedTaylorPolynomial (μ.restrict s) m φ hφ hsupp).comp
        (LpToLpRestrictCLM (EuclideanSpace ℝ ι) ℝ ℝ μ 1 s) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, averagedTaylorPolynomial_apply]
  rw [integral_congr_ae ((LpToLpRestrictCLM_coeFn ℝ s f).mono fun y hy ↦ by rw [hy]),
    setIntegral_mul_averagedTaylorKernel_eq_integral hs]

/-- Weighted {name}`iteratedFDeriv` pairing evaluation formula for {name}`averagedTaylorPolynomial`
on $`L^1(\mu)`, requiring only $`L^1` membership and cutoff regularity. -/
theorem averagedTaylorPolynomial_eq_sum_integral_iteratedFDeriv
    (μ : Measure (EuclideanSpace ℝ ι)) (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ 1 μ) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial μ m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y,
          iteratedFDeriv ℝ j (fun z ↦
            (∏ l : Fin j, ⟪EuclideanSpace.basisFun ι ℝ (I l), x - z⟫_ℝ) * φ z)
            y (EuclideanSpace.basisFun ι ℝ ∘ I) * f y ∂μ := by
  rw [averagedTaylorPolynomial_apply, ← setIntegral_univ,
    setIntegral_mul_averagedTaylorKernel_eq_sum_setIntegral_iteratedFDeriv hφ hsupp
      (subset_univ _) ((L1.integrable_coeFn f).locallyIntegrable.locallyIntegrableOn Set.univ) x]
  simp_rw [setIntegral_univ]

/-- Weighted {name}`iteratedFDeriv` pairing evaluation formula for {name}`averagedTaylorPolynomial`
on $`L^1` of the restriction of $`\mu` to $`\Omega`, matching
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor")}`TauCeti.Wkp.iteratedFDeriv_sum_setIntegral_iteratedFDeriv`.
-/
theorem averagedTaylorPolynomial_restrict_eq_sum_setIntegral_iteratedFDeriv
    {μ : Measure (EuclideanSpace ℝ ι)} {Ω : Set (EuclideanSpace ℝ ι)} {m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ 1 (μ.restrict Ω)) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y in Ω,
          iteratedFDeriv ℝ j (fun z ↦
            (∏ l : Fin j, ⟪EuclideanSpace.basisFun ι ℝ (I l), x - z⟫_ℝ) * φ z)
            y (EuclideanSpace.basisFun ι ℝ ∘ I) * f y ∂μ :=
  averagedTaylorPolynomial_eq_sum_integral_iteratedFDeriv (μ.restrict Ω) m φ hφ hsupp f x

/-- If {lean}`φ` is $`C^m` and compactly supported, integrating any {lean}`Integrable f μ` against
{lean}`averagedTaylorKernel φ m` produces a polynomial of total degree at most {lean}`m`. -/
theorem integral_mul_averagedTaylorKernel_mem_polynomialsDegLE
    {μ : Measure (EuclideanSpace ℝ ι)} {m : ℕ} {φ f : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hf : Integrable f μ) :
    (fun x ↦ ∫ y, f y * averagedTaylorKernel φ m x y ∂μ) ∈ polynomialsDegLE ι m := by
  have hf1 : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf
  have heq : (fun x ↦ ∫ y, f y * averagedTaylorKernel φ m x y ∂μ) =
      (averagedTaylorPolynomial μ m φ hφ hsupp (hf1.toLp f) : EuclideanSpace ℝ ι → ℝ) := by
    ext x
    rw [averagedTaylorPolynomial_apply]
    exact integral_congr_ae (hf1.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [heq]
  exact (averagedTaylorPolynomial μ m φ hφ hsupp (hf1.toLp f)).property

section AddHaar

variable {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]

private theorem integrable_mul_iteratedFDerivAlong_kernelTestTerm
    {m j : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y) (hj : j ≤ m) (x : EuclideanSpace ℝ ι)
    (I : Fin j → ι) :
    Integrable
      (fun y ↦ u y * iteratedFDerivAlong ℝ (coordDirections I) (kernelTestTerm φ x I) y) μ := by
  unfold kernelTestTerm
  have hcont : ContDiff ℝ m (fun z ↦ (∏ l : Fin j, (x (I l) - z (I l))) * φ z) :=
    contDiff_kernelTestTerm hφ x I
  simpa only [smul_eq_mul] using
    (hcont.iteratedFDerivAlong (m := 0) (coordDirections I)
      (by simp only [coordDirections, List.length_ofFn, zero_add]; exact_mod_cast hj)).continuous
      |>.integrable_smul_of_continuousOn (hsupp.mul_left.iteratedFDerivAlong ℝ _)
      ((tsupport_iteratedFDerivAlong_subset ℝ _ _).trans tsupport_mul_subset_right)
      fun y hy ↦ (hu y hy).continuousAt.continuousWithinAt

private theorem integrable_iteratedFDeriv_mul_kernelTestTerm
    {m j : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y) (hj : j ≤ m) (x : EuclideanSpace ℝ ι)
    (I : Fin j → ι) :
    Integrable (fun y ↦
      iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) *
        kernelTestTerm φ x I y) μ := by
  unfold kernelTestTerm
  have ha : ContinuousOn (fun y ↦
      iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l))) (tsupport φ) :=
    fun y hy ↦ ((continuous_eval_const _).continuousAt.comp
      ((hu y hy).continuousAt_iteratedFDeriv (by exact_mod_cast hj))).continuousWithinAt
  simpa only [smul_eq_mul, kernelTestTerm] using
    (contDiff_kernelTestTerm hφ x I).continuous.integrable_smul_of_continuousOn
      hsupp.mul_left tsupport_mul_subset_right ha

/-- Single-$`(j, I)` integration-by-parts identity moving {lean}`coordDirections I` from
{lean}`kernelTestTerm φ x I` onto {lean}`u` and identifying the reversed directional derivative with
$`\operatorname{iteratedFDeriv}(\mathbb{R}, j, u, y)`. -/
private theorem averagedTaylor_ibp_term
    {m j : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y) (hj : j ≤ m) (x : EuclideanSpace ℝ ι)
    (I : Fin j → ι) :
    ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
      (∫ y, u y * iteratedFDerivAlong ℝ (coordDirections I) (kernelTestTerm φ x I) y ∂μ) =
    (j.factorial : ℝ)⁻¹ * ∫ y,
      iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) *
        kernelTestTerm φ x I y ∂μ := by
  unfold kernelTestTerm
  set b := EuclideanSpace.basisFun ι ℝ
  have hlen : (coordDirections I).length = j := List.length_ofFn
  have hibp := integral_mul_iteratedFDerivAlong_eq (μ := μ) (coordDirections I)
    (f := u) (g := fun z ↦ (∏ l : Fin j, (x (I l) - z (I l))) * φ z)
    (fun y hy ↦ by
      rw [hlen]; exact (hu y (tsupport_mul_subset_right hy)).of_le (by exact_mod_cast hj))
    ((contDiff_kernelTestTerm hφ x I).of_le (by rw [hlen]; exact_mod_cast hj)) hsupp.mul_left
  rw [hlen] at hibp
  have hpt : (fun y ↦
      iteratedFDerivAlong ℝ (coordDirections I).reverse u y *
        ((∏ l : Fin j, (x (I l) - y (I l))) * φ y)) =
      fun y ↦ iteratedFDeriv ℝ j u y (fun l ↦ b (I l)) *
        ((∏ l : Fin j, (x (I l) - y (I l))) * φ y) := by
    ext y; by_cases hy : y ∈ tsupport φ
    · have huy : ContDiffAt ℝ j u y := (hu y hy).of_le (by exact_mod_cast hj)
      rw [(List.reverse_perm (coordDirections I)).iteratedFDerivAlong_eq_of_contDiffAt huy
          (by simp [List.length_reverse, hlen])]
      simp only [coordDirections, huy.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv le_rfl, b]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [hibp, hpt, ← mul_assoc, div_mul_eq_mul_div, ← mul_pow]; norm_num

/-- Expanding {lean}`∫ y, u y * averagedTaylorKernel φ m x y ∂μ` into its finite $`(j, I)` sum of
individual derivative integrals. -/
private theorem integral_mul_averagedTaylorKernel_eq_sum_ibp
    {m : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y) (x : EuclideanSpace ℝ ι) :
    ∫ y, u y * averagedTaylorKernel φ m x y ∂μ =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y,
          u y * iteratedFDerivAlong ℝ (coordDirections I) (kernelTestTerm φ x I) y ∂μ := by
  have hpt (y : EuclideanSpace ℝ ι) : u y * averagedTaylorKernel φ m x y =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι,
          u y * iteratedFDerivAlong ℝ (coordDirections I) (kernelTestTerm φ x I) y := by
    simp_rw [averagedTaylorKernel_def, averagedTaylorKernelTerm_def]
    simp only [Finset.mul_sum, mul_left_comm]
    rfl
  simp_rw [hpt]
  exact MeasureTheory.integral_sum_mul_sum (Finset.range (m + 1))
    (fun j ↦ (Finset.univ : Finset (Fin j → ι)))
    (fun j ↦ (-1 : ℝ) ^ j / (j.factorial : ℝ))
    (fun j I y ↦ u y * iteratedFDerivAlong ℝ (coordDirections I) (kernelTestTerm φ x I) y)
    fun j hj I _ ↦ integrable_mul_iteratedFDerivAlong_kernelTestTerm hφ hsupp hu
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x I

/-- *Kernel-adjoint identity for the averaged Taylor kernel.* On {lean}`EuclideanSpace ℝ ι` with an
additive Haar measure {lean}`μ`, if {lean}`φ` is $`C^m` with compact support and {lean}`u` is $`C^m`
at every point of {lean}`tsupport φ`, then pairing {lean}`u` against
{lean}`averagedTaylorKernel φ m x` recovers the cutoff average of the classical {lean}`m`-th Taylor
polynomial of {lean}`u`. -/
theorem integral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial
    {m : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y) (x : EuclideanSpace ℝ ι) :
    ∫ y, u y * averagedTaylorKernel φ m x y ∂μ =
      ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
  rw [integral_mul_averagedTaylorKernel_eq_sum_ibp hφ hsupp hu x]
  calc
    -- Move derivatives from `kernelTestTerm` onto `u` term by term.
    (∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y,
          u y * iteratedFDerivAlong ℝ (coordDirections I) (kernelTestTerm φ x I) y ∂μ)
      = ∑ j ∈ Finset.range (m + 1), (j.factorial : ℝ)⁻¹ *
          ∑ I : Fin j → ι,
            ∫ y, iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) *
              kernelTestTerm φ x I y ∂μ :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ ↦ averagedTaylor_ibp_term hφ hsupp hu
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x I
    -- Pull the finite `(j, I)` sums back inside the integral.
    _ = ∫ y, (∑ j ∈ Finset.range (m + 1), (j.factorial : ℝ)⁻¹ *
          ∑ I : Fin j → ι,
            iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) *
              kernelTestTerm φ x I y) ∂μ :=
        (MeasureTheory.integral_sum_mul_sum (Finset.range (m + 1))
          (fun j ↦ (Finset.univ : Finset (Fin j → ι))) (fun j ↦ (j.factorial : ℝ)⁻¹)
          (fun j I y ↦ iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) *
            kernelTestTerm φ x I y)
          fun j hj I _ ↦ integrable_iteratedFDeriv_mul_kernelTestTerm hφ hsupp hu
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x I).symm
    -- Reassemble the coordinate sums into `taylorPolynomial m u y x * φ y`.
    _ = ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
        congr 1; ext y; rw [taylorPolynomial_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hcoord : iteratedFDeriv ℝ j u y (fun _ ↦ x - y) =
            ∑ I : Fin j → ι, (∏ l : Fin j, (x (I l) - y (I l))) *
              iteratedFDeriv ℝ j u y (fun l ↦ EuclideanSpace.basisFun ι ℝ (I l)) := by
          simpa only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
            EuclideanSpace.basisFun_repr, PiLp.sub_apply, ContinuousMultilinearMap.coe_coe,
            smul_eq_mul] using
            (iteratedFDeriv ℝ j u y).toMultilinearMap.apply_eq_sum_prod_repr_smul
              (fun _ ↦ (EuclideanSpace.basisFun ι ℝ).toBasis) (fun _ ↦ x - y)
        rw [smul_eq_mul, hcoord, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun I _ ↦ by simp only [kernelTestTerm]; ring

/-- Shared representative-replacement and kernel-adjoint step on {lean}`μ.restrict s`
({lean}`tsupport φ ⊆ s`). -/
private theorem setIntegral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial_of_ae_eq
    {s : Set (EuclideanSpace ℝ ι)} {m : ℕ} {φ f u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hs : tsupport φ ⊆ s)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y)
    (hf : f =ᵐ[μ.restrict s] u) (x : EuclideanSpace ℝ ι) :
    ∫ y in s, f y * averagedTaylorKernel φ m x y ∂μ =
      ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
  rw [integral_congr_ae (hf.mono fun y hy ↦ congrArg (· * averagedTaylorKernel φ m x y) hy),
    setIntegral_mul_averagedTaylorKernel_eq_integral hs]
  exact integral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial hφ hsupp hu x

/-- *Integration-by-parts identity for {name}`averagedTaylorPolynomial` on $`L^1(\mu)`.* On an
additive Haar measure {lean}`μ`, if {lean}`φ` is $`C^m` with compact support, {lean}`u` is ambient
$`C^m` at every point of {lean}`tsupport φ`, and {lean}`f =ᵐ[μ] u`, then
{lean}`averagedTaylorPolynomial μ m φ hφ hsupp f` evaluates to
{lean}`∫ y, taylorPolynomial m u y x * φ y ∂μ`. -/
theorem averagedTaylorPolynomial_eq_integral_taylorPolynomial
    {m : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y)
    {f : Lp ℝ 1 μ} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ] u) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial μ m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
  rw [averagedTaylorPolynomial_apply, ← setIntegral_univ]
  exact setIntegral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial_of_ae_eq
    hφ hsupp (subset_univ _) hu (by simpa using hf) x

/-- *Integration-by-parts identity for {name}`averagedTaylorPolynomial` on $`L^1` of the restriction
of $`\mu` to $`B`.* On an additive Haar measure {lean}`μ`, if {lean}`φ` is $`C^m` with compact
support {lean}`tsupport φ ⊆ B`, {lean}`u` is ambient $`C^m` at every point of {lean}`tsupport φ`,
and {lean}`f =ᵐ[μ.restrict B] u`, then {lean}`averagedTaylorPolynomial (μ.restrict B)` evaluates to
{lean}`∫ y, taylorPolynomial m u y x * φ y ∂μ`. -/
theorem averagedTaylorPolynomial_restrict_eq_integral_taylorPolynomial
    {B : Set (EuclideanSpace ℝ ι)} {m : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hB : tsupport φ ⊆ B)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y)
    {f : Lp ℝ 1 (μ.restrict B)} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict B] u)
    (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial (μ.restrict B) m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
  rw [averagedTaylorPolynomial_apply]
  exact setIntegral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial_of_ae_eq
    hφ hsupp hB hu hf x

/-- *Polynomial reproduction on $`L^1`.* If {lean}`tsupport φ ⊆ B` and {lean}`∫ y, φ y ∂μ = 1` for
an additive Haar measure {lean}`μ`, then
{lean}`averagedTaylorPolynomial (μ.restrict B) m φ hφ hsupp` reproduces every polynomial
{lean}`q ∈ polynomialsDegLE ι m` belonging to $`L^1(\mu|_B)`. -/
theorem averagedTaylorPolynomial_toLp_eq_self
    {B : Set (EuclideanSpace ℝ ι)} {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hB : tsupport φ ⊆ B)
    (hint1 : ∫ y, φ y ∂μ = 1) {q : EuclideanSpace ℝ ι → ℝ} (hq : q ∈ polynomialsDegLE ι m)
    (hqL1 : MemLp q 1 (μ.restrict B)) :
    averagedTaylorPolynomial (μ.restrict B) m φ hφ hsupp (hqL1.toLp q) = ⟨q, hq⟩ := by
  ext x
  rw [averagedTaylorPolynomial_restrict_eq_integral_taylorPolynomial hφ hsupp hB
    (fun _ _ ↦ (contDiff_of_mem_polynomialsDegLE hq).contDiffAt) hqL1.coeFn_toLp]
  simp [taylorPolynomial_eq_of_mem_polynomialsDegLE hq, integral_const_mul, hint1]

end AddHaar

section LpDomain

/-- *The averaged Taylor polynomial on $`L^p`.* For a measure {lean}`μ` finite on compact sets,
exponent $`1 \le p`, and $`C^m` compactly supported cutoff {lean}`φ`, this continuous linear
operator sends $`f \in L^p(\mu)` to
$`x \mapsto \int f(y) \, \operatorname{averagedTaylorKernel}(\varphi, m, x, y) \, d\mu(y)`,
constructed via {name}`Set.LpToL1RestrictCLM`. -/
def averagedTaylorPolynomialLp (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) :
    Lp ℝ p μ →L[ℝ] polynomialsDegLE ι m :=
  (averagedTaylorPolynomial (μ.restrict (tsupport φ)) m φ hφ hsupp).comp
    (Set.LpToL1RestrictCLM (𝕜 := ℝ) (tsupport φ) hsupp.measure_lt_top)

private theorem averagedTaylorPolynomialLp_def (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) :
    averagedTaylorPolynomialLp μ p m φ hφ hsupp =
      (averagedTaylorPolynomial (μ.restrict (tsupport φ)) m φ hφ hsupp).comp
        (Set.LpToL1RestrictCLM (𝕜 := ℝ) (tsupport φ) hsupp.measure_lt_top) := by rfl

/-- Unconditional integral evaluation formula for {name}`averagedTaylorPolynomialLp`. -/
@[simp]
theorem averagedTaylorPolynomialLp_apply (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasureOnCompacts μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ p μ) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp μ p m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, f y * averagedTaylorKernel φ m x y ∂μ := by
  simp only [averagedTaylorPolynomialLp_def, ContinuousLinearMap.comp_apply,
    averagedTaylorPolynomial_apply]
  rw [integral_congr_ae ((Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) (tsupport φ)
      hsupp.measure_lt_top f).mono fun y hy ↦ by rw [hy]),
    setIntegral_mul_averagedTaylorKernel_eq_integral Subset.rfl]

/-- At exponent $`p = 1`, {name}`averagedTaylorPolynomialLp` coincides with
{name}`averagedTaylorPolynomial`. -/
@[simp]
theorem averagedTaylorPolynomialLp_one (μ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasureOnCompacts μ] (m : ℕ) (φ : EuclideanSpace ℝ ι → ℝ)
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) :
    averagedTaylorPolynomialLp μ 1 m φ hφ hsupp = averagedTaylorPolynomial μ m φ hφ hsupp := by
  ext f x; simp [averagedTaylorPolynomialLp_apply, averagedTaylorPolynomial_apply]

/-- Lowering the integrability exponent of an $`L^q` class does not change its averaged Taylor
polynomial. -/
@[simp]
theorem averagedTaylorPolynomialLp_ofExponentLEL {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p ≤ q) (m : ℕ) (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (f : Lp ℝ q μ) :
    averagedTaylorPolynomialLp μ p m φ hφ hsupp (Lp.ofExponentLEL ℝ ℝ hpq f) =
      averagedTaylorPolynomialLp μ q m φ hφ hsupp f := by
  ext x
  simp [averagedTaylorPolynomialLp_apply]

/-- Factoring {name}`averagedTaylorPolynomialLp` on $`L^p(\mu)` through
{name}`Set.LpToL1RestrictCLM` onto any finite-measure set {lean}`s` containing {lean}`tsupport φ`.
-/
theorem averagedTaylorPolynomialLp_eq_comp_LpToL1RestrictCLM
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasureOnCompacts μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    {s : Set (EuclideanSpace ℝ ι)} (hμs : μ s < (∞ : ℝ≥0∞)) (hs : tsupport φ ⊆ s) :
    averagedTaylorPolynomialLp μ p m φ hφ hsupp =
      (averagedTaylorPolynomial (μ.restrict s) m φ hφ hsupp).comp
        (Set.LpToL1RestrictCLM (𝕜 := ℝ) s hμs) := by
  ext f x
  simp only [averagedTaylorPolynomialLp_apply, ContinuousLinearMap.comp_apply,
    averagedTaylorPolynomial_apply]
  rw [integral_congr_ae ((Set.LpToL1RestrictCLM_coeFn (𝕜 := ℝ) s hμs f).mono
      fun y hy ↦ by rw [hy]),
    setIntegral_mul_averagedTaylorKernel_eq_integral hs]

/-- Weighted {name}`iteratedFDeriv` pairing evaluation formula for
{name}`averagedTaylorPolynomialLp` on $`L^p(\mu)`, requiring only $`L^p` membership and cutoff
regularity. -/
theorem averagedTaylorPolynomialLp_eq_sum_integral_iteratedFDeriv
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasureOnCompacts μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ) (φ : EuclideanSpace ℝ ι → ℝ)
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ p μ) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp μ p m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y,
          iteratedFDeriv ℝ j (fun z ↦
            (∏ l : Fin j, ⟪EuclideanSpace.basisFun ι ℝ (I l), x - z⟫_ℝ) * φ z)
            y (EuclideanSpace.basisFun ι ℝ ∘ I) * f y ∂μ := by
  rw [averagedTaylorPolynomialLp_apply, ← setIntegral_univ,
    setIntegral_mul_averagedTaylorKernel_eq_sum_setIntegral_iteratedFDeriv hφ hsupp
      (subset_univ _) (((Lp.memLp f).locallyIntegrable Fact.out).locallyIntegrableOn Set.univ) x]
  simp_rw [setIntegral_univ]

/-- Weighted {name}`iteratedFDeriv` pairing evaluation formula for
{name}`averagedTaylorPolynomialLp` on $`L^p` of the restriction of $`\mu` to $`\Omega`, matching
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.AveragedTaylor")}`TauCeti.Wkp.iteratedFDeriv_sum_setIntegral_iteratedFDeriv`.
-/
theorem averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasureOnCompacts μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ ι)} {m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (f : Lp ℝ p (μ.restrict Ω)) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp f :
      EuclideanSpace ℝ ι → ℝ) x =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ j / (j.factorial : ℝ)) *
        ∑ I : Fin j → ι, ∫ y in Ω,
          iteratedFDeriv ℝ j (fun z ↦
            (∏ l : Fin j, ⟪EuclideanSpace.basisFun ι ℝ (I l), x - z⟫_ℝ) * φ z)
            y (EuclideanSpace.basisFun ι ℝ ∘ I) * f y ∂μ :=
  averagedTaylorPolynomialLp_eq_sum_integral_iteratedFDeriv (μ.restrict Ω) p m φ hφ hsupp f x

/-- The averaged Taylor polynomial of $`f \in L^p(\mu|_{\Omega})`, evaluated at {lean}`x`, as the
sum over the orders $`r \le m` of the pairings of {lean}`f` with the Taylor kernel summands
{name}`TauCeti.taylorKernelTerm`, when the cutoff {lean}`φ` is supported in {lean}`Ω`. -/
theorem averagedTaylorPolynomialLp_restrict_apply_eq_sum
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasureOnCompacts μ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ ι)} {m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (f : Lp ℝ p (μ.restrict Ω)) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∑ r ∈ Finset.range (m + 1), ∫ y in Ω,
        taylorKernelTerm (EuclideanSpace.basisFun ι ℝ) φ r x y * f y ∂μ := by
  rw [averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv]
  refine Finset.sum_congr rfl fun r hr => ?_
  exact (setIntegral_taylorKernelTerm_mul_eq _
    (hφ.of_le (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))) hsupp hφs
    (Lp.locallyIntegrableOn f Fact.out) x).symm

/-- *Integration-by-parts identity for {name}`averagedTaylorPolynomialLp` on $`L^p(\mu)`.* On an
additive Haar measure {lean}`μ`, if {lean}`φ` is $`C^m` with compact support, {lean}`u` is ambient
$`C^m` at every point of {lean}`tsupport φ`, and {lean}`f =ᵐ[μ] u`, then
{lean}`averagedTaylorPolynomialLp μ p m φ hφ hsupp f` evaluates to
{lean}`∫ y, taylorPolynomial m u y x * φ y ∂μ`. -/
theorem averagedTaylorPolynomialLp_eq_integral_taylorPolynomial
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y)
    {f : Lp ℝ p μ} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ] u) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp μ p m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
  rw [averagedTaylorPolynomialLp_apply, ← setIntegral_univ]
  exact setIntegral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial_of_ae_eq
    hφ hsupp (subset_univ _) hu (by simpa using hf) x

/-- *Integration-by-parts identity for {name}`averagedTaylorPolynomialLp` on $`L^p` of the
restriction of $`\mu` to $`\Omega`.* On an additive Haar measure {lean}`μ`, if {lean}`φ` is $`C^m`
with compact support {lean}`tsupport φ ⊆ Ω`, {lean}`u` is ambient $`C^m` at every point of
{lean}`tsupport φ`, and {lean}`f =ᵐ[μ.restrict Ω] u`, then
{lean}`averagedTaylorPolynomialLp (μ.restrict Ω)` evaluates to
{lean}`∫ y, taylorPolynomial m u y x * φ y ∂μ`. -/
theorem averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ ι)}
    {m : ℕ} {φ u : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω)
    (hu : ∀ y ∈ tsupport φ, ContDiffAt ℝ m u y)
    {f : Lp ℝ p (μ.restrict Ω)} (hf : (f : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] u)
    (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp f : EuclideanSpace ℝ ι → ℝ) x =
      ∫ y, taylorPolynomial m u y x * φ y ∂μ := by
  rw [averagedTaylorPolynomialLp_apply]
  exact setIntegral_mul_averagedTaylorKernel_eq_integral_taylorPolynomial_of_ae_eq
    hφ hsupp hΩ hu hf x

/-- *Polynomial reproduction on $`L^p(\Omega)`.* If {lean}`tsupport φ ⊆ Ω` and
{lean}`∫ y, φ y ∂μ = 1` for an additive Haar measure {lean}`μ`, then
{lean}`averagedTaylorPolynomialLp (μ.restrict Ω)` reproduces every {lean}`q ∈ polynomialsDegLE ι m`
belonging to $`L^p(\mu|_{\Omega})`. In particular, when {lean}`Ω` is nonempty and star-shaped with
respect to $`\operatorname{ball}(x_0, \rho)` ($`0 < \rho`),
$`\operatorname{ball}(x_0, \rho) \subseteq \Omega` holds by
{name (scope := "TauCeti.Analysis.Convex.Star")}`Set.Nonempty.subset_of_forall_starConvex` and
$`\varphi` taken as the bump {name}`TauCeti.ballBump` at $`x_0` (from hρ), normalized against
$`\mu`, satisfies all cutoff hypotheses. -/
theorem averagedTaylorPolynomialLp_toLp_eq_self
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Set (EuclideanSpace ℝ ι)}
    {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hΩ : tsupport φ ⊆ Ω)
    (hint1 : ∫ y, φ y ∂μ = 1) {q : EuclideanSpace ℝ ι → ℝ} (hq : q ∈ polynomialsDegLE ι m)
    (hqLp : MemLp q p (μ.restrict Ω)) :
    averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (hqLp.toLp q) = ⟨q, hq⟩ := by
  ext x
  rw [averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial p hφ hsupp hΩ
    (fun _ _ ↦ (contDiff_of_mem_polynomialsDegLE hq).contDiffAt) hqLp.coeFn_toLp]
  simp [taylorPolynomial_eq_of_mem_polynomialsDegLE hq, integral_const_mul, hint1]

end LpDomain

end Operator

section AveragingError

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {Ω S : Set E} {u : E → F} {x : E}

/-- *The averaged Taylor error is the average of the Taylor remainders.* For a compact set {lean}`S`
of centres inside an open domain where {lean}`u` is $`C^m`, and a weight {lean}`ψ` continuous on
{lean}`S` with {lean}`∫ y in S, ψ y ∂μ = 1`, the error at {lean}`x` of averaging the
degree-{lean}`m` Taylor polynomials against {lean}`ψ` is the {lean}`ψ`-weighted average of the
Taylor remainders. -/
theorem sub_setIntegral_smul_taylorPolynomial_eq_setIntegral_smul_sub {m : ℕ} {ψ : E → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ m u Ω) (hS : IsCompact S) (hSΩ : S ⊆ Ω)
    (hψ : ContinuousOn ψ S) (hψ1 : ∫ y in S, ψ y ∂μ = 1) :
    u x - ∫ y in S, ψ y • taylorPolynomial m u y x ∂μ =
      ∫ y in S, ψ y • (u x - taylorPolynomial m u y x) ∂μ := by
  have hi : IntegrableOn (fun y ↦ ψ y • taylorPolynomial m u y x) S μ :=
    (hψ.smul ((continuousOn_taylorPolynomial_center hΩ hu x).mono hSΩ)).integrableOn_compact hS
  have hc : IntegrableOn (fun y ↦ ψ y • u x) S μ :=
    (hψ.smul (continuousOn_const (c := u x))).integrableOn_compact hS
  simp_rw [smul_sub]
  rw [integral_sub hc hi, integral_smul_const, hψ1, one_smul]

end AveragingError

section Examples

/-! ### Explicit evaluations on coordinate quadratics and half-balls -/

variable {ι : Type*} [Fintype ι]

/-- On {lean}`EuclideanSpace ℝ ι` with an additive Haar measure {lean}`μ`, if {lean}`φ` is $`C^1`,
compactly supported in {lean}`B`, and even ({lean}`∀ y, φ (-y) = φ y`), then for every coordinate
$`i : \iota` such that $`z \mapsto (z i)^2` belongs to $`L^1(\mu|_B)`, the first-order averaged
Taylor polynomial sends $`q(x) = (x i)^2` to the constant {lean}`-∫ y, (y i) ^ 2 * φ y ∂μ`. -/
theorem averagedTaylorPolynomial_sq_one_of_even
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {B : Set (EuclideanSpace ℝ ι)} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ (1 : ℕ) φ) (hsupp : HasCompactSupport φ) (hB : tsupport φ ⊆ B)
    (heven : ∀ y, φ (-y) = φ y) (i : ι)
    (hqL1 : MemLp (fun z : EuclideanSpace ℝ ι ↦ (z i) ^ 2) 1 (μ.restrict B))
    (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomial (μ.restrict B) 1 φ hφ hsupp
      (hqL1.toLp fun z ↦ (z i) ^ 2) : EuclideanSpace ℝ ι → ℝ) x =
      -∫ y, (y i) ^ 2 * φ y ∂μ := by
  let q₂ : EuclideanSpace ℝ ι → ℝ := fun z ↦ (z i) ^ 2
  have hq₂_smooth : ContDiff ℝ (1 : ℕ) q₂ := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2
  rw [averagedTaylorPolynomial_restrict_eq_integral_taylorPolynomial hφ hsupp hB
    (fun _ _ ↦ hq₂_smooth.contDiffAt) hqL1.coeFn_toLp]
  have htaylor (y : EuclideanSpace ℝ ι) :
      taylorPolynomial 1 q₂ y x = 2 * x i * y i - (y i) ^ 2 := by
    have hderiv := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i).pow 2
    simp [taylorPolynomial_succ, iteratedFDeriv_one_apply, q₂, hderiv.fderiv]; ring
  have hpi : Continuous (fun z : EuclideanSpace ℝ ι ↦ z i) :=
    PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i
  have hint1 : Integrable (fun y : EuclideanSpace ℝ ι ↦ 2 * x i * y i * φ y) μ :=
    ((continuous_const.mul hpi).mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i) ^ 2 * φ y) μ :=
    ((hpi.pow 2).mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  simp_rw [htaylor, sub_mul]
  rw [integral_sub hint1 hint2,
    MeasureTheory.integral_eq_zero_of_odd (g := fun y : EuclideanSpace ℝ ι ↦ 2 * x i * y i * φ y)
      (ae_of_all _ fun y ↦ by simp [heven y]), zero_sub]

/-- Limit of polynomial reproduction: on {lean}`Metric.ball 0 ρ` ($`0 < \rho`) in
{lean}`EuclideanSpace ℝ ι` with cutoff {lean}`(ballBump 0 hρ).normed μ` and any coordinate
$`i : \iota`, the order-$`1` averaged Taylor polynomial does *not* reproduce $`z \mapsto (z i)^2`
(whereas {name}`averagedTaylorPolynomial_toLp_eq_self` reproduces it at order $`2`). -/
theorem averagedTaylorPolynomial_normed_ballBump_sq_one_ne_self
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (i : ι) :
    let hqL1 : MemLp (fun z : EuclideanSpace ℝ ι ↦ (z i) ^ 2) 1 (μ.restrict (ball 0 ρ)) :=
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).pow 2).memLp_restrict_of_isBounded
        isBounded_ball 1
    (averagedTaylorPolynomial (μ.restrict (ball 0 ρ)) 1 ((ballBump 0 hρ).normed μ)
        ((ballBump 0 hρ).contDiff_normed (n := (1 : ℕ)))
        (ballBump 0 hρ).hasCompactSupport_normed
        (hqL1.toLp fun z ↦ (z i) ^ 2) : EuclideanSpace ℝ ι → ℝ) ≠
      fun z ↦ (z i) ^ 2 := by
  classical
  intro hqL1 heq
  set φ := (ballBump (0 : EuclideanSpace ℝ ι) hρ).normed μ
  have hval := congrFun heq 0
  rw [averagedTaylorPolynomial_sq_one_of_even ((ballBump 0 hρ).contDiff_normed (n := (1 : ℕ)))
      (ballBump 0 hρ).hasCompactSupport_normed (tsupport_normed_ballBump_subset_ball μ 0 hρ)
      (fun y ↦ (ballBump 0 hρ).normed_neg y) i hqL1 0,
    PiLp.zero_apply, zero_pow two_ne_zero] at hval
  let z₀ : EuclideanSpace ℝ ι := (ρ / 4) • EuclideanSpace.basisFun ι ℝ i
  have hz₀_ball : z₀ ∈ Function.support φ := by
    rw [(ballBump 0 hρ).support_normed_eq, ballBump_rOut, mem_ball_zero_iff, norm_smul,
      (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith
  have hz₀_coord : z₀ i = ρ / 4 := by simp [z₀, EuclideanSpace.basisFun_apply]
  have hpos : 0 < ∫ y : EuclideanSpace ℝ ι, (y i) ^ 2 * φ y ∂μ :=
    (((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).pow 2).mul
        (ballBump 0 hρ).continuous_normed).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := z₀) (ballBump 0 hρ).hasCompactSupport_normed.mul_left
      (fun y ↦ mul_nonneg (sq_nonneg _) ((ballBump 0 hρ).nonneg_normed y))
      (by
        rw [hz₀_coord]
        exact mul_ne_zero (pow_ne_zero 2 (by linarith)) (Function.mem_support.mp hz₀_ball))
  linarith

/-- Evaluating {name}`averagedTaylorPolynomial` at order $`0` with {lean}`(ballBump 0 hρ).normed μ`
on the discontinuous $`L^1` indicator of the positive half-ball
{lean}`{y ∈ ball (0 : EuclideanSpace ℝ ι) ρ | 0 ≤ y i}` yields the constant polynomial $`1 / 2`. -/
theorem averagedTaylorPolynomial_zero_halfBall_eq_half
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure] {ρ : ℝ} (hρ : 0 < ρ) (i : ι) :
    let hHm : MeasurableSet {y ∈ ball (0 : EuclideanSpace ℝ ι) ρ | 0 ≤ y i} :=
      measurableSet_ball.inter
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurableSet
    let hHfin : μ {y ∈ ball (0 : EuclideanSpace ℝ ι) ρ | 0 ≤ y i} ≠ (∞ : ℝ≥0∞) :=
      ((measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top).ne
    (averagedTaylorPolynomial μ 0 ((ballBump 0 hρ).normed μ)
      ((ballBump 0 hρ).contDiff_normed (n := (0 : ℕ)))
      (ballBump 0 hρ).hasCompactSupport_normed
      (indicatorConstLp 1 hHm hHfin (1 : ℝ)) : EuclideanSpace ℝ ι → ℝ) =
      fun _ ↦ (1 : ℝ) / 2 := by
  classical
  intro hHm hHfin
  set H : Set (EuclideanSpace ℝ ι) := {y ∈ ball 0 ρ | 0 ≤ y i}
  set φ := (ballBump (0 : EuclideanSpace ℝ ι) hρ).normed μ
  ext x; simp only [averagedTaylorPolynomial_apply, averagedTaylorKernel_zero]
  have hind : (fun y ↦ (indicatorConstLp 1 hHm hHfin (1 : ℝ)) y * φ y) =ᵐ[μ] H.indicator φ :=
    (indicatorConstLp_coeFn (μ := μ) (p := 1) (hs := hHm) (hμs := hHfin) (c := (1 : ℝ))).mono
      fun y hy ↦ by dsimp only; rw [hy, ← Set.indicator_mul_left]; simp
  have hHP : ∫ y in H, φ y ∂μ = ∫ y in {y | 0 ≤ EuclideanSpace.proj (𝕜 := ℝ) i y}, φ y ∂μ := by
    symm
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurableSet
      (fun _ hy ↦ hy.2) fun y hy ↦ ?_
    by_contra hyφ
    exact hy.2 ⟨tsupport_normed_ballBump_subset_ball μ 0 hρ
      (subset_tsupport _ (Function.mem_support.mpr hyφ)), hy.1⟩
  rw [integral_congr_ae hind, integral_indicator hHm, hHP]
  exact (ballBump 0 hρ).setIntegral_normed_halfSpace μ fun h0 ↦ one_ne_zero (α := ℝ) <| by
    simpa [EuclideanSpace.basisFun_apply] using
      congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L (EuclideanSpace.basisFun ι ℝ i)) h0

end Examples

end TauCeti
