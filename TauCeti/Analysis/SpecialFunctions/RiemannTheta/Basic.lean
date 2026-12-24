/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
public import TauCeti.LinearAlgebra.Complex.IntVec
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.LinearAlgebra.Matrix.PosDef.CoordinateBound
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann theta function with characteristics

For a finite index type $`\iota` (of cardinality the genus $`g`), real characteristics
$`a, b : \iota \to \mathbb{R}`, $`z : \iota \to \mathbb{C}` and
$`\Omega \in \operatorname{Matrix}(\iota, \iota, \mathbb{C})`, the *theta function with
characteristic* $`(a, b)` is

  $`\theta[a, b](z|\Omega) = \sum_{n\in\mathbb{Z}^g} \exp(\pi i (n + a)\cdot\Omega(n + a) + 2\pi i (n + a)\cdot(z + b))`

({forward}`TauCeti.riemannThetaChar`), and the *Riemann theta function* is
$`\theta(z|\Omega) = \theta[0, 0](z|\Omega)` ({forward}`TauCeti.riemannTheta`). Both are totalized
sums ({name}`tsum`).

The series converges absolutely as soon as the quadratic form
$`x \mapsto x\cdot(\operatorname{Im} \Omega)x` is positive on nonzero real vectors
({forward}`TauCeti.summable_norm_riemannThetaCharTerm`); neither $`\Omega` nor
$`\operatorname{Im} \Omega` need be symmetric. This holds in particular on the Siegel upper half
space
{name (scope := "TauCeti.Analysis.Complex.SiegelUpperHalfSpace")}`TauCeti.SiegelUpperHalfSpace` g,
whose members have positive definite imaginary part by
{name (scope := "TauCeti.Analysis.Complex.SiegelUpperHalfSpace")}`TauCeti.SiegelUpperHalfSpace.posDef_im`;
{name}`Matrix.PosDef.dotProduct_mulVec_pos` converts. The proof uses the uniform positivity
{name}`Matrix.exists_pos_mul_sum_sq_le_dotProduct_mulVec`. For such $`\Omega` the series converges
uniformly on every slab $`|\operatorname{Im} z_i| \le S`
({forward}`TauCeti.hasSumUniformlyOn_riemannThetaChar`), and by Osgood's lemma the theta function is
entire in $`z` ({forward}`TauCeti.differentiable_riemannThetaChar`).

The theta functions are quasi-periodic under translation by $`m + \Omega m'`, for
$`m, m' \in \mathbb{Z}^g`, whenever $`\Omega^\top m' = \Omega m'`
({forward}`TauCeti.riemannThetaChar_add_lattice`, {forward}`TauCeti.riemannTheta_add_lattice`). This
covers the integer translations, $`m' = 0`, for every $`\Omega`, and for symmetric $`\Omega` all
translations by the subgroup $`\mathbb{Z}^g + \Omega\mathbb{Z}^g`. For $`\Omega` in the Siegel upper
half space, which is symmetric by
{name (scope := "TauCeti.Analysis.Complex.SiegelUpperHalfSpace")}`TauCeti.SiegelUpperHalfSpace.transpose_eq`,
this subgroup is a lattice.

In genus one (an index type with exactly one element, such as {name}`Unit` or {lean}`Fin 1`) the
Riemann theta function is $`\operatorname{jacobiTheta_2}(z, \tau) = \theta_3(\pi z|\tau)`, and the
four half-integer characteristics give $`\theta_3`, $`\theta_4`, $`\theta_2` and $`-\theta_1` at
$`\pi z`.

## Main definitions

* {forward}`TauCeti.riemannThetaCharTerm` a b z Ω n: the $`n`-th term of the theta series.
* {forward}`TauCeti.riemannThetaChar` a b z Ω: the theta function $`\theta[a, b](z|\Omega)`.
* {forward}`TauCeti.riemannTheta` z Ω: the Riemann theta function $`\theta(z|\Omega)`.

## Main results

* {forward}`TauCeti.norm_riemannThetaCharTerm`: the modulus of a term,
  $`\exp(-\pi x\cdot(\operatorname{Im} \Omega)x - 2\pi x\cdot\operatorname{Im} z)` with
  $`x = n + a`.
* {forward}`TauCeti.summable_norm_riemannThetaCharTerm`, {forward}`TauCeti.hasSum_riemannThetaChar`:
  absolute convergence when the quadratic form of $`\operatorname{Im} \Omega` is positive.
* {forward}`TauCeti.hasSumUniformlyOn_riemannThetaChar`: uniform convergence on the slabs
  $`|\operatorname{Im} z_i| \le S`.
* {forward}`TauCeti.exists_summable_bound_riemannThetaCharTerm`: a summable majorant of the terms,
  uniform in $`b`, $`z` and $`\Omega`.
* {forward}`TauCeti.continuous_riemannThetaChar`,
  {forward}`TauCeti.differentiable_riemannThetaChar`: the theta function is continuous and entire in
  $`z`.
* {forward}`TauCeti.riemannThetaChar_add_lattice`, {forward}`TauCeti.riemannTheta_add_lattice`:
  quasi-periodicity.
* {forward}`TauCeti.riemannThetaChar_unique_eq`, {forward}`TauCeti.riemannTheta_unique_eq`,
  {forward}`TauCeti.riemannThetaChar_unique_zero_half_eq`,
  {forward}`TauCeti.riemannThetaChar_unique_half_zero_eq`,
  {forward}`TauCeti.riemannThetaChar_unique_half_half_eq`: genus one.

The convergence argument is adapted from DLMF/RiemannTheta/Basic/Convergence.lean and
DLMF/RiemannTheta/Basic/Analytic.lean of B. Braams, lean-DLMF
({url}`https://github.com/bjbraams/lean-DLMF`, Apache-2.0).

## References

* D. Mumford, _Tata Lectures on Theta I_, Birkhäuser, 1983, Ch. II §1, pp. 118–123.
* J.-I. Igusa, _Theta Functions_, Springer, 1972, Ch. I §10, pp. 49–50.
* NIST _Digital Library of Mathematical Functions_, 21.2.1 and 21.3.3,
  {url}`https://dlmf.nist.gov/21.2`.
-/

public section

open Complex Matrix Filter Set
open scoped Real Topology

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The term $`\exp(\pi i (n + a)\cdot\Omega(n + a) + 2\pi i (n + a)\cdot(z + b))` of the theta
series with real characteristic $`(a, b)`. -/
noncomputable def riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ)
    (n : ι → ℤ) : ℂ :=
  cexp (π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (Ω *ᵥ fun i ↦ (n i : ℂ) + a i)) +
    2 * π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (fun i ↦ z i + b i)))

/-- The defining formula of the terms of the theta series. -/
theorem riemannThetaCharTerm_def (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    riemannThetaCharTerm a b z Ω n =
      cexp (π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (Ω *ᵥ fun i ↦ (n i : ℂ) + a i)) +
        2 * π * I * ((fun i ↦ (n i : ℂ) + a i) ⬝ᵥ (fun i ↦ z i + b i))) := (rfl)

/-- The theta function with characteristic $`(a, b)`,
$`\theta[a, b](z|\Omega) = \sum_{n\in\mathbb{Z}^g} \exp(\pi i (n + a)\cdot\Omega(n + a) + 2\pi i (n + a)\cdot(z + b))`.
-/
noncomputable def riemannThetaChar (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ :=
  ∑' n : ι → ℤ, riemannThetaCharTerm a b z Ω n

/-- The theta function with characteristic is the sum of its terms over $`\mathbb{Z}^g`. -/
theorem riemannThetaChar_def (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannThetaChar a b z Ω = ∑' n : ι → ℤ, riemannThetaCharTerm a b z Ω n := (rfl)

/-- The Riemann theta function $`\theta(z|\Omega) = \theta[0, 0](z|\Omega)`. -/
noncomputable def riemannTheta (z : ι → ℂ) (Ω : Matrix ι ι ℂ) : ℂ := riemannThetaChar 0 0 z Ω

/-- The Riemann theta function is the theta function with characteristic $`(0, 0)`. -/
theorem riemannTheta_def (z : ι → ℂ) (Ω : Matrix ι ι ℂ) :
    riemannTheta z Ω = riemannThetaChar 0 0 z Ω := (rfl)

/-! ### The modulus of a term -/

/-- The modulus of a term of the theta series: with $`x = n + a`,
$`\|\exp(\pi i x\cdot\Omega x + 2\pi i x\cdot(z + b))\| = \exp(-\pi x\cdot(\operatorname{Im} \Omega)x - 2\pi x\cdot\operatorname{Im} z)`.
-/
theorem norm_riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    ‖riemannThetaCharTerm a b z Ω n‖ =
      Real.exp (-π * ((fun i ↦ (n i : ℝ) + a i) ⬝ᵥ
        (Ω.map Complex.im *ᵥ fun i ↦ (n i : ℝ) + a i)) -
          2 * π * ((fun i ↦ (n i : ℝ) + a i) ⬝ᵥ fun i ↦ (z i).im)) := by
  have hx : (fun i ↦ (n i : ℂ) + a i) = fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ) := by
    funext i
    simp only [Complex.ofReal_add, Complex.ofReal_intCast]
  have hq : ((fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ)) ⬝ᵥ
      (Ω *ᵥ fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ))).im =
        (fun i ↦ (n i : ℝ) + a i) ⬝ᵥ (Ω.map Complex.im *ᵥ fun i ↦ (n i : ℝ) + a i) := by
    simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]
  have hd : ((fun i ↦ (((n i : ℝ) + a i : ℝ) : ℂ)) ⬝ᵥ fun i ↦ z i + b i).im =
      (fun i ↦ (n i : ℝ) + a i) ⬝ᵥ fun i ↦ (z i).im := by
    simp [dotProduct, Complex.im_sum]
  rw [riemannThetaCharTerm_def, Complex.norm_exp, hx, ← hq, ← hd]
  congr 1
  simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

/-! ### Convergence -/

/-- The Gaussian product majorant $`\prod_i \exp(-\pi(c (n_i + a_i)^2 - 2S|n_i + a_i|))`. -/
private noncomputable def majorant (c S : ℝ) (a : ι → ℝ) (n : ι → ℤ) : ℝ :=
  ∏ i, Real.exp (-π * (c * ((n i : ℝ) + a i) ^ 2 - 2 * S * |(n i : ℝ) + a i|))

private theorem norm_riemannThetaCharTerm_le_majorant {a b : ι → ℝ} {z : ι → ℂ}
    {Ω : Matrix ι ι ℂ} {c S : ℝ}
    (hY : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Ω.map Complex.im *ᵥ x))
    (hS : ∀ i, |(z i).im| ≤ S) (n : ι → ℤ) :
    ‖riemannThetaCharTerm a b z Ω n‖ ≤ majorant c S a n := by
  rw [norm_riemannThetaCharTerm, majorant, ← Real.exp_sum, Real.exp_le_exp]
  set x : ι → ℝ := fun i ↦ (n i : ℝ) + a i
  have h1 := hY x
  have h2 : -(x ⬝ᵥ fun i ↦ (z i).im) ≤ S * ∑ i, |x i| := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc -(x i * (z i).im) ≤ |x i| * |(z i).im| := by
          rw [← abs_mul]
          exact neg_le_abs _
      _ ≤ |x i| * S := mul_le_mul_of_nonneg_left (hS i) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h3 : ∑ i, -π * (c * x i ^ 2 - 2 * S * |x i|) =
      -π * (c * ∑ i, x i ^ 2) + 2 * π * (S * ∑ i, |x i|) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h1 Real.pi_pos.le,
    mul_le_mul_of_nonneg_left h2 Real.pi_pos.le]

private theorem summable_majorant {c : ℝ} (hc : 0 < c) (S : ℝ) (a : ι → ℝ) :
    Summable (majorant c S a) :=
  (summable_norm_prod_of_summable_norm (R := ℝ) (β := ℤ) (f := fun i k ↦
    Real.exp (-π * (c * ((k : ℝ) + a i) ^ 2 - 2 * S * |(k : ℝ) + a i|)))
    fun i ↦ (Real.summable_exp_neg_mul_sq_sub_mul_abs hc S (a i)).abs).of_norm

/-- For fixed {lean}`a`, one summable majorant bounds the theta terms uniformly in $`b`, $`z` and
$`\Omega` when $`|\operatorname{Im} z_i| \le S` and the quadratic form of
$`\operatorname{Im} \Omega` dominates {lean}`c` times the squared Euclidean norm for a fixed
$`c > 0`. -/
theorem exists_summable_bound_riemannThetaCharTerm (a : ι → ℝ) {c : ℝ} (hc : 0 < c) (S : ℝ) :
    ∃ M : (ι → ℤ) → ℝ, Summable M ∧ ∀ (b : ι → ℝ) (z : ι → ℂ) (Ω : Matrix ι ι ℂ),
      (∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) →
      (∀ i, |(z i).im| ≤ S) → ∀ n, ‖riemannThetaCharTerm a b z Ω n‖ ≤ M n :=
  ⟨majorant c S a, summable_majorant hc S a,
    fun _ _ _ hY hS ↦ norm_riemannThetaCharTerm_le_majorant hY hS⟩

/-- *Absolute convergence* of the theta series with characteristic when the quadratic form of
$`\operatorname{Im} \Omega` is positive, in particular on the Siegel upper half space (Mumford, Ch.
II, Prop. 1.1). -/
theorem summable_norm_riemannThetaCharTerm (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Summable (fun n ↦ ‖riemannThetaCharTerm a b z Ω n‖) := by
  obtain ⟨c, hc, hY⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hΩ
  exact (summable_majorant hc ‖z‖ a).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_riemannThetaCharTerm_le_majorant hY fun i ↦
      (abs_im_le_norm (z i)).trans (norm_le_pi_norm z i))

/-- The theta series sums to $`\theta[a, b](z|\Omega)` when the quadratic form of
$`\operatorname{Im} \Omega` is positive. -/
theorem hasSum_riemannThetaChar (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    HasSum (riemannThetaCharTerm a b z Ω) (riemannThetaChar a b z Ω) :=
  (summable_norm_riemannThetaCharTerm a b z hΩ).of_norm.hasSum

/-- *Uniform convergence on slabs*: when the quadratic form of $`\operatorname{Im} \Omega` is
positive, the theta series converges to $`\theta[a, b](\cdot|\Omega)` uniformly on the slab
$`\{z \mid \forall i,\ |\operatorname{Im} z_i| \le S\}`, for every real {lean}`S`. -/
theorem hasSumUniformlyOn_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) (S : ℝ) :
    HasSumUniformlyOn (fun n z ↦ riemannThetaCharTerm a b z Ω n)
      (fun z ↦ riemannThetaChar a b z Ω) {z | ∀ i, |(z i).im| ≤ S} := by
  obtain ⟨c, hc, hY⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hΩ
  simp only [riemannThetaChar_def]
  exact .of_norm_le_summable (summable_majorant hc S a)
    fun n z hz ↦ norm_riemannThetaCharTerm_le_majorant hY hz n

/-! ### Holomorphy in $`z` -/

private theorem differentiable_riemannThetaCharTerm (a b : ι → ℝ) (Ω : Matrix ι ι ℂ)
    (n : ι → ℤ) : Differentiable ℂ fun z : ι → ℂ ↦ riemannThetaCharTerm a b z Ω n := by
  simp only [riemannThetaCharTerm_def, dotProduct]
  fun_prop

/-- The theta function with characteristic is *entire* in $`z` when the quadratic form of
$`\operatorname{Im} \Omega` is positive (Mumford, Ch. II, Prop. 1.1). -/
theorem differentiable_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Differentiable ℂ fun z ↦ riemannThetaChar a b z Ω := by
  obtain ⟨c, hc, hY⟩ := exists_pos_mul_sum_sq_le_dotProduct_mulVec hΩ
  intro z₀
  -- The series is dominated by the summable majorant on the open slab `|Im zᵢ| < S` around `z₀`.
  set S := ‖z₀‖ + 1
  have hU : IsOpen {z : ι → ℂ | ∀ i, |(z i).im| < S} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  exact (analyticOnNhd_tsum_of_summable_norm (summable_majorant hc S a)
    (fun n ↦ (differentiable_riemannThetaCharTerm a b Ω n).differentiableOn) hU
    (fun n z hz ↦ norm_riemannThetaCharTerm_le_majorant hY (fun i ↦ (hz i).le) n) z₀
    fun i ↦ ((abs_im_le_norm (z₀ i)).trans (norm_le_pi_norm z₀ i)).trans_lt
      (lt_add_one _)).differentiableAt

/-- The theta function with characteristic is continuous in $`z` when the quadratic form of
$`\operatorname{Im} \Omega` is positive. -/
theorem continuous_riemannThetaChar (a b : ι → ℝ) {Ω : Matrix ι ι ℂ}
    (hΩ : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Ω.map Complex.im *ᵥ x)) :
    Continuous fun z ↦ riemannThetaChar a b z Ω :=
  (differentiable_riemannThetaChar a b hΩ).continuous

/-! ### Quasi-periodicity -/

/-- *Quasi-periodicity* of the theta function with characteristic: for $`m, m' \in \mathbb{Z}^g`
with $`\Omega^\top m' = \Omega m'` (for instance $`m' = 0`, or any $`m'` when {lean}`Ω` is
symmetric),
$`\theta[a, b](z + m + \Omega m'|\Omega) = e^{2\pi i a\cdot m} e^{-\pi i m'\cdot\Omega m' - 2\pi i m'\cdot(z + b)} \theta[a, b](z|\Omega)`
(Mumford, Ch. II §1, p. 123). -/
theorem riemannThetaChar_add_lattice (a b : ι → ℝ) (z : ι → ℂ) {Ω : Matrix ι ι ℂ}
    (m m' : ι → ℤ) (hshift : Ωᵀ *ᵥ intVec m' = Ω *ᵥ intVec m') :
    riemannThetaChar a b (z + intVec m + Ω *ᵥ intVec m') Ω =
      cexp (2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ intVec m) -
        π * I * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m')) -
          2 * π * I * (intVec m' ⬝ᵥ (z + fun i ↦ (b i : ℂ)))) * riemannThetaChar a b z Ω := by
  rw [riemannThetaChar_def, riemannThetaChar_def, ← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight m').tsum_eq]
  refine tsum_congr fun n ↦ ?_
  set A : ι → ℂ := fun i ↦ (a i : ℂ)
  set B : ι → ℂ := fun i ↦ (b i : ℂ)
  have hX (k : ι → ℤ) : (fun i ↦ (k i : ℂ) + a i) = intVec k + A := by
    funext i
    simp [A]
  have hZ (w : ι → ℂ) : (fun i ↦ w i + b i) = w + B := by
    funext i
    simp [B]
  have hcomm (v : ι → ℂ) : intVec m' ⬝ᵥ (Ω *ᵥ v) = v ⬝ᵥ (Ω *ᵥ intVec m') := by
    rw [← hshift, dotProduct_transpose_mulVec]
  simp only [Equiv.coe_addRight, riemannThetaCharTerm_def, hX, hZ, intVec_add, ← exp_add]
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨n ⬝ᵥ m, ?_⟩
  simp only [dotProduct_add, add_dotProduct, mulVec_add, intVec_dotProduct_intVec]
  rw [hcomm (intVec n), hcomm A]
  ring

/-- *Quasi-periodicity* of the Riemann theta function: for $`m, m' \in \mathbb{Z}^g` with
$`\Omega^\top m' = \Omega m'` (for instance $`m' = 0`, or any $`m'` when {lean}`Ω` is symmetric),
$`\theta(z + m + \Omega m'|\Omega) = \exp(-\pi i m'\cdot\Omega m' - 2\pi i m'\cdot z) \theta(z|\Omega)`
(Mumford, Ch. II §1, p. 120; DLMF 21.3.3). -/
theorem riemannTheta_add_lattice (z : ι → ℂ) {Ω : Matrix ι ι ℂ} (m m' : ι → ℤ)
    (hshift : Ωᵀ *ᵥ intVec m' = Ω *ᵥ intVec m') :
    riemannTheta (z + intVec m + Ω *ᵥ intVec m') Ω =
      cexp (-(π * I * (intVec m' ⬝ᵥ (Ω *ᵥ intVec m'))) - 2 * π * I * (intVec m' ⬝ᵥ z)) *
        riemannTheta z Ω := by
  rw [riemannTheta_def, riemannThetaChar_add_lattice 0 0 z m m' hshift, riemannTheta_def]
  congr 2
  simp only [Pi.zero_apply, ofReal_zero, ← Pi.zero_def, zero_dotProduct, add_zero]
  ring

/-! ### Genus one

The index type is any type with exactly one element, such as {name}`Unit` or {lean}`Fin 1`. -/

section Unique

variable [Unique ι]

/-- In genus one,
$`\theta[a, b](z|\tau) = e^{\pi i\tau a^2 + 2\pi i a(z + b)} \vartheta(z + b + a\tau|\tau)` with
Mathlib's {forward_lean}`ϑ = jacobiTheta₂`. -/
theorem riemannThetaChar_unique_eq (a b : ℝ) (z τ : ℂ) :
    riemannThetaChar (ι := ι) (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      cexp (π * I * τ * a ^ 2 + 2 * π * I * a * (z + b)) * jacobiTheta₂ (z + b + a * τ) τ := by
  rw [riemannThetaChar_def, jacobiTheta₂, ← tsum_mul_left,
    ← (Equiv.funUnique ι ℤ).symm.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [riemannThetaCharTerm_def, jacobiTheta₂_term, dotProduct, mulVec, Finset.univ_unique,
    Finset.sum_singleton, Matrix.of_apply, Equiv.funUnique_symm_apply, uniqueElim_const,
    ← exp_add]
  congr 1
  ring

/-- In genus one, $`\theta(z|\tau) =` {lean}`jacobiTheta₂ z τ` $`= \theta_3(\pi z|\tau)`. -/
theorem riemannTheta_unique_eq (z τ : ℂ) :
    riemannTheta (ι := ι) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) = jacobiThetaThree (π * z) τ := by
  have h := riemannThetaChar_unique_eq (ι := ι) 0 0 z τ
  rw [riemannTheta_def, Pi.zero_def, h, jacobiThetaThree_def,
    mul_div_cancel_left₀ z (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp

/-- In genus one, $`\theta[0, \tfrac12](z|\tau) = \theta_4(\pi z|\tau)`. -/
theorem riemannThetaChar_unique_zero_half_eq (z τ : ℂ) :
    riemannThetaChar (ι := ι) 0 (fun _ ↦ 1 / 2) (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      jacobiThetaFour (π * z) τ := by
  rw [Pi.zero_def, riemannThetaChar_unique_eq, jacobiThetaFour_def,
    mul_div_cancel_left₀ z (ofReal_ne_zero.2 Real.pi_ne_zero)]
  simp

/-- In genus one, $`\theta[\tfrac12, 0](z|\tau) = \theta_2(\pi z|\tau)`. -/
theorem riemannThetaChar_unique_half_zero_eq (z τ : ℂ) :
    riemannThetaChar (ι := ι) (fun _ ↦ 1 / 2) 0 (fun _ ↦ z) (Matrix.of fun _ _ ↦ τ) =
      jacobiThetaTwo (π * z) τ := by
  rw [Pi.zero_def, riemannThetaChar_unique_eq, jacobiThetaTwo_def,
    thetaMultiplier_def, mul_div_cancel_left₀ z (ofReal_ne_zero.2 Real.pi_ne_zero)]
  congr 1 <;> (congr 1; push_cast; ring)

/-- In genus one, $`\theta[\tfrac12, \tfrac12](z|\tau) = -\theta_1(\pi z|\tau)`. -/
theorem riemannThetaChar_unique_half_half_eq (z τ : ℂ) :
    riemannThetaChar (ι := ι) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2) (fun _ ↦ z)
      (Matrix.of fun _ _ ↦ τ) = -jacobiThetaOne (π * z) τ := by
  have harg : (π : ℂ) * z + π / 2 = π * (z + 1 / 2) := by ring
  rw [← jacobiThetaTwo_add_pi_div_two, harg, ← riemannThetaChar_unique_half_zero_eq (ι := ι)]
  simp [Pi.zero_def, riemannThetaChar_unique_eq]

end Unique

end TauCeti
