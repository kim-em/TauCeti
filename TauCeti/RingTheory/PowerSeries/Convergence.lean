/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.RingTheory.PowerSeries.Entire.Eval
import TauCeti.RingTheory.PowerSeries.Restricted
import scripts.DocRoles

set_option doc.verso true

/-!
# Pointwise convergence of power series in normed extensions

Let $`f = \sum a_n X^n` be a power series over a normed ring $`R` acting isometrically on a
seminormed ring $`A` with multiplicative norm ({name}`NormSMulClass` $`R` $`A` and
{name}`NormMulClass` $`A`), such as a normed field extension $`L/K` ({name}`NormedField` $`K`,
{name}`NormedField` $`L` and {name}`NormedAlgebra` $`K` $`L`). In positive degree the individual
terms satisfy $`\|a_n \cdot x^n\| = \|a_n\| \|x\|^n` (and in degree $`0` as well when
$`\|(1 : A)\| = 1`), so $`a_n \cdot x^n \to 0` if and only if $`f` is restricted at the radius
$`\|x\|`. In particular, without any completeness or ultrametric assumption, summability of
$`\sum a_n \cdot x^n` forces {name}`PowerSeries.IsRestricted` of $`f` at $`\|x\|` and hence
$`\|x\|_e \le` {name}`PowerSeries.radius` of $`f`.

When $`A` is complete and ultrametric, summability is equivalent to the vanishing of the terms
({name}`NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero`), so convergence of $`f` at
$`x : A` is equivalent to {name}`PowerSeries.IsRestricted` of $`f` at $`\|x\|`. Consequently,
convergence on the closed ball {forward_lean}`Metric.closedBall 0 r` is equivalent to
{name}`PowerSeries.IsRestricted` of $`f` at $`r` whenever $`r` is attained as the norm of a point of
$`A` ({forward}`PowerSeries.forall_mem_closedBall_summable_iff_isRestricted`), complementing
closed-disc convergence and the Gauss-norm bound
({name}`PowerSeries.IsRestricted.summable_smul_pow`,
{name}`PowerSeries.IsRestricted.norm_evalAt_le_gaussNorm`) from
{module}`TauCeti.RingTheory.PowerSeries.EvalAt`.

To separate what points of $`A` witness from the coefficient invariant {name}`PowerSeries.radius`,
this file defines the _pointwise convergence radius_
$`\operatorname{convergenceRadius}(f, A) = \sup_{x : A,\ \sum_n \operatorname{coeff}(n, f) \cdot x^n \text{ summable}} \|x\|_e`
in $`\mathbb{R}\ge0\infty`. It always satisfies
$`\operatorname{convergenceRadius}(f, A) \le \operatorname{radius}(f)`, and over any complete
nontrivially normed field $`L` it is $`0` (resp. $`\top`) if and only if
$`\operatorname{radius}(f) = 0` (resp. $`f` is entire). When $`A` is complete and its positive norms
are dense in $`(0, \infty)` — for instance for any complete {name}`DenselyNormedField` such as
$`\mathbb{C}_p`, or any complete algebraically closed nontrivially normed field — equality
$`\operatorname{convergenceRadius}(f, A) = \operatorname{radius}(f)` holds, even without an
ultrametric hypothesis. Across a norm gap $`(r, c)` with $`0 \le c` — where every element of $`A`
has norm at most $`r` or at least $`c`, as in a discretely normed extension whose nonzero norms are
integer powers $`b^m` ($`b > 1`) via {name}`TauCeti.norm_le_zpow_or_zpow_succ_le_of_disc` —
nonrestrictedness at $`c` forces
$`\operatorname{convergenceRadius}(f, A) \le \operatorname{ofReal}(r)`, giving
$`\operatorname{convergenceRadius}(f, A) < \operatorname{radius}(f)` whenever
$`\operatorname{ofReal}(r) < \operatorname{radius}(f)`, and equality
$`\operatorname{convergenceRadius}(f, A) = \operatorname{ofReal}(r)` when $`A` is complete, $`r` is
attained as a norm in $`A`, and either $`\operatorname{ofReal}(r) < \operatorname{radius}(f)` or
$`A` is ultrametric and $`f` is restricted at $`r`.

## Main definitions

* {forward}`PowerSeries.convergenceRadius` $`f` $`A`: the supremum in $`\mathbb{R}\ge0\infty` of
  $`\|x\|_e` over the points $`x : A` at which $`\sum_n \operatorname{coeff}(n, f) \cdot x^n` is
  summable.

## Main results

* {forward}`PowerSeries.norm_coeff_smul_pow` and
  {forward}`PowerSeries.tendsto_smul_pow_cofinite_iff_isRestricted`: exact term norms
  $`\|a_n \cdot x^n\| = \|a_n\| \|x\|^n`, and equivalence between $`a_n \cdot x^n \to 0` and
  {name}`PowerSeries.IsRestricted` of $`f` at $`\|x\|`.
* {forward}`PowerSeries.isRestricted_norm_of_summable` and
  {forward}`PowerSeries.le_radius_of_summable`: summability at $`x` implies
  {name}`PowerSeries.IsRestricted` of $`f` at $`\|x\|` and $`\|x\|_e \le` {name}`PowerSeries.radius`
  of $`f`.
* {forward}`PowerSeries.summable_smul_pow_iff_isRestricted`,
  {forward}`PowerSeries.hasSum_evalAt_iff_isRestricted`,
  {forward}`PowerSeries.norm_evalAt_le_gaussNorm_of_summable_smul_pow` and
  {forward}`PowerSeries.forall_mem_closedBall_summable_iff_isRestricted`: in a complete ultrametric
  extension, convergence at $`x` (and on a closed ball of attained radius $`r`) is equivalent to
  restrictedness and implies closed-disc Gauss-norm bounds.
* {forward}`PowerSeries.summable_norm_of_lt_radius_of_norm_smul_le`,
  {forward}`PowerSeries.summable_of_lt_radius` and
  {forward}`PowerSeries.hasSum_evalAt_of_lt_radius`: absolute summability and evaluation strictly
  inside {name}`PowerSeries.radius` of $`f` under a contractive or bounded scalar action, without
  ultrametricity.
* {forward}`PowerSeries.convergenceRadius_le_radius`,
  {forward}`PowerSeries.convergenceRadius_pos_iff_radius_pos`,
  {forward}`PowerSeries.convergenceRadius_eq_zero_iff_radius_eq_zero` and
  {forward}`PowerSeries.convergenceRadius_eq_top_iff`: upper bound by {name}`PowerSeries.radius` of
  $`f`, and characterizations of vanishing and infinite pointwise convergence radius over complete
  nontrivially normed fields.
* {forward}`PowerSeries.radius_le_convergenceRadius_of_forall_exists_lt_norm_lt`,
  {forward}`PowerSeries.convergenceRadius_eq_radius_of_forall_exists_lt_norm_lt`,
  {forward}`PowerSeries.convergenceRadius_eq_radius` and
  {forward}`PowerSeries.convergenceRadius_eq_radius_of_isAlgClosed`: equality
  $`\operatorname{convergenceRadius}(f, A) = \operatorname{radius}(f)` when positive norms separate
  every open interval in $`(0, \infty)`.
* {forward}`PowerSeries.convergenceRadius_le_ofReal_of_norm_le_or_le`,
  {forward}`PowerSeries.convergenceRadius_lt_radius_of_norm_le_or_le`,
  {forward}`PowerSeries.convergenceRadius_eq_ofReal_of_norm_le_or_le` and
  {forward}`PowerSeries.convergenceRadius_eq_ofReal_of_norm_le_or_le_of_lt_radius`: upper bounds,
  exact formulas and strict inequality
  $`\operatorname{convergenceRadius}(f, A) < \operatorname{radius}(f)` across norm gaps (including
  discretely normed extensions via {name}`TauCeti.norm_le_zpow_or_zpow_succ_le_of_disc`).

## References

* N. Koblitz, _p-adic Numbers, p-adic Analysis, and Zeta-Functions_, second edition, Graduate
  Texts in Mathematics 58, Springer, 1984, Chapter IV §§1, 4.
* M. Lazard, _Les zéros d'une fonction analytique d'une variable sur un corps valué complet_,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
* A. M. Robert, _A Course in p-adic Analysis_, Graduate Texts in Mathematics 198, Springer, 2000,
  Chapter 6 §1.
-/

public section

namespace PowerSeries

open Filter
open scoped NNReal ENNReal Topology

section TermNorm

/-- In positive degree, the {lean}`n`-th term $`a_n \cdot x^n` has norm $`\|a_n\| \|x\|^n`, without
assuming $`\|(1 : A)\| = 1`. -/
theorem norm_coeff_smul_pow_succ {R A : Type*} [SeminormedRing R] [SeminormedRing A] [SMul R A]
    [NormSMulClass R A] [NormMulClass A] (f : R⟦X⟧) (x : A) (n : ℕ) :
    ‖coeff (n + 1) f • x ^ (n + 1)‖ = ‖coeff (n + 1) f‖ * ‖x‖ ^ (n + 1) := by
  rw [norm_smul, TauCeti.norm_pow_succ]

/-- When $`\|(1 : A)\| = 1`, every term $`a_n \cdot x^n` of {lean}`f` at {lean}`x` has norm
$`\|a_n\| \|x\|^n`. -/
theorem norm_coeff_smul_pow {R A : Type*} [SeminormedRing R] [SeminormedRing A] [SMul R A]
    [NormSMulClass R A] [NormMulClass A] [NormOneClass A] (f : R⟦X⟧) (x : A) (n : ℕ) :
    ‖coeff n f • x ^ n‖ = ‖coeff n f‖ * ‖x‖ ^ n := by
  rw [norm_smul, norm_pow]

variable {R A : Type*} [NormedRing R] [SeminormedRing A] [SMul R A] [NormSMulClass R A]
  [NormMulClass A] {f : R⟦X⟧} {x : A} {r : ℝ}

/-- The terms $`a_n \cdot x^n` tend to zero along the cofinite filter if and only if {lean}`f` is
restricted at the radius $`\|x\|`. -/
theorem tendsto_smul_pow_cofinite_iff_isRestricted :
    Tendsto (fun n ↦ coeff n f • x ^ n) cofinite (𝓝 0) ↔ f.IsRestricted ‖x‖ := by
  rw [tendsto_zero_iff_norm_tendsto_zero, isRestricted_iff]
  refine tendsto_congr' ?_
  filter_upwards [(Set.finite_singleton 0).compl_mem_cofinite] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Set.mem_compl_singleton_iff.mp hn)
  exact norm_coeff_smul_pow_succ f x m

/-- The terms $`a_n \cdot x^n` tend to zero as $`n \to \infty` if and only if {lean}`f` is
restricted at $`\|x\|`. -/
theorem tendsto_smul_pow_atTop_iff_isRestricted :
    Tendsto (fun n ↦ coeff n f • x ^ n) atTop (𝓝 0) ↔ f.IsRestricted ‖x‖ := by
  rw [← Nat.cofinite_eq_atTop, tendsto_smul_pow_cofinite_iff_isRestricted]

/-- *Summability implies restrictedness.* If $`\sum a_n \cdot x^n` is summable, then {lean}`f` is
restricted at $`\|x\|`. Neither completeness nor an ultrametric norm is needed. -/
theorem isRestricted_norm_of_summable (h : Summable fun n ↦ coeff n f • x ^ n) :
    f.IsRestricted ‖x‖ :=
  tendsto_smul_pow_cofinite_iff_isRestricted.mp h.tendsto_cofinite_zero

/-- If $`\sum a_n \cdot x^n` is summable and $`|r| \le \|x\|`, then {lean}`f` is restricted at
{lean}`r`. -/
theorem isRestricted_of_abs_le_norm_of_summable_smul_pow (hr : |r| ≤ ‖x‖)
    (h : Summable fun n ↦ coeff n f • x ^ n) : f.IsRestricted r :=
  TauCeti.PowerSeries.isRestricted_of_abs_le (isRestricted_norm_of_summable h)
    (by rwa [abs_norm])

/-- *Pointwise convergence is bounded by the coefficient radius.* If $`\sum a_n \cdot x^n` is
summable, then {lean}`‖x‖ₑ ≤ f.radius`. -/
theorem le_radius_of_summable (h : Summable fun n ↦ coeff n f • x ^ n) : ‖x‖ₑ ≤ f.radius := by
  simpa using le_radius_of_isRestricted (isRestricted_norm_of_summable h)

/-- *Convergence on a closed ball implies restrictedness at an attained radius.* If {lean}`r` is the
norm of a point of {lean}`A` and {lean}`f` is summable at every point of
{lean}`Metric.closedBall (0 : A) r`, then {lean}`f` is restricted at {lean}`r`. -/
theorem isRestricted_of_forall_mem_closedBall_summable (hr : ∃ x : A, ‖x‖ = r)
    (h : ∀ y ∈ Metric.closedBall (0 : A) r, Summable fun n ↦ coeff n f • y ^ n) :
    f.IsRestricted r := by
  obtain ⟨x, rfl⟩ := hr
  exact isRestricted_norm_of_summable (h x (mem_closedBall_zero_iff.mpr le_rfl))

/-- Strictly inside a restricted radius {lean}`r`, the term norms $`\|a_n \cdot x^n\|` are summable
under any contractive scalar action $`\|a \cdot y\| \le \|a\| \cdot \|y\|`, without completeness or
ultrametricity. -/
theorem IsRestricted.summable_norm_smul_pow_of_norm_smul_le {R A : Type*} [NormedRing R]
    [SeminormedRing A] [SMul R A] (hsmul : ∀ (a : R) (y : A), ‖a • y‖ ≤ ‖a‖ * ‖y‖)
    {f : R⟦X⟧} {r : ℝ} (hf : f.IsRestricted r) {x : A} (hx : ‖x‖ < |r|) :
    Summable fun n ↦ ‖coeff n f • x ^ n‖ :=
  PowerSeries.summable_norm_smul_pow_of_norm_smul_le hsmul
    (hf.summable_norm_coeff_mul_pow (by rwa [abs_norm x]))

end TermNorm

section Ultrametric

variable {R A : Type*} [NormedRing R] [SeminormedRing A] [SMul R A] [NormSMulClass R A]
  [NormMulClass A] [IsUltrametricDist A] [CompleteSpace A] {f : R⟦X⟧} {x y : A} {r : ℝ}

/-- *Pointwise convergence versus restrictedness.* In a complete ultrametric extension {lean}`A`
with multiplicative norm and isometric {lean}`R`-action, $`\sum a_n \cdot x^n` converges at $`x : A`
if and only if {lean}`f` is restricted at the radius $`\|x\|`. -/
theorem summable_smul_pow_iff_isRestricted :
    Summable (fun n ↦ coeff n f • x ^ n) ↔ f.IsRestricted ‖x‖ := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_smul_pow_cofinite_iff_isRestricted]

/-- In a complete ultrametric extension, convergence at one point {lean}`x` implies convergence at
every point {lean}`y` of the closed disc $`\|y\| \le \|x\|`. -/
theorem summable_smul_pow_of_summable_of_norm_le (hx : Summable fun n ↦ coeff n f • x ^ n)
    (hy : ‖y‖ ≤ ‖x‖) : Summable fun n ↦ coeff n f • y ^ n :=
  summable_smul_pow_iff_isRestricted.mpr
    (isRestricted_of_abs_le_norm_of_summable_smul_pow (by simpa only [abs_norm] using hy) hx)

/-- *Closed-ball convergence characterization.* When the radius {lean}`r` is attained as the norm of
a point of {lean}`A`, summability of {lean}`f` throughout {lean}`Metric.closedBall (0 : A) r` is
equivalent to {lean}`f.IsRestricted r`. -/
theorem forall_mem_closedBall_summable_iff_isRestricted (hr : ∃ x : A, ‖x‖ = r) :
    (∀ y ∈ Metric.closedBall (0 : A) r, Summable fun n ↦ coeff n f • y ^ n) ↔ f.IsRestricted r := by
  refine ⟨isRestricted_of_forall_mem_closedBall_summable hr, fun hf y hy ↦ ?_⟩
  exact summable_smul_pow_iff_isRestricted.mpr
    (TauCeti.PowerSeries.isRestricted_of_abs_le hf
      (by rw [abs_norm]; exact (mem_closedBall_zero_iff.mp hy).trans (le_abs_self r)))

end Ultrametric

section UltrametricEval

variable {R A : Type*} [NormedCommRing R] [SeminormedRing A] [Algebra R A] [NormSMulClass R A]
  [NormMulClass A] [IsUltrametricDist A] [CompleteSpace A] {f : R⟦X⟧} {x : A}

/-- In a complete ultrametric seminormed algebra with isometric scalar action and multiplicative
norm, $`\sum a_n \cdot x^n` sums to {lean}`f.evalAt x` if and only if {lean}`f` is restricted at
$`\|x\|`. -/
theorem hasSum_evalAt_iff_isRestricted :
    HasSum (fun n ↦ coeff n f • x ^ n) (f.evalAt x) ↔ f.IsRestricted ‖x‖ :=
  ⟨fun h ↦ isRestricted_norm_of_summable h.summable, fun h ↦ h.hasSum_evalAt le_rfl⟩

end UltrametricEval

/-- *Closed-disc evaluation bound from convergence at one point.* If {lean}`f` converges at
{lean}`x`, then {lean}`‖f.evalAt y‖ ≤ gaussNorm norm ‖x‖ f` for every $`y : A` with
$`\|y\| \le \|x\|`. -/
theorem norm_evalAt_le_gaussNorm_of_summable_smul_pow {R A : Type*} [NormedCommRing R]
    [SeminormedRing A] [Algebra R A] [NormSMulClass R A] [NormMulClass A] [IsUltrametricDist A]
    {f : R⟦X⟧} {x y : A} (hy : ‖y‖ ≤ ‖x‖) (h : Summable fun n ↦ coeff n f • x ^ n) :
    ‖f.evalAt y‖ ≤ gaussNorm norm ‖x‖ f :=
  norm_evalAt_le_gaussNorm_of_norm_algebraMap_le
    (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (isRestricted_norm_of_summable h))
    (TauCeti.norm_algebraMap_le_of_norm_one_le_one TauCeti.norm_one_le_one) hy

section ConvergenceRadiusDef

variable {R : Type*} [Semiring R]

/-- The _pointwise convergence radius_ of a power series $`f = \sum a_n X^n` in a seminormed
{lean}`R`-action {lean}`A`: the supremum, in $`\mathbb{R}\ge0\infty`, of $`\|x\|_e` over the points
$`x : A` at which $`\sum a_n \cdot x^n` is summable. Unlike {name}`PowerSeries.radius`, it depends
on the norms realised by points of {lean}`A`. -/
noncomputable def convergenceRadius (f : R⟦X⟧) (A : Type*) [SeminormedRing A] [SMul R A] :
    ℝ≥0∞ :=
  ⨆ (x : A) (_ : Summable fun n ↦ coeff n f • x ^ n), ‖x‖ₑ

/-- The pointwise convergence radius as the supremum of $`\|x\|_e` over convergence points $`x : A`.
-/
theorem convergenceRadius_def (f : R⟦X⟧) (A : Type*) [SeminormedRing A] [SMul R A] :
    f.convergenceRadius A = ⨆ (x : A) (_ : Summable fun n ↦ coeff n f • x ^ n), ‖x‖ₑ :=
  (rfl)

variable {A : Type*} [SeminormedRing A] [SMul R A] {f : R⟦X⟧} {x : A} {r : ℝ≥0∞}

/-- Every convergence point $`x : A` of {lean}`f` has extended norm at most
{lean}`f.convergenceRadius A`. -/
theorem le_convergenceRadius_of_summable (hx : Summable fun n ↦ coeff n f • x ^ n) :
    ‖x‖ₑ ≤ f.convergenceRadius A :=
  le_iSup₂ (f := fun (y : A) (_ : Summable fun n ↦ coeff n f • y ^ n) ↦ ‖y‖ₑ) x hx

/-- {lean}`f` is not summable at any point of extended norm strictly above
{lean}`f.convergenceRadius A`. -/
theorem not_summable_of_convergenceRadius_lt (hx : f.convergenceRadius A < ‖x‖ₑ) :
    ¬Summable fun n ↦ coeff n f • x ^ n :=
  fun h ↦ (le_convergenceRadius_of_summable h).not_gt hx

/-- Universal property of {name}`convergenceRadius`: {lean}`f.convergenceRadius A ≤ r` exactly when
every convergence point of {lean}`f` in {lean}`A` has extended norm at most {lean}`r`. -/
theorem convergenceRadius_le_iff :
    f.convergenceRadius A ≤ r ↔ ∀ x : A, Summable (fun n ↦ coeff n f • x ^ n) → ‖x‖ₑ ≤ r := by
  simp [convergenceRadius_def]

/-- {lean}`r < f.convergenceRadius A` exactly when {lean}`f` converges at some $`x : A` with
$`r < \|x\|_e`. -/
theorem lt_convergenceRadius_iff :
    r < f.convergenceRadius A ↔ ∃ x : A, Summable (fun n ↦ coeff n f • x ^ n) ∧ r < ‖x‖ₑ := by
  simp [convergenceRadius_def, lt_iSup_iff, and_comm]

/-- {lean}`0 < f.convergenceRadius A` exactly when {lean}`f` converges at some point of positive
norm in {lean}`A`. -/
theorem convergenceRadius_pos_iff :
    0 < f.convergenceRadius A ↔ ∃ x : A, 0 < ‖x‖ ∧ Summable fun n ↦ coeff n f • x ^ n := by
  simp [lt_convergenceRadius_iff, ← ofReal_norm, and_comm]

/-- If {lean}`f` is summable at every point of {lean}`A`, then {lean}`f.convergenceRadius A` is the
supremum of all extended norms in {lean}`A`. -/
theorem convergenceRadius_eq_iSup_of_forall_summable
    (h : ∀ x : A, Summable fun n ↦ coeff n f • x ^ n) :
    f.convergenceRadius A = ⨆ x : A, ‖x‖ₑ := by
  simp [convergenceRadius_def, h]

end ConvergenceRadiusDef

section ConvergenceRadiusMap

/-- Mapping coefficients along {lean}`φ : R →+* S` preserves the pointwise convergence radius in
{lean}`A` whenever {lean}`φ` intertwines the {lean}`R`- and {lean}`S`-actions on {lean}`A`. -/
theorem convergenceRadius_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (A : Type*)
    [SeminormedRing A] [SMul R A] [SMul S A] (hφ : ∀ r (x : A), φ r • x = r • x) (f : R⟦X⟧) :
    (f.map φ).convergenceRadius A = f.convergenceRadius A := by
  simp [convergenceRadius_def, hφ]

/-- Extension of scalars preserves the pointwise convergence radius in a scalar tower. -/
@[simp]
theorem convergenceRadius_map_algebraMap {R S : Type*} [CommSemiring R] [Semiring S]
    (A : Type*) [SeminormedRing A] [Algebra R S] [SMul R A] [MulAction S A]
    [IsScalarTower R S A] (f : R⟦X⟧) :
    (f.map (algebraMap R S)).convergenceRadius A = f.convergenceRadius A :=
  convergenceRadius_map (algebraMap R S) A (IsScalarTower.algebraMap_smul S) f

end ConvergenceRadiusMap

section ConvergenceRadiusAlgebraic

/-- A polynomial converges at every point of {lean}`A`, so its pointwise convergence radius in
{lean}`A` is the supremum {lean}`⨆ x : A, ‖x‖ₑ` of all norms in {lean}`A`. -/
theorem convergenceRadius_coe_eq_iSup {R : Type*} [Semiring R] (p : Polynomial R) (A : Type*)
    [SeminormedRing A] [SMulWithZero R A] :
    (p : R⟦X⟧).convergenceRadius A = ⨆ x : A, ‖x‖ₑ := by
  refine convergenceRadius_eq_iSup_of_forall_summable fun x ↦ ?_
  refine summable_of_ne_finset_zero (s := Finset.range (p.natDegree + 1)) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn]

/-- Over a nontrivially normed field {lean}`L`, every polynomial has infinite pointwise convergence
radius, regardless of the norms of its roots. -/
@[simp]
theorem convergenceRadius_coe {R : Type*} [Semiring R] (p : Polynomial R) (L : Type*)
    [NontriviallyNormedField L] [SMulWithZero R L] :
    (p : R⟦X⟧).convergenceRadius L = ⊤ := by
  rw [convergenceRadius_coe_eq_iSup, NormedField.iSup_eNorm_eq_top]

/-- Over a nontrivially normed field {lean}`L`, the zero series has infinite pointwise convergence
radius. -/
@[simp]
theorem convergenceRadius_zero {R : Type*} [Semiring R] (L : Type*) [NontriviallyNormedField L]
    [SMulWithZero R L] : (0 : R⟦X⟧).convergenceRadius L = ⊤ := by
  simpa using convergenceRadius_coe (0 : Polynomial R) L

/-- Over a nontrivially normed field {lean}`L`, $`1` has infinite pointwise convergence radius. -/
@[simp]
theorem convergenceRadius_one {R : Type*} [Semiring R] (L : Type*) [NontriviallyNormedField L]
    [SMulWithZero R L] : (1 : R⟦X⟧).convergenceRadius L = ⊤ := by
  simpa using convergenceRadius_coe (1 : Polynomial R) L

/-- Over a nontrivially normed field {lean}`L`, constant series have infinite pointwise convergence
radius. -/
@[simp]
theorem convergenceRadius_C {R : Type*} [Semiring R] (L : Type*) [NontriviallyNormedField L]
    [SMulWithZero R L] (a : R) : (C a).convergenceRadius L = ⊤ := by
  simpa using convergenceRadius_coe (Polynomial.C a) L

/-- Over a nontrivially normed field {lean}`L`, every monomial has infinite pointwise convergence
radius. -/
@[simp]
theorem convergenceRadius_monomial {R : Type*} [Semiring R] (L : Type*) [NontriviallyNormedField L]
    [SMulWithZero R L] (n : ℕ) (a : R) : (monomial n a).convergenceRadius L = ⊤ := by
  simpa using convergenceRadius_coe (Polynomial.monomial n a) L

/-- Over a nontrivially normed field {lean}`L`, {name}`X` has infinite pointwise convergence radius.
-/
@[simp]
theorem convergenceRadius_X {R : Type*} [Semiring R] (L : Type*) [NontriviallyNormedField L]
    [SMulWithZero R L] : (X : R⟦X⟧).convergenceRadius L = ⊤ := by
  simpa using convergenceRadius_coe (Polynomial.X : Polynomial R) L

/-- Negating a series preserves its pointwise convergence radius. -/
@[simp]
theorem convergenceRadius_neg {R : Type*} [Ring R] (f : R⟦X⟧) (A : Type*) [SeminormedRing A]
    [Module R A] : (-f).convergenceRadius A = f.convergenceRadius A := by
  have hneg (g : R⟦X⟧) : g.convergenceRadius A ≤ (-g).convergenceRadius A :=
    convergenceRadius_le_iff.mpr fun x hx ↦
      le_convergenceRadius_of_summable (by simpa [neg_smul] using hx.neg)
  exact le_antisymm (by simpa using hneg (-f)) (hneg f)

/-- Under a contractive {lean}`R`-action ($`\|a \cdot x\| \le \|a\| \cdot \|x\|`) on a complete
seminormed ring {lean}`A`, an entire series converges at every point of {lean}`A`, so its pointwise
convergence radius in {lean}`A` is {lean}`⨆ x : A, ‖x‖ₑ`. -/
theorem IsEntire.convergenceRadius_eq_iSup_of_norm_smul_le {R : Type*} [NormedRing R] {f : R⟦X⟧}
    (hf : f.IsEntire) (A : Type*) [SeminormedRing A] [SMul R A] [CompleteSpace A]
    (hsmul : ∀ (a : R) (x : A), ‖a • x‖ ≤ ‖a‖ * ‖x‖) :
    f.convergenceRadius A = ⨆ x : A, ‖x‖ₑ :=
  convergenceRadius_eq_iSup_of_forall_summable fun x ↦
    (summable_norm_smul_pow_of_norm_smul_le hsmul (hf.summable_norm_coeff_mul_pow ‖x‖)).of_norm

/-- Over a complete nontrivially normed field {lean}`L`, every entire series has infinite pointwise
convergence radius. -/
theorem IsEntire.convergenceRadius_eq_top {R : Type*} [NormedRing R] {f : R⟦X⟧} (hf : f.IsEntire)
    (L : Type*) [NontriviallyNormedField L] [SMulZeroClass R L] [IsBoundedSMul R L]
    [CompleteSpace L] : f.convergenceRadius L = ⊤ := by
  rw [convergenceRadius_eq_iSup_of_forall_summable hf.summable_smul_pow,
    NormedField.iSup_eNorm_eq_top]

end ConvergenceRadiusAlgebraic

section ConvergenceRadiusUltrametric

variable {R A : Type*} [NormedRing R] [SeminormedRing A]

/-- In a complete ultrametric extension, {lean}`f.convergenceRadius A` is the supremum of $`\|x\|_e`
over the points $`x : A` whose norm is a restricted radius of {lean}`f`. -/
theorem convergenceRadius_eq_iSup_isRestricted [SMul R A] [NormSMulClass R A] [NormMulClass A]
    [IsUltrametricDist A] [CompleteSpace A] (f : R⟦X⟧) :
    f.convergenceRadius A = ⨆ (x : A) (_ : f.IsRestricted ‖x‖), ‖x‖ₑ := by
  simp_rw [convergenceRadius_def, summable_smul_pow_iff_isRestricted]

private theorem min_convergenceRadius_le_of_isRestricted [SMul R A] [NormSMulClass R A]
    [NormMulClass A] [IsUltrametricDist A] [CompleteSpace A] {f g h : R⟦X⟧}
    (hfg : ∀ c, f.IsRestricted c → g.IsRestricted c → h.IsRestricted c) :
    min (f.convergenceRadius A) (g.convergenceRadius A) ≤ h.convergenceRadius A := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  obtain ⟨x₁, hf₁, hr₁⟩ := lt_convergenceRadius_iff.mp (lt_min_iff.mp hr).1
  obtain ⟨x₂, hg₂, hr₂⟩ := lt_convergenceRadius_iff.mp (lt_min_iff.mp hr).2
  obtain ⟨x, hx₁, hx₂, hrx⟩ : ∃ x : A, ‖x‖ ≤ ‖x₁‖ ∧ ‖x‖ ≤ ‖x₂‖ ∧ (r : ℝ≥0∞) ≤ ‖x‖ₑ :=
    if hle : ‖x₁‖ ≤ ‖x₂‖ then ⟨x₁, le_rfl, hle, hr₁.le⟩ else ⟨x₂, le_of_not_ge hle, le_rfl, hr₂.le⟩
  exact hrx.trans (le_convergenceRadius_of_summable
    ((summable_smul_pow_iff_isRestricted (R := R)).mpr
      (hfg ‖x‖
        (isRestricted_of_abs_le_norm_of_summable_smul_pow (by simpa only [abs_norm] using hx₁) hf₁)
        (isRestricted_of_abs_le_norm_of_summable_smul_pow
          (by simpa only [abs_norm] using hx₂) hg₂))))

/-- In a complete ultrametric extension, the pointwise convergence radius of $`f + g` is at least
{lean}`min (f.convergenceRadius A) (g.convergenceRadius A)`. -/
theorem min_convergenceRadius_le_convergenceRadius_add [SMul R A] [NormSMulClass R A]
    [NormMulClass A] [IsUltrametricDist A] [CompleteSpace A] (f g : R⟦X⟧) :
    min (f.convergenceRadius A) (g.convergenceRadius A) ≤ (f + g).convergenceRadius A :=
  min_convergenceRadius_le_of_isRestricted fun _ hf hg ↦ hf.add hg

/-- In a complete ultrametric extension over an ultrametric ring, the pointwise convergence radius
of $`f \cdot g` is at least {lean}`min (f.convergenceRadius A) (g.convergenceRadius A)`. -/
theorem min_convergenceRadius_le_convergenceRadius_mul [IsUltrametricDist R] [SMul R A]
    [NormSMulClass R A] [NormMulClass A] [IsUltrametricDist A] [CompleteSpace A] (f g : R⟦X⟧) :
    min (f.convergenceRadius A) (g.convergenceRadius A) ≤ (f * g).convergenceRadius A :=
  min_convergenceRadius_le_of_isRestricted fun _ hf hg ↦ hf.mul hg

end ConvergenceRadiusUltrametric

section Comparison

/-- *Strictly inside the intrinsic radius, terms are absolutely summable.* Under any contractive
scalar action $`\|a \cdot y\| \le \|a\| \cdot \|y\|`, if {lean}`‖x‖ₑ < f.radius`, then
$`\sum \|a_n \cdot x^n\|` is summable. Neither completeness nor an ultrametric norm is needed. -/
theorem summable_norm_of_lt_radius_of_norm_smul_le {R A : Type*} [NormedRing R]
    [SeminormedRing A] [SMul R A] (hsmul : ∀ (a : R) (y : A), ‖a • y‖ ≤ ‖a‖ * ‖y‖)
    {f : R⟦X⟧} {x : A} (hx : ‖x‖ₑ < f.radius) :
    Summable fun n ↦ ‖coeff n f • x ^ n‖ := by
  obtain ⟨s, hxs, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
  have hs : f.IsRestricted s := isRestricted_of_lt_radius (by simpa using hsr)
  have hlt : ‖x‖ < |(s : ℝ)| := by
    rw [abs_of_nonneg s.coe_nonneg]
    exact_mod_cast (by simpa only [eNorm_eq_nnNorm, ENNReal.coe_lt_coe] using hxs : ‖x‖₊ < s)
  exact hs.summable_norm_smul_pow_of_norm_smul_le hsmul hlt

/-- In a complete seminormed ring with a bounded scalar action, {lean}`f` is summable at every point
$`x : A` with {lean}`‖x‖ₑ < f.radius`. -/
theorem summable_of_lt_radius {R A : Type*} [NormedRing R] [SeminormedRing A]
    [SMulZeroClass R A] [IsBoundedSMul R A] [CompleteSpace A] {f : R⟦X⟧} {x : A}
    (hx : ‖x‖ₑ < f.radius) :
    Summable fun n ↦ coeff n f • x ^ n :=
  (summable_norm_of_lt_radius_of_norm_smul_le norm_smul_le hx).of_norm

/-- In a complete seminormed algebra with a bounded scalar action, {lean}`f` sums to
{lean}`f.evalAt x` at every point $`x : A` with {lean}`‖x‖ₑ < f.radius`. -/
theorem hasSum_evalAt_of_lt_radius {R A : Type*} [NormedCommRing R] [SeminormedRing A]
    [Algebra R A] [IsBoundedSMul R A] [CompleteSpace A] {f : R⟦X⟧} {x : A}
    (hx : ‖x‖ₑ < f.radius) :
    HasSum (fun n ↦ coeff n f • x ^ n) (f.evalAt x) :=
  hasSum_evalAt_of_summable_norm (summable_norm_of_lt_radius_of_norm_smul_le norm_smul_le hx)

/-- *Comparison with the coefficient radius.* The pointwise convergence radius
{lean}`f.convergenceRadius A` never exceeds the intrinsic coefficient radius {lean}`f.radius`.
Neither completeness nor an ultrametric norm is needed. -/
theorem convergenceRadius_le_radius {R : Type*} [NormedRing R] (f : R⟦X⟧) (A : Type*)
    [SeminormedRing A] [SMul R A] [NormSMulClass R A] [NormMulClass A] :
    f.convergenceRadius A ≤ f.radius :=
  convergenceRadius_le_iff.mpr fun _ hx ↦ le_radius_of_summable hx

/-- *Inside the pointwise convergence disc, terms are absolutely summable.* If
{lean}`‖x‖ₑ < f.convergenceRadius A`, then $`\sum \|a_n \cdot x^n\|` is summable. Neither
completeness nor an ultrametric norm is needed. -/
theorem summable_norm_of_lt_convergenceRadius {R A : Type*} [NormedRing R] [SeminormedRing A]
    [SMul R A] [NormSMulClass R A] [NormMulClass A] {f : R⟦X⟧} {x : A}
    (hx : ‖x‖ₑ < f.convergenceRadius A) :
    Summable fun n ↦ ‖coeff n f • x ^ n‖ :=
  summable_norm_of_lt_radius_of_norm_smul_le (fun a z ↦ (norm_smul a z).le)
    (hx.trans_le (f.convergenceRadius_le_radius A))

/-- In a complete extension, {lean}`f` is summable at every point $`x : A` with
{lean}`‖x‖ₑ < f.convergenceRadius A`. -/
theorem summable_of_lt_convergenceRadius {R A : Type*} [NormedRing R] [SeminormedRing A]
    [SMul R A] [NormSMulClass R A] [NormMulClass A] [CompleteSpace A] {f : R⟦X⟧} {x : A}
    (hx : ‖x‖ₑ < f.convergenceRadius A) :
    Summable fun n ↦ coeff n f • x ^ n :=
  (summable_norm_of_lt_convergenceRadius hx).of_norm

/-- In a complete seminormed algebra with isometric scalar action and multiplicative norm, {lean}`f`
sums to {lean}`f.evalAt x` at every point $`x : A` with {lean}`‖x‖ₑ < f.convergenceRadius A`. -/
theorem hasSum_evalAt_of_lt_convergenceRadius {R A : Type*} [NormedCommRing R] [SeminormedRing A]
    [Algebra R A] [NormSMulClass R A] [NormMulClass A] [CompleteSpace A] {f : R⟦X⟧} {x : A}
    (hx : ‖x‖ₑ < f.convergenceRadius A) :
    HasSum (fun n ↦ coeff n f • x ^ n) (f.evalAt x) :=
  hasSum_evalAt_of_lt_radius (hx.trans_le (f.convergenceRadius_le_radius A))

/-- If {lean}`f` has infinite pointwise convergence radius in {lean}`A`, then {lean}`f` is entire.
-/
theorem isEntire_of_convergenceRadius_eq_top {R A : Type*} [NormedRing R] [SeminormedRing A]
    [SMul R A] [NormSMulClass R A] [NormMulClass A] {f : R⟦X⟧}
    (h : f.convergenceRadius A = ⊤) : f.IsEntire :=
  radius_eq_top_iff.mp (top_unique (h ▸ f.convergenceRadius_le_radius A))

/-- Over any complete nontrivially normed field {lean}`L` with isometric {lean}`R`-action, {lean}`f`
has infinite pointwise convergence radius if and only if {lean}`f` is entire. -/
@[simp]
theorem convergenceRadius_eq_top_iff {R : Type*} [NormedRing R] (f : R⟦X⟧) (L : Type*)
    [NontriviallyNormedField L] [SMul R L] [NormSMulClass R L] [CompleteSpace L] :
    f.convergenceRadius L = ⊤ ↔ f.IsEntire :=
  ⟨isEntire_of_convergenceRadius_eq_top, fun hf ↦ by
    rw [hf.convergenceRadius_eq_iSup_of_norm_smul_le L fun a x ↦ (norm_smul a x).le,
      NormedField.iSup_eNorm_eq_top]⟩

/-- Over any complete nontrivially normed field {lean}`L`, {lean}`f` has positive pointwise
convergence radius in {lean}`L` if and only if {lean}`0 < f.radius`, because {lean}`L` contains
elements of arbitrarily small positive norm. -/
theorem convergenceRadius_pos_iff_radius_pos {R : Type*} [NormedRing R] (f : R⟦X⟧) (L : Type*)
    [NontriviallyNormedField L] [SMul R L] [NormSMulClass R L] [CompleteSpace L] :
    0 < f.convergenceRadius L ↔ 0 < f.radius := by
  refine ⟨fun h ↦ h.trans_le (f.convergenceRadius_le_radius L), fun h ↦ ?_⟩
  obtain ⟨r, hr0, hfr⟩ := radius_pos_iff.mp h
  obtain ⟨x, hx0, hxr⟩ := NormedField.exists_norm_lt L hr0
  have hnorm : Summable fun n ↦ ‖coeff n f • x ^ n‖ :=
    hfr.summable_norm_smul_pow_of_norm_smul_le (fun a y ↦ (norm_smul a y).le)
      (by rwa [abs_of_pos hr0])
  exact convergenceRadius_pos_iff.mpr ⟨x, hx0, hnorm.of_norm⟩

/-- Over any complete nontrivially normed field {lean}`L`, {lean}`f.convergenceRadius L = 0` if and
only if {lean}`f.radius = 0`. -/
theorem convergenceRadius_eq_zero_iff_radius_eq_zero {R : Type*} [NormedRing R] (f : R⟦X⟧)
    (L : Type*) [NontriviallyNormedField L] [SMul R L] [NormSMulClass R L] [CompleteSpace L] :
    f.convergenceRadius L = 0 ↔ f.radius = 0 := by
  simpa [pos_iff_ne_zero] using (f.convergenceRadius_pos_iff_radius_pos L).not

/-- *Lower bound under dense positive norms.* In a complete seminormed ring {lean}`A` with a
contractive {lean}`R`-action ($`\|a \cdot x\| \le \|a\| \cdot \|x\|`), if every open subinterval
$`(r_1, r_2) \subseteq (0, \infty)` contains the norm of a point of {lean}`A`, then
{lean}`f.radius ≤ f.convergenceRadius A`. -/
theorem radius_le_convergenceRadius_of_forall_exists_lt_norm_lt {R : Type*} [NormedRing R]
    (f : R⟦X⟧) (A : Type*) [SeminormedRing A] [SMul R A] [CompleteSpace A]
    (hsmul : ∀ (a : R) (x : A), ‖a • x‖ ≤ ‖a‖ * ‖x‖)
    (hdense : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∃ x : A, r₁ < ‖x‖ ∧ ‖x‖ < r₂) :
    f.radius ≤ f.convergenceRadius A := by
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr₀ hr ↦ ?_
  obtain ⟨s, hrs, hsr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  obtain ⟨x, hrx, hxs⟩ := hdense r s (NNReal.coe_pos.mpr hr₀) (ENNReal.coe_lt_coe.mp hrs)
  have hxf : ‖x‖ₑ < f.radius := by
    rw [eNorm_eq_nnNorm]
    exact (ENNReal.coe_lt_coe.mpr (by exact_mod_cast hxs)).trans hsr
  have hle : (r : ℝ≥0∞) ≤ ‖x‖ₑ := by simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hrx.le
  exact hle.trans (le_convergenceRadius_of_summable
    (summable_norm_of_lt_radius_of_norm_smul_le hsmul hxf).of_norm)

/-- *Equality of pointwise and intrinsic radii under interval separation.* If {lean}`A` is complete
and every interval $`(r_1, r_2) \subseteq (0, \infty)` contains the norm of a point of {lean}`A`,
then {lean}`f.convergenceRadius A = f.radius`. -/
theorem convergenceRadius_eq_radius_of_forall_exists_lt_norm_lt {R : Type*} [NormedRing R]
    (f : R⟦X⟧) (A : Type*) [SeminormedRing A] [SMul R A] [NormSMulClass R A] [NormMulClass A]
    [CompleteSpace A] (hdense : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → ∃ x : A, r₁ < ‖x‖ ∧ ‖x‖ < r₂) :
    f.convergenceRadius A = f.radius :=
  le_antisymm (f.convergenceRadius_le_radius A)
    (f.radius_le_convergenceRadius_of_forall_exists_lt_norm_lt A (fun a x ↦ (norm_smul a x).le)
      hdense)

/-- *Over a complete densely normed extension field {lean}`L` (such as $`\mathbb{C}_p`), the
pointwise convergence radius equals the intrinsic radius.* -/
theorem convergenceRadius_eq_radius {R : Type*} [NormedRing R] (f : R⟦X⟧) (L : Type*)
    [DenselyNormedField L] [SMul R L] [NormSMulClass R L] [CompleteSpace L] :
    f.convergenceRadius L = f.radius :=
  f.convergenceRadius_eq_radius_of_forall_exists_lt_norm_lt L fun _ _ hr₁ hr ↦
    NormedField.exists_lt_norm_lt L hr₁.le hr

/-- *Over a complete algebraically closed nontrivially normed extension field {lean}`L`, the
pointwise convergence radius equals the intrinsic radius.* -/
theorem convergenceRadius_eq_radius_of_isAlgClosed {R : Type*} [NormedRing R] (f : R⟦X⟧)
    (L : Type*) [NontriviallyNormedField L] [IsAlgClosed L] [SMul R L] [NormSMulClass R L]
    [CompleteSpace L] :
    f.convergenceRadius L = f.radius :=
  f.convergenceRadius_eq_radius_of_forall_exists_lt_norm_lt L fun _ _ hr₁ hr ↦
    NormedField.exists_lt_norm_lt_of_isAlgClosed L hr₁.le hr

end Comparison

section NormGap

variable {R A : Type*} [NormedRing R] [SeminormedRing A] [SMul R A] [NormSMulClass R A]
  [NormMulClass A] {f : R⟦X⟧} {r c : ℝ}

/-- If every element of {lean}`A` has norm at most {lean}`r` or at least $`c \ge 0` (so the open
interval $`(r, c)` contains no norms of {lean}`A`), and {lean}`f` is not restricted at {lean}`c`,
then {lean}`f.convergenceRadius A` is at most {lean}`ENNReal.ofReal r`. -/
theorem convergenceRadius_le_ofReal_of_norm_le_or_le (hc : 0 ≤ c)
    (hgap : ∀ y : A, ‖y‖ ≤ r ∨ c ≤ ‖y‖) (hnc : ¬f.IsRestricted c) :
    f.convergenceRadius A ≤ ENNReal.ofReal r := by
  refine convergenceRadius_le_iff.mpr fun y hy ↦ ?_
  rcases hgap y with hyr | hcy
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hyr
  · exact (hnc (isRestricted_of_abs_le_norm_of_summable_smul_pow
      (by simpa only [abs_of_nonneg hc] using hcy) hy)).elim

/-- *Strict inequality across a norm gap.* If no element of {lean}`A` has norm in the open interval
$`(r, c)` with $`0 \le c`, {lean}`ENNReal.ofReal r < f.radius`, and {lean}`f` is not restricted at
{lean}`c`, then the pointwise convergence radius {lean}`f.convergenceRadius A` is at most
{lean}`ENNReal.ofReal r` and therefore strictly smaller than {lean}`f.radius`. Neither completeness
nor ultrametricity is needed. -/
theorem convergenceRadius_lt_radius_of_norm_le_or_le (hc : 0 ≤ c)
    (hgap : ∀ y : A, ‖y‖ ≤ r ∨ c ≤ ‖y‖)
    (hrf : ENNReal.ofReal r < f.radius) (hnc : ¬f.IsRestricted c) :
    f.convergenceRadius A < f.radius :=
  (convergenceRadius_le_ofReal_of_norm_le_or_le hc hgap hnc).trans_lt hrf

/-- *Exact pointwise convergence radius across a norm gap.* If {lean}`r` is attained as the norm of
an element of {lean}`A`, {lean}`f` is restricted at {lean}`r` and not at $`c \ge 0`, and no element
of {lean}`A` has norm in $`(r, c)`, then {lean}`f.convergenceRadius A = ENNReal.ofReal r`. -/
theorem convergenceRadius_eq_ofReal_of_norm_le_or_le [IsUltrametricDist A] [CompleteSpace A]
    (hc : 0 ≤ c) (hf : f.IsRestricted r) (hx : ∃ x : A, ‖x‖ = r)
    (hgap : ∀ y : A, ‖y‖ ≤ r ∨ c ≤ ‖y‖) (hnc : ¬f.IsRestricted c) :
    f.convergenceRadius A = ENNReal.ofReal r := by
  refine le_antisymm (convergenceRadius_le_ofReal_of_norm_le_or_le hc hgap hnc) ?_
  obtain ⟨x, rfl⟩ := hx
  rw [ofReal_norm]
  exact le_convergenceRadius_of_summable (summable_smul_pow_iff_isRestricted.mpr hf)

/-- *Exact pointwise convergence radius across a norm gap strictly inside {lean}`f.radius`.* In any
complete target {lean}`A` (without assuming an ultrametric norm), if {lean}`r` is attained as the
norm of an element of {lean}`A`, {lean}`ENNReal.ofReal r < f.radius`, no element of {lean}`A` has
norm in $`(r, c)`, and {lean}`f` is not restricted at $`c \ge 0`, then
{lean}`f.convergenceRadius A = ENNReal.ofReal r`. -/
theorem convergenceRadius_eq_ofReal_of_norm_le_or_le_of_lt_radius [CompleteSpace A]
    (hc : 0 ≤ c) (hrf : ENNReal.ofReal r < f.radius) (hx : ∃ x : A, ‖x‖ = r)
    (hgap : ∀ y : A, ‖y‖ ≤ r ∨ c ≤ ‖y‖) (hnc : ¬f.IsRestricted c) :
    f.convergenceRadius A = ENNReal.ofReal r := by
  refine le_antisymm (convergenceRadius_le_ofReal_of_norm_le_or_le hc hgap hnc) ?_
  obtain ⟨x, rfl⟩ := hx
  rw [ofReal_norm] at hrf ⊢
  exact le_convergenceRadius_of_summable
    (summable_norm_of_lt_radius_of_norm_smul_le (fun a y ↦ (norm_smul a y).le) hrf).of_norm

end NormGap

end PowerSeries
