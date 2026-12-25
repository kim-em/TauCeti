/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Isometry
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Mahler
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transition
public import TauCeti.NumberTheory.Padics.Distribution.Dual
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The Amice transform of locally analytic distributions

The Mahler term $`x \mapsto \binom{x}{n} \cdot e` is locally analytic on $`\mathbb{Z}_p`. As an
element of the algebraic direct limit $`\operatorname{LA}(\mathbb{Z}_p, E)` of the analytic stages
it is {forward}`TauCeti.LocallyAnalytic.mahlerTerm` applied to $`p`, $`S`, $`e` and $`n`, the class
of Amice's vector $`e_{n,n} \cdot e`: at level $`n` the factor $`\lfloor n / p^n\rfloor!` of Amice's
polynomial $`e_{n,n}(x) = \lfloor n / p^n\rfloor! \binom{x}{n}` is $`1`. It evaluates to Mathlib's
{name}`PadicInt.mahlerTerm` applied to $`e` and $`n`. At every level $`h`, Amice's vector
$`e_{h,n} \cdot e` is the class of the Mahler term $`\binom{x}{n} \cdot \lfloor n / p^h\rfloor! e`
({forward}`TauCeti.LocallyAnalytic.ofStage_amiceTerm`). This identity uses only the integral
diagonal transitions between the levels, so it holds for every coefficient module, including torsion
ones.

Let $`K` be a complete nontrivially normed field with contractive $`\mathbb{Z}_p`-action. The *Amice
transform* of a locally analytic distribution $`\mu` on $`\mathbb{Z}_p` with values in $`K` is the
power series $`\sum_n \mu(x \mapsto \binom{x}{n}) T^n` of its moments,
{forward}`TauCeti.LocallyAnalyticDistribution.amiceTransform`. On a measure it is Mathlib's
{name}`AbstractMeasure.amiceTransform`
({forward (full := TauCeti.LocallyAnalyticDistribution.amiceTransform_ofMeasure)}`amiceTransform_ofMeasure`).

Since Amice's vectors form an orthonormal basis of the stage $`\operatorname{LA}_h(K)`, the
restriction of $`\mu` to $`\operatorname{LA}_h(K)` is the linear combination map of its values
$`\lfloor n / p^h\rfloor! b_n` on that basis, where $`b_n` is the $`n`-th moment. Hence its operator
norm is

$`\|\mu\|_h = \sup_n \|b_n\| \|\lfloor n / p^h\rfloor!\|`

({forward (full := TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_iSup)}`stageSeminorm_eq_iSup`).
When $`K` is a normed $`\mathbb{Q}_p`-algebra, this is the dual stage norm
{name}`TauCeti.amiceDualNorm` at $`p` and $`h` of the Amice transform
({forward (full := TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm)}`stageSeminorm_eq_amiceDualNorm`).
Comparing with the Gauss norms $`S_h` at the radii $`r_h = p^{-1 / ((p - 1) p^h)}` gives
$`S_h(A\mu) \le \|\mu\|_h \le p \, S_{h+1}(A\mu)`.

Only the norms of natural numbers in $`K` enter here, so no compatibility between the given
$`\mathbb{Z}_p`-action and the $`\mathbb{Q}_p`-algebra structure is needed.

Every moment family is thus bounded against the factorial weights at every level, so the Amice
transform of a distribution converges on the open unit disc. Conversely, a power series on the open
unit disc has coefficients defining a compatible family of bounded functionals on the stages, hence
a distribution. This proves *Amice's theorem* for distributions: the Amice transform is injective
({forward (full := TauCeti.LocallyAnalyticDistribution.amiceTransform_injective)}`amiceTransform_injective`)
and its range consists exactly of the power series converging on the open unit disc
({forward (full := TauCeti.LocallyAnalyticDistribution.mem_range_amiceTransform_iff)}`mem_range_amiceTransform_iff`).
Its inverse is {forward (full := TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc)}`ofOnOpenDisc`
({forward (full := TauCeti.LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc)}`amiceTransform_ofOnOpenDisc`,
{forward (full := TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc_amiceTransform)}`ofOnOpenDisc_amiceTransform`).
Bundled, it is the $`K`-linear equivalence
{forward (full := TauCeti.LocallyAnalyticDistribution.amiceTransformEquiv)}`amiceTransformEquiv`
with the subring {name}`PowerSeries.OnOpenDisc.subring` of $`K` at radius $`1`. Since
$`\log (1 + T)` lies on the open unit disc but is not the transform of a measure, distributions
strictly enlarge the measures
({forward (full := TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc_log_notMem_range_ofMeasure)}`ofOnOpenDisc_log_notMem_range_ofMeasure`).

## Main definitions

* {forward}`TauCeti.LocallyAnalytic.mahlerTerm` applied to $`p`, $`S`, $`e` and $`n`: the locally
  analytic Mahler term $`x \mapsto \binom{x}{n} \cdot e`.
* {forward}`TauCeti.LocallyAnalyticDistribution.amiceTransform`: the power series of the moments
  $`\mu(x \mapsto \binom{x}{n})`.
* {forward}`TauCeti.LocallyAnalyticDistribution.ofOnOpenDisc`: the distribution whose moments are
  the coefficients of a power series on the open unit disc, inverse to the Amice transform.
* {forward}`TauCeti.LocallyAnalyticDistribution.amiceTransformEquiv`: the Amice transform as a
  $`K`-linear equivalence onto the power series on the open unit disc.

## Main results

* {forward}`TauCeti.LocallyAnalytic.ofStage_amiceTerm`: Amice's vector $`e_{h,n} \cdot e` is the
  Mahler term $`\binom{x}{n} \cdot \lfloor n / p^h\rfloor! e`.
* {forward}`TauCeti.LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm`: the stage seminorm
  of level $`h` is the dual stage norm $`\sup_n \|b_n\| \|\lfloor n / p^h\rfloor!\|` of the Amice
  transform.
* {forward}`TauCeti.LocallyAnalyticDistribution.amiceTransform_injective`: a distribution is
  determined by its moments.
* {forward}`TauCeti.LocallyAnalyticDistribution.hasSum_coeff_amiceTransform_smul_mahlerEquiv`: on
  every locally analytic function $`f`, $`\mu` takes the value of the convergent series
  $`\sum_n b_n a_n` of its moments against the Mahler coefficients $`a_n` of $`f`.
* {forward}`TauCeti.LocallyAnalyticDistribution.mem_range_amiceTransform_iff`: the Amice transforms
  of distributions are exactly the power series on the open unit disc.

## References

* Y. Amice, _Interpolation p-adique_, Bull. Soc. Math. France 92 (1964), 117–180.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.4 and §II.2.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3,
  Theorem 3.43.
-/

public section

open Nat ZeroAtInftyContinuousMap
open scoped ENNReal ZeroAtInfty

namespace TauCeti

variable {p : ℕ} [hp : Fact p.Prime]

namespace LocallyAnalytic

open AnalyticStage

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E] [SMulCommClass ℤ_[p] S E]

/-- Raising the level from {lean}`h` to {lean}`k` multiplies the coefficient of Amice's vector
$`e_{h,n} \cdot e` by an integer $`r` with $`\lfloor n / p^k\rfloor! r = \lfloor n / p^h\rfloor!`.
-/
private theorem exists_ofStage_amiceTerm_eq {h k : ℕ} (hhk : h ≤ k) (n : ℕ) (e : E) :
    ∃ r : ℤ_[p], ((n / p ^ k)! : ℤ_[p]) * r = (n / p ^ h)! ∧
      ofStage S h (amiceTerm p h n e) = ofStage S k (amiceTerm p k n (r • e)) := by
  induction k, hhk using Nat.le_induction with
  | base => exact ⟨1, mul_one _, by rw [one_smul]⟩
  | succ k _ ih =>
    obtain ⟨r, hr, he⟩ := ih
    refine ⟨amiceTransitionCoeff p k n * r, ?_, ?_⟩
    · rw [← mul_assoc, factorial_mul_amiceTransitionCoeff, hr]
    · rw [he, ← ofStage_transition S (amiceTerm p k n (r • e)), transition_amiceTerm, smul_smul]

variable (p) in
/-- The locally analytic Mahler term $`x \mapsto \binom{x}{n} \cdot e`: the class of Amice's vector
$`e_{n,n} \cdot e` of level {lean}`n`, whose factor $`\lfloor n / p^n\rfloor!` is $`1`. At another
level $`h`, {forward}`ofStage_amiceTerm` identifies Amice's vector $`e_{h,n} \cdot e` with the
factorial-weighted term $`\operatorname{mahlerTerm}(p, S, \lfloor n / p^h\rfloor! \cdot e, n)`. -/
noncomputable def mahlerTerm (e : E) (n : ℕ) : LocallyAnalytic p S E :=
  ofStage S n (amiceTerm p n n e)

/-- The Mahler term is the class of Amice's vector of level {lean}`n`. -/
theorem mahlerTerm_def (e : E) (n : ℕ) : mahlerTerm p S e n = ofStage S n (amiceTerm p n n e) :=
  (rfl)

/-- The locally analytic Mahler term evaluates to Mathlib's Mahler term
$`x \mapsto \binom{x}{n} \cdot e`. -/
@[simp]
theorem eval_mahlerTerm (e : E) (n : ℕ) :
    eval S (mahlerTerm p S e n) = PadicInt.mahlerTerm e n := by
  rw [mahlerTerm_def, eval_ofStage, eval_amiceTerm,
    Nat.div_eq_of_lt (Nat.lt_pow_self hp.out.one_lt), factorial_zero, one_smul]

/-- The Mahler term is additive in its coefficient. -/
theorem mahlerTerm_add (e f : E) (n : ℕ) :
    mahlerTerm p S (e + f) n = mahlerTerm p S e n + mahlerTerm p S f n := by
  rw [mahlerTerm_def, amiceTerm_add, map_add, ← mahlerTerm_def, ← mahlerTerm_def]

/-- The Mahler term commutes with scalars acting on {lean}`E` compatibly with $`\mathbb{Z}_p`. -/
theorem mahlerTerm_smul (s : S) (e : E) (n : ℕ) :
    mahlerTerm p S (s • e) n = s • mahlerTerm p S e n := by
  rw [mahlerTerm_def, amiceTerm_smul, map_smul, ← mahlerTerm_def]

/-- *Amice's vectors are Mahler terms.* At every level {lean}`h`, Amice's vector $`e_{h,n} \cdot e`
is the class of the Mahler term $`x \mapsto \binom{x}{n} \cdot \lfloor n / p^h\rfloor! e`. No
torsion-freeness of {lean}`E` is needed.
-/
@[simp]
theorem ofStage_amiceTerm (h n : ℕ) (e : E) :
    ofStage S h (amiceTerm p h n e) = mahlerTerm p S ((n / p ^ h)! • e) n := by
  have hk : n / p ^ max h n = 0 :=
    Nat.div_eq_of_lt ((Nat.lt_pow_self hp.out.one_lt).trans_le
      (Nat.pow_le_pow_right hp.out.pos (le_max_right h n)))
  obtain ⟨r, hr, he⟩ := exists_ofStage_amiceTerm_eq (p := p) S (le_max_left h n) n e
  obtain ⟨r', hr', he'⟩ :=
    exists_ofStage_amiceTerm_eq (p := p) S (le_max_right h n) n ((n / p ^ h)! • e)
  rw [hk, factorial_zero, Nat.cast_one, one_mul] at hr hr'
  rw [Nat.div_eq_of_lt (Nat.lt_pow_self hp.out.one_lt), factorial_zero, Nat.cast_one] at hr'
  rw [he, mahlerTerm_def, he', hr, hr', one_smul, Nat.cast_smul_eq_nsmul]

end LocallyAnalytic

namespace LocallyAnalyticDistribution

open AnalyticStage LocallyAnalytic

variable {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

/-- The *Amice transform* of a locally analytic distribution $`\mu` on $`\mathbb{Z}_p`: the power
series $`\sum_n \mu(x \mapsto \binom{x}{n}) T^n` of its moments. -/
noncomputable def amiceTransform : LocallyAnalyticDistribution p K →ₗ[K] PowerSeries K where
  toFun μ :=
    PowerSeries.mk fun n ↦ (μ : Module.Dual K (LocallyAnalytic p K K)) (mahlerTerm p K 1 n)
  map_add' μ ν := by ext; simp
  map_smul' a μ := by ext; simp

/-- The {lean}`n`-th coefficient of the Amice transform is the moment
$`\mu(x \mapsto \binom{x}{n})`. -/
@[simp]
theorem coeff_amiceTransform (μ : LocallyAnalyticDistribution p K) (n : ℕ) :
    (amiceTransform μ).coeff n =
      (μ : Module.Dual K (LocallyAnalytic p K K)) (mahlerTerm p K 1 n) := by
  simp [amiceTransform]

/-- The value of a distribution on Amice's vector $`e_{h,n} \cdot e` is
$`\lfloor n / p^h\rfloor! e b_n`, where $`b_n` is the {lean}`n`-th moment. -/
theorem stage_amiceTerm (μ : LocallyAnalyticDistribution p K) (h n : ℕ) (e : K) :
    stage h μ (amiceTerm p h n e) = ((n / p ^ h)! : K) * e * (amiceTransform μ).coeff n := by
  have he : (n / p ^ h)! • e = (((n / p ^ h)! : K) * e) • (1 : K) := by
    rw [smul_eq_mul, mul_one, nsmul_eq_mul]
  rw [stage_apply, ofStage_amiceTerm, he, mahlerTerm_smul, map_smul, coeff_amiceTransform,
    smul_eq_mul]

/-- The restriction of a distribution to the stage $`\operatorname{LA}_h(K)`, read in Amice's
coordinates $`C_0(\mathbb{N}, K)`, sends the coordinate vector {lean}`single n e` to
$`\lfloor n / p^h\rfloor! e b_n`. -/
private theorem stage_comp_amiceEquiv_single (μ : LocallyAnalyticDistribution p K) (h n : ℕ)
    (e : K) :
    (stage h μ ∘L (amiceEquiv p h K (E := K) : C₀(ℕ, K) →L[K] AnalyticStage p h K)) (single n e) =
      ((n / p ^ h)! : K) * e * (amiceTransform μ).coeff n := by
  rw [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', amiceEquiv_apply,
    amiceMap_single, stage_amiceTerm]

/-- The values $`\lfloor n / p^h\rfloor! b_n` of a distribution on Amice's basis of
$`\operatorname{LA}_h(K)` are bounded. -/
theorem bddAbove_norm_coeff_amiceTransform_mul_norm_factorial
    (μ : LocallyAnalyticDistribution p K) (h : ℕ) :
    BddAbove (Set.range fun n ↦ ‖(amiceTransform μ).coeff n‖ * ‖((n / p ^ h)! : K)‖) := by
  have hmem := memℓp_infty_iff.mp
    (memℓp_infty_apply_single (stage h μ ∘L (amiceEquiv p h K (E := K) : C₀(ℕ, K) →L[K] _)))
  simpa only [stage_comp_amiceEquiv_single, mul_one, norm_mul, mul_comm] using hmem

/-- *The stage seminorms in Amice's coordinates.* The norm of a distribution on the stage
$`\operatorname{LA}_h(K)` is $`\sup_n \|b_n\| \|\lfloor n / p^h\rfloor!\|`, where $`b_n` is the
$`n`-th moment, the factorials being taken in {lean}`K`. -/
theorem stageSeminorm_eq_iSup (μ : LocallyAnalyticDistribution p K) (h : ℕ) :
    stageSeminorm h μ = ⨆ n, ‖(amiceTransform μ).coeff n‖ * ‖((n / p ^ h)! : K)‖ := by
  have hnorm := opNorm_linearCombination (K := K) ⟨_, memℓp_infty_apply_single
    (stage h μ ∘L (amiceEquiv p h K (E := K) : C₀(ℕ, K) →L[K] AnalyticStage p h K))⟩
  rw [linearCombination_self, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    lp.norm_eq_ciSup] at hnorm
  rw [stageSeminorm_apply, hnorm]
  simp only [lp.coe_mk, stage_comp_amiceEquiv_single, mul_one, norm_mul, mul_comm]

/-- *A distribution is determined by its moments.* -/
theorem amiceTransform_injective :
    Function.Injective (amiceTransform (p := p) (K := K)) := by
  refine (injective_iff_map_eq_zero _).mpr fun μ hμ ↦ ext fun h ↦ ?_
  have hzero : stage h μ ∘L (amiceEquiv p h K (E := K) : C₀(ℕ, K) →L[K] AnalyticStage p h K) = 0 :=
    continuousLinearMap_ext_single_one fun n ↦ by
      rw [stage_comp_amiceEquiv_single, hμ, map_zero, mul_zero]
      simp
  ext c
  simpa using DFunLike.congr_fun hzero ((amiceEquiv p h K (E := K)).symm c)

/-- On a measure, the Amice transform of distributions is Mathlib's Amice transform of measures:
the locally analytic Mahler terms evaluate to Mathlib's Mahler terms. -/
@[simp]
theorem amiceTransform_ofMeasure (μ : AbstractMeasure ℤ_[p] K K) :
    amiceTransform (ofMeasure μ) = AbstractMeasure.amiceTransform μ := by
  ext n
  rw [coeff_amiceTransform, coe_ofMeasure_apply, eval_mahlerTerm,
    AbstractMeasure.coeff_amiceTransform, PadicInt.mahlerTerm, ContinuousMap.const_one]

/-- *Integration in Mahler coordinates.* On every locally analytic function {lean}`f`, a locally
analytic distribution {lean}`μ` takes the value $`\sum_n b_n a_n`, the series of its moments $`b_n`
against the Mahler coefficients $`a_n` of {lean}`f`, and this series converges. -/
theorem hasSum_coeff_amiceTransform_smul_mahlerEquiv (μ : LocallyAnalyticDistribution p K)
    (f : LocallyAnalytic p K K) :
    HasSum
      (fun n ↦ (amiceTransform μ).coeff n • PadicInt.mahlerEquiv K (LocallyAnalytic.eval K f) n)
      ((μ : Module.Dual K (LocallyAnalytic p K K)) f) := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage K f
  have hsum := (hasSum_amiceMap K ((amiceEquiv p h K).symm c)).mapL (stage h μ)
  rw [← amiceEquiv_apply, LinearIsometryEquiv.apply_symm_apply] at hsum
  rw [← stage_apply]
  convert hsum using 2 with n
  rw [stage_amiceTerm, eval_ofStage, mahlerEquiv_eval, nsmul_eq_mul, smul_eq_mul, mul_comm]

section NormedAlgebra

variable [NormedAlgebra ℚ_[p] K]

/-- *The stage seminorm is the dual stage norm of the Amice transform.* For a normed
$`\mathbb{Q}_p`-algebra {lean}`K`, the norm of a distribution on the stage $`\operatorname{LA}_h(K)`
is $`D_h(A\mu) = \sup_n \|b_n\| \|\lfloor n / p^h\rfloor!\|`, the factorials being taken in
$`\mathbb{Q}_p`. -/
theorem stageSeminorm_eq_amiceDualNorm (μ : LocallyAnalyticDistribution p K) (h : ℕ) :
    stageSeminorm h μ = amiceDualNorm p h (amiceTransform μ) := by
  simp only [stageSeminorm_eq_iSup, amiceDualNorm_def, norm_natCast_eq_norm_padic (p := p)]

/-- The Gauss norm of the Amice transform at the radius $`r_h` is at most the stage seminorm of
level {lean}`h`. -/
theorem gaussNorm_amiceRadius_le_stageSeminorm (μ : LocallyAnalyticDistribution p K) (h : ℕ) :
    (amiceTransform μ).gaussNorm norm (amiceRadius p h) ≤ stageSeminorm h μ := by
  rw [stageSeminorm_eq_amiceDualNorm]
  refine gaussNorm_amiceRadius_le_amiceDualNorm ?_
  simpa only [norm_natCast_eq_norm_padic (p := p)] using
    bddAbove_norm_coeff_amiceTransform_mul_norm_factorial μ h

/-- The stage seminorm of level {lean}`h` is at most {lean}`p` times the Gauss norm of the Amice
transform at the radius $`r_{h+1}`. -/
theorem stageSeminorm_le_mul_gaussNorm_amiceRadius_succ (μ : LocallyAnalyticDistribution p K)
    (h : ℕ) :
    stageSeminorm h μ ≤ p * (amiceTransform μ).gaussNorm norm (amiceRadius p (h + 1)) := by
  rw [stageSeminorm_eq_amiceDualNorm]
  refine amiceDualNorm_le_mul_gaussNorm_amiceRadius_succ ?_
  refine hasGaussNorm_amiceRadius_of_bddAbove ?_
  simpa only [norm_natCast_eq_norm_padic (p := p)] using
    bddAbove_norm_coeff_amiceTransform_mul_norm_factorial μ (h + 1)

/-- The Amice transform of a distribution converges on the open unit disc. -/
theorem onOpenDisc_amiceTransform (μ : LocallyAnalyticDistribution p K) :
    (amiceTransform μ).OnOpenDisc 1 :=
  (onOpenDisc_iff_forall_bddAbove_norm_coeff_mul_norm_factorial (p := p)).mpr fun h ↦ by
    simpa only [norm_natCast_eq_norm_padic (p := p)] using
      bddAbove_norm_coeff_amiceTransform_mul_norm_factorial μ h

section OfOnOpenDisc

variable (p) {F : PowerSeries K} (hF : F.OnOpenDisc 1)
include hF

/-- The functional on $`\operatorname{LA}_h(K)` taking the value $`\lfloor n / p^h\rfloor! c_n` on
Amice's vector $`e_{h,n}`. -/
private noncomputable def stageOfOnOpenDisc (h : ℕ) : AnalyticStage p h K →L[K] K :=
  linearCombination K ⟨_, memℓp_factorial_mul_coeff_of_onOpenDisc p hF h⟩ ∘L
    ((amiceEquiv p h K (E := K)).symm : AnalyticStage p h K →L[K] C₀(ℕ, K))

private theorem stageOfOnOpenDisc_amiceTerm (h n : ℕ) (e : K) :
    stageOfOnOpenDisc p hF h (amiceTerm p h n e) = e * (((n / p ^ h)! : K) * F.coeff n) := by
  rw [stageOfOnOpenDisc, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
    amiceEquiv_symm_amiceTerm, linearCombination_single, smul_eq_mul, lp.coe_mk]

/-- The functionals {name}`stageOfOnOpenDisc` are compatible with re-expansion: the diagonal
transition multiplies the $`n`-th Amice coordinate by
$`\lfloor n / p^h\rfloor! / \lfloor n / p^{h+1}\rfloor!`. -/
private theorem stageOfOnOpenDisc_comp_transition (h : ℕ) :
    stageOfOnOpenDisc p hF (h + 1) ∘L transition K = stageOfOnOpenDisc p hF h := by
  have hcomp : stageOfOnOpenDisc p hF (h + 1) ∘L transition K ∘L
        (amiceEquiv p h K (E := K) : C₀(ℕ, K) →L[K] AnalyticStage p h K) =
      stageOfOnOpenDisc p hF h ∘L
        (amiceEquiv p h K (E := K) : C₀(ℕ, K) →L[K] AnalyticStage p h K) := by
    refine continuousLinearMap_ext_single_one fun n ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'', amiceEquiv_apply,
      amiceMap_single, transition_amiceTerm, stageOfOnOpenDisc_amiceTerm, one_mul,
      Algebra.smul_def, mul_one]
    rw [← mul_assoc, ← map_natCast (algebraMap ℤ_[p] K) (n / p ^ (h + 1))!, ← map_mul,
      mul_comm (amiceTransitionCoeff p h n), factorial_mul_amiceTransitionCoeff, map_natCast]
  ext c
  simpa using DFunLike.congr_fun hcomp ((amiceEquiv p h K (E := K)).symm c)

/-- The distribution whose moments are the coefficients of a power series on the open unit disc: the
inverse of the Amice transform ({forward}`amiceTransform_ofOnOpenDisc`,
{forward}`ofOnOpenDisc_amiceTransform`).
-/
noncomputable def ofOnOpenDisc : LocallyAnalyticDistribution p K :=
  stagesEquiv.symm ⟨fun h ↦ stageOfOnOpenDisc p hF h,
    mem_compatibleStageFunctionals_iff.mpr (stageOfOnOpenDisc_comp_transition p hF)⟩

/-- The moments of {lean}`ofOnOpenDisc p hF` are the coefficients of {lean}`F`. -/
@[simp]
theorem amiceTransform_ofOnOpenDisc : amiceTransform (ofOnOpenDisc p hF) = F := by
  ext n
  rw [coeff_amiceTransform, mahlerTerm_def, ← stage_apply, ofOnOpenDisc, stage_stagesEquiv_symm,
    stageOfOnOpenDisc_amiceTerm, Nat.div_eq_of_lt (Nat.lt_pow_self hp.out.one_lt),
    factorial_zero, Nat.cast_one, one_mul, one_mul]

end OfOnOpenDisc

/-- A distribution is recovered from its Amice transform by {name}`ofOnOpenDisc`. -/
@[simp]
theorem ofOnOpenDisc_amiceTransform (μ : LocallyAnalyticDistribution p K) :
    ofOnOpenDisc p (onOpenDisc_amiceTransform μ) = μ :=
  amiceTransform_injective (amiceTransform_ofOnOpenDisc p _)

/-- *Amice's theorem for distributions.* When the complete field {lean}`K` is a normed
$`\mathbb{Q}_p`-algebra, a power series over {lean}`K` is the Amice transform of a locally analytic
distribution exactly when it converges on the open unit disc. Together with
{name}`amiceTransform_injective`, the Amice transform identifies distributions with the power series
on the open unit disc. -/
theorem mem_range_amiceTransform_iff {F : PowerSeries K} :
    F ∈ LinearMap.range (amiceTransform (p := p) (K := K)) ↔ F.OnOpenDisc 1 := by
  refine ⟨?_, fun hF ↦ ⟨ofOnOpenDisc p hF, amiceTransform_ofOnOpenDisc p hF⟩⟩
  rintro ⟨μ, rfl⟩
  exact onOpenDisc_amiceTransform μ

/-- The Amice bijection between locally analytic distributions and the {lean}`K`-algebra of power
series on the open unit disc, bundled as a {lean}`K`-linear equivalence. -/
noncomputable def amiceTransformEquiv :
    LocallyAnalyticDistribution p K ≃ₗ[K] PowerSeries.OnOpenDisc.subring K 1 where
  toFun μ := ⟨amiceTransform μ, PowerSeries.OnOpenDisc.mem_subring.mpr
    (onOpenDisc_amiceTransform μ)⟩
  invFun F := ofOnOpenDisc p (PowerSeries.OnOpenDisc.mem_subring.mp F.property)
  left_inv := ofOnOpenDisc_amiceTransform
  right_inv F := Subtype.ext (amiceTransform_ofOnOpenDisc p
    (PowerSeries.OnOpenDisc.mem_subring.mp F.property))
  map_add' μ ν := Subtype.ext (map_add amiceTransform μ ν)
  map_smul' a μ := Subtype.ext <| by simp

/-- The bijection has the Amice transform as its underlying power series. -/
@[simp]
theorem coe_amiceTransformEquiv (μ : LocallyAnalyticDistribution p K) :
    (amiceTransformEquiv μ : PowerSeries K) = amiceTransform μ := (rfl)

/-- The inverse bijection constructs the distribution from the given open-disc series. -/
@[simp]
theorem amiceTransformEquiv_symm_apply (F : PowerSeries.OnOpenDisc.subring K 1) :
    amiceTransformEquiv.symm F =
      ofOnOpenDisc p (PowerSeries.OnOpenDisc.mem_subring.mp F.property) := (rfl)

end NormedAlgebra

/-- The logarithm $`\log (1 + T)` is the Amice transform of a distribution which is not induced by
a continuous measure. Thus passing from measures to distributions strictly enlarges the range of
the transform. -/
theorem ofOnOpenDisc_log_notMem_range_ofMeasure :
    ofOnOpenDisc p (PowerSeries.onOpenDisc_log (K := ℚ_[p])) ∉
      LinearMap.range (ofMeasure (p := p) (K := ℚ_[p])) := by
  rintro ⟨μ, hμ⟩
  apply log_notMem_range_amiceTransform (p := p)
  refine ⟨μ, ?_⟩
  rw [← amiceTransform_ofMeasure, hμ, amiceTransform_ofOnOpenDisc]

end LocallyAnalyticDistribution

end TauCeti
