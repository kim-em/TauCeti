/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.Monoid
public import TauCeti.NumberTheory.Padics.Distribution.Dual
public import TauCeti.NumberTheory.Padics.Distribution.StageConvolution
public import TauCeti.NumberTheory.Padics.Distribution.Translation
import TauCeti.NumberTheory.Padics.Measure.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# Point masses and additive convolution of locally analytic distributions on $`\mathbb{Z}_p`

Let $`K` be a complete nontrivially normed field with contractive $`\mathbb{Z}_p`-action. Using the
two-variable addition re-expansion {name}`TauCeti.AnalyticStage.comul` and the stage-level right
convolution operator {name}`TauCeti.LocallyAnalyticDistribution.convolveFunRightStage` (from
{module}`TauCeti.NumberTheory.Padics.Distribution.StageConvolution`), this file equips the space
{name}`TauCeti.LocallyAnalyticDistribution` (for $`p` and $`K`) with point masses and its genuine
additive convolution $`K`-algebra structure directly across the analytic stages:

* {forward}`TauCeti.LocallyAnalyticDistribution.dirac`: the point-mass distribution $`\delta_x` at
  $`x \in \mathbb{Z}_p`, evaluating locally analytic functions at $`x`, with
  $`\operatorname{stageSeminorm}(h, \operatorname{dirac}(x)) = 1` at every analytic level $`h`;
* the {name}`One` and {name}`Mul` instances on {name}`TauCeti.LocallyAnalyticDistribution` (for
  $`p` and $`K`): the unit $`1 = \operatorname{dirac}(0)` and the additive convolution
  $`\mu \cdot \nu`, defined on each analytic stage $`\operatorname{LA}_h(K)` by
  $`(\operatorname{stage}(h, \mu)) \circ \operatorname{convolveFunRightStage}(\operatorname{stage}(h, \nu))`,
  equivalently
  $`(\operatorname{stage}(h, \mu) \otimes \operatorname{stage}(h, \nu)) \circ \operatorname{comul}`;
* {forward}`TauCeti.LocallyAnalyticDistribution.stageSeminorm_mul_le`: submultiplicativity of every
  stage seminorm,
  $`\operatorname{stageSeminorm}(h, \mu \cdot \nu) \le \operatorname{stageSeminorm}(h, \mu) \cdot \operatorname{stageSeminorm}(h, \nu)`;
* the {name}`CommRing` instance and the {name}`Algebra` instance over $`K` on
  {name}`TauCeti.LocallyAnalyticDistribution` (for $`p` and $`K`): the commutative
  convolution $`K`-algebra structure, proved from the counit, cocommutativity, transition
  compatibility, and coassociativity of {name}`TauCeti.AnalyticStage.comul` without
  appealing to the Amice transform or assuming characteristic zero;
* {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRight`: the right-handed convolution
  action of distributions on locally analytic test functions, sending $`f` to
  $`x \mapsto \nu (y \mapsto f (x + y))` and satisfying
  $`(\mu \cdot \nu)(f) = \mu(\operatorname{convolveFunRight}(\nu, f))`;
* {forward}`TauCeti.LocallyAnalyticDistribution.ofMeasure_map_add_prodMk'` and
  {forward}`TauCeti.LocallyAnalyticDistribution.ofMulMeasure`: compatibility of
  {name}`TauCeti.LocallyAnalyticDistribution.ofMeasure` with native additive measure convolution on
  $`\mathbb{Z}_p`, bundled as an injective $`K`-algebra homomorphism from
  $`D(\operatorname{Multiplicative}(\mathbb{Z}_p), K)` to
  {name}`TauCeti.LocallyAnalyticDistribution` (for $`p` and $`K`).

## Main definitions

* {forward}`TauCeti.LocallyAnalyticDistribution.dirac`: point-mass distribution at
  $`x \in \mathbb{Z}_p`.
* {forward}`TauCeti.LocallyAnalyticDistribution.diracHom`: the monoid homomorphism from
  $`\operatorname{Multiplicative}(\mathbb{Z}_p)` to {name}`TauCeti.LocallyAnalyticDistribution` (for
  $`p` and $`K`) sending $`\operatorname{ofAdd}(x)` to $`\operatorname{dirac}(x)`.
* {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRight`: right convolution on
  $`\operatorname{LA}(\mathbb{Z}_p, K)`.
* {forward}`TauCeti.LocallyAnalyticDistribution.ofMulMeasure`: the convolution $`K`-algebra
  embedding from $`D(\operatorname{Multiplicative}(\mathbb{Z}_p), K)` to
  {name}`TauCeti.LocallyAnalyticDistribution` (for $`p` and $`K`).

## Main results

* {forward}`TauCeti.LocallyAnalyticDistribution.stageSeminorm_dirac`: every point mass has stage
  seminorm $`1` at every level.
* {forward}`TauCeti.LocallyAnalyticDistribution.dirac_injective`:
  {forward (full := TauCeti.LocallyAnalyticDistribution.dirac)}`dirac` is injective.
* {forward}`TauCeti.LocallyAnalyticDistribution.stage_mul`: stage restriction of $`\mu \cdot \nu` is
  $`\operatorname{prodFunctional}(\operatorname{stage}(h, \mu), \operatorname{stage}(h, \nu), \_) \circ \operatorname{comul}(K)`.
* {forward}`TauCeti.LocallyAnalyticDistribution.stageSeminorm_mul_le`: stage seminorms are
  submultiplicative.
* {forward}`TauCeti.LocallyAnalyticDistribution.dirac_add`:
  $`\operatorname{dirac}(x + y) = \operatorname{dirac}(x) \cdot \operatorname{dirac}(y)`.
* {forward}`TauCeti.LocallyAnalyticDistribution.coe_mul_apply`,
  {forward}`TauCeti.LocallyAnalyticDistribution.eval_convolveFunRight_zero`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRight_injective`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRight_dirac`,
  {forward}`TauCeti.LocallyAnalyticDistribution.convolveFunRight_mul`: evaluation, zero-evaluation
  recovery, faithfulness, Dirac specialization, and module action for right convolution.
* {forward}`TauCeti.LocallyAnalyticDistribution.ofMeasure_map_add_prodMk'`:
  {name}`TauCeti.LocallyAnalyticDistribution.ofMeasure` intertwines pushforward product-measure
  convolution along $`+ : \mathbb{Z}_p \times \mathbb{Z}_p \to \mathbb{Z}_p` with distribution
  convolution.
* {forward}`TauCeti.LocallyAnalyticDistribution.ofMulMeasure_injective`:
  {forward (full := TauCeti.LocallyAnalyticDistribution.ofMulMeasure)}`ofMulMeasure` is injective.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.4 and §II.2.
* P. Schneider and J. Teitelbaum, _p-adic Fourier theory_, Documenta Math. 6 (2001), 447–481.
-/

public section

open scoped AbstractMeasure ZeroAtInfty
open ZeroAtInftyContinuousMap

namespace TauCeti.LocallyAnalyticDistribution

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

open AnalyticStage LocallyAnalytic

/-! ### Point-mass distributions -/

/-- *Point-mass locally analytic distribution* $`\delta_x` at $`x \in \mathbb{Z}_p`, induced by the
Dirac measure at {lean}`x`. -/
noncomputable def dirac (x : ℤ_[p]) : LocallyAnalyticDistribution p K :=
  ofMeasure (AbstractMeasure.dirac K x)

/-- The image of a Dirac measure under {name}`ofMeasure` is {name}`dirac`. -/
@[simp]
theorem ofMeasure_dirac (x : ℤ_[p]) :
    ofMeasure (p := p) (K := K) (AbstractMeasure.dirac K x) = dirac x :=
  (rfl)

/-- $`\operatorname{dirac}(x)` evaluates a locally analytic function at {lean}`x`. -/
@[simp]
theorem coe_dirac_apply (x : ℤ_[p]) (f : LocallyAnalytic p K K) :
    (dirac (K := K) x : Module.Dual K (LocallyAnalytic p K K)) f =
      LocallyAnalytic.eval K f x := by
  rw [dirac, coe_ofMeasure_apply, AbstractMeasure.dirac_apply]

/-- On the analytic stage $`\operatorname{LA}_h(K)`, $`\operatorname{dirac}(x)` evaluates the series
of {lean}`c` at {lean}`x`. -/
theorem stage_dirac_apply (h : ℕ) (x : ℤ_[p]) (c : AnalyticStage p h K) :
    stage h (dirac (K := K) x) c = AnalyticStage.eval K c x := by
  simp

/-- On every analytic stage $`\operatorname{LA}_h(K)`, the point mass $`\operatorname{dirac}(x)` has
operator norm $`1`. -/
@[simp]
theorem norm_stage_dirac (h : ℕ) (x : ℤ_[p]) :
    ‖stage h (dirac (p := p) (K := K) x)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    rw [stage_dirac_apply, one_mul]
    exact (ContinuousMap.norm_coe_le_norm (AnalyticStage.eval K c) x).trans (norm_eval_le K c)
  · let c : AnalyticStage p h K := single (PadicInt.toZModPow h x, 0) 1
    have hc_norm : ‖c‖ = 1 := by simp [c]
    have hc_eval : stage h (dirac (p := p) (K := K) x) c = 1 := by
      rw [stage_dirac_apply]
      simp [c, eval_single]
    have hle := (stage h (dirac (p := p) (K := K) x)).le_opNorm c
    rw [hc_eval, hc_norm, norm_one, mul_one] at hle
    exact hle

/-- Every point mass $`\operatorname{dirac}(x)` has stage seminorm equal to $`1` at every analytic
level {lean}`h`.
-/
theorem stageSeminorm_dirac (h : ℕ) (x : ℤ_[p]) :
    stageSeminorm h (dirac (p := p) (K := K) x) = 1 := by
  simp

/-- Every point-mass distribution is nonzero. -/
@[simp]
theorem dirac_ne_zero (x : ℤ_[p]) : dirac (p := p) (K := K) x ≠ 0 := by
  intro hx
  have h1 := stageSeminorm_dirac (p := p) (K := K) 0 x
  rw [hx, map_zero] at h1
  exact zero_ne_one h1

/-- Distinct points of $`\mathbb{Z}_p` define distinct point-mass distributions, separated by
locally constant indicator functions of residue discs. -/
theorem dirac_injective : Function.Injective (dirac (p := p) (K := K)) := by
  intro x y hxy
  refine PadicInt.ext_of_toZModPow.mp fun h ↦ ?_
  have heval := DFunLike.congr_fun (congrArg (stage h) hxy)
    (single (PadicInt.toZModPow h x, 0) (1 : K))
  simp only [stage_dirac_apply, eval_single, pow_zero, one_smul] at heval
  by_contra hne
  simp [Ne.symm hne] at heval

/-- Two point-mass distributions are equal if and only if they are supported at the same point. -/
@[simp]
theorem dirac_inj {x y : ℤ_[p]} : dirac (p := p) (K := K) x = dirac y ↔ x = y :=
  dirac_injective.eq_iff

/-! ### Stage-level right convolution specializations -/

/-- For a distribution {lean}`ν`, the stage-level right convolution operators commute with adjacent
transitions. -/
theorem convolveFunRightStage_stage_transition (ν : LocallyAnalyticDistribution p K) {h : ℕ}
    (c : AnalyticStage p h K) :
    convolveFunRightStage (stage (h + 1) ν) (transition K c) =
      transition K (convolveFunRightStage (stage h ν) c) := by
  rw [convolveFunRightStage_transition, stage_comp_transition]

/-- For a distribution {lean}`ν`, the stage-level right convolution operators commute with
multi-level transitions. -/
theorem convolveFunRightStage_stage_transitionLE (ν : LocallyAnalyticDistribution p K) {h k : ℕ}
    (hhk : h ≤ k) (c : AnalyticStage p h K) :
    convolveFunRightStage (stage k ν) (transitionLE K hhk c) =
      transitionLE K hhk (convolveFunRightStage (stage h ν) c) := by
  rw [convolveFunRightStage_transitionLE, stage_comp_transitionLE]

/-- On the analytic stage $`\operatorname{LA}_h(K)`, $`\operatorname{dirac}(x)` is evaluation at
{lean}`x`. -/
theorem stage_dirac (h : ℕ) (x : ℤ_[p]) :
    stage h (dirac (p := p) (K := K) x) =
      (ContinuousMap.evalCLM K x).comp (AnalyticStage.eval K) := by
  ext c
  simp

/-- Stage-level right convolution with a Dirac distribution at {lean}`x` is stage translation by
{lean}`x`. -/
theorem convolveFunRightStage_stage_dirac (h : ℕ) (x : ℤ_[p]) :
    convolveFunRightStage (stage h (dirac (p := p) (K := K) x)) =
      (AnalyticStage.translate K x).toLinearIsometry.toContinuousLinearMap := by
  rw [stage_dirac, convolveFunRightStage_evalCLM_comp_eval]

/-- Stage-level right convolution with a Dirac distribution at {lean}`x` is translation by
{lean}`x`. -/
@[simp]
theorem convolveFunRightStage_stage_dirac_apply (x : ℤ_[p]) {h : ℕ} (c : AnalyticStage p h K) :
    convolveFunRightStage (stage h (dirac x)) c = AnalyticStage.translate K x c := by
  simpa using DFunLike.congr_fun (convolveFunRightStage_stage_dirac h x) c

/-! ### Stage-by-stage additive convolution and {name}`CommRing` / {name}`Algebra` structure -/

/-- The convolution unit of {lean}`LocallyAnalyticDistribution p K` is the point mass
{lean}`(dirac 0 : LocallyAnalyticDistribution p K)`. -/
noncomputable instance : One (LocallyAnalyticDistribution p K) where
  one := dirac 0

/-- The convolution unit $`1` is the point mass at $`0`. -/
theorem one_def : (1 : LocallyAnalyticDistribution p K) = dirac 0 := (rfl)

/-- The point mass at $`0` is the convolution unit $`1`. -/
@[simp]
theorem dirac_zero : dirac (p := p) (K := K) 0 = 1 := (rfl)

/-- The convolution unit $`1` evaluates a locally analytic function at $`0`. -/
@[simp]
theorem coe_one_apply (f : LocallyAnalytic p K K) :
    ((1 : LocallyAnalyticDistribution p K) : Module.Dual K (LocallyAnalytic p K K)) f =
      LocallyAnalytic.eval K f 0 :=
  coe_dirac_apply 0 f

instance : Nontrivial (LocallyAnalyticDistribution p K) :=
  nontrivial_of_ne 1 0 (dirac_ne_zero 0)

/-- *Additive convolution of locally analytic distributions*, defined on each analytic stage
$`\operatorname{LA}_h(K)` by composing $`\operatorname{stage}(h, \mu)` with
$`\operatorname{convolveFunRightStage}(\operatorname{stage}(h, \nu))`. -/
noncomputable instance : Mul (LocallyAnalyticDistribution p K) where
  mul μ ν := stagesEquiv.symm
    ⟨fun h ↦ (stage h μ).comp (convolveFunRightStage (stage h ν)),
      mem_compatibleStageFunctionals_iff.mpr fun h ↦ by
        ext c
        simp only [ContinuousLinearMap.comp_apply, convolveFunRightStage_stage_transition]
        rw [← ContinuousLinearMap.comp_apply (stage (h + 1) μ), stage_comp_transition μ h]⟩

/-- On the stage $`\operatorname{LA}_h(K)`, the convolution unit $`1` evaluates the
$`(0, 0)`-coordinate. -/
@[simp]
theorem stage_one (h : ℕ) :
    stage h (1 : LocallyAnalyticDistribution p K) = evalCLM K (0, 0) := by
  ext c
  rw [one_def, stage_dirac_apply, eval_apply_zero, evalCLM_apply]

/-- Restricting the convolution $`\mu \cdot \nu` to stage {lean}`h` composes {lean}`stage h μ` with
the stage-level right convolution operator of {lean}`stage h ν`. -/
theorem stage_mul_eq_comp_convolveFunRightStage (h : ℕ) (μ ν : LocallyAnalyticDistribution p K) :
    stage h (μ * ν) = (stage h μ).comp (convolveFunRightStage (stage h ν)) :=
  stage_stagesEquiv_symm _ h

/-- On the stage $`\operatorname{LA}_h(K)`, $`\mu \cdot \nu` is the two-variable product functional
of {lean}`stage h μ` and {lean}`stage h ν` composed with $`\operatorname{comul}(K)`. -/
theorem stage_mul (h : ℕ) (μ ν : LocallyAnalyticDistribution p K) :
    stage h (μ * ν) =
      (prodFunctional (stage h μ) (stage h ν)
        ((stage h ν).bound.imp fun _ hb ↦ hb.2)).comp (comul K) := by
  ext c
  rw [stage_mul_eq_comp_convolveFunRightStage, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, prodFunctional_apply, curryEquiv_comul]
  exact congrArg (stage h μ) (by ext i; simp)

/-- *Submultiplicativity of the stage seminorms* under additive convolution. -/
theorem stageSeminorm_mul_le (h : ℕ) (μ ν : LocallyAnalyticDistribution p K) :
    stageSeminorm h (μ * ν) ≤ stageSeminorm h μ * stageSeminorm h ν := by
  rw [stageSeminorm_apply, stageSeminorm_apply, stageSeminorm_apply, stage_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [opNorm_prodFunctional]
  exact mul_le_of_le_one_right (by positivity) opNorm_comul_le_one

/-- Every stage seminorm of the convolution unit $`1` equals $`1`. -/
theorem stageSeminorm_one (h : ℕ) :
    stageSeminorm h (1 : LocallyAnalyticDistribution p K) = 1 := by
  simp

noncomputable instance : MulZeroClass (LocallyAnalyticDistribution p K) where
  zero_mul ν := LocallyAnalyticDistribution.ext fun h ↦ by
    simp [stage_mul_eq_comp_convolveFunRightStage]
  mul_zero μ := LocallyAnalyticDistribution.ext fun h ↦ by
    simp [stage_mul_eq_comp_convolveFunRightStage]

noncomputable instance : Distrib (LocallyAnalyticDistribution p K) where
  left_distrib μ ν₁ ν₂ := LocallyAnalyticDistribution.ext fun h ↦ by
    simp [stage_mul_eq_comp_convolveFunRightStage]
  right_distrib μ₁ μ₂ ν := LocallyAnalyticDistribution.ext fun h ↦ by
    simp [stage_mul_eq_comp_convolveFunRightStage]

noncomputable instance : NonUnitalNonAssocRing (LocallyAnalyticDistribution p K) where
  left_distrib := left_distrib
  right_distrib := right_distrib
  zero_mul := zero_mul
  mul_zero := mul_zero

noncomputable instance : Ring (LocallyAnalyticDistribution p K) where
  mul_assoc μ ν ρ := LocallyAnalyticDistribution.ext fun h ↦ by
    simp only [stage_mul_eq_comp_convolveFunRightStage, convolveFunRightStage_comp,
      ContinuousLinearMap.comp_assoc]
  one_mul ν := LocallyAnalyticDistribution.ext fun h ↦ ContinuousLinearMap.ext fun c ↦ by
    simp [stage_mul_eq_comp_convolveFunRightStage]
  mul_one μ := LocallyAnalyticDistribution.ext fun h ↦ by
    rw [stage_mul_eq_comp_convolveFunRightStage, stage_one, convolveFunRightStage_evalCLM_zero,
      ContinuousLinearMap.comp_id]

/-- Locally analytic distributions form a commutative ring under additive convolution, with unit
$`1 = \operatorname{dirac}(0)`. -/
noncomputable instance : CommRing (LocallyAnalyticDistribution p K) where
  mul_comm μ ν := LocallyAnalyticDistribution.ext fun h ↦ ContinuousLinearMap.ext fun c ↦ by
    simp only [stage_mul, ContinuousLinearMap.comp_apply]
    rw [← prodFunctional_comp_congrLeft_prodComm (stage h ν)
      ((stage h ν).bound.imp fun _ hb ↦ hb.2) (stage h μ)
      ((stage h μ).bound.imp fun _ hb ↦ hb.2)]
    simp

/-- Locally analytic distributions form a commutative {lean}`K`-algebra under additive convolution,
with scalar action inherited without diamond from the defining {lean}`Submodule K`. -/
noncomputable instance : Algebra K (LocallyAnalyticDistribution p K) :=
  have hsmul_mul (r : K) (μ ν : LocallyAnalyticDistribution p K) : (r • μ) * ν = r • (μ * ν) :=
    LocallyAnalyticDistribution.ext fun h ↦ ContinuousLinearMap.ext fun c ↦ by
      simp [stage_mul_eq_comp_convolveFunRightStage]
  Algebra.ofModule hsmul_mul fun r μ ν ↦ by
    rw [mul_comm, hsmul_mul, mul_comm]

-- Defeq sanity checks against `Submodule` additive and module structures.
example : (inferInstance : CommRing (LocallyAnalyticDistribution p K)).toAddCommGroup =
    Submodule.addCommGroup (LocallyAnalyticDistribution p K) := rfl

example : (inferInstance : Algebra K (LocallyAnalyticDistribution p K)).toModule =
    Submodule.module (LocallyAnalyticDistribution p K) := rfl

/-- A scalar distribution {lean}`(algebraMap K _ a : LocallyAnalyticDistribution p K)` evaluates a
locally analytic function at $`0`, scaled by {lean}`a`. -/
@[simp]
theorem coe_algebraMap_apply (a : K) (f : LocallyAnalytic p K K) :
    (algebraMap K (LocallyAnalyticDistribution p K) a :
      Module.Dual K (LocallyAnalytic p K K)) f = a * LocallyAnalytic.eval K f 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp

/-- On the stage $`\operatorname{LA}_h(K)`,
{lean}`(algebraMap K _ a : LocallyAnalyticDistribution p K)` is
$`a \cdot \operatorname{evalCLM}(K, (0, 0))`. -/
@[simp]
theorem stage_algebraMap (h : ℕ) (a : K) :
    stage h (algebraMap K (LocallyAnalyticDistribution p K) a) = a • evalCLM K (0, 0) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, stage_one]

/-- Every stage seminorm of a scalar distribution
{lean}`(algebraMap K _ a : LocallyAnalyticDistribution p K)` equals $`\|a\|`. -/
theorem stageSeminorm_algebraMap (h : ℕ) (a : K) :
    stageSeminorm h (algebraMap K (LocallyAnalyticDistribution p K) a) = ‖a‖ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, stageSeminorm_one, mul_one]

/-- Convolution of point-mass distributions corresponds to addition in $`\mathbb{Z}_p`. -/
theorem dirac_add (x y : ℤ_[p]) :
    dirac (p := p) (K := K) (x + y) = dirac x * dirac y := by
  refine LocallyAnalyticDistribution.ext fun h ↦ ContinuousLinearMap.ext fun c ↦ ?_
  rw [stage_mul_eq_comp_convolveFunRightStage, ContinuousLinearMap.comp_apply,
    convolveFunRightStage_stage_dirac_apply, stage_dirac_apply, stage_dirac_apply,
    AnalyticStage.eval_translate, add_comm]

/-- Point-mass distributions as a monoid homomorphism from
$`\operatorname{Multiplicative}(\mathbb{Z}_p)`. -/
noncomputable def diracHom : Multiplicative ℤ_[p] →* LocallyAnalyticDistribution p K where
  toFun x := dirac x.toAdd
  map_one' := dirac_zero
  map_mul' x y := dirac_add x.toAdd y.toAdd

/-- {name}`diracHom` sends $`x \in \operatorname{Multiplicative}(\mathbb{Z}_p)` to
{lean}`(dirac x.toAdd : LocallyAnalyticDistribution p K)`. -/
@[simp]
theorem diracHom_apply (x : Multiplicative ℤ_[p]) :
    diracHom (p := p) (K := K) x = dirac x.toAdd := (rfl)

/-! ### Comparison with native convolution of measures -/

/-- *Compatibility of {name}`ofMeasure` with additive convolution of measures on $`\mathbb{Z}_p`.*
Pushing the product measure {lean}`μ.prodMk' ν` forward along
$`+ : \mathbb{Z}_p \times \mathbb{Z}_p \to \mathbb{Z}_p` and viewing the result as a locally
analytic distribution gives the stage-wise convolution {lean}`ofMeasure μ * ofMeasure ν`. -/
theorem ofMeasure_map_add_prodMk' (μ ν : D(ℤ_[p], K)) :
    ofMeasure (p := p) (K := K)
        (AbstractMeasure.map ⟨fun q : ℤ_[p] × ℤ_[p] ↦ q.1 + q.2, continuous_add⟩ (μ.prodMk' ν)) =
      ofMeasure μ * ofMeasure ν := by
  refine LocallyAnalyticDistribution.ext fun h ↦ ContinuousLinearMap.ext fun c ↦ ?_
  simp only [stage_ofMeasure, ContinuousLinearMap.comp_apply, AbstractMeasure.coe_toCLMEquiv,
    AbstractMeasure.map_apply, AbstractMeasure.prodMk'_apply,
    stage_mul_eq_comp_convolveFunRightStage]
  refine congrArg μ (ContinuousMap.ext fun x ↦ ?_)
  simp only [ContinuousMap.comp_apply, ContinuousLinearMap.comp_apply,
    AbstractMeasure.coe_toCLMEquiv, AbstractMeasure.contractSnd_apply, eval_convolveFunRightStage]
  refine congrArg ν (ContinuousMap.ext fun y ↦ ?_)
  simp

/-- *Embedding of multiplicative $`\mathbb{Z}_p`-measures as a {lean}`K`-algebra homomorphism.*
Transports a measure on $`\operatorname{Multiplicative}(\mathbb{Z}_p)` along {name}`Homeomorph.symm`
of {name}`Homeomorph.ofAdd` and views it as a locally analytic distribution on $`\mathbb{Z}_p`,
intertwining Mathlib's measure convolution with distribution convolution. -/
noncomputable def ofMulMeasure :
    D(Multiplicative ℤ_[p], K) →ₐ[K] LocallyAnalyticDistribution p K :=
  AlgHom.ofLinearMap
    (ofMeasure.comp (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm).toLinearMap)
    (by simp [AbstractMeasure.coe_arrowCongrLeft, AbstractMeasure.one_def])
    (fun μ ν ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hpush : AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm (μ * ν) =
          AbstractMeasure.map ⟨fun q : ℤ_[p] × ℤ_[p] ↦ q.1 + q.2, continuous_add⟩
            ((AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm μ).prodMk'
              (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm ν)) := by
        ext g
        simp only [AbstractMeasure.mul_def, AbstractMeasure.arrowCongrLeft_apply,
          AbstractMeasure.map_apply, AbstractMeasure.prodMk'_apply]
        refine congrArg μ (ContinuousMap.ext fun x ↦ ?_)
        simp only [ContinuousMap.comp_apply, AbstractMeasure.contractSnd_apply,
          AbstractMeasure.arrowCongrLeft_apply]
        refine congrArg ν (ContinuousMap.ext fun y ↦ ?_)
        simp [ContinuousMap.comp_apply, toAdd_mul]
      rw [hpush, ofMeasure_map_add_prodMk'])

/-- {name}`ofMulMeasure` applies {name}`ofMeasure` after transporting along {name}`Homeomorph.symm`
of {name}`Homeomorph.ofAdd`.
-/
theorem ofMulMeasure_apply (μ : D(Multiplicative ℤ_[p], K)) :
    ofMulMeasure (p := p) (K := K) μ =
      ofMeasure (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm μ) :=
  (rfl)

/-- Transporting an additive $`\mathbb{Z}_p`-measure along {name}`Homeomorph.ofAdd` and applying
{name}`ofMulMeasure` recovers {name}`ofMeasure`. -/
@[simp]
theorem ofMulMeasure_ofAdd (μ : D(ℤ_[p], K)) :
    ofMulMeasure (p := p) (K := K) (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd μ) =
      ofMeasure μ := by
  rw [ofMulMeasure_apply, ← AbstractMeasure.arrowCongrLeft_symm, LinearEquiv.symm_apply_apply]

/-- {name}`ofMulMeasure` sends the Dirac measure at
$`x \in \operatorname{Multiplicative}(\mathbb{Z}_p)` to
{lean}`(dirac x.toAdd : LocallyAnalyticDistribution p K)`. -/
@[simp]
theorem ofMulMeasure_dirac (x : Multiplicative ℤ_[p]) :
    ofMulMeasure (p := p) (K := K) (AbstractMeasure.dirac K x) = dirac x.toAdd := by
  simp [ofMulMeasure_apply, AbstractMeasure.coe_arrowCongrLeft]

/-- The {lean}`K`-algebra homomorphism {name}`ofMulMeasure` is injective. -/
theorem ofMulMeasure_injective :
    Function.Injective (ofMulMeasure (p := p) (K := K)) :=
  ofMeasure_injective.comp (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm).injective

/-- Every stage seminorm of {lean}`ofMulMeasure μ` is bounded by the measure norm of {lean}`μ`. -/
theorem stageSeminorm_ofMulMeasure_le (μ : D(Multiplicative ℤ_[p], K)) (h : ℕ) :
    stageSeminorm h (ofMulMeasure (p := p) (K := K) μ) ≤ ‖AbstractMeasure.toCLMEquiv μ‖ := by
  rw [ofMulMeasure_apply, AbstractMeasure.coe_arrowCongrLeft]
  exact (stageSeminorm_ofMeasure_le _ h).trans (AbstractMeasure.norm_toCLMEquiv_map_le μ _)

/-! ### Right convolution on test functions -/

/-- Stage-level right convolution is associative with respect to distribution convolution. -/
theorem convolveFunRightStage_stage_mul (μ ν : LocallyAnalyticDistribution p K) (h : ℕ) :
    convolveFunRightStage (stage h (μ * ν)) =
      (convolveFunRightStage (stage h μ)).comp (convolveFunRightStage (stage h ν)) := by
  rw [stage_mul_eq_comp_convolveFunRightStage, convolveFunRightStage_comp]

/-- Right convolution of a locally analytic function with a distribution, as a {lean}`K`-algebra
homomorphism into {lean}`Module.End K (LocallyAnalytic p K K)`, sending $`\nu` to
$`f \mapsto (x \mapsto \nu (y \mapsto f (x + y)))`. -/
noncomputable def convolveFunRight :
    LocallyAnalyticDistribution p K →ₐ[K] Module.End K (LocallyAnalytic p K K) :=
  AlgHom.ofLinearMap
    { toFun ν := Module.DirectLimit.map
        (fun h ↦ (convolveFunRightStage (stage h ν)).toLinearMap)
        (fun _ _ hhk ↦ LinearMap.ext (convolveFunRightStage_stage_transitionLE ν hhk))
      map_add' ν₁ ν₂ := Module.DirectLimit.hom_ext fun h ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, Module.DirectLimit.map_apply_of,
          ContinuousLinearMap.coe_coe, map_add, _root_.add_apply]
      map_smul' a ν := Module.DirectLimit.hom_ext fun h ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
          Module.DirectLimit.map_apply_of, ContinuousLinearMap.coe_coe, map_smul,
          _root_.smul_apply] }
    (Module.DirectLimit.hom_ext fun h ↦ LinearMap.ext fun c ↦ by simp)
    (fun μ ν ↦ Module.DirectLimit.hom_ext fun h ↦ LinearMap.ext fun c ↦ by
      simp [convolveFunRightStage_stage_mul])

/-- Right convolution restricts to {lean}`convolveFunRightStage (stage h ν)` on stage {lean}`h`. -/
@[simp]
theorem convolveFunRight_ofStage (ν : LocallyAnalyticDistribution p K) (h : ℕ)
    (c : AnalyticStage p h K) :
    convolveFunRight ν (ofStage K h c) =
      ofStage K h (convolveFunRightStage (stage h ν) c) := by
  simp [convolveFunRight, ofStage_def]

/-- Evaluating {lean}`convolveFunRight ν f` at {lean}`x` applies {lean}`ν` to the translate of
{lean}`f` by {lean}`x`. -/
@[simp]
theorem eval_convolveFunRight (ν : LocallyAnalyticDistribution p K) (f : LocallyAnalytic p K K)
    (x : ℤ_[p]) :
    LocallyAnalytic.eval K (convolveFunRight ν f) x =
      (ν : Module.Dual K (LocallyAnalytic p K K)) (LocallyAnalytic.translate K x f) := by
  obtain ⟨h, c, rfl⟩ := Module.DirectLimit.exists_of f
  rw [← ofStage_def, convolveFunRight_ofStage, eval_ofStage, eval_convolveFunRightStage,
    LocallyAnalytic.translate_ofStage, stage_apply]

/-- Evaluating {lean}`convolveFunRight ν f` at $`0` recovers $`\nu f`. -/
theorem eval_convolveFunRight_zero (ν : LocallyAnalyticDistribution p K)
    (f : LocallyAnalytic p K K) :
    LocallyAnalytic.eval K (convolveFunRight ν f) 0 =
      (ν : Module.Dual K (LocallyAnalytic p K K)) f := by
  simp

/-- The right convolution action {name}`convolveFunRight` is injective. -/
theorem convolveFunRight_injective :
    Function.Injective (convolveFunRight (p := p) (K := K)) := by
  intro μ ν hμν
  refine Subtype.ext <| LinearMap.ext fun f ↦ ?_
  simpa only [eval_convolveFunRight_zero] using
    congrArg (fun T ↦ LocallyAnalytic.eval K (T f) 0) hμν

/-- Right convolution with a Dirac distribution at {lean}`x` is translation by {lean}`x`. -/
@[simp]
theorem convolveFunRight_dirac (x : ℤ_[p]) (f : LocallyAnalytic p K K) :
    convolveFunRight (dirac x) f = LocallyAnalytic.translate K x f := by
  obtain ⟨h, c, rfl⟩ := Module.DirectLimit.exists_of f
  rw [← ofStage_def, convolveFunRight_ofStage, convolveFunRightStage_stage_dirac_apply,
    LocallyAnalytic.translate_ofStage]

/-- Right convolution with $`1` is the identity on locally analytic functions. -/
theorem convolveFunRight_one (f : LocallyAnalytic p K K) :
    convolveFunRight (1 : LocallyAnalyticDistribution p K) f = f := by
  simp

/-- Applying the convolution $`\mu \cdot \nu` to {lean}`f` applies {lean}`μ` to
{lean}`convolveFunRight ν f`. -/
@[simp]
theorem coe_mul_apply (μ ν : LocallyAnalyticDistribution p K) (f : LocallyAnalytic p K K) :
    ((μ * ν : LocallyAnalyticDistribution p K) : Module.Dual K (LocallyAnalytic p K K)) f =
      (μ : Module.Dual K (LocallyAnalytic p K K)) (convolveFunRight ν f) := by
  obtain ⟨h, c, rfl⟩ := Module.DirectLimit.exists_of f
  rw [← ofStage_def, convolveFunRight_ofStage, ← stage_apply, ← stage_apply,
    stage_mul_eq_comp_convolveFunRightStage, ContinuousLinearMap.comp_apply]

/-- Right convolution turns {lean}`LocallyAnalytic p K K` into a module action of the convolution
algebra: {lean}`convolveFunRight (μ * ν) = convolveFunRight μ ∘ convolveFunRight ν`. -/
theorem convolveFunRight_mul (μ ν : LocallyAnalyticDistribution p K) (f : LocallyAnalytic p K K) :
    convolveFunRight (μ * ν) f = convolveFunRight μ (convolveFunRight ν f) := by
  rw [map_mul, mul_apply_eq_comp]

end TauCeti.LocallyAnalyticDistribution
