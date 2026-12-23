/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples for interior regularity with Sobolev coefficients

Write $`z = s + i t` on $`\mathbb{C}` and $`D \xi = \partial_s \xi + J \partial_t \xi + S \xi` for
coefficient fields $`J, S`, maps from $`\mathbb{C}` to continuous $`\mathbb{R}`-linear maps from
$`V` to $`V`, where $`\partial_s \xi(z) = D\xi(z)(1)` and $`\partial_t \xi(z) = D\xi(z)(I)`.
Interior regularity for $`D` is proved by differentiating the equation: the first derivatives of a
solution solve a system of the same shape whose coefficients involve the derivatives of $`J` and
$`S`. This file computes that differentiated system, shows that its coupling term cannot be dropped,
and shows that the constant in an interior estimate for $`D` must depend on a bound for $`S`.

## Main results

* {forward}`TauCeti.crOperator_differentiated_system`: for $`\xi` that is $`C^2` near $`z`, $`J, S`
  differentiable at $`z` and $`\eta = \partial_s \xi + J \partial_t \xi + S \xi`, the pair
  $`\Xi = (\partial_s \xi, \partial_t \xi)` solves at $`z` the equation
  $`\partial_s \Xi + J_2 \partial_t \Xi + S_2 \Xi = (\partial_s \eta - (\partial_s S) \xi, \partial_t \eta - (\partial_t S) \xi)`
  with $`J_2 = \operatorname{diag}(J, J)` and $`S_2 = `
  {forward_lean (ns := TauCeti)}`differentiatedCRCoefficient (S z) (fderiv ℝ J z)`.
* {forward}`TauCeti.crOperator_differentiated_system_diag_ne`: for a non-constant complex structure
  $`J` on $`\mathbb{R}^2`, the plausible wrong coefficient $`S_2 = \operatorname{diag}(S, S)` gives
  a false equation.
* {forward}`TauCeti.eLpNorm_partialS_expNegRe`: for $`J = i`, $`S = m` and $`m \ge 0`, the function
  $`\xi = e^{-m s}` solves $`D \xi = 0` and $`\|\partial_s \xi\|_{L^q} = m \|\xi\|_{L^q}` for every
  measure, in particular on every box $`K`.
* {forward}`TauCeti.exists_lt_eLpNorm_partialT_expIIm`: for $`J = i` and $`S = m`, the solutions
  $`\xi = e^{i m t}` of $`D \xi = 0` show that no constant independent of $`m` bounds
  $`\|\partial_t \xi\|_{L^q(K)}` by $`\|\xi\|_{L^q(\Omega')}` for $`K \subseteq \Omega'`, so the
  constant of an interior estimate needs a bound on $`\|S\|`.

The exponent arithmetic of the bootstrap is checked in
{name (scope := "TauCeti.Analysis.Sobolev.ExponentLadder")}`TauCeti.sobolevExponentLadder_four`, and
$`J_2^2 = -1` whenever $`J^2 = -1` is
{name (scope := "TauCeti.Analysis.Normed.Operator.Basic")}`TauCeti.prodMap_mul_self_eq_neg_one`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Lemma B.4.4 and Proposition B.4.9.
-/

public section

open Complex MeasureTheory
open scoped ENNReal

namespace TauCeti

/-! ### The differentiated system -/

section Differentiated

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- *The differentiated system.* For a map {lean}`ξ` that is $`C^2` near {lean}`z`, coefficients
$`J, S` differentiable at {lean}`z` and $`\eta = \partial_s \xi + J \partial_t \xi + S \xi`, the
pair $`\Xi = (\partial_s \xi, \partial_t \xi)` solves at {lean}`z` the equation
$`\partial_s \Xi + J_2 \partial_t \Xi + S_2 \Xi = (\partial_s \eta - (\partial_s S) \xi, \partial_t \eta - (\partial_t S) \xi)`
with $`J_2 = \operatorname{diag}(J, J)` and
$`S_2 = \begin{pmatrix} S & \partial_s J \\ 0 & S + \partial_t J \end{pmatrix}`
({name}`TauCeti.differentiatedCRCoefficient`). The off-diagonal $`\partial_s J` and the
$`\partial_t J` term come from differentiating the coefficient {lean}`J`. -/
theorem crOperator_differentiated_system {ξ η : ℂ → V} {Ξ : ℂ → V × V} {J S : ℂ → V →L[ℝ] V}
    {z : ℂ} (hξ : ContDiffAt ℝ 2 ξ z) (hJ : DifferentiableAt ℝ J z)
    (hS : DifferentiableAt ℝ S z)
    (hη : η = fun w => fderiv ℝ ξ w 1 + J w (fderiv ℝ ξ w I) + S w (ξ w))
    (hΞ : Ξ = fun w => (fderiv ℝ ξ w 1, fderiv ℝ ξ w I)) :
    fderiv ℝ Ξ z 1 + (J z).prodMap (J z) (fderiv ℝ Ξ z I) +
        differentiatedCRCoefficient (S z) (fderiv ℝ J z) (Ξ z) =
      (fderiv ℝ η z 1 - fderiv ℝ S z 1 (ξ z), fderiv ℝ η z I - fderiv ℝ S z I (ξ z)) := by
  subst hη hΞ
  set D2 := fderiv ℝ (fderiv ℝ ξ) z
  have hsymm : ∀ v w, D2 v w = D2 w v := hξ.isSymmSndFDerivAt (by simp)
  have hDξ : HasFDerivAt (fderiv ℝ ξ) D2 z :=
    ((hξ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hξz : HasFDerivAt ξ (fderiv ℝ ξ z) z := (hξ.differentiableAt two_ne_zero).hasFDerivAt
  have hJz : HasFDerivAt J (fderiv ℝ J z) z := hJ.hasFDerivAt
  have hSz : HasFDerivAt S (fderiv ℝ S z) z := hS.hasFDerivAt
  have hpart (u : ℂ) : HasFDerivAt (fun w => fderiv ℝ ξ w u) (D2.flip u) z := by
    simpa using hDξ.clm_apply (hasFDerivAt_const u z)
  have hΞd : HasFDerivAt (fun w => (fderiv ℝ ξ w 1, fderiv ℝ ξ w I))
      ((D2.flip 1).prod (D2.flip I)) z := (hpart 1).prodMk (hpart I)
  have hηd : HasFDerivAt (fun w => fderiv ℝ ξ w 1 + J w (fderiv ℝ ξ w I) + S w (ξ w)) _ z :=
    ((hpart 1).add (hJz.clm_apply (hpart I))).add (hSz.clm_apply hξz)
  rw [hΞd.fderiv, hηd.fderiv]
  ext <;> simp [hsymm 1 I] <;> abel

/-- A non-constant complex structure on $`\mathbb{R}^2`:
$`J(s + i t)(x, y) = (s x - (1 + s^2) y, x - s y)`, the conjugate of the standard one by the shear
$`(x, y) \mapsto (x + s y, y)`. -/
noncomputable def shearComplexStructure (z : ℂ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  z.re • (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ) +
    z.re ^ 2 • (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ)

/-- $`J(s + i t)(x, y) = (s x - (1 + s^2) y, x - s y)`. -/
@[simp]
theorem shearComplexStructure_apply (z : ℂ) (x : ℝ × ℝ) :
    shearComplexStructure z x = (z.re * x.1 - (1 + z.re ^ 2) * x.2, x.1 - z.re * x.2) := by
  ext <;> simp [shearComplexStructure] <;> ring

/-- {name}`TauCeti.shearComplexStructure` is a complex structure: $`J^2 = -1` at every point. -/
theorem shearComplexStructure_mul_self (z : ℂ) :
    shearComplexStructure z * shearComplexStructure z = -1 := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_ <;>
    simp <;> ring

/-- The plausible wrong coefficient $`S_2 = \operatorname{diag}(S, S)` fails. Take the non-constant
complex structure {forward_lean}`J = TauCeti.shearComplexStructure`, $`S = 0` and
$`\xi(s + i t) = (t, 0)`, so that $`\eta = J \partial_t \xi` and $`\operatorname{diag}(S, S) = 0`.
Then $`\partial_s \Xi + J_2 \partial_t \Xi \ne (\partial_s \eta, \partial_t \eta)` at $`0`: the
$`\partial_s J` entry of $`S_2` cannot be dropped. -/
theorem crOperator_differentiated_system_diag_ne {η : ℂ → ℝ × ℝ} {Ξ : ℂ → (ℝ × ℝ) × (ℝ × ℝ)}
    (hη : η = fun w => fderiv ℝ (fun w : ℂ => (w.im, (0 : ℝ))) w 1 +
      shearComplexStructure w (fderiv ℝ (fun w : ℂ => (w.im, (0 : ℝ))) w I))
    (hΞ : Ξ = fun w => (fderiv ℝ (fun w : ℂ => (w.im, (0 : ℝ))) w 1,
      fderiv ℝ (fun w : ℂ => (w.im, (0 : ℝ))) w I)) :
    fderiv ℝ Ξ 0 1 + (shearComplexStructure 0).prodMap (shearComplexStructure 0)
        (fderiv ℝ Ξ 0 I) ≠ (fderiv ℝ η 0 1, fderiv ℝ η 0 I) := by
  have hξ (w : ℂ) : fderiv ℝ (fun w : ℂ => (w.im, (0 : ℝ))) w = imCLM.prod 0 :=
    (imCLM.prod (0 : ℂ →L[ℝ] ℝ)).fderiv
  have hΞ' : Ξ = fun _ => (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))) := by
    funext w
    simp [hΞ, hξ]
  have hη' : η = fun w => (w.re, 1) := by
    funext w
    simp [hη, hξ]
  have hηd : fderiv ℝ η 0 = reCLM.prod 0 := by
    rw [hη']
    simpa using (reCLM.hasFDerivAt (x := 0)).prodMk (hasFDerivAt_const (1 : ℝ) 0) |>.fderiv
  rw [hΞ', hηd]
  intro h
  simpa using congr($h.1.1)

end Differentiated

/-! ### Uniformity -/

/-- The derivative of $`\xi = e^{-m s}`: $`D\xi(z)(v) = -m \operatorname{Re}(v) \xi(z)`. -/
theorem fderiv_expNegRe_apply (m : ℝ) (z v : ℂ) :
    fderiv ℝ (fun w : ℂ => (Real.exp (-m * w.re) : ℂ)) z v =
      (-m * v.re : ℂ) * (Real.exp (-m * z.re) : ℂ) := by
  have h := ofRealCLM.hasFDerivAt.comp z ((reCLM.hasFDerivAt (x := z)).const_mul (-m)).exp
  simp only [Function.comp_def, ofRealCLM_apply, reCLM_apply] at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply,
    reCLM_apply, ofRealCLM_apply, smul_eq_mul, ofReal_mul, ofReal_neg]
  ring

/-- For $`J = i` and $`S = m`, the function $`\xi = e^{-m s}` solves
$`\partial_s \xi + i \partial_t \xi + m \xi = 0`. -/
theorem crOperator_expNegRe_eq_zero (m : ℝ) (z : ℂ) :
    fderiv ℝ (fun w : ℂ => (Real.exp (-m * w.re) : ℂ)) z 1 +
        I * fderiv ℝ (fun w : ℂ => (Real.exp (-m * w.re) : ℂ)) z I +
        m * (Real.exp (-m * z.re) : ℂ) = 0 := by
  rw [fderiv_expNegRe_apply, fderiv_expNegRe_apply]
  simp

/-- For $`\xi = e^{-m s}` with $`m \ge 0`, $`\|\partial_s \xi\|_{L^q(\mu)} = m \|\xi\|_{L^q(\mu)}`
for every exponent {lean}`q` and every measure {lean}`μ`, for instance Lebesgue measure restricted
to a box $`K`. Since $`\xi` solves $`D \xi = 0` for $`J = i` and $`S = m`, on a bounded box $`K` of
positive Lebesgue measure and for $`1 \le q < \infty`, where $`0 < \|\xi\|_{L^q(K)} < \infty`, the
ratio $`\|\xi\|_{W^{1,q}(K)} / \|\xi\|_{L^q(K)}` is at least {lean}`m`. -/
theorem eLpNorm_partialS_expNegRe {m : ℝ} (hm : 0 ≤ m) (q : ℝ≥0∞) (μ : Measure ℂ) :
    eLpNorm (fun z => fderiv ℝ (fun w : ℂ => (Real.exp (-m * w.re) : ℂ)) z 1) q μ =
      ENNReal.ofReal m * eLpNorm (fun w : ℂ => (Real.exp (-m * w.re) : ℂ)) q μ := by
  have h : (fun z => fderiv ℝ (fun w : ℂ => (Real.exp (-m * w.re) : ℂ)) z 1) =
      (-m : ℂ) • fun w : ℂ => (Real.exp (-m * w.re) : ℂ) := by
    funext z
    rw [fderiv_expNegRe_apply]
    simp
  rw [h, eLpNorm_const_smul]
  simp [← ofReal_norm, abs_of_nonneg hm]

/-- The derivative of $`\xi = e^{i m t}`: $`D\xi(z)(v) = i m \operatorname{Im}(v) \xi(z)`. -/
theorem fderiv_expIIm_apply (m : ℝ) (z v : ℂ) :
    fderiv ℝ (fun w : ℂ => cexp ((m * w.im : ℝ) * I)) z v =
      (m * v.im : ℂ) * I * cexp ((m * z.im : ℝ) * I) := by
  have h := (((ofRealCLM ∘L (m • imCLM)).hasFDerivAt (x := z)).mul_const I).cexp
  simp only [ContinuousLinearMap.comp_apply, smul_apply, imCLM_apply, ofRealCLM_apply,
    smul_eq_mul] at h
  rw [h.fderiv]
  simp
  ring

/-- For $`J = i` and $`S = m`, the function $`\xi = e^{i m t}` solves
$`\partial_s \xi + i \partial_t \xi + m \xi = 0`.
-/
theorem crOperator_expIIm_eq_zero (m : ℝ) (z : ℂ) :
    fderiv ℝ (fun w : ℂ => cexp ((m * w.im : ℝ) * I)) z 1 +
        I * fderiv ℝ (fun w : ℂ => cexp ((m * w.im : ℝ) * I)) z I +
        m * cexp ((m * z.im : ℝ) * I) = 0 := by
  rw [fderiv_expIIm_apply, fderiv_expIIm_apply]
  simp only [one_im, I_im, ofReal_mul, ofReal_one, ofReal_zero, mul_zero, zero_mul, mul_one,
    zero_add]
  linear_combination (m * cexp (m * z.im * I)) * I_sq

/-- *No uniform constant for unbounded $`S`.* For $`J = i` and $`S = m`, the solutions
$`\xi = e^{i m t}` of $`D \xi = 0` have $`|\xi| = 1` and $`|\partial_t \xi| = |m|`. So for
$`K \subseteq \Omega'` with {lean}`0 < μ K` and {lean}`μ Ω' < ∞`, no constant {lean}`C` independent
of $`m` gives $`\|\partial_t \xi\|_{L^q(K)} \le C \|\xi\|_{L^q(\Omega')}`: the interior estimate's
constant must depend on a bound for $`\|S\|`. -/
theorem exists_lt_eLpNorm_partialT_expIIm {q : ℝ≥0∞} (hq : q ≠ 0) {μ : Measure ℂ}
    {K Ω' : Set ℂ} (hK : μ K ≠ 0) (hKΩ : K ⊆ Ω') (hΩ : μ Ω' ≠ ∞) {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∃ m : ℝ, C * eLpNorm (fun w : ℂ => cexp ((m * w.im : ℝ) * I)) q (μ.restrict Ω') <
      eLpNorm (fun z => fderiv ℝ (fun w : ℂ => cexp ((m * w.im : ℝ) * I)) z I) q
        (μ.restrict K) := by
  have hΩ0 : μ Ω' ≠ 0 := fun h => hK (measure_mono_null hKΩ h)
  have hKtop : μ K ≠ ∞ := ne_top_of_le_ne_top hΩ (measure_mono hKΩ)
  have hq' : 0 ≤ 1 / q.toReal := by positivity
  set A := μ Ω' ^ (1 / q.toReal)
  set B := μ K ^ (1 / q.toReal)
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq' hΩ
  have hB0 : B ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hK) hKtop).ne'
  have hB : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq' hKtop
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top (ENNReal.mul_ne_top hC hA) hB0).ne
  refine ⟨n, ?_⟩
  have hξ (ν : Measure ℂ) (hν : ν ≠ 0) :
      eLpNorm (fun w : ℂ => cexp (((n : ℝ) * w.im : ℝ) * I)) q ν = ν Set.univ ^ (1 / q.toReal) := by
    rw [eLpNorm_congr_norm_ae (g := fun _ : ℂ => (1 : ℂ))
        (by fun_prop : Continuous fun w : ℂ => cexp (((n : ℝ) * w.im : ℝ) * I)).aestronglyMeasurable
        aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun w => by simp only [norm_exp_ofReal_mul_I, norm_one]),
      eLpNorm_const _ hq hν]
    simp
  have hD : (fun z => fderiv ℝ (fun w : ℂ => cexp (((n : ℝ) * w.im : ℝ) * I)) z I) =
      ((n : ℂ) * I) • fun w : ℂ => cexp (((n : ℝ) * w.im : ℝ) * I) := by
    funext z
    rw [fderiv_expIIm_apply]
    simp
  have hnI : ‖(n : ℂ) * I‖ₑ = n := by simp [← ofReal_norm]
  rw [hD, eLpNorm_const_smul, hξ _ (by simpa using hΩ0), hξ _ (by simpa using hK), hnI]
  simp only [Measure.restrict_apply_univ]
  exact (ENNReal.div_lt_iff (.inl hB0) (.inl hB)).mp hn

end TauCeti
