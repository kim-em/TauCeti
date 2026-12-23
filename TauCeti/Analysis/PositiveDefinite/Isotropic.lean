/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.PositiveDefinite.CompletelyMonotone
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotropic correlation functions valid in every dimension

A function $`\varphi` on $`[0, \infty)` is an _isotropic correlation function on $`\mathbb{R}^d`_ if
it is continuous on $`[0, \infty)`, $`\varphi(0) = 1`, and $`x \mapsto \varphi(\|x\|)` is positive
definite on $`\mathbb{R}^d`; these functions form the class $`\Phi_d` =
{forward_lean}`TauCeti.isotropicClass d`. The class $`\Phi_{\infty}` =
{forward}`TauCeti.isotropicClassInf` of the functions valid in every dimension is the intersection
of the $`\Phi_d`, $`d \ge 1`.

A function $`\varphi` with $`\varphi(0) = 1` for which $`t \mapsto \varphi(\sqrt{t})` is continuous
and completely monotone on $`[0, \infty)` lies in $`\Phi_{\infty}`: by Bernstein's theorem
$`\varphi(\sqrt{t})` is a mixture of the exponentials $`e^{-rt}`, so $`\varphi(\|x\|)` is a mixture
of the Gaussians $`e^{-r\|x\|^2}`, positive definite in every dimension. This applies to every
continuous completely monotone $`\varphi` with $`\varphi(0) = 1`, since $`\sqrt{\cdot}` is a
Bernstein function, and to the powered exponential $`e^{-c|t|^{\alpha}}` ($`c \ge 0`) and the
generalized Cauchy family $`(1 + |t|^{\alpha})^{-\beta/\alpha}` ($`\beta \ge 0`) for
$`0 < \alpha \le 2`, since $`t^{\alpha/2}` is a Bernstein function for $`\alpha \le 2`.

## Main definitions

* {forward_lean}`TauCeti.isotropicClass d`: the class $`\Phi_d`.
* {forward}`TauCeti.isotropicClassInf`: the class $`\Phi_{\infty} = \bigcap_{d \ge 1} \Phi_d`.

## Main statements

* {forward}`TauCeti.mem_isotropicClass_of_completelyMonotone_sqrt`,
  {forward}`TauCeti.mem_isotropicClassInf_of_completelyMonotone_sqrt`: $`\varphi(0) = 1` and
  $`t \mapsto \varphi(\sqrt{t})` continuous completely monotone give $`\varphi \in \Phi_d` for every
  $`d`, and $`\varphi \in \Phi_{\infty}`.
* {forward}`TauCeti.mem_isotropicClassInf_of_completelyMonotone`: every continuous completely
  monotone $`\varphi` with $`\varphi(0) = 1` lies in $`\Phi_{\infty}`.
* {forward}`TauCeti.exp_neg_rpow_mem_isotropicClassInf`: the powered exponential family.
* {forward}`TauCeti.cauchyType_mem_isotropicClassInf`: the generalized Cauchy family.

## References

* T. Gneiting, _Strictly and non-strictly positive definite functions on spheres_, Bernoulli 19
  (2013), Table 2, p. 1330.
* T. Gneiting, _Nonseparable, stationary covariance functions for space–time data_, Journal of
  the American Statistical Association 97 (2002), (9), p. 593.
* J.-P. Chilès and P. Delfiner, _Geostatistics: Modeling Spatial Uncertainty_, 2nd ed., Wiley,
  2012, pp. 72–73.

The definitions and the completely monotone members follow the file MSSS/RandomFields/Isotropic.lean
(its definition of the class $`\Phi_d`, its definition of the class $`\Phi_{\infty}`, its lemma that
completely monotone functions lie in $`\Phi_{\infty}`, its lemma on the powered exponential family,
its lemma on the Cauchy-type family) of B. Braams,
[bjbraams/lean-MSSS](https://github.com/bjbraams/lean-MSSS)
({url}`https://github.com/bjbraams/lean-MSSS`), where the two families are proved for
$`\alpha \le 1`.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The class $`\Phi_d` of isotropic correlation functions on $`\mathbb{R}^d`: the $`\varphi`
continuous on $`[0, \infty)` with $`\varphi(0) = 1` for which $`x \mapsto \varphi(\|x\|)` is
positive definite on $`\mathbb{R}^d`. -/
def isotropicClass (d : ℕ) : Set (ℝ → ℝ) :=
  {φ | ContinuousOn φ (Ici 0) ∧ φ 0 = 1 ∧
    IsPositiveDefiniteSub fun x : EuclideanSpace ℝ (Fin d) ↦ (φ ‖x‖ : ℂ)}

/-- Membership in $`\Phi_d` unfolded. -/
theorem mem_isotropicClass {d : ℕ} {φ : ℝ → ℝ} :
    φ ∈ isotropicClass d ↔ ContinuousOn φ (Ici 0) ∧ φ 0 = 1 ∧
      IsPositiveDefiniteSub fun x : EuclideanSpace ℝ (Fin d) ↦ (φ ‖x‖ : ℂ) :=
  Iff.rfl

/-- The class $`\Phi_{\infty} = \bigcap_{d \ge 1} \Phi_d` of the isotropic correlation functions
valid in every dimension. -/
def isotropicClassInf : Set (ℝ → ℝ) :=
  ⋂ d : ℕ, isotropicClass (d + 1)

/-- A function lies in $`\Phi_{\infty}` exactly when it lies in $`\Phi_{d+1}` for every $`d`. -/
theorem mem_isotropicClassInf {φ : ℝ → ℝ} :
    φ ∈ isotropicClassInf ↔ ∀ d : ℕ, φ ∈ isotropicClass (d + 1) :=
  mem_iInter

/-- *The completely monotone criterion, in one dimension {lean}`d`.* If $`\varphi(0) = 1` and
$`t \mapsto \varphi(\sqrt{t})` is continuous and completely monotone on $`[0, \infty)`, then
$`\varphi \in \Phi_d`. -/
theorem mem_isotropicClass_of_completelyMonotone_sqrt {φ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi fun t ↦ φ (Real.sqrt t)) (h0 : φ 0 = 1) (d : ℕ) :
    φ ∈ isotropicClass d := by
  -- on `[0, ∞)`, `φ` is `t ↦ φ(√(t²))`
  have hc : ContinuousOn φ (Ici 0) :=
    (hφ.continuousOn.comp (continuous_pow 2).continuousOn fun t _ ↦ mem_Ici.2 (sq_nonneg t)).congr
      fun t ht ↦ by simp [Real.sqrt_sq (mem_Ici.1 ht)]
  refine ⟨hc, h0, ?_⟩
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    isPositiveDefiniteSub_sq_norm_of_isContinuousCompletelyMonotoneOnIoi
      (E := EuclideanSpace ℝ (Fin d)) hφ

/-- *The completely monotone criterion, sufficiency* (Gneiting (2002), (9)): if $`\varphi(0) = 1`
and $`t \mapsto \varphi(\sqrt{t})` is continuous and completely monotone on $`[0, \infty)`, then
$`\varphi \in \Phi_{\infty}`. -/
theorem mem_isotropicClassInf_of_completelyMonotone_sqrt {φ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi fun t ↦ φ (Real.sqrt t)) (h0 : φ 0 = 1) :
    φ ∈ isotropicClassInf :=
  mem_isotropicClassInf.2 fun d ↦ mem_isotropicClass_of_completelyMonotone_sqrt hφ h0 (d + 1)

/-- *Completely monotone correlations lie in $`\Phi_{\infty}`.* A function that is continuous and
completely monotone on $`[0, \infty)` with $`\varphi(0) = 1` lies in $`\Phi_{\infty}`, since
$`t \mapsto \varphi(\sqrt{t})` is the composition with the Bernstein function $`\sqrt{\cdot}`. -/
theorem mem_isotropicClassInf_of_completelyMonotone {φ : ℝ → ℝ}
    (hφ : IsContinuousCompletelyMonotoneOnIoi φ) (h0 : φ 0 = 1) :
    φ ∈ isotropicClassInf := by
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt ?_ h0
  simpa only [Function.comp_def, ← Real.sqrt_eq_rpow] using
    hφ.comp_isBernsteinFunction (isBernsteinFunction_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))

/-- *The powered exponential family* (Gneiting (2013), Table 2): $`t \mapsto e^{-c|t|^{\alpha}}`
lies in $`\Phi_{\infty}` for $`c \ge 0` and $`0 < \alpha \le 2`, since
$`t \mapsto e^{-c t^{\alpha/2}}` is completely monotone. -/
theorem exp_neg_rpow_mem_isotropicClassInf {c α : ℝ} (hc : 0 ≤ c) (hα₀ : 0 < α)
    (hα₂ : α ≤ 2) : (fun t ↦ Real.exp (-c * |t| ^ α)) ∈ isotropicClassInf := by
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt
    ((isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow (s := α / 2) hc (by positivity)
      (by linarith)).congr fun t ht ↦ ?_) ?_
  · simp only [abs_of_nonneg (Real.sqrt_nonneg t), Real.rpow_div_two_eq_sqrt α (mem_Ici.1 ht)]
  · simp [Real.zero_rpow hα₀.ne']

/-- *The generalized Cauchy family* (Gneiting (2013), Table 2):
$`t \mapsto (1 + |t|^{\alpha})^{-\beta/\alpha}` lies in $`\Phi_{\infty}` for $`0 \le \alpha \le 2`
and $`\beta \ge 0`, since $`t \mapsto (1 + t^{\alpha/2})^{-\beta/\alpha}` is the completely monotone
$`u \mapsto u^{-\beta/\alpha}` composed with the Bernstein function $`t \mapsto 1 + t^{\alpha/2}`.
At $`\alpha = 0` the exponent $`-\beta/\alpha` is $`0` and the function is the constant $`1`. -/
theorem cauchyType_mem_isotropicClassInf {α β : ℝ} (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2) (hβ : 0 ≤ β) :
    (fun t ↦ (1 + |t| ^ α) ^ (-β / α)) ∈ isotropicClassInf := by
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < 1 + t ^ (α / 2) := by positivity
  have hcm : IsContinuousCompletelyMonotoneOnIoi fun t ↦ (1 + t ^ (α / 2)) ^ (-(β / α)) :=
    isContinuousCompletelyMonotoneOnIoi_iff.2
      ⟨(continuousOn_const.add (Real.continuous_rpow_const (by positivity)).continuousOn).rpow_const
        fun t ht ↦ Or.inl (hpos t (mem_Ici.1 ht)).ne',
      (isCompletelyMonotoneOnIoi_rpow_neg (div_nonneg hβ hα₀)).comp_isBernsteinFunction
        ((isBernsteinFunction_rpow (by positivity) (by linarith)).const_add zero_le_one)
        fun t ht ↦ hpos t ht.le⟩
  refine mem_isotropicClassInf_of_completelyMonotone_sqrt (hcm.congr fun t ht ↦ ?_) ?_
  · simp only [abs_of_nonneg (Real.sqrt_nonneg t), Real.rpow_div_two_eq_sqrt α (mem_Ici.1 ht),
      neg_div]
  · rcases hα₀.eq_or_lt with rfl | hα
    · simp
    · simp [Real.zero_rpow hα.ne']

end TauCeti
