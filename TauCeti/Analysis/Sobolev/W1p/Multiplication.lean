/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Leibniz
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a smooth cutoff on $`W^{1,p}(\Omega)`

The Leibniz rule of {module}`TauCeti.Analysis.Sobolev.Leibniz` says that $`\psi u` is weakly
differentiable whenever $`u` is and $`\psi` is smooth. This file upgrades that from a statement
about weak derivatives to a statement about the Sobolev space itself: if $`\psi` and $`\nabla\psi`
are bounded by a constant $`M`, then

$`u \mapsto \psi u`

is a continuous linear operator on $`W^{1,p}(\Omega)` of norm at most $`2 M`, with value component
$`\psi u` and gradient component $`\psi \nabla u + u \nabla\psi`.

Boundedness of $`\psi` _and_ of $`\nabla\psi` on $`\Omega` is what the statement needs, and neither
is automatic: for $`\psi(x) = \exp \|x\|^2` on $`\Omega = \mathbb{R}^n`, multiplication by $`\psi`
need not preserve $`L^p`. Both bounds are therefore carried explicitly, through a single constant
$`M`, so that the operator norm is visible rather than hidden behind an unquantified $`\exists C`. A
cutoff built from {name}`ContDiffBump` satisfies them, which is the intended use.

## Multiplication as localization

Multiplication by a cutoff is the standard localization device for Sobolev spaces: it is the first
step of the Meyers--Serrin $`H = W` density theorem and of the extension operator, and it is what
converts an interior estimate into an estimate on a compactly contained subdomain.  Having it as a
_bounded operator_, rather than as a pointwise membership statement, is what lets those arguments
range over a family of cutoffs while keeping uniform control of the resulting Sobolev norms.

The factor $`2` in $`\|\psi u\| \le 2 M \|u\|` is explicit, and it is the only shape the downstream
localization arguments need.

## Main declarations

* {forward}`TauCeti.W1p.contDiffSMul`: the product $`\psi u`, as an element of $`W^{1,p}(\Omega)`.
* {forward}`TauCeti.W1p.value_contDiffSMul_ae` and {forward}`TauCeti.W1p.gradient_contDiffSMul_ae`:
  its two components, $`\psi u` and $`\psi \nabla u + u \nabla\psi`.
* {forward}`TauCeti.W1p.restrictL_contDiffSMul`: restriction to a smaller open set commutes with the
  product.
* {forward}`TauCeti.W1p.eLpNorm_le_eLpNorm_value_contDiffSMul`: if $`\psi = 1` on
  $`s \subseteq \Omega`, the $`L^q(s)` norm of $`u` is at most the $`L^q(\Omega)` norm of $`\psi u`.
* {forward}`TauCeti.W1p.norm_contDiffSMul_le`: the bound $`\|\psi u\| \le 2 M \|u\|`.
* {forward}`TauCeti.W1p.contDiffSMulL`: the same map, bundled as a continuous linear operator.
* {forward}`TauCeti.W1p.norm_gradient_contDiffSMul_sq_le`: at exponent two, the weighted bound
  $`\|\nabla(\psi u)\|_2^2 \le 2 \int \psi^2 \|\nabla u\|^2 + 2 \int \|\nabla\psi\|^2 u^2`.
* {forward}`TauCeti.W1p.eLpNorm_smul_gradient_add_smul_le`: the bound
  $`\|\psi \nabla u + u \nabla\psi\|_p \le P \|\nabla u\|_p + N \|u\|_p` with separate bounds
  $`|\psi| \le P` and $`\|\nabla\psi\| \le N`.
* {forward}`TauCeti.W1p.contDiffSMul_mem_w1p0Submodule`: it preserves $`W^{1,p}_0(\Omega)`, the
  closure of $`C_c^{\infty}(\Omega)`;
  {forward}`TauCeti.W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule` is the form for a
  compactly supported cutoff, with no bounds to supply.
* {forward}`TauCeti.W1p.testFunctionSMulComp`: for $`p < \infty`, a test function $`\varphi` and a
  $`C^1` function $`G` with bounded derivative, the product $`\varphi G(u)`, with weak gradient
  $`\varphi G'(u) \nabla u + G(u) \nabla\varphi`. Unlike {name}`TauCeti.W1p.contDiffComp`, it does
  not require $`G(0) = 0`.

## References

L. C. Evans, _Partial Differential Equations_, §5.2.3, Theorem 1(iv) and §5.3.3.
-/

public section

noncomputable section

namespace TauCeti

open _root_.MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {psi : E → ℝ} {M : ℝ}

/-! ### The two $`L^p` components -/

omit [FiniteDimensional ℝ E] in
/-- The value component $`\psi u` of the product is $`L^p`, because $`\psi` is bounded. -/
theorem W1p.memLp_smul_value (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (u : W1p mu Omega p) :
    MemLp (fun x => psi x • W1p.value u x) p (mu.restrict Omega) := by
  refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M) ?_ ?_
  · exact hpsi.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hpsiM x hx) (abs_nonneg _)

/-- The gradient component $`\psi \nabla u + u \nabla\psi` of the product is $`L^p`, because $`\psi`
and $`\nabla\psi` are bounded. -/
theorem W1p.memLp_smul_gradient (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    MemLp (fun x => psi x • W1p.gradient u x + W1p.value u x • ∇ psi x) p (mu.restrict Omega) := by
  refine MemLp.add ?_ ?_
  · refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul M) ?_ ?_
    · exact hpsi.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
    · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hpsiM x hx) (norm_nonneg _)
  · refine MemLp.of_le ((Lp.memLp (W1p.value u)).const_mul M) ?_ ?_
    · exact (Lp.aestronglyMeasurable _).smul
        (ContDiff.continuous_gradient hpsi (by simp)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hgradM x hx) (abs_nonneg _)

/-! ### The product -/

/-- *Multiplication by a smooth cutoff.* If $`\psi` is smooth with $`|\psi| \le M` and
$`\|\nabla\psi\| \le M` on $`\Omega`, the product $`\psi u` of $`\psi` with a Sobolev function
$`u \in W^{1,p}(\Omega)` is again in $`W^{1,p}(\Omega)`; its weak gradient is
$`\psi \nabla u + u \nabla\psi` by the Leibniz rule. -/
def W1p.contDiffSMul (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) (u : W1p mu Omega p) :
    W1p mu Omega p :=
  W1p.mk ((W1p.memLp_smul_value hpsi hM hpsiM u).toLp _)
    ((W1p.memLp_smul_gradient hpsi hM hpsiM hgradM u).toLp _)
    (by
      have hv := (W1p.memLp_smul_value (mu := mu) (Omega := Omega) (p := p)
        hpsi hM hpsiM u).coeFn_toLp
      have hg := (W1p.memLp_smul_gradient (mu := mu) (Omega := Omega) (p := p)
        hpsi hM hpsiM hgradM u).coeFn_toLp
      refine (((W1p.hasWeakFDerivOn u).contDiff_smul_gradient hpsi).congr_ae
        hv.symm).congr_ae_deriv (hg.mono fun x hx => ?_)
      simp only [hx])

/-- The value component of $`\psi u` is $`\psi u`. -/
theorem W1p.value_contDiffSMul_ae (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • W1p.value u x := by
  rw [W1p.contDiffSMul, W1p.value_mk]
  exact MemLp.coeFn_toLp _

/-- If a cutoff $`\psi` equals $`1` on a measurable set $`s \subseteq \Omega` and {lean}`f` agrees
almost everywhere with {lean}`u`, then the $`L^q(s)` norm of {lean}`f` is at most the $`L^q(\Omega)`
norm of $`\psi u`. -/
theorem W1p.eLpNorm_le_eLpNorm_value_contDiffSMul (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    {u : W1p mu Omega p} {f : E → ℝ} (huf : W1p.value u =ᵐ[mu.restrict Omega] f) {s : Set E}
    (hs : s ⊆ Omega) (hsm : MeasurableSet s) (hpsi1 : EqOn psi 1 s) (q : ENNReal) :
    eLpNorm f q (mu.restrict s) ≤
      eLpNorm (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u)) q (mu.restrict Omega) := by
  calc eLpNorm f q (mu.restrict s)
      = eLpNorm (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u)) q (mu.restrict s) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hs
            (W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u),
          ae_restrict_of_ae_restrict_of_subset hs huf, ae_restrict_mem hsm] with x h1 h2 hx
        rw [h1, ← h2, hpsi1 hx, Pi.one_apply, one_smul]
    _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hs le_rfl)

/-- *The Leibniz rule in $`W^{1,p}(\Omega)`*: the weak gradient of $`\psi u` is
$`\psi \nabla u + u \nabla\psi`. -/
theorem W1p.gradient_contDiffSMul_ae (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u) x
        = psi x • W1p.gradient u x + W1p.value u x • ∇ psi x := by
  rw [W1p.contDiffSMul, W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-! ### Linearity and boundedness -/

/-- Multiplication by $`\psi` is additive. -/
theorem W1p.contDiffSMul_add (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u v : W1p mu Omega p) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM (u + v)
      = W1p.contDiffSMul psi hpsi hM hpsiM hgradM u
        + W1p.contDiffSMul psi hpsi hM hpsiM hgradM v := by
  have hvalue : ∀ w z : W1p mu Omega p, W1p.value (w + z) = W1p.value w + W1p.value z := by
    intro w z
    rw [map_add]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hvalue]
  filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM (u + v),
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM v,
    Lp.coeFn_add (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u))
      (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM v)),
    Lp.coeFn_add (W1p.value u) (W1p.value v)] with x h h₁ h₂ hadd hadd'
  simp only [h, h₁, h₂, hadd, hadd', hvalue u v, Pi.add_apply, smul_eq_mul]
  ring

/-- Multiplication by $`\psi` commutes with scalars. -/
theorem W1p.contDiffSMul_smul (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (c : ℝ) (u : W1p mu Omega p) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM (c • u)
      = c • W1p.contDiffSMul psi hpsi hM hpsiM hgradM u := by
  have hvalue : ∀ (a : ℝ) (w : W1p mu Omega p), W1p.value (a • w) = a • W1p.value w := by
    intro a w
    rw [map_smul]
  refine W1p.ext_value (Lp.ext ?_)
  rw [hvalue]
  filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM (c • u),
    W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
    Lp.coeFn_smul c (W1p.value (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u)),
    Lp.coeFn_smul c (W1p.value u)] with x h h₁ hsmul hsmul'
  simp only [h, h₁, hsmul, hsmul', hvalue c u, Pi.smul_apply, smul_eq_mul]
  ring

/-- *The operator bound.* Multiplication by $`\psi` increases the $`W^{1,p}` norm by a factor of at
most $`2 M`, where {lean}`M` bounds both $`|\psi|` and $`\|\nabla\psi\|`. The two bounds enter
separately: {lean}`M` scales the value and the $`\psi \nabla u` half of the gradient, while the
second {lean}`M` pays for the Leibniz error $`u \nabla\psi`, which is why a bound on $`\psi` alone
cannot suffice. -/
theorem W1p.norm_contDiffSMul_le (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    ‖W1p.contDiffSMul psi hpsi hM hpsiM hgradM u‖ ≤ 2 * M * ‖u‖ := by
  have hle : ‖(W1p.contDiffSMul psi hpsi hM hpsiM hgradM u : Sobolev1JetLp mu Omega p)‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp mu Omega p)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [W1p.norm_apply_sq_ae (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u),
      W1p.norm_apply_sq_ae u, W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u,
      W1p.gradient_contDiffSMul_ae hpsi hM hpsiM hgradM u,
      Lp.coeFn_smul (2 * M) (u : Sobolev1JetLp mu Omega p),
      ae_restrict_mem Omega.isOpen.measurableSet] with x hsq hsq' hv hg hsmul hx
    have ha : (0 : ℝ) ≤ ‖W1p.value u x‖ := norm_nonneg _
    have hb : (0 : ℝ) ≤ ‖W1p.gradient u x‖ := norm_nonneg _
    have h₁ : ‖psi x • W1p.value u x‖ ≤ M * ‖W1p.value u x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hpsiM x hx) ha
    have h₂ : ‖psi x • W1p.gradient u x + W1p.value u x • ∇ psi x‖
        ≤ M * ‖W1p.gradient u x‖ + ‖W1p.value u x‖ * M := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hpsiM x hx) hb
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hgradM x hx) (norm_nonneg _)
    have hsqle : ‖(W1p.contDiffSMul psi hpsi hM hpsiM hgradM u : Sobolev1JetLp mu Omega p) x‖ ^ 2
        ≤ (2 * M * ‖(u : Sobolev1JetLp mu Omega p) x‖) ^ 2 := by
      rw [hsq, hv, hg, mul_pow, hsq']
      have hs₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
      have hs₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      nlinarith [sq_nonneg (‖W1p.value u x‖ - ‖W1p.gradient u x‖), sq_nonneg M,
        mul_nonneg ha hb, mul_nonneg (mul_nonneg hM hM) (mul_nonneg ha hb)]
    have hBnn : (0 : ℝ) ≤ 2 * M * ‖(u : Sobolev1JetLp mu Omega p) x‖ := by positivity
    have hfinal := Real.sqrt_le_sqrt hsqle
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hBnn] at hfinal
    rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hfinal
  calc ‖W1p.contDiffSMul psi hpsi hM hpsiM hgradM u‖
      ≤ ‖(2 * M) • (u : Sobolev1JetLp mu Omega p)‖ := hle
    _ = 2 * M * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * M)]
        rfl

/-- *Multiplication by a smooth cutoff, as a continuous linear operator* on $`W^{1,p}(\Omega)`, of
norm at most $`2 M`. -/
def W1p.contDiffSMulL (psi : E → ℝ) (hpsi : ContDiff ℝ ∞ psi) {M : ℝ}
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M)
    (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) :
    W1p mu Omega p →L[ℝ] W1p mu Omega p :=
  LinearMap.mkContinuous
    { toFun := W1p.contDiffSMul psi hpsi hM hpsiM hgradM
      map_add' := W1p.contDiffSMul_add hpsi hM hpsiM hgradM
      map_smul' := W1p.contDiffSMul_smul hpsi hM hpsiM hgradM }
    (2 * M) (W1p.norm_contDiffSMul_le hpsi hM hpsiM hgradM)

@[simp]
theorem W1p.contDiffSMulL_apply (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    W1p.contDiffSMulL psi hpsi hM hpsiM hgradM u
      = W1p.contDiffSMul psi hpsi hM hpsiM hgradM u :=
  (rfl)

/-! ### Restriction -/

/-- Restriction to a smaller open set commutes with multiplication by a smooth cutoff. -/
@[simp]
theorem W1p.restrictL_contDiffSMul {U : Opens E} (hU : U ≤ Omega) (hpsi : ContDiff ℝ ∞ psi)
    (hM : 0 ≤ M) (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega p) :
    W1p.restrictL hU (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u) =
      W1p.contDiffSMul psi hpsi hM (fun x hx => hpsiM x (hU hx)) (fun x hx => hgradM x (hU hx))
        (W1p.restrictL hU u) := by
  refine W1p.restrictL_eq_of_value_ae_eq hU ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU)
      (W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM u),
    W1p.value_contDiffSMul_ae hpsi hM _ _ (W1p.restrictL hU u), W1p.value_restrictL_ae hU u]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-! ### The $`L^2` Leibniz estimate -/

/-- *The $`L^2` Leibniz estimate.* At exponent two, the gradient $`\psi \nabla u + u \nabla\psi` of
$`\psi u` satisfies

$`\|\nabla(\psi u)\|_2^2 \le 2 \int_\Omega \psi^2 \|\nabla u\|^2 + 2 \int_\Omega \|\nabla\psi\|^2 u^2`.

Unlike {name}`TauCeti.W1p.norm_contDiffSMul_le`, the two terms keep their weights $`\psi^2` and
$`\|\nabla\psi\|^2`, which is the form in which energy estimates such as Caccioppoli's inequality
are applied to a localized function. -/
theorem W1p.norm_gradient_contDiffSMul_sq_le (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (u : W1p mu Omega 2) :
    ‖W1p.gradient (W1p.contDiffSMul psi hpsi hM hpsiM hgradM u)‖ ^ 2 ≤
      2 * ∫ x in Omega, psi x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu +
        2 * ∫ x in Omega, ‖∇ psi x‖ ^ 2 * W1p.value u x ^ 2 ∂mu := by
  have hmem := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  have hI1 : Integrable (fun x => psi x ^ 2 * ‖W1p.gradient u x‖ ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq.bdd_mul
      (hpsi.continuous.pow 2).aestronglyMeasurable
      (c := M ^ 2) (hmem.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpsiM x hx) 2)
  have hI2 : Integrable (fun x => ‖∇ psi x‖ ^ 2 * W1p.value u x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_sq.bdd_mul
      ((ContDiff.continuous_gradient hpsi (by simp)).norm.pow 2).aestronglyMeasurable (c := M ^ 2)
      (hmem.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_pow, abs_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgradM x hx) 2)
  rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hI1.const_mul 2) (hI2.const_mul 2)]
  refine integral_mono_ae (Lp.memLp (W1p.gradient _)).norm.integrable_sq
    ((hI1.const_mul 2).add (hI2.const_mul 2)) ?_
  filter_upwards [W1p.gradient_contDiffSMul_ae hpsi hM hpsiM hgradM u] with x hx
  have htri := norm_add_le (psi x • W1p.gradient u x) (W1p.value u x • ∇ psi x)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at htri
  rw [hx]
  have h1 : |psi x| ^ 2 = psi x ^ 2 := sq_abs _
  have h2 : |W1p.value u x| ^ 2 = W1p.value u x ^ 2 := sq_abs _
  nlinarith [norm_nonneg (psi x • W1p.gradient u x + W1p.value u x • ∇ psi x),
    abs_nonneg (psi x), abs_nonneg (W1p.value u x), norm_nonneg (W1p.gradient u x),
    norm_nonneg (∇ psi x),
    sq_nonneg (|psi x| * ‖W1p.gradient u x‖ - |W1p.value u x| * ‖∇ psi x‖)]

/-- *The $`L^p` Leibniz bound with separate constants.* If $`|\psi| \le P` and
$`\|\nabla\psi\| \le N` on $`\Omega`, the gradient $`\psi \nabla u + u \nabla\psi` of $`\psi u`
satisfies

$`\|\psi \nabla u + u \nabla\psi\|_{L^p(\Omega)} \le P \|\nabla u\|_{L^p(\Omega)} + N \|u\|_{L^p(\Omega)}`.

Unlike {name}`TauCeti.W1p.norm_contDiffSMul_le`, the bounds on $`\psi` and on $`\nabla\psi` enter
separately. This is the form that estimates on a ball of radius $`r` need, where a cutoff has
$`|\psi| \le 1` but $`\|\nabla\psi\|` of order $`1 / r`. -/
theorem W1p.eLpNorm_smul_gradient_add_smul_le (hpsi : ContDiff ℝ ∞ psi) {P N : ℝ} (hP0 : 0 ≤ P)
    (hN0 : 0 ≤ N) (hP : ∀ x ∈ Omega, |psi x| ≤ P) (hN : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ N)
    (u : W1p mu Omega p) :
    eLpNorm (fun x => psi x • W1p.gradient u x + W1p.value u x • ∇ psi x) p (mu.restrict Omega) ≤
      ENNReal.ofReal (P * ‖W1p.gradient u‖ + N * ‖W1p.value u‖) := by
  have hmem := ae_restrict_mem (μ := mu) Omega.isOpen.measurableSet
  have h1 : eLpNorm (fun x => psi x • W1p.gradient u x) p (mu.restrict Omega) ≤
      ENNReal.ofReal P * eLpNorm (W1p.gradient u) p (mu.restrict Omega) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => psi x • W1p.gradient u x)
      (hpsi.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (hmem.mono fun x hx => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hP x hx) (norm_nonneg _)) _
  have h2 : eLpNorm (fun x => W1p.value u x • ∇ psi x) p (mu.restrict Omega) ≤
      ENNReal.ofReal N * eLpNorm (W1p.value u) p (mu.restrict Omega) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun x => W1p.value u x • ∇ psi x)
      ((Lp.aestronglyMeasurable (W1p.value u)).smul
        (ContDiff.continuous_gradient hpsi (by simp)).aestronglyMeasurable)
      (hmem.mono fun x hx => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hN x hx) (norm_nonneg _)) _
  refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans ((add_le_add h1 h2).trans_eq ?_)
  simp only [← Lp.eNorm_def, ← ofReal_norm]
  rw [← ENNReal.ofReal_mul hP0, ← ENNReal.ofReal_mul hN0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ### The zero-boundary subspace is preserved -/

/-- Multiplying a test function by a smooth $`\psi` gives the test function $`\psi \varphi`,
whichever of the two orders — multiply then embed, or embed then multiply — is used. -/
theorem W1p.contDiffSMul_ofTestFunctionₗ (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    (phi Phi : 𝓓(Omega, ℝ))
    (hPhi : (Phi : E → ℝ) = psi * (phi : E → ℝ)) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM (W1p.ofTestFunctionₗ mu Omega p phi)
      = W1p.ofTestFunctionₗ mu Omega p Phi := by
  refine W1p.ext_value (Lp.ext ?_)
  rw [W1p.value_ofTestFunctionₗ]
  filter_upwards [W1p.value_contDiffSMul_ae hpsi hM hpsiM hgradM
      (W1p.ofTestFunctionₗ mu Omega p phi),
    testFunctionLp_apply_ae (mu := mu) p phi, testFunctionLp_apply_ae (mu := mu) p Phi]
    with x h h₁ h₂
  rw [h, W1p.value_ofTestFunctionₗ, h₁, h₂, hPhi, Pi.mul_apply, smul_eq_mul]

/-- *$`W^{1,p}_0(\Omega)` is stable under multiplication by a smooth cutoff.* Since $`\psi \varphi`
is again a test function supported in $`\Omega`, the operator maps the generating test-function jets
back into $`W^{1,p}_0(\Omega)`, and continuity extends that to their closure. This is the form
localization arguments for zero-boundary functions use, because a cutoff must not create a boundary
trace. -/
theorem W1p.contDiffSMul_mem_w1p0Submodule (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    W1p.contDiffSMul psi hpsi hM hpsiM hgradM u ∈ w1p0Submodule mu Omega p := by
  have hclosed : IsClosed (W1p.contDiffSMulL psi hpsi hM hpsiM hgradM ⁻¹'
      (w1p0Submodule mu Omega p : Set (W1p mu Omega p))) :=
    (w1p0Submodule mu Omega p).isClosed.preimage
      (W1p.contDiffSMulL psi hpsi hM hpsiM hgradM).continuous
  have htest : ∀ phi : 𝓓(Omega, ℝ), W1p.ofTestFunctionₗ mu Omega p phi ∈
      W1p.contDiffSMulL psi hpsi hM hpsiM hgradM ⁻¹'
        (w1p0Submodule mu Omega p : Set (W1p mu Omega p)) := by
    intro phi
    obtain ⟨Phi, hPhi⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hpsi.contDiffOn phi
    simp only [Set.mem_preimage, SetLike.mem_coe, W1p.contDiffSMulL_apply,
      W1p.contDiffSMul_ofTestFunctionₗ hpsi hM hpsiM hgradM phi Phi hPhi]
    exact W1p.ofTestFunctionₗ_mem_w1p0Submodule Phi
  have := w1p0Submodule_subset_of_isClosed hclosed htest hu
  simpa using this

/-- If $`u \in W^{1,p}_0(\Omega)` and $`\psi` is smooth and compactly supported, then $`\psi u` is
the value of an element of $`W^{1,p}_0(\Omega)`. The bounds on $`\psi` and $`\nabla\psi` come from
the compact support. -/
theorem W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule (hpsi : ContDiff ℝ ∞ psi)
    (hpsic : HasCompactSupport psi) {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    ∃ v : W1p0 mu Omega p,
      W1p.value (v : W1p mu Omega p) =ᵐ[mu.restrict Omega] fun x => psi x * W1p.value u x := by
  obtain ⟨M, hM, hpsiM, hgradM⟩ := (hpsi.of_le (by simp)).exists_abs_le_and_norm_gradient_le hpsic
  exact ⟨⟨_, W1p.contDiffSMul_mem_w1p0Submodule hpsi hM (fun x _ => hpsiM x)
    (fun x _ => hgradM x) hu⟩, (W1p.value_contDiffSMul_ae hpsi hM (fun x _ => hpsiM x)
      (fun x _ => hgradM x) u).mono fun x hx => by rw [hx, smul_eq_mul]⟩

/-- The operator norm of multiplication by $`\psi` is at most $`2 M`. -/
theorem W1p.norm_contDiffSMulL_le (hpsi : ContDiff ℝ ∞ psi) (hM : 0 ≤ M)
    (hpsiM : ∀ x ∈ Omega, |psi x| ≤ M) (hgradM : ∀ x ∈ Omega, ‖∇ psi x‖ ≤ M) :
    ‖W1p.contDiffSMulL (mu := mu) (Omega := Omega) (p := p)
      psi hpsi hM hpsiM hgradM‖ ≤ 2 * M :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-! ### Products of a test function with a composition -/

section TestFunctionSMulComp

open scoped NNReal

variable {G : ℝ → ℝ} {N : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A test function and its gradient are bounded on $`\Omega` by a common nonnegative constant. -/
private theorem exists_abs_le_and_norm_gradient_le_testFunction (phi : 𝓓(Omega, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ Omega, |phi x| ≤ M) ∧ ∀ x ∈ Omega, ‖∇ (phi : E → ℝ) x‖ ≤ M := by
  obtain ⟨M, hM, hphiM, hgradM⟩ :=
    (phi.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le phi.hasCompactSupport
  exact ⟨M, hM, fun x _ => hphiM x, fun x _ => hgradM x⟩

/-- *The product of a test function with a composition.* For $`1 \le p < \infty`, a test function
$`\varphi \in C_c^{\infty}(\Omega)` and a $`C^1` function {lean}`G` with bounded derivative, the
product $`\varphi G(u)` of $`\varphi` with the composition $`G(u)` of a Sobolev function
$`u \in W^{1,p}(\Omega)` is again in $`W^{1,p}(\Omega)`. Its value and weak gradient are
$`\varphi G(u)` and $`\varphi G'(u) \nabla u + G(u) \nabla\varphi`, by
{forward}`TauCeti.W1p.value_testFunctionSMulComp_ae` and
{forward}`TauCeti.W1p.gradient_testFunctionSMulComp_ae`.

Unlike {name}`TauCeti.W1p.contDiffComp`, no condition $`G(0) = 0` is needed: the compact support of
$`\varphi` makes the constant part $`G(0) \varphi` a Sobolev function. The product is formed as
$`\varphi (G(u) - G(0)) + G(0) \varphi`. -/
def W1p.testFunctionSMulComp (hp : p ≠ (∞ : ℝ≥0∞)) (phi : 𝓓(Omega, ℝ)) (hG : ContDiff ℝ 1 G)
    (hN : ∀ t, ‖deriv G t‖₊ ≤ N) (u : W1p mu Omega p) : W1p mu Omega p :=
  W1p.contDiffSMul phi phi.contDiff
      (exists_abs_le_and_norm_gradient_le_testFunction phi).choose_spec.1
      (exists_abs_le_and_norm_gradient_le_testFunction phi).choose_spec.2.1
      (exists_abs_le_and_norm_gradient_le_testFunction phi).choose_spec.2.2
      (W1p.contDiffComp hp (hG.sub contDiff_const)
        (fun t => by rw [deriv_sub_const]; exact hN t) (sub_self (G 0)) u) +
    G 0 • W1p.ofTestFunctionₗ mu Omega p phi

/-- The value of {lean}`W1p.testFunctionSMulComp hp phi hG hN u` is $`\varphi G(u)` almost
everywhere. -/
theorem W1p.value_testFunctionSMulComp_ae (hp : p ≠ (∞ : ℝ≥0∞)) (phi : 𝓓(Omega, ℝ))
    (hG : ContDiff ℝ 1 G) (hN : ∀ t, ‖deriv G t‖₊ ≤ N) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.value (W1p.testFunctionSMulComp hp phi hG hN u) x = phi x * G (W1p.value u x) := by
  rw [W1p.testFunctionSMulComp]
  set w := W1p.contDiffComp hp (hG.sub contDiff_const)
    (fun t => by rw [deriv_sub_const]; exact hN t) (sub_self (G 0)) u
  set h := exists_abs_le_and_norm_gradient_le_testFunction phi
  set Φ := W1p.ofTestFunctionₗ mu Omega p phi
  set Ψ := W1p.contDiffSMul phi phi.contDiff h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2 w
  have hlin : W1p.value (Ψ + G 0 • Φ) = W1p.value Ψ + G 0 • W1p.value Φ := by
    simp only [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (W1p.value Ψ) (G 0 • W1p.value Φ),
    Lp.coeFn_smul (G 0) (W1p.value Φ),
    W1p.value_contDiffSMul_ae phi.contDiff h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2 w,
    W1p.value_contDiffComp_ae hp (hG.sub contDiff_const)
      (fun t => by rw [deriv_sub_const]; exact hN t) (sub_self (G 0)) u,
    testFunctionLp_apply_ae (mu := mu) p phi] with x h₁ h₂ h₃ h₄ h₅
  rw [hlin, h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, W1p.value_ofTestFunctionₗ, h₅,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The weak gradient of {lean}`W1p.testFunctionSMulComp hp phi hG hN u` is
$`\varphi G'(u) \nabla u + G(u) \nabla\varphi` almost everywhere. -/
theorem W1p.gradient_testFunctionSMulComp_ae (hp : p ≠ (∞ : ℝ≥0∞)) (phi : 𝓓(Omega, ℝ))
    (hG : ContDiff ℝ 1 G) (hN : ∀ t, ‖deriv G t‖₊ ≤ N) (u : W1p mu Omega p) :
    ∀ᵐ x ∂mu.restrict Omega,
      W1p.gradient (W1p.testFunctionSMulComp hp phi hG hN u) x =
        (phi x * deriv G (W1p.value u x)) • W1p.gradient u x +
          G (W1p.value u x) • ∇ (phi : E → ℝ) x := by
  rw [W1p.testFunctionSMulComp]
  set w := W1p.contDiffComp hp (hG.sub contDiff_const)
    (fun t => by rw [deriv_sub_const]; exact hN t) (sub_self (G 0)) u
  set h := exists_abs_le_and_norm_gradient_le_testFunction phi
  set Φ := W1p.ofTestFunctionₗ mu Omega p phi
  set Ψ := W1p.contDiffSMul phi phi.contDiff h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2 w
  have hlin : W1p.gradient (Ψ + G 0 • Φ) = W1p.gradient Ψ + G 0 • W1p.gradient Φ := by
    simp only [map_add, map_smul]
  filter_upwards [Lp.coeFn_add (W1p.gradient Ψ) (G 0 • W1p.gradient Φ),
    Lp.coeFn_smul (G 0) (W1p.gradient Φ),
    W1p.gradient_contDiffSMul_ae phi.contDiff h.choose_spec.1 h.choose_spec.2.1
      h.choose_spec.2.2 w,
    W1p.value_contDiffComp_ae hp (hG.sub contDiff_const)
      (fun t => by rw [deriv_sub_const]; exact hN t) (sub_self (G 0)) u,
    W1p.gradient_contDiffComp_ae hp (hG.sub contDiff_const)
      (fun t => by rw [deriv_sub_const]; exact hN t) (sub_self (G 0)) u,
    gradientTestFunctionLp_apply_ae (mu := mu) p phi] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [hlin, h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, h₅, W1p.gradient_ofTestFunctionₗ, h₆,
    deriv_sub_const, mul_smul, sub_smul]
  abel

end TestFunctionSMulComp

/-- The Leibniz rule for a $`C^1` scalar factor $`\psi` on $`\Omega`. If $`u, D \in W^{1,p}(\Omega)`
and {lean}`D` is the weak derivative of {lean}`u` along {lean}`w`, then
$`\psi \langle \nabla u, w \rangle` has the weak derivative
$`\psi \langle \nabla D, v \rangle + (\partial_v \psi) \langle \nabla u, w \rangle` along any
direction {lean}`v`. -/
theorem W1p.hasWeakLineDerivOn_smul_inner_gradient (hpsi : ContDiffOn ℝ 1 psi Omega)
    {u D : W1p mu Omega p} {v w : E}
    (hD : HasWeakLineDerivOn mu Omega (W1p.value u) (W1p.value D) w) :
    HasWeakLineDerivOn mu Omega
      (fun x => psi x • innerSL ℝ (W1p.gradient u x) w)
      (fun x => psi x • innerSL ℝ (W1p.gradient D x) v +
        fderiv ℝ psi x v • innerSL ℝ (W1p.gradient u x) w) v := by
  -- `∂_w u` agrees with the value of `D` almost everywhere on `Ω`, so it has the same weak
  -- derivatives.
  have hae : W1p.value D =ᵐ[mu.restrict Omega]
      fun x => innerSL ℝ (W1p.gradient u x) w :=
    hD.ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn _)
  exact (((W1p.hasWeakFDerivOn D).hasWeakLineDerivOn _).congr_ae hae).contDiffOn_smul_of_ne_zero
    hpsi one_ne_zero

end TauCeti
