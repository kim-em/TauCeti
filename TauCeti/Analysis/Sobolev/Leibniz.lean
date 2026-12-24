/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.Measurable
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Distribution.TestFunction.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import scripts.DocRoles

set_option doc.verso true

/-!
# The product rule for weak derivatives

A weak derivative is additive and commutes with scalars ({name}`TauCeti.HasWeakLineDerivOn.add`,
{name}`TauCeti.HasWeakLineDerivOn.const_smul`), but localization needs one more algebraic rule:
multiplication by a _variable_ smooth factor. This file proves it. For a smooth
$`\psi : E \to \mathbb{R}` and a weakly differentiable $`u`,

$`\partial_v (\psi u) = \psi\, \partial_v u + (\partial_v \psi)\, u`

on $`\Omega`, in the weak sense of {name}`TauCeti.HasWeakLineDerivOn`.

The proof is the one-line distributional computation. Testing $`\psi u` against
$`\partial_v \varphi` is the same as testing $`u` against
$`\psi\, \partial_v \varphi = \partial_v (\psi \varphi) - (\partial_v \psi)\, \varphi`, and
$`\psi \varphi` is again a test function on $`\Omega`, because multiplying by a smooth function
neither enlarges a support nor destroys smoothness. So the defining identity for $`u` applies to it,
and the leftover term $`(\partial_v \psi)\, \varphi` is the second summand of the Leibniz formula.
No smoothness of $`u` is used, and no boundary hypothesis on $`\Omega`: $`\psi \varphi` is compactly
supported _inside_ $`\Omega`, so no boundary term appears.

Smoothness of $`\psi` is what makes $`\psi \varphi` a member of Mathlib's {name}`TestFunction` type,
whose smoothness order is $`\infty`, and it is what cutoffs built from {name}`ContDiffBump` supply.
Only smoothness on $`\Omega` is used ({forward}`TauCeti.HasWeakLineDerivOn.contDiffOn_smul`), since
$`\psi \varphi` only sees $`\psi` on $`\operatorname{tsupport}(\varphi)`; a coefficient field of an
elliptic operator, smooth in the domain but not beyond it, is a factor of this kind. For an additive
Haar measure, a factor that is only $`C^1` on $`\Omega` also suffices
({forward}`TauCeti.HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero`), as a consequence of the
Lipschitz rule below. Expanding in a basis gives the rule $`D(T u) = T\, Du + (DT)\, u` for a $`C^1`
field $`T` of linear maps between finite-dimensional spaces
({forward}`TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero`).

## Lipschitz factors

The rule also holds for a factor $`\psi` that is only Lipschitz on $`\Omega`, with
$`\partial_v \psi` its directional derivative, which exists almost everywhere by Rademacher's
theorem ({forward}`TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul`). This is the form needed for
coefficient fields that are merely Lipschitz, such as those produced by flattening a $`C^2`
boundary. The proof mollifies a Lipschitz extension of $`\psi` by normalized bumps $`\rho_n` of
radius $`1 / (n + 1)` and applies the smooth rule to $`\psi_n = \rho_n \star \psi`. The factors
$`\psi_n` converge to $`\psi` uniformly, while $`\partial_v \psi_n = \rho_n \star \partial_v \psi`
stays bounded by the Lipschitz constant and converges to $`\partial_v \psi` almost everywhere by the
Lebesgue differentiation theorem. The identity tested against a fixed $`\varphi` then passes to the
limit: uniform convergence handles the $`\psi_n` terms
({name}`ContDiffBump.tendsto_integral_normed_convolution_smul`) and dominated convergence the
$`\partial_v \psi_n` term
({name}`LipschitzWith.tendsto_integral_fderiv_normed_convolution_apply_smul`). For a factor that is
also bounded, an $`L^p` weak derivative of $`u` gives one of $`\psi u`, with the $`L^p` bound
$`\|\partial_v (\psi u)\| \le M \|\partial_v u\| + K \|v\| \|u\|` for $`|\psi| \le M`
({forward}`TauCeti.HasWeakLineDerivOn.exists_norm_le_lipschitzOnWith_smul`).

## Why this is the localization tool

Typically $`\psi` is a cutoff. Multiplying by one is how a global statement about $`W^{k,p}(\Omega)`
is reduced to a local one: it is the first step of the Meyers–Serrin $`H = W` density theorem and of
the extension operator, and it is what turns an interior estimate into an estimate on a compactly
contained subdomain. The second summand $`(\partial_v \psi)\, u` is exactly the error such an
argument has to absorb, so having it with an explicit, non-asymptotic formula is the point.

## Main declarations

* {forward}`TauCeti.HasWeakLineDerivOn.contDiffOn_smul`: the Leibniz rule in a direction $`v`, for a
  factor smooth on $`\Omega`.
* {forward}`TauCeti.HasWeakLineDerivOn.contDiff_smul`: its case of a factor smooth on all of $`E`.
* {forward}`TauCeti.HasWeakFDerivOn.contDiffOn_smul`,
  {forward}`TauCeti.HasWeakFDerivOn.contDiff_smul`: its Fréchet form, with the rank-one correction
  $`v \mapsto (D\psi(x)\, v)\, u(x)`.
* {forward}`TauCeti.HasWeakLineDerivOn.smul_contDiff` and
  {forward}`TauCeti.HasWeakFDerivOn.smul_contDiff`: the rule with the roles exchanged, for a weakly
  differentiable scalar $`a` and a smooth vector-valued $`g`: $`D(a g) = a\, Dg + Da \otimes g`.
* {forward}`TauCeti.HasWeakLineDerivOn.lipschitzWith_smul` and
  {forward}`TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul`: the rule in a direction $`v` for a
  Lipschitz factor, with its almost-everywhere directional derivative.
* {forward}`TauCeti.HasWeakLineDerivOn.locallyLipschitzOn_smul`: the same for a factor that is only
  locally Lipschitz on $`\Omega`, such as the continuous representative of a $`W^{1,\infty}`
  function.
* {forward}`TauCeti.HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero`,
  {forward}`TauCeti.HasWeakFDerivOn.contDiffOn_smul_of_ne_zero`: the rule in both forms for a factor
  that is $`C^n` on $`\Omega` with $`n \ne 0` (at least $`C^1`), for an additive Haar measure.
* {forward}`TauCeti.HasWeakLineDerivOn.contDiffOn_clm_apply_of_ne_zero`,
  {forward}`TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero`: the same rule in both forms
  for a $`C^1` factor with values in linear maps between finite-dimensional spaces,
  $`\partial_v (\Phi u) = \Phi\, \partial_v u + (\partial_v \Phi)\, u`.
* {forward}`TauCeti.HasWeakLineDerivOn.exists_norm_le_lipschitzOnWith_smul`: a bounded Lipschitz
  factor keeps an $`L^p` weak derivative in $`L^p`, with an explicit bound.
* {forward}`TauCeti.eLpNorm_smul_add_fderiv_smulRight_le`: for $`1 \le p`, the $`L^p` bound
  $`\|\psi\, Du + D\psi \otimes u\|_{L^p} \le A \|Du\|_{L^p} + B \|u\|_{L^p}` when $`|\psi| \le A`
  and $`\|D\psi\| \le B` almost everywhere.
* {forward}`TauCeti.eLpNorm_fderiv_le_of_eqOn_smul`: the same bound for the derivative of a function
  equal to $`\psi u` on an open set, for a cutoff $`\psi` vanishing off a subset $`K`, with the
  derivative of $`u` measured on $`K` only.
* {forward}`TauCeti.HasWeakFDerivOn.contDiffOn_smul_gradient`,
  {forward}`TauCeti.HasWeakFDerivOn.contDiff_smul_gradient`: the form consumed by
  {name (scope := "TauCeti.Analysis.Sobolev.W1p.Basic")}`TauCeti.W1p`, where a weak derivative of a
  scalar function is recorded by its Riesz representative and the rule reads
  $`\nabla(\psi u) = \psi \nabla u + u \nabla\psi`.

## References

* L. C. Evans, _Partial Differential Equations_, §5.2.3, Theorem 1(iv).
* L. C. Evans, R. F. Gariepy, _Measure Theory and Fine Properties of Functions_, revised ed.,
  §4.2.2 (products of Sobolev functions with Lipschitz functions).
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

section General

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [OpensMeasurableSpace E]
  {Ω : Opens E} {v : E} {μ : Measure E} {u u' : E → F} {ψ : E → ℝ}

/-- *The Leibniz rule for weak directional derivatives, local form.* If {lean}`u'` is a weak
derivative of {lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`ψ` is smooth on
{lean}`Ω`, then $`\psi u` is weakly differentiable in the direction {lean}`v` on {lean}`Ω`, with
derivative $`\psi u' + (\partial_v \psi)\, u`.

Nothing is assumed about {lean}`ψ` off {lean}`Ω`, and nothing about {lean}`Ω` beyond openness: the
test function $`\psi \varphi` used in the proof is still compactly supported inside {lean}`Ω`, so
the boundary term of the classical integration by parts is absent here just as it is in the
definition. -/
theorem HasWeakLineDerivOn.contDiffOn_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) v := by
  have hdψ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ ψ x v) Ω :=
    (hψ.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
  have hu : LocallyIntegrableOn (fun x => ψ x • u x) Ω μ :=
    h.locallyIntegrableOn.continuousOn_smul_of_isOpen Ω.isOpen hψ.continuousOn
  have hu' : LocallyIntegrableOn (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) Ω μ :=
    (h.locallyIntegrableOn_deriv.continuousOn_smul_of_isOpen Ω.isOpen hψ.continuousOn).add
      (h.locallyIntegrableOn.continuousOn_smul_of_isOpen Ω.isOpen hdψ.continuousOn)
  rw [hasWeakLineDerivOn_iff_testFunction]
  refine ⟨h.completeSpace, hu, hu', fun φ => ?_⟩
  -- `ψ φ` and `(∂_v ψ) φ` are test functions on `Ω`.
  obtain ⟨Φ, hΦ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hψ φ
  obtain ⟨Ψ, hΨ⟩ := TestFunction.exists_coe_eq_smul_of_contDiffOn hdψ φ
  have hint1 : Integrable (fun x => lineDeriv ℝ (Φ : E → ℝ) x v • u x) μ :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn h.locallyIntegrableOn Φ v
  have hint2 : Integrable (fun x => (Ψ : E → ℝ) x • u x) μ :=
    Ψ.integrable_smul h.locallyIntegrableOn
  have hint3 : Integrable (fun x => (Φ : E → ℝ) x • u' x) μ :=
    Φ.integrable_smul h.locallyIntegrableOn_deriv
  -- The classical product rule for the smooth factors.
  have hlineΦ : ∀ x, lineDeriv ℝ (Φ : E → ℝ) x v
      = ψ x * lineDeriv ℝ (φ : E → ℝ) x v + (Ψ : E → ℝ) x := fun x => by
    rw [hΦ, hΨ, TestFunction.lineDeriv_fun_smul_of_differentiableOn
      (hψ.differentiableOn (by simp)) φ le_top x v]
    simp only [smul_eq_mul]
  have hsplit : ∫ x, (φ : E → ℝ) x • (ψ x • u' x + fderiv ℝ ψ x v • u x) ∂μ
      = ∫ x, (Φ : E → ℝ) x • u' x ∂μ + ∫ x, (Ψ : E → ℝ) x • u x ∂μ := by
    rw [← integral_add hint3 hint2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hΦ, hΨ, smul_add, smul_smul, smul_eq_mul, mul_comm]
  calc ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (ψ x • u x) ∂μ
      = ∫ x, (lineDeriv ℝ (Φ : E → ℝ) x v • u x - (Ψ : E → ℝ) x • u x) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hlineΦ x, add_smul, add_sub_cancel_right, smul_smul, mul_comm]
    _ = ∫ x, lineDeriv ℝ (Φ : E → ℝ) x v • u x ∂μ - ∫ x, (Ψ : E → ℝ) x • u x ∂μ :=
        integral_sub hint1 hint2
    _ = -∫ x, (Φ : E → ℝ) x • u' x ∂μ - ∫ x, (Ψ : E → ℝ) x • u x ∂μ := by
        rw [h.integral_lineDeriv_smul_eq_neg_integral_smul Φ]
    _ = -∫ x, (φ : E → ℝ) x • (ψ x • u' x + fderiv ℝ ψ x v • u x) ∂μ := by
        rw [hsplit]; abel

/-- *The Leibniz rule for weak directional derivatives.* If {lean}`u'` is a weak derivative of
{lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`ψ` is smooth, then $`\psi u` is weakly
differentiable in the direction {lean}`v` on {lean}`Ω`, with derivative
$`\psi u' + (\partial_v \psi)\, u`. -/
theorem HasWeakLineDerivOn.contDiff_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) v :=
  h.contDiffOn_smul hψ.contDiffOn

/-- *The Leibniz rule for weak Fréchet derivatives, local form*:
$`D(\psi u) = \psi\, Du + u \otimes D\psi` on {lean}`Ω` for {lean}`ψ` smooth on {lean}`Ω`, the
correction being the rank-one map $`v \mapsto (D\psi\, v)\, u`.
-/
theorem HasWeakFDerivOn.contDiffOn_smul {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • U x + (fderiv ℝ ψ x).smulRight (u x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := (h.hasWeakLineDerivOn v).contDiffOn_smul hψ
  convert hv using 2 with x
  simp

/-- *The Leibniz rule for weak Fréchet derivatives*: $`D(\psi u) = \psi\, Du + u \otimes D\psi`, the
correction being the rank-one map $`v \mapsto (D\psi\, v)\, u`. -/
theorem HasWeakFDerivOn.contDiff_smul {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • U x + (fderiv ℝ ψ x).smulRight (u x)) :=
  h.contDiffOn_smul hψ.contDiffOn

/-- *The Leibniz rule with a smooth vector-valued factor.* If {lean}`a'` is a weak derivative of a
scalar function {lean}`a` in the direction {lean}`v` on {lean}`Ω` and {lean}`g` is smooth with
values in a finite-dimensional space, then $`a g` is weakly differentiable in the direction
{lean}`v` on {lean}`Ω`, with derivative $`a\, \partial_v g + a' g`. -/
theorem HasWeakLineDerivOn.smul_contDiff [FiniteDimensional ℝ F] {a a' : E → ℝ} {g : E → F}
    (h : HasWeakLineDerivOn μ Ω a a' v) (hg : ContDiff ℝ ∞ g) :
    HasWeakLineDerivOn μ Ω (fun x => a x • g x) (fun x => a x • fderiv ℝ g x v + a' x • g x) v := by
  -- Expand `g` in a basis `(bᵢ)` of `F`: `a g = ∑ᵢ (gᵢ a) bᵢ` with smooth scalar coordinates `gᵢ`,
  -- to each of which the scalar Leibniz rule applies.
  set b := Module.finBasis ℝ F
  let c : Fin (Module.finrank ℝ F) → F →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap
    (b.coord i)
  have hc : ∀ i, ContDiff ℝ ∞ fun x => c i (g x) := fun i => (c i).contDiff.comp hg
  have hfd : ∀ i x, fderiv ℝ (fun y => c i (g y)) x v = c i (fderiv ℝ g x v) := fun i x => by
    rw [fderiv_fun_comp x (c i).differentiableAt ((hg.differentiable (by simp)) x),
      ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]
  have hsum := HasWeakLineDerivOn.sum (F := F) Finset.univ fun i _ =>
    ((h.contDiff_smul (hc i)).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (b i)))
  have hrepr : ∀ y : F, ∑ i, c i y • b i = y := fun y => by
    simp [c, Module.Basis.coord_apply]
  refine (hsum.congr_ae (Filter.Eventually.of_forall fun x => ?_)).congr_ae_deriv
    (Filter.Eventually.of_forall fun x => ?_)
  · simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm, mul_smul,
      ← Finset.smul_sum, hrepr]
  · simp only [ContinuousLinearMap.toSpanSingleton_apply, hfd, add_smul, Finset.sum_add_distrib,
      smul_eq_mul, mul_comm (c _ _), mul_smul, ← Finset.smul_sum, hrepr, add_comm]

/-- *The Leibniz rule with a smooth vector-valued factor, Fréchet form*:
$`D(a g) = a\, Dg + Da \otimes g`, the correction being the rank-one map $`v \mapsto (Da\, v)\, g`.
-/
theorem HasWeakFDerivOn.smul_contDiff [FiniteDimensional ℝ F] {a : E → ℝ} {A : E → E →L[ℝ] ℝ}
    {g : E → F} (h : HasWeakFDerivOn μ Ω a A) (hg : ContDiff ℝ ∞ g) :
    HasWeakFDerivOn μ Ω (fun x => a x • g x)
      (fun x => a x • fderiv ℝ g x + (A x).smulRight (g x)) := by
  rw [hasWeakFDerivOn_iff] at h ⊢
  intro v
  convert (h v).smul_contDiff hg using 2 with x
  simp

end General

section Lipschitz

open Filter Topology Metric ContinuousLinearMap
open scoped ENNReal NNReal Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω : Opens E} {v : E} {μ : Measure E} [μ.IsAddHaarMeasure] {u u' : E → F} {ψ : E → ℝ}
  {K : ℝ≥0}

/-- The Leibniz identity against a test function, for the mollification of the Lipschitz factor
by a bump {lean}`ρ`, which is smooth. -/
private theorem integral_lineDeriv_smul_normed_convolution_eq
    (h : HasWeakLineDerivOn μ Ω u u' v) (hψ : LipschitzWith K ψ) (ρ : ContDiffBump (0 : E))
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x • (lineDeriv ℝ (φ : E → ℝ) x v • u x) ∂μ =
      -(∫ x, (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x • ((φ : E → ℝ) x • u' x) ∂μ +
        ∫ x, fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v • ((φ : E → ℝ) x • u x) ∂μ) := by
  have hsmooth : ContDiff ℝ ∞ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) :=
    ρ.contDiff_normed_convolution hψ.continuous.locallyIntegrable
  have hw₃ : Integrable (fun x => (φ : E → ℝ) x • u x) μ :=
    φ.integrable_smul h.locallyIntegrableOn
  have hw₂c : Integrable (fun x => (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x •
      ((φ : E → ℝ) x • u' x)) μ :=
    integrable_continuousOn_smul_of_forall_notMem_eq_zero φ.hasCompactSupport.isCompact
      (φ.integrable_smul h.locallyIntegrableOn_deriv)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hsmooth.continuous.continuousOn
  have h₃ : Integrable (fun x => fderiv ℝ (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x v •
      ((φ : E → ℝ) x • u x)) μ :=
    hw₃.bdd_smul (K * ‖v‖) ((hsmooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).aestronglyMeasurable
      (Eventually.of_forall fun x => hψ.norm_fderiv_normed_convolution_apply_le ρ x v)
  have hn := (h.contDiff_smul hsmooth).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [← integral_add hw₂c h₃]
  convert hn using 2
  · ext x; simp only [smul_comm ((ρ.normed μ ⋆[lsmul ℝ ℝ, μ] ψ) x)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_add, smul_comm ((φ : E → ℝ) x)]

/-- The Leibniz identity against a test function, by passing to the limit along mollifications of
the Lipschitz factor. -/
private theorem integral_lineDeriv_smul_lipschitzWith_smul_eq
    (h : HasWeakLineDerivOn μ Ω u u' v) (hψ : LipschitzWith K ψ) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : E → ℝ) x v • ψ x • u x ∂μ =
      -∫ x, (φ : E → ℝ) x • (ψ x • u' x + lineDeriv ℝ ψ x v • u x) ∂μ := by
  -- Mollify `ψ` by normalized bumps of radius `1 / (n + 1)`.
  set ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have h'ρ : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn :=
    Eventually.of_forall fun n => (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le
  -- The three integrands of the Leibniz identity, before multiplication by the factor.
  set w₁ : E → F := fun x => lineDeriv ℝ (φ : E → ℝ) x v • u x
  set w₂ : E → F := fun x => (φ : E → ℝ) x • u' x
  set w₃ : E → F := fun x => (φ : E → ℝ) x • u x
  have hw₁ : Integrable w₁ μ := integrable_lineDeriv_smul_of_locallyIntegrableOn
    h.locallyIntegrableOn φ v
  have hw₂ : Integrable w₂ μ := φ.integrable_smul h.locallyIntegrableOn_deriv
  have hw₃ : Integrable w₃ μ := φ.integrable_smul h.locallyIntegrableOn
  -- `w₂` vanishes off the support of `φ`, so it stays integrable against continuous factors.
  have hw₂c : ∀ f : E → ℝ, Continuous f → Integrable (fun x => f x • w₂ x) μ := fun f hf =>
    integrable_continuousOn_smul_of_forall_notMem_eq_zero φ.hasCompactSupport.isCompact hw₂
      (fun x hx => by simp [w₂, image_eq_zero_of_notMem_tsupport hx]) hf.continuousOn
  -- Pass to the limit on both sides: uniform convergence for `ψₙ`, dominated convergence for
  -- `∂_v ψₙ`.
  have hlimit := tendsto_nhds_unique
    (ContDiffBump.tendsto_integral_normed_convolution_smul hψ.uniformContinuous hρ hw₁)
    (((ContDiffBump.tendsto_integral_normed_convolution_smul hψ.uniformContinuous hρ hw₂).add
      (hψ.tendsto_integral_fderiv_normed_convolution_apply_smul hρ h'ρ v hw₃)).neg.congr
        fun n => (integral_lineDeriv_smul_normed_convolution_eq h hψ (ρ n) φ).symm)
  rw [← integral_add (hw₂c ψ hψ.continuous) (hψ.integrable_lineDeriv_smul hw₃)]
    at hlimit
  convert hlimit using 2
  · ext x; simp only [w₁, smul_comm (ψ x)]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [w₂, w₃, smul_add, smul_comm ((φ : E → ℝ) x)]

/-- *The Leibniz rule for weak directional derivatives with a Lipschitz factor.* If {lean}`u'` is a
weak derivative of {lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`ψ` is Lipschitz,
then $`\psi u` is weakly differentiable in the direction {lean}`v` on {lean}`Ω`, with derivative
$`\psi u' + (\partial_v \psi)\, u`, where $`\partial_v \psi`, that is
{lean}`fun x => lineDeriv ℝ ψ x v`, exists almost everywhere by Rademacher's theorem. -/
theorem HasWeakLineDerivOn.lipschitzWith_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : LipschitzWith K ψ) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) v := by
  have hΩ : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  have hu1 : LocallyIntegrableOn (fun x => ψ x • u x) Ω μ :=
    h.locallyIntegrableOn.continuousOn_smul hΩ hψ.continuous.continuousOn
  have hu2 : LocallyIntegrableOn (fun x => lineDeriv ℝ ψ x v • u x) Ω μ := by
    rw [locallyIntegrableOn_iff hΩ]
    intro k hk hkc
    exact hψ.integrable_lineDeriv_smul
      (h.locallyIntegrableOn.integrableOn_compact_subset hk hkc)
  rw [hasWeakLineDerivOn_iff_testFunction]
  exact ⟨h.completeSpace, hu1,
    (h.locallyIntegrableOn_deriv.continuousOn_smul hΩ hψ.continuous.continuousOn).add hu2,
    integral_lineDeriv_smul_lipschitzWith_smul_eq h hψ⟩

/-- *The Leibniz rule for weak directional derivatives with a factor Lipschitz on the domain.* If
{lean}`u'` is a weak derivative of {lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`ψ`
is Lipschitz on {lean}`Ω`, then $`\psi u` is weakly differentiable in the direction {lean}`v` on
{lean}`Ω`, with derivative $`\psi u' + (\partial_v \psi)\, u`. Nothing is assumed about {lean}`ψ`
off {lean}`Ω`. -/
theorem HasWeakLineDerivOn.lipschitzOnWith_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : LipschitzOnWith K ψ Ω) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) v := by
  -- Replace `ψ` by a Lipschitz extension, which agrees with it near every point of `Ω`.
  obtain ⟨g, hg, hgψ⟩ := hψ.extend_real
  have hnear : ∀ x ∈ (Ω : Set E), g =ᶠ[𝓝 x] ψ := fun x hx =>
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy => (hgψ hy).symm
  refine ((h.lipschitzWith_smul hg).congr_ae ?_).congr_ae_deriv ?_
  · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
      simp only [← hgψ hx]
  · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => by
      simp only [← hgψ hx, (hnear x hx).lineDeriv_eq]

/-- *The Leibniz rule for weak directional derivatives with a locally Lipschitz factor.* If
{lean}`u'` is a weak derivative of {lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`ψ`
is locally Lipschitz on {lean}`Ω`, then $`\psi u` is weakly differentiable in the direction
{lean}`v` on {lean}`Ω`, with derivative $`\psi u' + (\partial_v \psi)\, u`. Neither {lean}`ψ` nor
its directional derivative need be bounded on {lean}`Ω`. -/
theorem HasWeakLineDerivOn.locallyLipschitzOn_smul (h : HasWeakLineDerivOn μ Ω u u' v)
    (hψ : LocallyLipschitzOn (Ω : Set E) ψ) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) v := by
  -- On each relatively compact open `V` with closure in `Ω` the factor is Lipschitz, so the
  -- Lipschitz rule applies there.
  refine hasWeakLineDerivOn_iff_forall_isCompact_closure.2 fun V hVc hVΩ => ?_
  obtain ⟨K, hK⟩ := (hψ.mono hVΩ).exists_lipschitzOnWith_of_compact hVc
  exact (h.mono (subset_closure.trans hVΩ)).lipschitzOnWith_smul (hK.mono subset_closure)

/-- *The Leibniz rule for weak directional derivatives with a $`C^1` factor.* If {lean}`u'` is a
weak derivative of {lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`ψ` is $`C^n` on
{lean}`Ω` for some $`n \ne 0`, then $`\psi u` is weakly differentiable in the direction {lean}`v` on
{lean}`Ω`, with derivative $`\psi u' + (\partial_v \psi)\, u`.

This is {name}`TauCeti.HasWeakLineDerivOn.contDiffOn_smul` at finite regularity, for an additive
Haar measure. -/
theorem HasWeakLineDerivOn.contDiffOn_smul_of_ne_zero {n : WithTop ℕ∞}
    (h : HasWeakLineDerivOn μ Ω u u' v) (hψ : ContDiffOn ℝ n ψ Ω) (hn : n ≠ 0) :
    HasWeakLineDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • u' x + fderiv ℝ ψ x v • u x) v := by
  -- The factor is locally Lipschitz on `Ω`, and its directional derivative is the classical one.
  have hψ1 : ContDiffOn ℝ 1 ψ Ω := hψ.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  have hll : LocallyLipschitzOn (Ω : Set E) ψ := fun x hx => by
    obtain ⟨K, t, ht, hK⟩ :=
      ((hψ1 x hx).contDiffAt (Ω.isOpen.mem_nhds hx)).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  refine (h.locallyLipschitzOn_smul hll).congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
  rw [((hψ1.differentiableOn one_ne_zero x hxΩ).differentiableAt
    (Ω.isOpen.mem_nhds hxΩ)).lineDeriv_eq_fderiv]

/-- *The Leibniz rule for weak Fréchet derivatives with a $`C^1` factor*:
$`D(\psi u) = \psi\, Du + u \otimes D\psi` on {lean}`Ω` for {lean}`ψ` that is $`C^n` on {lean}`Ω`
with $`n \ne 0`, for an additive Haar measure. -/
theorem HasWeakFDerivOn.contDiffOn_smul_of_ne_zero {n : WithTop ℕ∞} {U : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u U) (hψ : ContDiffOn ℝ n ψ Ω) (hn : n ≠ 0) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • u x)
      (fun x => ψ x • U x + (fderiv ℝ ψ x).smulRight (u x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := (h.hasWeakLineDerivOn v).contDiffOn_smul_of_ne_zero hψ hn
  convert hv using 2 with x
  simp

/-- *The Leibniz rule with a $`C^1` operator-valued factor.* If {lean}`u'` is a weak derivative of
{lean}`u` in the direction {lean}`v` on {lean}`Ω` and {lean}`Φ : E → (F →L[ℝ] G)` is $`C^n` on
{lean}`Ω` for some $`n \ne 0`, between finite-dimensional spaces, then {lean}`fun x => Φ x (u x)` is
weakly differentiable in the direction {lean}`v` on {lean}`Ω`, with derivative
$`\Phi u' + (\partial_v \Phi)\, u`, for an additive Haar measure. -/
theorem HasWeakLineDerivOn.contDiffOn_clm_apply_of_ne_zero [FiniteDimensional ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {n : WithTop ℕ∞} {Φ : E → F →L[ℝ] G} (h : HasWeakLineDerivOn μ Ω u u' v)
    (hΦ : ContDiffOn ℝ n Φ Ω) (hn : n ≠ 0) :
    HasWeakLineDerivOn μ Ω (fun x => Φ x (u x)) (fun x => Φ x (u' x) + fderiv ℝ Φ x v (u x))
      v := by
  -- Expand `Φ x = ∑ₘ cₘ (Φ x) • bₘ` in a basis `(bₘ)` of `F →L[ℝ] G`; the scalar `C¹` Leibniz
  -- rule applies to each `cₘ (Φ x) • bₘ (u x)`.
  set b := Module.finBasis ℝ (F →L[ℝ] G)
  let c : Fin (Module.finrank ℝ (F →L[ℝ] G)) → (F →L[ℝ] G) →L[ℝ] ℝ := fun m =>
    LinearMap.toContinuousLinearMap (b.coord m)
  have hexp (T : F →L[ℝ] G) (y : F) : ∑ m, c m T • b m y = T y := by
    calc ∑ m, c m T • b m y = (∑ m, b.repr T m • b m) y := by
          simp [-Module.Basis.sum_repr, c]
      _ = T y := by rw [b.sum_repr]
  have hsum := HasWeakLineDerivOn.sum (F := G) Finset.univ fun m _ =>
    (h.clm_comp (b m)).contDiffOn_smul_of_ne_zero ((c m).contDiff.comp_contDiffOn hΦ) hn
  refine (hsum.congr_ae (Filter.Eventually.of_forall fun x => hexp (Φ x) (u x))).congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  have hd : DifferentiableAt ℝ Φ x :=
    ((hΦ.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).differentiableOn one_ne_zero x
      hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  simp only [Finset.sum_add_distrib, fderiv_comp x (c _).differentiableAt hd,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply, hexp]

/-- *The Leibniz rule for weak Fréchet derivatives with a $`C^1` operator-valued factor*:
$`D(\Phi u) = \Phi\, Du + (D\Phi)\, u` on {lean}`Ω` for {lean}`Φ : E → (F →L[ℝ] G)` that is $`C^n`
on {lean}`Ω` with $`n \ne 0`, between finite-dimensional spaces, for an additive Haar measure. -/
theorem HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero [FiniteDimensional ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {n : WithTop ℕ∞} {Φ : E → F →L[ℝ] G} {U : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u U)
    (hΦ : ContDiffOn ℝ n Φ Ω) (hn : n ≠ 0) :
    HasWeakFDerivOn μ Ω (fun x => Φ x (u x))
      (fun x => (Φ x).comp (U x) + (fderiv ℝ Φ x).flip (u x)) := by
  rw [hasWeakFDerivOn_iff]
  intro v
  have hv := (h.hasWeakLineDerivOn v).contDiffOn_clm_apply_of_ne_zero hΦ hn
  convert hv using 2 with x
  simp

/-- *A bounded Lipschitz factor keeps an $`L^p` weak derivative.* Let $`1 \le p`. If
$`u \in L^p(\Omega)` has a weak derivative $`u' \in L^p(\Omega)` in the direction {lean}`v` and
{lean}`ψ` is {lean}`K`-Lipschitz on {lean}`Ω` with $`\|\psi\| \le M` there, then $`\psi u` has a
weak derivative $`G` in the direction {lean}`v` that lies in $`L^p(\Omega)`, namely
$`\psi u' + (\partial_v \psi)\, u` from {name}`TauCeti.HasWeakLineDerivOn.lipschitzOnWith_smul`,
with

$`\|G\|_{L^p(\Omega)} \le M \|u'\|_{L^p(\Omega)} + K \|v\| \|u\|_{L^p(\Omega)}`. -/
theorem HasWeakLineDerivOn.exists_norm_le_lipschitzOnWith_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {M : ℝ} (h : HasWeakLineDerivOn μ Ω u u' v) (hψ : LipschitzOnWith K ψ Ω)
    (hψb : ∀ x ∈ (Ω : Set E), ‖ψ x‖ ≤ M) (hu : MemLp u p (μ.restrict Ω))
    (hu' : MemLp u' p (μ.restrict Ω)) :
    ∃ G : Lp F p (μ.restrict Ω),
      ‖G‖ ≤ M * (eLpNorm u' p (μ.restrict Ω)).toReal +
          K * ‖v‖ * (eLpNorm u p (μ.restrict Ω)).toReal ∧
        HasWeakLineDerivOn μ Ω (fun x => ψ x • u x) G v := by
  have hΩm : MeasurableSet (Ω : Set E) := Ω.isOpen.measurableSet
  have hm := ((memLp_top_of_bound (hψ.continuousOn.aestronglyMeasurable hΩm) M
    ((ae_restrict_mem hΩm).mono hψb)).smul (r := p) hu').add
    ((hψ.memLp_lineDeriv Ω.isOpen v).smul (r := p) hu)
  refine ⟨hm.toLp _, ?_, (h.lipschitzOnWith_smul hψ).congr_ae_deriv hm.coeFn_toLp.symm⟩
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩ | ⟨x₀, hx₀⟩
  · simp [Lp.norm_toLp, hΩ]
  lift M to ℝ≥0 using (norm_nonneg _).trans (hψb x₀ hx₀)
  -- Pointwise, `|ψ| ≤ M` and `|∂_v ψ| ≤ K ‖v‖` on `Ω`.
  have hle := eLpNorm_le_mul_add_mul_of_ae_norm_le (A := M) (B := K * ‖v‖₊) (p := p)
    (f := fun x => ψ x • u' x + lineDeriv ℝ ψ x v • u x) Fact.out
    hm.aestronglyMeasurable hu'.aestronglyMeasurable hu.aestronglyMeasurable <| by
      filter_upwards [ae_restrict_mem hΩm] with x hx
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hψb x hx) (norm_nonneg _)
      · rw [norm_smul, NNReal.coe_mul, coe_nnNorm]
        exact mul_le_mul_of_nonneg_right
          (norm_lineDeriv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hx) hψ) (norm_nonneg _)
  have hu_ne := hu.eLpNorm_ne_top
  have hu'_ne := hu'.eLpNorm_ne_top
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (by finiteness) hle).trans_eq ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp

end Lipschitz

section LpBound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} {p : ENNReal}

/-- *$`L^p` bound for the Leibniz derivative.* Let {lean}`μ` be a measure on a finite-dimensional
real normed space {lean}`E` and let $`\psi : E \to \mathbb{R}` satisfy $`|\psi| \le A` and
$`\|D\psi\| \le B` almost everywhere. Then the derivative $`\psi\, Du + D\psi \otimes u` of
$`\psi u` in {name}`TauCeti.HasWeakFDerivOn.contDiffOn_smul` satisfies
$`\|D(\psi u)\|_{L^p(\mu)} \le A \|Du\|_{L^p(\mu)} + B \|u\|_{L^p(\mu)}` for $`1 \le p`. The local
bound on a measurable set $`K` is the case $`\mu = \operatorname{volume}|_K` (the restriction of
{name (full := MeasureTheory.MeasureSpace.volume)}`volume` to $`K`). -/
theorem eLpNorm_smul_add_fderiv_smulRight_le (hp : 1 ≤ p) {ψ : E → ℝ}
    (hψ : AEStronglyMeasurable ψ μ) {A B : NNReal} (hA : ∀ᵐ z ∂μ, ‖ψ z‖ ≤ A)
    (hB : ∀ᵐ z ∂μ, ‖fderiv ℝ ψ z‖ ≤ B) {u : E → F} {D : E → E →L[ℝ] F}
    (hD : AEStronglyMeasurable D μ) (hu : AEStronglyMeasurable u μ) :
    eLpNorm (fun z => ψ z • D z + (fderiv ℝ ψ z).smulRight (u z)) p μ ≤
      A * eLpNorm D p μ + B * eLpNorm u p μ := by
  have hm : AEStronglyMeasurable (fun z => ψ z • D z + (fderiv ℝ ψ z).smulRight (u z)) μ :=
    (hψ.smul hD).add ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F).aestronglyMeasurable_comp₂
      (measurable_fderiv ℝ ψ).aestronglyMeasurable hu)
  refine eLpNorm_le_mul_add_mul_of_ae_norm_le hp hm hD hu ?_
  filter_upwards [hA, hB] with z hAz hBz
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hAz (norm_nonneg _)
  · rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_right hBz (norm_nonneg _)

/-- *$`L^p` bound for the derivative of a product with a cutoff.* Let $`v = \psi u` on an open set
{lean}`U`, with {lean}`ψ` and {lean}`u` differentiable on {lean}`U`, $`\|\psi\| \le A` and
$`\|D\psi\| \le B` on {lean}`U`, and $`\psi = 0` on {lean}`U` off a measurable subset
$`K \subseteq U`. Then $`\|Dv\|_{L^p(U)} \le A \|Du\|_{L^p(K)} + B \|u\|_{L^p(U)}` for $`1 \le p`:
the derivative of {lean}`u` only enters where the cutoff can be nonzero. -/
theorem eLpNorm_fderiv_le_of_eqOn_smul [CompleteSpace F] [SecondCountableTopology F]
    (hp : 1 ≤ p) {U K : Set E} (hU : IsOpen U) (hK : MeasurableSet K) (hKU : K ⊆ U) {ψ : E → ℝ}
    {u v : E → F} (hψ : DifferentiableOn ℝ ψ U) (hu : DifferentiableOn ℝ u U)
    (hv : Set.EqOn v (fun y => ψ y • u y) U) {A B : NNReal} (hA : ∀ z ∈ U, ‖ψ z‖ ≤ A)
    (hB : ∀ z ∈ U, ‖fderiv ℝ ψ z‖ ≤ B) (hψK : ∀ z ∈ U, z ∉ K → ψ z = 0) :
    eLpNorm (fderiv ℝ v) p (μ.restrict U) ≤
      A * eLpNorm (fderiv ℝ u) p (μ.restrict K) + B * eLpNorm u p (μ.restrict U) := by
  have hUm := hU.measurableSet
  -- On `U`, the derivative of `v` is `ψ Du + Dψ ⊗ u`, and `ψ Du` only sees `Du` on `K`.
  have hdv : fderiv ℝ v =ᵐ[μ.restrict U]
      fun z => ψ z • K.indicator (fderiv ℝ u) z + (fderiv ℝ ψ z).smulRight (u z) := by
    filter_upwards [ae_restrict_mem hUm] with z hz
    rw [Filter.EventuallyEq.fderiv_eq (hv.eventuallyEq_of_mem (hU.mem_nhds hz)),
      fderiv_fun_smul ((hψ z hz).differentiableAt (hU.mem_nhds hz))
        ((hu z hz).differentiableAt (hU.mem_nhds hz))]
    by_cases hzK : z ∈ K
    · rw [Set.indicator_of_mem hzK]
    · rw [hψK z hz hzK, zero_smul, zero_smul]
  rw [eLpNorm_congr_ae hdv, ← Measure.restrict_restrict_of_subset hKU,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet]
  exact eLpNorm_smul_add_fderiv_smulRight_le hp (hψ.continuousOn.aestronglyMeasurable hUm)
    ((ae_restrict_mem hUm).mono hA) ((ae_restrict_mem hUm).mono hB)
    ((measurable_fderiv ℝ u).indicator hK).aestronglyMeasurable
    (hu.continuousOn.aestronglyMeasurable hUm)

end LpBound

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [FiniteDimensional ℝ E] {Ω : Opens E} {μ : Measure E}
  {a ψ : E → ℝ} {g : E → E}

open scoped Gradient

/-- *The Leibniz rule in gradient form, local form*:
$`\nabla(\psi a) = \psi \nabla a + a \nabla\psi` on {lean}`Ω` for {lean}`ψ` smooth on {lean}`Ω`. -/
theorem HasWeakFDerivOn.contDiffOn_smul_gradient
    (h : HasWeakFDerivOn μ Ω a fun x => innerSL ℝ (g x)) (hψ : ContDiffOn ℝ ∞ ψ Ω) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • a x)
      (fun x => innerSL ℝ (ψ x • g x + a x • ∇ ψ x)) := by
  have hv := h.contDiffOn_smul hψ
  convert hv using 2 with x
  ext w
  simp [inner_gradient_left (𝕜 := ℝ) (f := ψ) (x := x), mul_comm]

/-- *The Leibniz rule in gradient form*: $`\nabla(\psi a) = \psi \nabla a + a \nabla\psi`.

This is the shape {name (scope := "TauCeti.Analysis.Sobolev.W1p.Basic")}`TauCeti.W1p` stores a weak
derivative in — a scalar function together with the Riesz representative of its weak Fréchet
derivative — so it is the form a multiplication operator on the Sobolev space consumes. -/
theorem HasWeakFDerivOn.contDiff_smul_gradient
    (h : HasWeakFDerivOn μ Ω a fun x => innerSL ℝ (g x)) (hψ : ContDiff ℝ ∞ ψ) :
    HasWeakFDerivOn μ Ω (fun x => ψ x • a x)
      (fun x => innerSL ℝ (ψ x • g x + a x • ∇ ψ x)) :=
  h.contDiffOn_smul_gradient hψ.contDiffOn

end InnerProduct

end TauCeti
