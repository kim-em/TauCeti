/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Convolution.CompactSupport
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.Regularity.Hessian.Poisson
import TauCeti.Analysis.Sobolev.WeakDeriv.Convolution.Basic
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Potentials of a fundamental solution of the Laplacian lie in $`W^{2,p}_{\mathrm{loc}}`

Let $`E` be a finite-dimensional real inner product space and let $`K : E \to \mathbb{R}` be a
fundamental solution of $`-\Delta` with a weak derivative $`K'`, both locally integrable:
integration by parts against $`K` holds across its singularity,

$`\int \partial_v g(x) K(x - t)\,dx = -\int g(x) K'(x - t) v\,dx`,

and $`-\Delta K = \delta`, in the form $`\int \Delta\varphi(x) K(x - t)\,dx = -\varphi(t)`, for
every pole $`t` and all smooth functions $`g` and $`\varphi` with compact support. For $`1 \le p`
and $`f \in L^p(E)` with compact support, the potential $`K \star f` lies in $`W^{1,p}(U)` on every
bounded open set $`U`, with weak gradient $`K' \star f`
({forward}`TauCeti.exists_w1p_value_gradient_ae_eq_convolution`); this needs only the integration by
parts. For $`1 < p < \infty` the potential moreover has second weak derivatives in $`L^p` on every
bounded open set $`U`: it is the value of an element $`w` of $`W^{2,p}(U)`, and $`w` solves
Poisson's equation $`-\Delta w = f` strongly, the trace of its weak Hessian being $`-f` almost
everywhere in $`U` ({forward}`TauCeti.exists_wkp_two_value_ae_eq_convolution`).

The Newtonian kernels are such fundamental solutions, in the form
{name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic")}`TauCeti.newtonianKernel`
$`n` on $`\mathbb{R}^n` for $`n \ne 0, 2` and
{name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic")}`TauCeti.planarNewtonianKernel`
on $`\mathbb{C}`. The corresponding statements are
{name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Sobolev")}`TauCeti.exists_wkp_two_value_ae_eq_newtonianKernel_convolution`
and
{name (scope := "TauCeti.Analysis.PDE.FundamentalSolution.Planar.Sobolev")}`TauCeti.exists_wkp_two_value_ae_eq_planarNewtonianKernel_convolution`.
Together they are the regularity half of the constant-coefficient Calderón–Zygmund theory of the
Laplacian in every positive dimension.

## The argument

The potential is weakly differentiable with gradient $`K' \star f`
({name}`TauCeti.hasWeakFDerivOn_convolution_of_forall_integral_fderiv_mul_sub`), and both it and its
gradient lie in $`L^p` on bounded sets by Young's inequality
({name}`HasCompactSupport.memLp_convolution_right_of_isBounded`). So it lies in $`W^{1,p}` of a ball
containing $`U`. Pairing it with $`\Delta\varphi` and exchanging the integrals moves the Laplacian
onto the kernel, where $`-\Delta K = \delta` gives $`-\Delta(K \star f) = f` in the sense of
distributions
({name}`TauCeti.integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub`). Interior
$`W^{2,p}` regularity for Poisson's equation
({name}`TauCeti.W1p.exists_wkp_two_value_ae_eq_of_integral_laplacian_smul_eq`) then gives the second
derivatives on $`U`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 9.9.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter III,
  §1.3.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ContDiff Distributions Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- *The potential of a locally integrable kernel lies in $`W^{1,p}_{\mathrm{loc}}`.* Let {lean}`K`
be locally integrable with locally integrable weak derivative {lean}`K'`, in the sense that
$`\int \partial_v g(x) K(x - t)\,dx = -\int g(x) K'(x - t) v\,dx` for every smooth $`g` with compact
support. Let $`1 \le p` and let $`f \in L^p(E)` have compact support. On every bounded open set
{lean}`U`, the potential {lean}`K ⋆ f` is the value of an element $`u` of $`W^{1,p}(U)` whose weak
gradient is the potential $`K' \star f`. -/
theorem exists_w1p_value_gradient_ae_eq_convolution {K : E → ℝ} {K' : E → E →L[ℝ] ℝ}
    (hK : LocallyIntegrable K) (hK' : LocallyIntegrable K')
    (hibp : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ v t,
      ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    {p : ENNReal} [Fact (1 ≤ p)] {f : E → ℝ} (hf : MemLp f p) (hfc : HasCompactSupport f)
    {U : Opens E} (hU : Bornology.IsBounded (U : Set E)) :
    ∃ u : W1p volume U p, W1p.value u =ᵐ[volume.restrict U] K ⋆ f ∧
      W1p.gradient u =ᵐ[volume.restrict U]
        fun x ↦ (toDual ℝ E).symm ((K' ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] f) x) := by
  -- `f` is integrable, being `Lᵖ` on the compact set carrying it.
  have hfi : Integrable f := hf.integrable_of_ae_notMem_eq_zero Fact.out
    hfc.isCompact.measure_lt_top.ne (ae_of_all _ fun _ ↦ image_eq_zero_of_notMem_tsupport)
  exact W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (hfc.memLp_convolution_right_of_isBounded _ hK hf Fact.out hU)
    (hfc.memLp_convolution_right_of_isBounded _ hK' hf Fact.out hU)
    (hasWeakFDerivOn_convolution_of_forall_integral_fderiv_mul_sub hK hK' hibp hfi hfc U)

/-- *The potential of a fundamental solution of $`-\Delta` lies in $`W^{2,p}_{\mathrm{loc}}`.* Let
{lean}`K` be locally integrable with locally integrable weak derivative {lean}`K'`, in the sense
that $`\int \partial_v g(x) K(x - t)\,dx = -\int g(x) K'(x - t) v\,dx` for every smooth $`g` with
compact support, and let $`-\Delta K = \delta`: $`\int \Delta\varphi(x) K(x - t)\,dx = -\varphi(t)`
for every smooth $`\varphi` with compact support. Let $`1 < p < \infty` and let $`f \in L^p(E)` have
compact support. On every bounded open set {lean}`U`, the potential {lean}`K ⋆ f` is the value of an
element $`w` of $`W^{2,p}(U)`, and $`w` solves Poisson's equation $`-\Delta w = f` strongly: the
trace of its weak Hessian is $`-f` almost everywhere in {lean}`U`. -/
theorem exists_wkp_two_value_ae_eq_convolution {K : E → ℝ} {K' : E → E →L[ℝ] ℝ}
    (hK : LocallyIntegrable K) (hK' : LocallyIntegrable K')
    (hibp : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∀ v t,
      ∫ x, fderiv ℝ g x v * K (x - t) = -∫ x, g x * K' (x - t) v)
    (hΔ : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ t,
      ∫ x, Δ φ x * K (x - t) = -φ t)
    {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {f : E → ℝ} (hf : MemLp f p)
    (hfc : HasCompactSupport f) {U : Opens E} (hU : Bornology.IsBounded (U : Set E)) :
    ∃ w : Wkp volume U p 2,
      (Wkp.value 2 w : E → ℝ) =ᵐ[volume.restrict U] K ⋆ f ∧
      (fun x ↦ LinearMap.trace ℝ E (Wkp.iteratedGradient 1 w x)) =ᵐ[volume.restrict U] -f := by
  -- Work on a ball `Ω` whose interior contains the closure of `U`.
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  let Ω : Opens E := ⟨ball 0 (R + 1), isOpen_ball⟩
  have hUΩ : closure (U : Set E) ⊆ Ω :=
    (closure_minimal hR isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
  -- `f` is integrable, being `Lᵖ` on the compact set carrying it.
  have hfi : Integrable f := hf.integrable_of_ae_notMem_eq_zero hp.le
    hfc.isCompact.measure_lt_top.ne (ae_of_all _ fun _ ↦ image_eq_zero_of_notMem_tsupport)
  -- The potential lies in `W^{1,p}(Ω)`.
  obtain ⟨u, hu, -⟩ := exists_w1p_value_gradient_ae_eq_convolution hK hK' hibp hf hfc
    (U := Ω) isBounded_ball
  -- It solves `Δu = -f` against the test functions on `Ω`.
  have heq : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • W1p.value u x =
      ∫ x, (φ : E → ℝ) x • (-f) x := fun φ ↦ by
    have hu' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hu
    have hφ : ContDiff ℝ 2 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
    calc ∫ x, Δ (φ : E → ℝ) x • W1p.value u x = ∫ x, Δ (φ : E → ℝ) x * (K ⋆ f) x := by
          refine integral_congr_ae (hu'.mono fun x hx ↦ ?_)
          by_cases hxΩ : x ∈ (Ω : Set E)
          · simp only [smul_eq_mul, hx hxΩ]
          · have hΔφ : Δ (φ : E → ℝ) x = 0 :=
              laplacian_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h)
            simp [hΔφ]
      _ = -∫ x, (φ : E → ℝ) x * f x :=
          integral_laplacian_mul_convolution_of_forall_integral_laplacian_mul_sub hK hφ
            φ.hasCompactSupport (hΔ _ φ.contDiff φ.hasCompactSupport) hfi hfc
      _ = ∫ x, (φ : E → ℝ) x • (-f) x := by
          simp [integral_neg]
  obtain ⟨w, hwv, hwtr⟩ := W1p.exists_wkp_two_value_ae_eq_of_integral_laplacian_smul_eq hp
    hp_top hU.isCompact_closure hUΩ u (hf.neg.restrict _) heq
  exact ⟨w, hwv.trans (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hUΩ) hu), hwtr⟩

end TauCeti
