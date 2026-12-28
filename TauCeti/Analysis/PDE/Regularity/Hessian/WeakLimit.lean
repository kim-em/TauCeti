/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.WeakDual
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Trace
import TauCeti.MeasureTheory.Function.Lp.WeakConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

set_option doc.verso true

/-!
# Weak limits of strong solutions of non-divergence-form equations

Let $`\Omega` be an open subset of a finite-dimensional real inner product space $`V` and
$`1 < p`. Suppose that $`u_n \in W^{2,p}(\Omega)` are strong solutions of

$`\operatorname{tr}(A_n \circ D^2 u_n) = f_n` almost everywhere in $`\Omega`,

with coefficient fields $`A_n` bounded by a common $`\Lambda` and converging almost everywhere to
$`A_0`, that $`u_n \to u_0` weakly in $`W^{2,p}(\Omega)`, and that
$`\int_S f_n \to \int_S f_0` for every set $`S \subseteq \Omega` of finite measure. Then $`u_0`
solves the limit equation $`\operatorname{tr}(A_0 \circ D^2 u_0) = f_0` almost everywhere in
$`\Omega`
({forward}`TauCeti.ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace`). No symmetry,
continuity or ellipticity of the coefficients is needed, nor any regularity of $`\Omega`.

The difficulty is that $`\operatorname{tr}(A_n \circ D^2 u_n)` is a product of two sequences of
which only the first converges strongly, almost everywhere, and the second only weakly, in
$`L^p`. Since the $`A_n` are bounded, $`A_n \to A_0` in $`L^q(S)` for every finite $`q`, in
particular for the exponent conjugate to $`p`, and this strong convergence pairs with the weak
convergence of the Hessians
({name}`ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace`).

This is the passage to the limit in the contradiction argument for a priori estimates of the
Dirichlet problem that are uniform over a class of coefficient fields. The space
$`W^{2,p}(\Omega)` is reflexive by
{name (scope := "TauCeti.Analysis.Sobolev.Wkp.Reflexive")}`TauCeti.Wkp.surjective_inclusionInDoubleDual`
so a normalized sequence of solutions has a weakly convergent subsequence. If the coefficient
fields are precompact for convergence almost everywhere, as fields with a common bound and a
common modulus of vanishing mean oscillation are, the limit solves the limit equation. A
zero-order term $`c_n u_n` with bounded $`c_n` is handled by moving it into $`f_n`: when
$`u_n \to u_0` strongly in $`L^p(\Omega)`, as a compact embedding provides, and
$`c_n \to c_0` weak-\* in $`L^\infty(\Omega)`, then $`\int_S c_n u_n \to \int_S c_0 u_0`.

## References

* F. Chiarenza, M. Frasca, P. Longo, _$`W^{2,p}`-solvability of the Dirichlet problem for
  nondivergence elliptic equations with VMO coefficients_, Trans. Amer. Math. Soc. *336* (1993),
  841–853, §4.
* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Lemma 9.17 (the contradiction argument removing the $`L^p` norm from the a priori estimate).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] {Omega : Opens V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *Weak limits of strong solutions with converging coefficients.* Let $`1 < p`, let $`u_n \to u_0`
weakly in $`W^{2,p}(\Omega)`, and let the coefficient fields $`A_n` be bounded by {lean}`Λ` and
converge almost everywhere on $`\Omega` to {lean}`A₀`. If $`tr (A_n \circ D^2u_n) = f_n` almost
everywhere on $`\Omega`, and $`\int_S f_n \to \int_S f_0` for every measurable $`S` of finite
measure, with {lean}`f₀` integrable on such sets, then $`tr (A_0 \circ D^2u_0) = f_0` almost
everywhere on $`\Omega`. -/
theorem ae_traceCLM_comp_iteratedGradient_eq_of_tendsto_toWeakSpace (hp : 1 < p)
    {A : ℕ → V → V →L[ℝ] V} {A₀ : V → V →L[ℝ] V} {Λ : ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) (μ.restrict Omega))
    (hAΛ : ∀ n, ∀ᵐ x ∂μ.restrict Omega, ‖A n x‖ ≤ Λ)
    (hAlim : ∀ᵐ x ∂μ.restrict Omega, Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x)))
    {u : ℕ → Wkp μ Omega p 2} {u₀ : Wkp μ Omega p 2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ (Wkp μ Omega p 2) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Wkp μ Omega p 2) u₀)))
    {f : ℕ → V → ℝ} {f₀ : V → ℝ}
    (hf₀ : ∀ S, MeasurableSet S → μ.restrict Omega S < ∞ → IntegrableOn f₀ S (μ.restrict Omega))
    (hf : ∀ S, MeasurableSet S → μ.restrict Omega S < ∞ →
      Tendsto (fun n ↦ ∫ x in S, f n x ∂μ.restrict Omega) atTop
        (𝓝 (∫ x in S, f₀ x ∂μ.restrict Omega)))
    (heq : ∀ n, ∀ᵐ x ∂μ.restrict Omega,
      traceCLM ℝ V (A n x ∘L Wkp.iteratedGradient 1 (u n) x) = f n x) :
    ∀ᵐ x ∂μ.restrict Omega, traceCLM ℝ V (A₀ x ∘L Wkp.iteratedGradient 1 u₀ x) = f₀ x := by
  -- The bilinear form `(a, G) ↦ tr (a ∘ G)`.
  let B := (ContinuousLinearMap.compL ℝ (V →L[ℝ] V) (V →L[ℝ] V) ℝ (traceCLM ℝ V)).comp
    (ContinuousLinearMap.compL ℝ V V V)
  have hB (a G : V →L[ℝ] V) : B a G = traceCLM ℝ V (a ∘L G) := by simp [B]
  -- The Hessians converge weakly in `Lᵖ`.
  have hD :=
    (Wkp.iteratedGradientL (mu := μ) (Omega := Omega) (p := p) 1).tendsto_toWeakSpace_comp hu
  -- `tr (A₀ ∘ D²u₀)` is the `Lᵖ` function `T (D²u₀)`, integrable on sets of finite measure.
  have hA₀ : AEStronglyMeasurable A₀ (μ.restrict Omega) :=
    aestronglyMeasurable_of_tendsto_ae atTop hA hAlim
  have hA₀Λ := ae_norm_le_of_ae_tendsto hAΛ hAlim
  obtain ⟨T, hT⟩ := exists_continuousLinearMap_traceCLM_comp (p := p) hA₀ hA₀Λ
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun S _ hSμ ↦ ?_) hf₀
    (fun S hS hSμ ↦ ?_)
  · have : IsFiniteMeasure ((μ.restrict Omega).restrict S) := isFiniteMeasure_restrict.2 hSμ.ne
    exact (((Lp.memLp (T (Wkp.iteratedGradient 1 u₀))).restrict S).integrable
      (Fact.out : (1 : ℝ≥0∞) ≤ p)).congr (ae_restrict_of_ae (hT _))
  -- Both sides are the limit of `∫_S tr (Aₙ ∘ D²uₙ) = ∫_S fₙ`.
  have hlim :=
    ContinuousLinearMap.tendsto_setIntegral_apply_apply_of_ae_tendsto_of_tendsto_toWeakSpace
      B hp hA hAΛ hAlim hD hSμ.ne
  have hGL (w : Wkp μ Omega p 2) : Wkp.iteratedGradientL 1 w = Wkp.iteratedGradient 1 w :=
    Wkp.iteratedGradientL_apply 1 w
  simp only [hB, hGL] at hlim
  refine tendsto_nhds_unique hlim ((hf S hS hSμ).congr fun n ↦ ?_)
  exact integral_congr_ae (ae_restrict_of_ae ((heq n).mono fun x hx ↦ hx.symm))

end TauCeti
