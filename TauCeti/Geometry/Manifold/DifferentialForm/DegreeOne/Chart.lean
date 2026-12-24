/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The coordinate expression of a one-form in the charts of the cotangent bundle

A smooth real one-form $`\alpha` on a manifold $`M` is a smooth section $`x \mapsto \alpha_x` of the
cotangent bundle $`T\cdot M` ({name}`TauCeti.SmoothForm.degreeOneEquiv`). Let $`\varphi` be the
extended chart of $`M` at a point $`c`. The preferred chart $`\psi` of $`T\cdot M` at any covector
over $`c` sends the covector $`\alpha_x` to $`(\varphi x, \alpha_x \circ d(\varphi^{-1}))`
({name}`TauCeti.CotangentBundle.extChartAt_apply`), so the fibre coordinate of the section at the
chart coordinate $`z = \varphi x` is the coordinate expression of the form at $`z`, read as a linear
functional rather than as an alternating map of one argument
({forward}`TauCeti.SmoothForm.inChartAt_eq_ofSubsingleton_extChartAt_snd`). On the chart target,

$`\operatorname{inChartAt}(\alpha, c) = L \circ \operatorname{pr}_2 \circ \psi \circ \alpha \circ \varphi^{-1}`,

where $`L` is the linear isometry {name}`ContinuousAlternatingMap.ofSubsingletonLIE` and $`\alpha`
stands for its section $`M \to T\cdot M`
({forward}`TauCeti.SmoothForm.eqOn_inChartAt_ofSubsingletonLIE_comp`). So the coordinate derivatives
of a one-form are those of the fibre component of its section in the charts of $`T\cdot M`, the
coordinate derivatives that define the weak Whitney topology on smooth maps $`M \to T\cdot M`
({name}`ContMDiffMap.manifoldWeakWhitneyTopology`). Consequently, if the sections of smooth
one-forms $`\alpha_p` depend continuously on a parameter $`p` in the weak Whitney topology, then the
coordinate derivatives of $`\alpha_p` of every order converge uniformly on compact subsets of the
chart targets ({forward}`TauCeti.SmoothForm.tendstoUniformlyOn_iteratedFDerivWithin_inChartAt`).
These are the bounds that finite-atlas estimates of operators on one-forms consume.

## References

* M. Hirsch, _Differential Topology_, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1 (the weak $`C^r` topology through coordinate derivatives).
-/

public section

open Bundle Filter Set Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.SmoothForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Chart

variable [IsManifold I 1 M]

/-- *The coordinate expression of a one-form is the fibre coordinate of its section.* Let {lean}`z₀`
be a covector over $`c`, and {lean}`z` a point of the target of the extended chart $`\varphi` of
{lean}`M` at $`c`. The fibre coordinate of the covector $`\alpha_x`, $`x = \varphi^{-1} z`, in the
preferred chart of the cotangent bundle at {lean}`z₀` is the coordinate expression
{name}`TauCeti.RoughForm.inChartAt` of {lean}`α` at $`c`, evaluated at {lean}`z`, read as a linear
functional. -/
theorem inChartAt_eq_ofSubsingleton_extChartAt_snd (α : SmoothForm I M ℝ 1)
    (z₀ : CotangentBundle I M) {z : E} (hz : z ∈ (extChartAt I z₀.proj).target) :
    RoughForm.inChartAt (α : RoughForm I M ℝ 1) z₀.proj z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀
          (TotalSpace.mk' (E →L[ℝ] ℝ) ((extChartAt I z₀.proj).symm z)
            (degreeOneEquiv α ((extChartAt I z₀.proj).symm z)))).2 := by
  have hb : (extChartAt I z₀.proj).symm z ∈ (chartAt H z₀.proj).source := by
    simpa [extChartAt_source] using (extChartAt I z₀.proj).map_target hz
  ext v
  rw [RoughForm.inChartAt_apply, CotangentBundle.extChartAt_apply]
  dsimp only
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
    degreeOneEquiv_apply_apply, TangentBundle.symmL_trivializationAt hb,
    (extChartAt I z₀.proj).right_inv hz]
  exact congrArg _ (funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl)

/-- *The coordinate expression of a one-form in the charts of its section.* Let
$`f : M \to T\cdot M` be the section of the smooth one-form {lean}`α`, $`\varphi` the extended chart
of {lean}`M` at the base point of a covector {lean}`z₀` and $`\psi` the preferred chart of
$`T\cdot M` at {lean}`z₀`. On the target of $`\varphi`, the coordinate expression
{name}`TauCeti.RoughForm.inChartAt` of {lean}`α` is the fibre component of
$`\psi \circ f \circ \varphi^{-1}` followed by the linear isometry
{name}`ContinuousAlternatingMap.ofSubsingletonLIE`. -/
theorem eqOn_inChartAt_ofSubsingletonLIE_comp (α : SmoothForm I M ℝ 1)
    {f : M → CotangentBundle I M}
    (hf : ∀ x, f x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x))
    (z₀ : CotangentBundle I M) :
    EqOn (RoughForm.inChartAt (α : RoughForm I M ℝ 1) z₀.proj)
      (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1) ∘
        Prod.snd ∘ extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f ∘ (extChartAt I z₀.proj).symm)
      (extChartAt I z₀.proj).target := fun z hz ↦ by
  rw [inChartAt_eq_ofSubsingleton_extChartAt_snd α z₀ hz]
  simp only [Function.comp_apply, hf, ContinuousAlternatingMap.ofSubsingletonLIE_apply]

end Chart

section WeakWhitney

variable [IsManifold I ∞ M]

/-- The linear map $`(q, p) \mapsto` {name}`ContinuousAlternatingMap.ofSubsingleton` $`p` reading
the fibre coordinate of a chart of the cotangent bundle as an alternating map of one argument. -/
private noncomputable def fiberCoordCLM : (E × (E →L[ℝ] ℝ)) →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))

/-- The chart expression $`\psi \circ f \circ \varphi^{-1}` of a smooth map $`f : M \to T\cdot M`
equal to the section of a one-form is smooth on the target of $`\varphi`: {lean}`f` sends
$`\varphi^{-1}` of that target into the source of $`\psi`. -/
private theorem contDiffWithinAt_extChartAt_comp (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯)
    (hf : ∀ x, f x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x))
    (z₀ : CotangentBundle I M) {z : E} (hz : z ∈ (extChartAt I z₀.proj).target) :
    ContDiffWithinAt ℝ ∞ (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f ∘
      (extChartAt I z₀.proj).symm) (extChartAt I z₀.proj).target z :=
  f.contDiffWithinAt_extChartAt hz (by
    rw [hf]
    exact CotangentBundle.mk'_mem_extChartAt_source z₀ ((extChartAt I z₀.proj).map_target hz) _)

/-- The coordinate derivatives of a one-form are those of the chart expression of any smooth map
$`f : M \to T\cdot M` equal to its section, followed by {name}`fiberCoordCLM`. -/
private theorem iteratedFDerivWithin_inChartAt_eq (α : SmoothForm I M ℝ 1)
    (f : C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯)
    (hf : ∀ x, f x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv α x))
    (z₀ : CotangentBundle I M) (l : ℕ) {z : E} (hz : z ∈ (extChartAt I z₀.proj).target) :
    iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α : RoughForm I M ℝ 1) z₀.proj)
        (extChartAt I z₀.proj).target z =
      fiberCoordCLM.compContinuousMultilinearMap (iteratedFDerivWithin ℝ l
        (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f ∘ (extChartAt I z₀.proj).symm)
        (extChartAt I z₀.proj).target z) := by
  rw [iteratedFDerivWithin_congr (eqOn_inChartAt_ofSubsingletonLIE_comp α hf z₀) hz]
  exact fiberCoordCLM.iteratedFDerivWithin_comp_left
    (contDiffWithinAt_extChartAt_comp α f hf z₀ hz) (uniqueDiffOn_extChartAt_target _) hz
    ENat.LEInfty.out

/-- *Weak Whitney convergence of one-forms gives uniform convergence of their coordinate
derivatives.* Let $`\alpha_p`, for $`p` in a topological space, be smooth one-forms whose sections
$`f_p : M \to T\cdot M` depend continuously on $`p` in the weak Whitney topology. Then on every
compact subset {lean}`C` of the target of the extended chart at {lean}`c`, the coordinate
derivatives of order {lean}`l` of $`\alpha_p` converge to those of $`\alpha_{p_0}` uniformly on
{lean}`C` as $`p \to p_0`. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_inChartAt {P : Type*} [TopologicalSpace P]
    {f : P → C^∞⟮I, M; I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M⟯} (hf : Continuous f)
    {α : P → SmoothForm I M ℝ 1}
    (hfα : ∀ p x, f p x = TotalSpace.mk' (E →L[ℝ] ℝ) x (degreeOneEquiv (α p) x)) (p₀ : P)
    (c : M) {C : Set E} (hC : IsCompact C) (hCc : C ⊆ (extChartAt I c).target) (l : ℕ) :
    TendstoUniformlyOn
      (fun p z ↦ iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α p : RoughForm I M ℝ 1) c)
        (extChartAt I c).target z)
      (fun z ↦ iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α p₀ : RoughForm I M ℝ 1) c)
        (extChartAt I c).target z) (𝓝 p₀) C := by
  let z₀ : CotangentBundle I M := TotalSpace.mk' (E →L[ℝ] ℝ) c 0
  have hD (p : P) {z : E} (hz : z ∈ (extChartAt I c).target) :
      iteratedFDerivWithin ℝ l (RoughForm.inChartAt (α p : RoughForm I M ℝ 1) c)
          (extChartAt I c).target z =
        fiberCoordCLM.compContinuousMultilinearMap (iteratedFDerivWithin ℝ l
          (extChartAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z₀ ∘ f p ∘ (extChartAt I c).symm)
          (extChartAt I c).target z) :=
    iteratedFDerivWithin_inChartAt_eq (α p) (f p) (hfα p) z₀ l hz
  -- The chart expressions of the sections converge with their derivatives, uniformly on `C`.
  have hR := ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt (f₀ := f p₀)
    (y := z₀) hC hCc (fun w hw ↦ by
      rw [hfα]
      exact CotangentBundle.mk'_mem_extChartAt_source z₀ ((extChartAt I c).map_target (hCc hw)) _)
    (m := l) ENat.LEInfty.out
  -- Post-composing with the continuous linear map `fiberCoordCLM` preserves uniform convergence.
  -- Naming `E₁` and `E₂` fixes the uniform structures before the topologies are unified.
  have hT : UniformContinuous fun a : E [×l]→L[ℝ] (E × (E →L[ℝ] ℝ)) ↦
      (fiberCoordCLM (E := E)).compContinuousMultilinearMap a :=
    ContinuousLinearMap.uniformContinuous (E₁ := E [×l]→L[ℝ] (E × (E →L[ℝ] ℝ)))
      (E₂ := E [×l]→L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ)) (ContinuousLinearMap.compContinuousMultilinearMapL
        ℝ (fun _ : Fin l ↦ E) (E × (E →L[ℝ] ℝ)) (E [⋀^Fin 1]→L[ℝ] ℝ) fiberCoordCLM)
  refine (TendstoUniformlyOn.congr ?_ (Eventually.of_forall fun p z hz ↦
    (hD p (hCc hz)).symm)).congr_right fun z hz ↦ (hD p₀ (hCc hz)).symm
  exact fun u hu ↦ hf.continuousAt (hT.comp_tendstoUniformlyOn hR u hu)

end WeakWhitney

end TauCeti.SmoothForm
