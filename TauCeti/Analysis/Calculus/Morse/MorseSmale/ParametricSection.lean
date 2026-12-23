/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MetricGradient.Basic
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Perturbation
public import TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation
public import TauCeti.Analysis.ODE.TrajectoryOperator.ParametricSection
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.LinearAlgebra.Submodule.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Local parametric transversality of gradient trajectories under potential and metric variations

Let $`f` be a function on a finite-dimensional real inner product space $`E`, and $`\gamma` a
negative gradient trajectory, $`\gamma' = -\nabla f(\gamma)`, from a nondegenerate critical point
$`p` at $`-\infty` to a nondegenerate critical point $`q` at $`+\infty`. Perturbing $`f` by finitely
many functions $`h_i` gives the family $`\operatorname{perturb}(f, h, c) = f + \sum_i c_i h_i`,
$`c \in \mathbb{R}^N`, whose negative gradients are $`-\nabla f + \sum_i c_i (-\nabla h_i)`. Around
$`\gamma` the trajectories of the whole family are the zeros of the parametric trajectory section
{name}`TauCeti.WeakDerivStep.parametricTrajectorySection` of $`V = -\nabla f` and the variations
$`Y_i = -\nabla h_i`, from $`W^{1,2}(\mathbb{R}, E) \times \mathbb{R}^N` to $`L^2(\mathbb{R}, E)`,
and its derivative at $`(0, 0)` is the universal linearization
$`(\xi, \mu) \mapsto D_{\gamma} \xi + \sum_i \mu_i \nabla h_i(\gamma)`, with
$`D_{\gamma} \xi = \xi' + \operatorname{Hess} f(\gamma) \xi`.

This file proves that suitable finitely many potential variations make this family transverse near
$`\gamma`, in the sense of local Sard–Smale
({forward}`IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb`):
if $`f` is $`C^{k+2}` with $`\operatorname{ind}(p) - \operatorname{ind}(q) \le k`, and $`U` is a
neighbourhood of a point $`\gamma s_0` that is not a critical point of $`f`, then there are finitely
many compactly supported $`C^{k+2}` functions $`h_i`, supported in $`U` and vanishing on $`\gamma`,
a neighbourhood $`Q` of $`(0, 0)` and a nowhere dense set $`B` of parameters, such that for
$`(\xi, c) \in Q` with $`c \notin B`, whenever $`\gamma + \xi` is a negative gradient trajectory of
$`f + \sum_i c_i h_i`, its linearized operator
$`\xi' + \operatorname{Hess}(f + \sum_i c_i h_i)(\gamma + \xi) \xi` is onto.

Three inputs combine:

* the potential variations localized in $`U` and the range of $`D_{\gamma}` span
  $`L^2(\mathbb{R}, E)` ({name}`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top`),
  and since $`D_{\gamma}` is Fredholm
  ({name}`IsIntegralCurve.isFredholm_trajectoryOperator_hessianOperator`) finitely many of their
  generating paths $`\nabla h_i(\gamma)` already do
  ({name}`IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top`, in
  {module}`TauCeti.Analysis.Calculus.Morse.MorseSmale.PotentialVariation`);
* the index of $`D_{\gamma}` is $`\operatorname{ind}(p) - \operatorname{ind}(q)`
  ({name}`IsIntegralCurve.index_trajectoryOperator_hessianOperator`), and the parametric section of
  $`C^{k+1}` fields is $`C^{k+1}`, which is above Smale's threshold;
* local parametric transversality for the parametric section
  ({name (full := TauCeti.WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator)}`exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator`,
  in the namespace {name}`TauCeti.WeakDerivStep`).

The perturbations vanish on $`\gamma` itself, so each $`\nabla h_i(\gamma)` is orthogonal to
$`\gamma'` and the perturbations move $`\gamma` only in normal directions. Passing from this
neighbourhood of one trajectory to all trajectories between two critical points, and to residual
sets of potentials, requires the compactness of broken trajectories and a countable cover, and is
not asserted here.

*Metric variations.* The same holds when $`f` is kept fixed and the metric varies. For finitely many
smooth compactly supported fields $`H_i` of self-adjoint operators and $`c \in \mathbb{R}^N`, the
operators $`G_c(x) = (1 + \sum_i c_i H_i(x))^{-1}` are, for all small $`c`, self-adjoint with
quadratic form at least $`\frac{2}{25} \|v\|^2` at every point
({name}`TauCeti.eventually_forall_isInvertible_one_add_sum_smul`, in
{module}`TauCeti.Analysis.InnerProductSpace.Coercive`): they define uniformly coercive metrics
$`\langle G_c(x) u, v \rangle`. The gradient of $`f` for $`G_c` is $`(1 + \sum_i c_i H_i) \nabla f`
({name}`TauCeti.metricGradient_inverse`), so the negative gradients
$`-\nabla f + \sum_i c_i (-H_i \nabla f)` of these metrics form the same kind of family, with the
variations $`Y_i = -H_i \nabla f`, whose paths $`-H_i(\gamma) \nabla f(\gamma)` are minus the metric
variations of {module}`TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation`. These move the
gradient along $`\gamma` in every direction, tangential ones included: the metric variations
localized in $`U` and the range of $`D_{\gamma}` span $`L^2(\mathbb{R}, E)`
({name}`TauCeti.range_trajectoryOperator_sup_metricVariations_eq_top`), so, $`D_{\gamma}` being
Fredholm, finitely many of them already do ({name}`Submodule.exists_fin_sup_span_range_eq_top`). So
for $`(\xi, c) \in Q` with $`c \notin B`, whenever $`\gamma + \xi` is a negative gradient trajectory
of $`f` for $`G_c`, its linearized operator
$`\xi' + D(\operatorname{metricGradient}(G_c, f))(\gamma + \xi) \xi` is onto
({forward (full := IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient)}`exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient`,
in the namespace {name}`IsIntegralCurve`). This is the local transversality step of the genericity
of Morse–Smale metrics for a fixed Morse function.

## Main results

* {forward}`IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb`:
  local parametric transversality near a gradient trajectory under finitely many potential
  variations.
* {forward (full := IsIntegralCurve.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient)}`exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient`,
  in the namespace {name}`IsIntegralCurve`: local parametric transversality near a gradient
  trajectory under finitely many metric variations.

## References

* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* D. Salamon, _Morse theory, the Conley index and Floer homology_, Bull. London Math. Soc. *22*
  (1990), 113--140 (genericity of Morse–Smale data by the Sard–Smale theorem, with the cokernel
  killed by variations of the metric).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {γ : ℝ → E} {p q : E}

namespace IsIntegralCurve

open TauCeti TauCeti.WeakDerivStep

/-- *Local parametric transversality under finitely many variations spanning the cokernel.* Let
{lean}`γ` be a negative gradient trajectory of a $`C^{k+2}` function {lean}`f` between nondegenerate
critical points {lean}`p` and {lean}`q` with $`\operatorname{ind}(p) - \operatorname{ind}(q) \le k`,
and let $`Y_j` be finitely many $`C^{k+1}` fields whose paths, through classes
$`g_j = -Y_j(\gamma)`, together with the range of $`D_{\gamma}` span $`L^2`. Then the fields
$`-\nabla f + \sum_j c_j Y_j` are transverse near {lean}`γ` for all parameters $`c` outside a
nowhere dense set.
-/
private theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_add_sum_smul
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hk : morseIndex f p - morseIndex f q ≤ k)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s))
    {N : ℕ} {Y : Fin N → E → E} (hY : ∀ j, ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (Y j))
    {g : Fin N → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hg : ∀ j, g j =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -Y j (γ s))
    (hspan : (trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ (range g) = ⊤) :
    ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
        (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
        (0 : Fin N → ℝ)),
      ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
        IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
          (fun _ x ↦ (-∇ f) x + ∑ j, c j • Y j x) →
        ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
          A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
            -(fderiv ℝ (-∇ f) (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t) +
              ∑ j, c j • fderiv ℝ (Y j) (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t))) →
          Surjective (trajectoryOperator (p := 2) A) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le le_add_self
  have hb : Bornology.IsBounded (range γ) :=
    hγ.continuous.isBounded_range_iff_isBigO_atTop_atBot.2 ⟨htop.isBigO_one ℝ, hbot.isBigO_one ℝ⟩
  have hYγ (j : Fin N) : MemLp (fun s ↦ Y j (γ s)) 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) := by
    simpa only [Pi.neg_def, neg_neg] using ((Lp.memLp (g j)).ae_eq (hg j)).neg
  -- The classes `gⱼ` are minus the classes of the paths `Yⱼ(γ)`, so both span the same subspace.
  have hgY : g = fun j ↦ -(hYγ j).toLp _ := funext fun j ↦ Lp.ext <| by
    filter_upwards [hg j, Lp.coeFn_neg ((hYγ j).toLp _), (hYγ j).coeFn_toLp] with s h₁ h₂ h₃
    rw [h₁, h₂, Pi.neg_apply, h₃]
  exact exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator (p := 2)
    hγ.continuous hb ENNReal.ofNat_ne_top hγ hYγ (hf.gradient_right (by norm_cast)).neg hY
    (by filter_upwards [hAL] with s hs
        rw [hs, hf2.contDiffAt.hasFDerivAt_neg_gradient.fderiv, neg_neg])
    (hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL)
    (by rwa [hgY, ← Set.neg_range, Submodule.span_neg] at hspan)
    (by rw [hγ.index_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL, Int.toNat_sub]
        exact_mod_cast Nat.succ_le_succ hk)

/-- *Local parametric transversality of gradient trajectories under potential variations.* Let
{lean}`f` be a $`C^{k+2}` function on a finite-dimensional real inner product space and {lean}`γ` a
negative gradient trajectory from a nondegenerate critical point {lean}`p` at $`-\infty` to a
nondegenerate critical point {lean}`q` at $`+\infty`, with
$`\operatorname{ind}(p) - \operatorname{ind}(q) \le k`. Let {lean}`U` be a neighbourhood of a point
{lean}`γ s₀` of the trajectory that is not a critical point of {lean}`f`. Then there are finitely
many compactly supported $`C^{k+2}` functions $`h_i` supported in {lean}`U` and vanishing on
{lean}`γ`, a neighbourhood $`Q` of $`(0, 0)` in $`W^{1,2}(\mathbb{R}, E) \times \mathbb{R}^N` and a
nowhere dense set $`B` of parameters with the following property: for $`(\xi, c) \in Q` with
$`c \notin B`, if $`\gamma + \xi` is a negative gradient trajectory of the perturbation
$`\operatorname{perturb}(f, h, c) = f + \sum_i c_i h_i`, then its linearized operator
$`\xi \mapsto \xi' + \operatorname{Hess}(f + \sum_i c_i h_i)(\gamma + \xi) \xi` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_perturb
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hk : morseIndex f p - morseIndex f q ≤ k)
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ (N : ℕ) (h : Fin N → E → ℝ),
      (∀ i, ContDiff ℝ (k + 2) (h i) ∧ HasCompactSupport (h i) ∧ tsupport (h i) ⊆ U ∧
        ∀ s, h i (γ s) = 0) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
          (0 : Fin N → ℝ)),
        ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
          IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            (fun _ x ↦ -∇ (perturb f h (WithLp.toLp 2 c)) x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              hessianOperator (perturb f h (WithLp.toLp 2 c))
                (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t)) →
            Surjective (trajectoryOperator (p := 2) A) := by
  have h2 : (2 : WithTop ℕ∞) ≤ k + 2 := le_add_self
  have hf2 : ContDiff ℝ 2 f := hf.of_le h2
  -- The linearized operator `D_γ` along `γ` and the variations spanning its cokernel.
  set AL := (hf2.memLp_top_hessianOperator_comp hγ.continuous hbot htop
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).toLp _
  have hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s) :=
    MemLp.coeFn_toLp _
  obtain ⟨N, h, g, hh, hspan⟩ := hγ.exists_range_trajectoryOperator_sup_span_gradient_eq_top
    (n := ((k + 2 : ℕ) : ℕ∞)) (by exact_mod_cast hf) (by simp) hp hq hbot htop hAL hU hcrit
  have hhk (j : Fin N) : ContDiff ℝ (k + 2) (h j) := by exact_mod_cast (hh j).1
  have hh2 (j : Fin N) : ContDiff ℝ 2 (h j) := (hhk j).of_le h2
  -- The variations of the parametric section are `Yⱼ = -∇hⱼ`.
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_add_sum_smul hγ hf hp hq
      hbot htop hk hAL (Y := fun j ↦ -∇ (h j))
      (fun j ↦ ((hhk j).gradient_right (by norm_cast)).neg)
      (fun j ↦ (hh j).2.2.2.2.trans (.of_forall fun s ↦ by simp)) hspan
  refine ⟨N, h, fun j ↦ ⟨(hhk j), (hh j).2.1, (hh j).2.2.1, (hh j).2.2.2.1⟩, Q, hQ, B, hB,
    fun ξ c hξc hc hint A hA ↦ hQB ξ c hξc hc ?_ A ?_⟩
  · -- The perturbed field is the negative gradient of `f + ∑ cⱼ hⱼ`.
    convert hint using 2 with t
    funext x
    simp only [Pi.neg_apply, gradient_perturb (hf2.differentiable (by simp) x)
      (fun j ↦ (hh2 j).differentiable (by simp) x), smul_neg, Finset.sum_neg_distrib, neg_add]
  · -- Its Hessian is minus the derivative of the perturbed field.
    have hd {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x : E) : fderiv ℝ (-∇ u) x = -hessianOperator u x :=
      hu.contDiffAt.hasFDerivAt_neg_gradient.fderiv
    filter_upwards [hA] with s hs
    rw [hs, hessianOperator_perturb hf2.contDiffAt (fun j ↦ (hh2 j).contDiffAt)]
    simp only [hd hf2, fun j ↦ hd (hh2 j), smul_neg, Finset.sum_neg_distrib, neg_add, neg_neg]

/-- *Local parametric transversality of gradient trajectories under metric variations.* Let
{lean}`f` be a $`C^{k+2}` function on a finite-dimensional real inner product space and {lean}`γ` a
negative gradient trajectory from a nondegenerate critical point {lean}`p` at $`-\infty` to a
nondegenerate critical point {lean}`q` at $`+\infty`, with
$`\operatorname{ind}(p) - \operatorname{ind}(q) \le k`. Let {lean}`U` be a neighbourhood of a point
{lean}`γ s₀` of the trajectory that is not a critical point of {lean}`f`. Then there are finitely
many smooth compactly supported fields $`H_i` of self-adjoint operators supported in {lean}`U`, a
neighbourhood $`Q` of $`(0, 0)` in $`W^{1,2}(\mathbb{R}, E) \times \mathbb{R}^N` and a nowhere dense
set $`B` of parameters with the following properties. For $`(\xi, c) \in Q` the field
$`G_c(x) = (1 + \sum_i c_i H_i(x))^{-1}` is a metric, self-adjoint and uniformly coercive. If
moreover $`c \notin B` and $`\gamma + \xi` is a negative gradient trajectory of {lean}`f` for
$`G_c`, then its linearized operator
$`\xi \mapsto \xi' + D(\operatorname{metricGradient}(G_c, f))(\gamma + \xi) \xi` from
$`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_metricGradient
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {k : ℕ} (hf : ContDiff ℝ (k + 2) f)
    (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    (hk : morseIndex f p - morseIndex f q ≤ k)
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ (N : ℕ) (H : Fin N → E → E →L[ℝ] E),
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (H i) ∧ HasCompactSupport (H i) ∧ tsupport (H i) ⊆ U ∧
        ∀ x, IsSelfAdjoint (H i x)) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
          (0 : Fin N → ℝ)),
        (∀ ξ c, (ξ, c) ∈ Q → ∀ x, (1 + ∑ i, c i • H i x).IsInvertible ∧
          IsSelfAdjoint (1 + ∑ i, c i • H i x).inverse ∧
          ∀ v, 2 / 25 * ‖v‖ ^ 2 ≤ ⟪(1 + ∑ i, c i • H i x).inverse v, v⟫_ℝ) ∧
        ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ c, (ξ, c) ∈ Q → c ∉ B →
          IsIntegralCurve (γ + ⇑(toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            (fun _ x ↦ -metricGradient (fun y ↦ (1 + ∑ i, c i • H i y).inverse) f x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              fderiv ℝ (metricGradient (fun y ↦ (1 + ∑ i, c i • H i y).inverse) f)
                (γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t)) →
            Surjective (trajectoryOperator (p := 2) A) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le le_add_self
  -- The linearized operator `D_γ` along `γ` and finitely many metric variations spanning its
  -- cokernel.
  set AL := (hf2.memLp_top_hessianOperator_comp hγ.continuous hbot htop
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))).toLp _
  have hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s) :=
    MemLp.coeFn_toLp _
  have := (hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL).finite_coker
  obtain ⟨N, g, hgM, hspan⟩ := Submodule.exists_fin_sup_span_range_eq_top
    (S := (metricVariations f γ 0 U : Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)))))
    (by
      rw [Submodule.span_eq]
      exact range_trajectoryOperator_sup_metricVariations_eq_top hf2 hγ hp hq hbot htop hAL hU
        hcrit)
  choose H hH using fun j ↦ mem_metricVariations.1 (hgM j)
  -- The variations of the parametric section are `Yⱼ = -Hⱼ ∇f`.
  set Y : Fin N → E → E := fun j x ↦ -H j x (∇ f x)
  have hgrad : ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (∇ f) :=
    hf.gradient_right (by norm_cast)
  have hYk (j : Fin N) : ContDiff ℝ ((k + 1 : ℕ∞) : WithTop ℕ∞) (Y j) :=
    (((hH j).1.of_le (by exact_mod_cast le_top)).clm_apply hgrad).neg
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_add_sum_smul hγ hf hp hq
      hbot htop hk hAL hYk (fun j ↦ (hH j).2.2.2.2.trans (.of_forall fun s ↦ by simp [Y])) hspan
  -- Shrink `Q` so that every `G_c` with `(ξ, c) ∈ Q` is a metric.
  have hmet := eventually_forall_isInvertible_one_add_sum_smul (fun j ↦ (hH j).2.2.2.1)
    fun j ↦ ((hH j).1.continuous.norm.bddAbove_range_of_hasCompactSupport (hH j).2.1.norm).imp
      fun _ h x ↦ h (mem_range_self x)
  obtain ⟨Q', hQ', hQ'Q⟩ :=
    ((eventually_mem_set.2 hQ).and ((continuous_snd.tendsto _).eventually hmet)).exists_mem
  refine ⟨N, H, fun j ↦ ⟨(hH j).1, (hH j).2.1, (hH j).2.2.1, (hH j).2.2.2.1⟩, Q', hQ',
    fun ξ c hξc ↦ (hQ'Q _ hξc).2, B, hB, fun ξ c hξc hc hint A hA ↦ ?_⟩
  obtain ⟨hξcQ, hmetc⟩ := hQ'Q _ hξc
  -- For these parameters the negative metric gradient is the perturbed field `V + ∑ cⱼ Yⱼ`.
  have hfield : metricGradient (fun y ↦ (1 + ∑ j, c j • H j y).inverse) f =
      -fun x ↦ -∇ f x + ∑ j, c j • Y j x := by
    ext1 x
    rw [metricGradient_inverse (hmetc x).1]
    simp [Y, add_comm]
  refine hQB ξ c hξcQ hc ?_ A ?_
  · simpa only [hfield, Pi.neg_apply, neg_neg] using hint
  · filter_upwards [hA] with t ht
    set z := γ t + toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t
    have hd : HasFDerivAt (fun x ↦ -∇ f x + ∑ j, c j • Y j x)
        (fderiv ℝ (-∇ f) z + ∑ j, c j • fderiv ℝ (Y j) z) z :=
      (hgrad.neg.differentiable (by simp) z).hasFDerivAt.add (HasFDerivAt.fun_sum fun j _ ↦
        ((hYk j).differentiable (by simp) z).hasFDerivAt.const_smul (c j))
    rw [ht, hfield, fderiv_neg, hd.fderiv]

end IsIntegralCurve
