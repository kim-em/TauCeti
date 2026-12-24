/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LipschitzDomain
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Convex
public import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz representatives of $`W^{1,\infty}` functions

Let $`\Omega` be a convex open subset of a finite-dimensional real inner product space. A function
$`u \in W^{1,\infty}(\Omega)` has a representative that is Lipschitz on $`\Omega` with constant
$`\|\nabla u\|_{\infty}` ({name}`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`).
Being uniformly continuous, it extends to $`\operatorname{closure}(\Omega)`, with the same Lipschitz
constant and the same supremum bound $`\|u\|_{\infty}`. This defines a bounded linear map

$`W^{1,\infty}(\Omega) \to C^{0,1}(\operatorname{closure}(\Omega))`
({forward}`TauCeti.W1p.lipschitzRepresentativeL`),

characterised by agreeing almost everywhere on $`\Omega` with $`u`
({forward}`TauCeti.W1p.lipschitzRepresentativeL_eq_iff`). Neither boundedness nor boundary
regularity of $`\Omega` is needed; convexity is what makes the local Lipschitz bound global. The
higher-order consequence $`W^{k,\infty} \subseteq C^{k-1,1}` is in
{module -checked}`TauCeti.Analysis.Sobolev.Wkp.LipschitzRepresentative`.

Near a boundary point the same local bound gives Lipschitz representatives of zero-trace functions
that vanish at the point. If $`u \in W^{1,p}_0(\Omega)` has essentially bounded gradient near $`x`,
and $`x` is a limit of points outside a closed set containing $`\Omega`, then the precise
representative of the extension of $`u` by zero is Lipschitz near $`x` and vanishes at $`x`
({forward}`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`). A representative that
is $`C^1` near $`x` with bounded derivative is then itself Lipschitz near $`x` and tends to $`0` at
$`x` ({forward}`TauCeti.W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn`). On a bounded $`\Omega`,
taking $`x` outside $`\operatorname{closure}(\Omega)` with $`\Omega` inside the ball, a function of
$`W^{1,p}_0(\Omega)` whose gradient agrees almost everywhere with a continuous bounded field $`g`
has a representative that is $`C^1` on $`\Omega` with gradient $`g` and Lipschitz on $`\Omega`
({forward}`TauCeti.W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith`).

On a bounded Lipschitz domain $`\Omega`, a function $`u \in W^{1,p}(\Omega)` with a continuous
representative $`v` and a gradient that agrees almost everywhere with a field $`g` continuous on
$`\Omega` is differentiable on $`\Omega` with derivative $`g`, and Lipschitz there with constant
$`C (\sup \|g\| + \sup |v|)` for a constant $`C` depending only on $`\Omega`
({forward}`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`). In particular a
Hölder representative whose gradient is Hölder on $`\Omega` is $`C^1` and Lipschitz on $`\Omega`
({forward}`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`). If $`u` is
represented by an element $`\varphi` of $`C^{k+1,\alpha}(\Omega)`, then $`\nabla u` agrees almost
everywhere with a field bounded by $`\|\varphi\|` and $`\alpha`-Hölder on
$`\operatorname{closure}(\Omega)` with constant $`C \|\varphi\|`
({forward}`TauCeti.W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend`); this
is how boundary values in $`C^{k+1,\alpha}(\Omega)` enter global gradient estimates with constants.

## Main declarations

* {forward}`TauCeti.W1p.lipschitzRepresentativeL`: the Lipschitz representative on
  $`\operatorname{closure}(\Omega)` as a continuous linear map
  $`W^{1,\infty}(\Omega) \to C^{0,1}(\operatorname{closure}(\Omega))`, with
  {forward}`TauCeti.W1p.lipschitzRepresentativeL_apply` (it is the precise representative on
  $`\Omega`), {forward}`TauCeti.W1p.ae_lipschitzRepresentativeL_eq`,
  {forward}`TauCeti.W1p.lipschitzRepresentativeL_eq_iff`,
  {forward}`TauCeti.W1p.lipschitzWith_lipschitzRepresentativeL` (the sharp constant
  $`\|\nabla u\|_{\infty}`) and {forward}`TauCeti.W1p.norm_lipschitzRepresentativeL_apply_le`.
* {forward}`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`: a function of
  $`W^{1,p}_0(\Omega)` with essentially bounded gradient near a point $`x` that is a limit of points
  outside a closed set $`F \supseteq \Omega` has a representative that is Lipschitz near $`x` and
  vanishes at $`x`.
* {forward}`TauCeti.W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn`: near such a point, a $`C^1`
  representative with bounded derivative is Lipschitz and tends to $`0`.
* {forward}`TauCeti.W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith`: on a bounded
  $`\Omega`, a function of $`W^{1,p}_0(\Omega)` whose gradient is continuous and bounded by $`K` on
  $`\Omega` has a representative that is $`C^1` and $`K`-Lipschitz on $`\Omega`.
* {forward}`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`: on a bounded
  Lipschitz domain, a continuous representative of $`u \in W^{1,p}(\Omega)` bounded by $`M` on
  $`\Omega`, whose gradient is continuous and bounded by $`L` on $`\Omega`, is $`C(L + M)`-Lipschitz
  on $`\Omega` for a constant $`C` depending only on $`\Omega`.
* {forward}`TauCeti.W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq`: on a
  bounded Lipschitz domain, a Hölder representative of $`u \in W^{1,p}(\Omega)` whose gradient is
  Hölder on $`\Omega` is $`C^1` and Lipschitz on $`\Omega`.
* {forward}`TauCeti.W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend`: on a
  bounded Lipschitz domain, the gradient of $`u \in W^{1,p}(\Omega)` represented by
  $`\varphi \in C^{k+1,\alpha}(\Omega)` is bounded by $`\|\varphi\|` and $`\alpha`-Hölder on
  $`\operatorname{closure}(\Omega)` with constant $`C \|\varphi\|`.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.2.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal Gradient NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} (hΩ : Convex ℝ (Ω : Set E))
include hΩ

/-- *The Lipschitz representative on the closure.* On a convex domain, the precise representative of
$`u \in W^{1,\infty}(\Omega)` extends to a function on $`\operatorname{closure}(\Omega)` bounded by
$`\|u\|_{\infty}` and Lipschitz with constant $`\|\nabla u\|_{\infty}`. -/
private theorem W1p.exists_lipschitzRepresentative (u : W1p μ Ω ∞) :
    ∃ G : HolderSpace 1 (closure (Ω : Set E)) ℝ,
      (∀ x (hx : x ∈ Ω), G ⟨x, subset_closure hx⟩ = preciseRepresentative μ (W1p.value u) x) ∧
        LipschitzWith ‖W1p.gradient u‖₊ G ∧ ∀ x, ‖G x‖ ≤ ‖W1p.value u‖ := by
  set f := preciseRepresentative μ (W1p.value u)
  set s : Set (closure (Ω : Set E)) := {x | (x : E) ∈ Ω}
  -- The points of `Ω` are dense in `closure Ω`.
  have hd : Dense s := by
    rw [show s = range (inclusion subset_closure) from (range_inclusion _).symm]
    exact (denseRange_inclusion_iff _).2 subset_rfl
  -- On the points of `Ω`, the representative is Lipschitz with constant `‖∇u‖_∞`.
  have hL : HolderOnWith ‖W1p.gradient u‖₊ 1 (fun x : closure (Ω : Set E) ↦ f x) s := by
    rw [holderOnWith_one]
    have h := (W1p.lipschitzOnWith_preciseRepresentative_of_convex u hΩ subset_rfl).comp
      (LipschitzWith.subtypeVal (closure (Ω : Set E))).lipschitzOnWith
      (fun _ hx ↦ hx : MapsTo Subtype.val s (Ω : Set E))
    rw [mul_one] at h
    exact h
  obtain ⟨g, hg, hgf⟩ := hL.extend_of_dense hd
  have hgc : Continuous g := (holderWith_one.1 hg).continuous
  -- The bound by `‖u‖_∞` holds on the dense set `s`, hence everywhere.
  have hbd : ∀ x, ‖g x‖ ≤ ‖W1p.value u‖ := by
    have hcl : IsClosed {x | ‖g x‖ ≤ ‖W1p.value u‖} := isClosed_le hgc.norm continuous_const
    have hsub : s ⊆ {x | ‖g x‖ ≤ ‖W1p.value u‖} := fun x (hx : (x : E) ∈ Ω) ↦ by
      simpa [← hgf hx] using W1p.norm_preciseRepresentative_le u hx
    intro x
    exact hcl.closure_subset_iff.2 hsub (hd.closure_eq ▸ mem_univ x)
  let G : HolderSpace 1 (closure (Ω : Set E)) ℝ :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup g hgc _ hbd) ⟨_, hg⟩
  have hG : ⇑G = g := funext fun x ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  refine ⟨G, fun x hx ↦ ?_, hG ▸ holderWith_one.1 hg, hG ▸ hbd⟩
  rw [hG]
  exact (hgf (x := ⟨x, subset_closure hx⟩) hx).symm

/-- The Lipschitz representative of {lean}`u` on $`\operatorname{closure}(\Omega)`, chosen by
{name}`W1p.exists_lipschitzRepresentative`. -/
private def W1p.lipschitzRepresentative (u : W1p μ Ω ∞) : HolderSpace 1 (closure (Ω : Set E)) ℝ :=
  (W1p.exists_lipschitzRepresentative hΩ u).choose

private theorem W1p.lipschitzRepresentative_spec (u : W1p μ Ω ∞) :
    (∀ x (hx : x ∈ Ω), W1p.lipschitzRepresentative hΩ u ⟨x, subset_closure hx⟩ =
        preciseRepresentative μ (W1p.value u) x) ∧
      LipschitzWith ‖W1p.gradient u‖₊ (W1p.lipschitzRepresentative hΩ u) ∧
        ∀ x, ‖W1p.lipschitzRepresentative hΩ u x‖ ≤ ‖W1p.value u‖ :=
  (W1p.exists_lipschitzRepresentative hΩ u).choose_spec

/-- The Lipschitz representative agrees almost everywhere on {lean}`Ω` with {lean}`u`. -/
private theorem W1p.ae_lipschitzRepresentative_eq (u : W1p μ Ω ∞) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, W1p.lipschitzRepresentative hΩ u ⟨x, subset_closure hx⟩ =
      W1p.value u x := by
  have h := W1p.ae_eq_preciseRepresentative u
  rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet] at h
  filter_upwards [h] with x hx hxΩ
  rw [(W1p.lipschitzRepresentative_spec hΩ u).1 x hxΩ, hx hxΩ]

/-- The Lipschitz representative is the only element of $`C^{0,1}(\operatorname{closure}(\Omega))`
that agrees almost everywhere on {lean}`Ω` with {lean}`u`. -/
private theorem W1p.lipschitzRepresentative_eq_of_ae_eq (u : W1p μ Ω ∞)
    {G : HolderSpace 1 (closure (Ω : Set E)) ℝ}
    (h : ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, G ⟨x, subset_closure hx⟩ = W1p.value u x) :
    W1p.lipschitzRepresentative hΩ u = G :=
  HolderSpace.ext <| congrFun <| Ω.isOpen.ext_closure_of_ae_eq (μ := μ)
    (HolderSpace.continuous _) (HolderSpace.continuous _) <| by
    filter_upwards [W1p.ae_lipschitzRepresentative_eq hΩ u, h] with x h₁ h₂ hx
    rw [h₁ hx, h₂ hx]

/-- *The Lipschitz representative* of $`W^{1,\infty}` functions on a convex domain {lean}`Ω`, as a
bounded linear map $`W^{1,\infty}(\Omega) \to C^{0,1}(\operatorname{closure}(\Omega))`. On {lean}`Ω`
it is the precise representative ({forward}`TauCeti.W1p.lipschitzRepresentativeL_apply`); it is the
only element of $`C^{0,1}(\operatorname{closure}(\Omega))` agreeing almost everywhere on {lean}`Ω`
with $`u` ({forward}`TauCeti.W1p.lipschitzRepresentativeL_eq_iff`). -/
def W1p.lipschitzRepresentativeL : W1p μ Ω ∞ →L[ℝ] HolderSpace 1 (closure (Ω : Set E)) ℝ :=
  LinearMap.mkContinuous
    { toFun := W1p.lipschitzRepresentative hΩ
      map_add' u v := W1p.lipschitzRepresentative_eq_of_ae_eq hΩ (u + v) <| by
        filter_upwards [W1p.ae_lipschitzRepresentative_eq hΩ u,
          W1p.ae_lipschitzRepresentative_eq hΩ v,
          (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1p.value_add_ae u v)]
          with x h₁ h₂ h₃ hx
        rw [HolderSpace.add_apply, h₁ hx, h₂ hx, h₃ hx, Pi.add_apply]
      map_smul' c u := W1p.lipschitzRepresentative_eq_of_ae_eq hΩ (c • u) <| by
        filter_upwards [W1p.ae_lipschitzRepresentative_eq hΩ u,
          (ae_restrict_iff' Ω.isOpen.measurableSet).1 (W1p.value_smul_ae c u)]
          with x h₁ h₂ hx
        rw [RingHom.id_apply, HolderSpace.smul_apply, h₁ hx, h₂ hx, Pi.smul_apply] }
    2 fun u ↦ by
      obtain ⟨-, hL, hbd⟩ := W1p.lipschitzRepresentative_spec hΩ u
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg _) hbd
        (holderWith_one.2 hL)).trans ?_
      rw [coe_nnNorm, two_mul]
      exact add_le_add (W1p.norm_value_le u) (W1p.norm_gradient_le u)

/-- On {lean}`Ω`, the Lipschitz representative is the precise representative. -/
theorem W1p.lipschitzRepresentativeL_apply (u : W1p μ Ω ∞) {x : E} (hx : x ∈ Ω) :
    W1p.lipschitzRepresentativeL hΩ u ⟨x, subset_closure hx⟩ =
      preciseRepresentative μ (W1p.value u) x :=
  (W1p.lipschitzRepresentative_spec hΩ u).1 x hx

/-- The Lipschitz representative agrees almost everywhere on {lean}`Ω` with {lean}`u`. -/
theorem W1p.ae_lipschitzRepresentativeL_eq (u : W1p μ Ω ∞) :
    ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, W1p.lipschitzRepresentativeL hΩ u ⟨x, subset_closure hx⟩ =
      W1p.value u x :=
  W1p.ae_lipschitzRepresentative_eq hΩ u

/-- The Lipschitz representative is the only element of $`C^{0,1}(\operatorname{closure}(\Omega))`
that agrees almost everywhere on {lean}`Ω` with {lean}`u`. -/
theorem W1p.lipschitzRepresentativeL_eq_iff (u : W1p μ Ω ∞)
    {G : HolderSpace 1 (closure (Ω : Set E)) ℝ} :
    W1p.lipschitzRepresentativeL hΩ u = G ↔
      ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, G ⟨x, subset_closure hx⟩ = W1p.value u x :=
  ⟨fun h ↦ h ▸ W1p.ae_lipschitzRepresentativeL_eq hΩ u,
    W1p.lipschitzRepresentative_eq_of_ae_eq hΩ u⟩

/-- *The sharp Lipschitz constant.* The Lipschitz representative of {lean}`u` is Lipschitz on
$`\operatorname{closure}(\Omega)` with constant the essential supremum $`\|\nabla u\|_{\infty}` of
the weak gradient. -/
theorem W1p.lipschitzWith_lipschitzRepresentativeL (u : W1p μ Ω ∞) :
    LipschitzWith ‖W1p.gradient u‖₊ (W1p.lipschitzRepresentativeL hΩ u) :=
  (W1p.lipschitzRepresentative_spec hΩ u).2.1

/-- The Lipschitz representative of {lean}`u` is bounded by $`\|u\|_{\infty}`. -/
theorem W1p.norm_lipschitzRepresentativeL_apply_le (u : W1p μ Ω ∞)
    (x : closure (Ω : Set E)) : ‖W1p.lipschitzRepresentativeL hΩ u x‖ ≤ ‖W1p.value u‖ :=
  (W1p.lipschitzRepresentative_spec hΩ u).2.2 x


omit hΩ in
/-- *A representative vanishing at a boundary point.* Let {lean}`Ω` lie in a closed set {lean}`F`
and let {lean}`x` be a limit of points outside {lean}`F`. If the weak gradient of
$`u \in W^{1,p}_0(\Omega)` is essentially bounded by {lean}`M` on $`\Omega \cap B(x, \rho)`, then
{lean}`u` has a representative that is {lean}`M`-Lipschitz on $`B(x, \rho)` and vanishes at
{lean}`x`: the precise representative of the extension of {lean}`u` by zero, which vanishes outside
{lean}`F`. -/
theorem W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set E} (hF : IsClosed F) (hΩF : (Ω : Set E) ⊆ F) (u : W1p0 μ Ω p) {x : E}
    (hx : x ∈ closure Fᶜ) {ρ : ℝ} (hρ : 0 < ρ) {M : ℝ≥0}
    (hM : ∀ᵐ z ∂μ, z ∈ (Ω : Set E) ∩ Metric.ball x ρ → ‖W1p.gradient (u : W1p μ Ω p) z‖ ≤ M) :
    ∃ u' : E → ℝ, W1p.value (u : W1p μ Ω p) =ᵐ[μ.restrict Ω] u' ∧
      LipschitzOnWith M u' (Metric.ball x ρ) ∧ u' x = 0 := by
  set u₀ : W1p μ (⊤ : Opens E) p := (W1p0.extendByZeroL (Omega' := ⊤) le_top u).val
  have hval : W1p.value u₀ =ᵐ[μ] (Ω : Set E).indicator (W1p.value (u : W1p μ Ω p)) :=
    W1p0.value_extendByZeroL_top_ae u
  have hprec : W1p.value u₀ =ᵐ[μ] preciseRepresentative μ (W1p.value u₀) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using W1p.ae_eq_preciseRepresentative u₀
  -- Near `x` the gradient of the extension is bounded by `M`: it vanishes off `Ω`.
  have hgrad : ∀ᵐ z ∂μ.restrict (Metric.ball x ρ), ‖W1p.gradient u₀ z‖ ≤ M := by
    refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_
    filter_upwards [W1p0.gradient_extendByZeroL_top_ae u, hM] with z h1 h2 hz
    rw [h1]
    by_cases hzΩ : z ∈ (Ω : Set E)
    · rw [indicator_of_mem hzΩ]
      exact h2 ⟨hzΩ, hz⟩
    · rw [indicator_of_notMem hzΩ, norm_zero]
      exact M.coe_nonneg
  set u' := preciseRepresentative μ (W1p.value u₀)
  have hL : LipschitzOnWith M u' (Metric.ball x ρ) :=
    W1p.lipschitzOnWith_preciseRepresentative_of_ae_norm_gradient_le u₀
      (V := ⟨Metric.ball x ρ, Metric.isOpen_ball⟩) le_top (convex_ball x ρ) subset_rfl hgrad
  refine ⟨u', ?_, hL, ?_⟩
  · refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [hval, hprec] with z h1 h2 hz
    rw [← h2, h1, indicator_of_mem hz]
  · -- Outside `F` the representative vanishes, and `x` is a limit of such points near `x`.
    set O : Set E := Metric.ball x ρ ∩ Fᶜ
    have hO : IsOpen O := Metric.isOpen_ball.inter hF.isOpen_compl
    have hzero : EqOn u' 0 O := by
      refine Measure.eqOn_open_of_ae_eq (μ := μ) ?_ hO (hL.continuousOn.mono inter_subset_left)
        continuousOn_const
      refine (ae_restrict_iff' hO.measurableSet).2 ?_
      filter_upwards [hval, hprec] with z h1 h2 hz
      rw [← h2, h1, indicator_of_notMem fun hzΩ => hz.2 (hΩF hzΩ), Pi.zero_apply]
    have hxO : x ∈ closure O := Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self hρ, hx⟩
    exact hzero.of_subset_closure
      (hL.continuousOn.mono (insert_subset (Metric.mem_ball_self hρ) inter_subset_left))
      continuousOn_const (subset_insert _ _) (insert_subset hxO subset_closure) (mem_insert _ _)

omit hΩ in
/-- *A $`C^1` representative tends to zero at a boundary point.* Let {lean}`Ω` lie in a closed set
{lean}`F` and let {lean}`x` be a limit of points outside {lean}`F`. If $`u \in W^{1,p}_0(\Omega)`
agrees almost everywhere on $`\Omega \cap B(x, \rho)` with a function {lean}`g` that is $`C^1` there
with $`\|Dg\| \le M`, then {lean}`g` is {lean}`M`-Lipschitz on $`\Omega \cap B(x, \rho)`, satisfies
$`\|g y\| \le M \|y - x\|` there, and tends to $`0` at {lean}`x` within {lean}`Ω`: on
$`\Omega \cap B(x, \rho)` it agrees with the Lipschitz representative vanishing at {lean}`x` of
{name}`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`. -/
theorem W1p0.lipschitzOnWith_and_tendsto_of_contDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set E} (hF : IsClosed F) (hΩF : (Ω : Set E) ⊆ F) (u : W1p0 μ Ω p) {x : E}
    (hx : x ∈ closure Fᶜ) {ρ : ℝ} (hρ : 0 < ρ) {g : E → ℝ}
    (hg : ContDiffOn ℝ 1 g ((Ω : Set E) ∩ Metric.ball x ρ))
    (hug : W1p.value (u : W1p μ Ω p) =ᵐ[μ.restrict ((Ω : Set E) ∩ Metric.ball x ρ)] g)
    {M : ℝ≥0} (hM : ∀ y ∈ (Ω : Set E) ∩ Metric.ball x ρ, ‖fderiv ℝ g y‖ ≤ M) :
    LipschitzOnWith M g ((Ω : Set E) ∩ Metric.ball x ρ) ∧
      (∀ y ∈ (Ω : Set E) ∩ Metric.ball x ρ, ‖g y‖ ≤ M * dist y x) ∧
      Tendsto g (𝓝[Ω] x) (𝓝 0) := by
  set T : Opens E := Ω ⊓ ⟨Metric.ball x ρ, Metric.isOpen_ball⟩
  have hTΩ : T ≤ Ω := inf_le_left
  -- On `T` the weak gradient is the classical one, so it is bounded by `M`.
  have hgrad : ∀ᵐ y ∂μ, y ∈ T → W1p.gradient (u : W1p μ Ω p) y = ∇ g y :=
    (ae_restrict_iff' T.isOpen.measurableSet).1 ((W1p.gradient_restrictL_ae hTΩ _).symm.trans
      (W1p.gradient_ae_eq_of_contDiffOn _ hg ((W1p.value_restrictL_ae hTΩ _).trans hug)))
  obtain ⟨u', hu', hL, hu'x⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le hF hΩF u
    hx hρ (M := M) (by
      filter_upwards [hgrad] with y hy hyT
      rw [hy hyT, norm_gradient_eq_norm_fderiv]
      exact hM y hyT)
  -- The Lipschitz representative `u'` is `g` on `T`.
  have heq : EqOn g u' T :=
    Measure.eqOn_open_of_ae_eq (μ := μ)
      (hug.symm.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hu')) T.isOpen
      hg.continuousOn (hL.continuousOn.mono inter_subset_right)
  have hb (y : E) (hy : y ∈ T) : ‖g y‖ ≤ M * dist y x := by
    rw [heq hy, ← dist_zero_right, ← hu'x]
    exact hL.dist_le_mul y hy.2 x (Metric.mem_ball_self hρ)
  refine ⟨LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_, hb, ?_⟩
  · rw [heq hy, heq hz]
    exact hL.dist_le_mul y hy.2 z hz.2
  · -- Near `x`, `Ω` and `T` agree, and `‖g‖ ≤ M dist · x` on `T`.
    rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hρ))]
    have hc : Continuous fun y : E => (M : ℝ) * dist y x := by fun_prop
    exact squeeze_zero_norm' (eventually_nhdsWithin_of_forall hb)
      (by simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds)

omit hΩ in
/-- *A $`C^1` Lipschitz representative.* Let {lean}`Ω` be bounded and $`u \in W^{1,p}_0(\Omega)`. If
$`\nabla u` agrees almost everywhere on {lean}`Ω` with a field {lean}`g` that is continuous on
{lean}`Ω` and bounded there by {lean}`K`, then {lean}`u` agrees almost everywhere on {lean}`Ω` with
a function $`v` that is $`C^1` on {lean}`Ω` with $`\nabla v = g` and {lean}`K`-Lipschitz on
{lean}`Ω`. It is the representative of the extension of {lean}`u` by zero of
{name}`TauCeti.W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le`, on a ball containing
{lean}`Ω` centred outside $`\operatorname{closure}(\Omega)`; no regularity of the boundary is
needed. -/
theorem W1p0.exists_value_ae_eq_and_contDiffOn_and_lipschitzOnWith [Nontrivial E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hb : Bornology.IsBounded (Ω : Set E)) (u : W1p0 μ Ω p) {g : E → E}
    (hgu : ⇑(W1p.gradient (u : W1p μ Ω p)) =ᵐ[μ.restrict Ω] g) (hg : ContinuousOn g Ω) {K : ℝ≥0}
    (hgK : ∀ x ∈ (Ω : Set E), ‖g x‖ ≤ K) :
    ∃ v : E → ℝ, W1p.value (u : W1p μ Ω p) =ᵐ[μ.restrict Ω] v ∧ ContDiffOn ℝ 1 v Ω ∧
      (∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x) ∧ LipschitzOnWith K v Ω := by
  -- A point outside `closure Ω`, and a ball around it containing `Ω`.
  obtain ⟨x₀, hx₀⟩ : (closure (Ω : Set E))ᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun h => NormedSpace.unbounded_univ ℝ E (h ▸ hb.closure)
  obtain ⟨ρ, hρ, hΩρ⟩ := hb.subset_ball_lt 0 x₀
  obtain ⟨v, huv, hvL, -⟩ := W1p0.exists_lipschitzOnWith_ae_eq_of_ae_norm_gradient_le
    isClosed_closure subset_closure u (subset_closure hx₀) hρ (M := K) (by
      filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).1 hgu] with x hx hxΩ
      rw [hx hxΩ.1]
      exact hgK x hxΩ.1)
  -- `v` is continuous on `Ω` with the continuous weak derivative `⟪g, ·⟫`, so it is `C¹` there.
  have hvc : ContinuousOn v Ω := hvL.continuousOn.mono hΩρ
  have hW := ((W1p.hasWeakFDerivOn (u : W1p μ Ω p)).congr_ae huv).congr_ae_deriv
    (hgu.fun_comp (innerSL ℝ))
  have hgc := (innerSL ℝ).continuous.comp_continuousOn hg
  exact ⟨v, huv, by simpa using hW.contDiffOn_succ hvc (n := 0) (contDiffOn_zero.2 hgc),
    fun x hx => hW.hasFDerivAt_of_continuousOn hvc hgc hx, hvL.mono hΩρ⟩

end TauCeti

/-! ### Lipschitz representatives on Lipschitz domains -/

namespace TauCeti

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- *Lipschitz representatives, with constants.* On a bounded Lipschitz domain {lean}`Ω` in a
finite-dimensional real inner product space there is a constant $`C`, depending only on {lean}`Ω`,
with the following property. Let $`u \in W^{1,p}(\Omega)` agree almost everywhere on {lean}`Ω` with
a function $`v` continuous on {lean}`Ω` and bounded there by $`M`, and let $`\nabla u` agree almost
everywhere on {lean}`Ω` with a field $`g` continuous on {lean}`Ω` and bounded there by $`L`. Then
$`v` has derivative $`g` at every point of {lean}`Ω`
({name}`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`), and it is Lipschitz on {lean}`Ω` with
constant $`C(L + M)` ({name}`Set.IsLipschitzDomain.exists_holderOnWith_of_norm_fderiv_le`). -/
theorem W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hLip : (Ω : Set E).IsLipschitzDomain E')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0, ∀ {u : W1p μ Ω p} {v : E → ℝ} {g : E → E} {M L : ℝ≥0},
      W1p.value u =ᵐ[μ.restrict Ω] v → ContinuousOn v Ω → (∀ x ∈ (Ω : Set E), |v x| ≤ M) →
      ⇑(W1p.gradient u) =ᵐ[μ.restrict Ω] g → ContinuousOn g Ω →
      (∀ x ∈ (Ω : Set E), ‖g x‖ ≤ L) →
      (∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x) ∧
        LipschitzOnWith (C * (L + M)) v Ω := by
  obtain ⟨C, hC⟩ := hLip.exists_holderOnWith_of_norm_fderiv_le hΩ (α := 1) le_rfl
  refine ⟨C, fun {u v g M L} huv hv hvM hgu hg hgL => ?_⟩
  have hW := ((W1p.hasWeakFDerivOn u).congr_ae huv).congr_ae_deriv (hgu.fun_comp (innerSL ℝ))
  have hder : ∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x := fun x hx =>
    hW.hasFDerivAt_of_continuousOn hv ((innerSL ℝ).continuous.comp_continuousOn hg) hx
  exact ⟨hder, holderOnWith_one.1 (hC (fun x hx => (hder x hx).differentiableAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hvM x hx)
    (fun x hx => by rw [(hder x hx).fderiv, innerSL_apply_norm]; exact hgL x hx))⟩

/-- *Lipschitz representatives.* Let {lean}`Ω` be a bounded Lipschitz domain in a finite-dimensional
real inner product space and $`u \in W^{1,p}(\Omega)`. If {lean}`u` agrees almost everywhere on
{lean}`Ω` with a function {lean}`v` that is {lean}`γ`-Hölder on {lean}`Ω`, and $`\nabla u` with a
field {lean}`g` that is {lean}`β`-Hölder on {lean}`Ω`, for some $`\gamma, \beta > 0`, then {lean}`v`
is $`C^1` on {lean}`Ω` with $`\nabla v = g`
({name}`TauCeti.HasWeakFDerivOn.hasFDerivAt_of_continuousOn`). Its derivative is bounded, so
{lean}`v` is Lipschitz on {lean}`Ω`
({name}`TauCeti.W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq`). -/
theorem W1p.contDiffOn_and_hasFDerivAt_and_exists_lipschitzOnWith_of_ae_eq
    (hΩ : Bornology.IsBounded (Ω : Set E))
    (hLip : (Ω : Set E).IsLipschitzDomain E')
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : W1p μ Ω p} {v : E → ℝ} {g : E → E} {γ β Cv Cg : ℝ≥0}
    (hγ : 0 < γ) (hβ : 0 < β) (huv : W1p.value u =ᵐ[μ.restrict Ω] v)
    (hv : HolderOnWith Cv γ v Ω) (hgu : ⇑(W1p.gradient u) =ᵐ[μ.restrict Ω] g)
    (hg : HolderOnWith Cg β g Ω) :
    ContDiffOn ℝ 1 v Ω ∧
      (∀ x ∈ (Ω : Set E), HasFDerivAt v (innerSL ℝ (g x)) x) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K v Ω := by
  have hW := ((W1p.hasWeakFDerivOn u).congr_ae huv).congr_ae_deriv (hgu.fun_comp (innerSL ℝ))
  have hgc := (innerSL ℝ).continuous.comp_continuousOn (hg.continuousOn hβ)
  obtain ⟨M₀, hM₀⟩ := (hv.isBounded_image hΩ).exists_norm_le
  obtain ⟨M₁, hM₁⟩ := (hg.isBounded_image hΩ).exists_norm_le
  obtain ⟨C, hC⟩ := W1p.exists_forall_hasFDerivAt_and_lipschitzOnWith_of_ae_eq (μ := μ) hΩ hLip
    (p := p)
  obtain ⟨hder, hL⟩ := hC (M := M₀.toNNReal) (L := M₁.toNNReal) huv (hv.continuousOn hγ)
    (fun x hx => (hM₀ _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _)) hgu
    (hg.continuousOn hβ)
    (fun x hx => (hM₁ _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _))
  exact ⟨by simpa using hW.contDiffOn_succ (hv.continuousOn hγ) (n := 0) (contDiffOn_zero.2 hgc),
    hder, _, hL⟩


/-- *The gradient of a $`C^{k+1,\alpha}` representative, with constants.* On a bounded Lipschitz
domain {lean}`Ω` in a finite-dimensional real inner product space and for $`0 < \alpha \le 1`, there
is a constant $`C`, depending only on {lean}`Ω` and {lean}`α`, with the following property. If
$`u \in W^{1,p}(\Omega)` agrees almost everywhere on {lean}`Ω` with an element $`\varphi` of
$`C^{k+1,\alpha}(\Omega)`, then $`\nabla u` agrees almost everywhere on {lean}`Ω` with a field that
is bounded by $`\|\varphi\|` and {lean}`α`-Hölder with constant $`C \|\varphi\|` on
$`\operatorname{closure}(\Omega)`. The field is $`\nabla\varphi` on {lean}`Ω`
({name}`TauCeti.W1p.gradient_ae_eq_of_contDiffOn`), whose Hölder bound is
{name}`TauCeti.CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain`, extended to
$`\operatorname{closure}(\Omega)` by continuity. -/
theorem W1p.exists_forall_gradient_ae_eq_and_holderOnWith_closure_of_ae_eq_extend
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hLip : (Ω : Set E).IsLipschitzDomain E')
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ C : ℝ≥0, ∀ {k : ℕ} (φ : CkHolderSpaceOn (k + 1) α Ω ℝ) {u : W1p μ Ω p},
      W1p.value u =ᵐ[μ.restrict Ω] φ.extend →
      ∃ g : E → E, ⇑(W1p.gradient u) =ᵐ[μ.restrict Ω] g ∧
        HolderOnWith (C * ‖φ‖₊) α g (closure (Ω : Set E)) ∧
        ∀ y ∈ closure (Ω : Set E), ‖g y‖ ≤ ‖φ‖ := by
  obtain ⟨C, hC⟩ := CkHolderSpaceOn.exists_holderOnWith_fderiv_of_isLipschitzDomain hLip hΩ hα1
  refine ⟨C, fun {k} φ u hu => ?_⟩
  -- The gradient is the derivative read through the Riesz isometry, extended to `closure Ω`.
  obtain ⟨g, hg, hgK⟩ := ((InnerProductSpace.toDual ℝ E).symm.lipschitzWith.comp_holderOnWith
    (hC φ φ.extend_apply)).exists_eqOn_holderOnWith_closure hα
  rw [one_mul] at hgK
  have hgM : ∀ y ∈ (Ω : Set E), ‖g y‖ ≤ ‖φ‖ := fun y hy => by
    have h1 := φ.norm_iteratedFDeriv_apply_le_norm_iteratedFDeriv φ.extend_apply 1 ⟨y, hy⟩
    simp only [Fin.val_one] at h1
    rw [hg hy, Function.comp_apply, LinearIsometryEquiv.norm_map, ← norm_iteratedFDeriv_one]
    exact h1.trans (φ.norm_iteratedFDeriv_le 1)
  exact ⟨g, (W1p.gradient_ae_eq_of_contDiffOn u
      (φ.contDiffOn_extend.of_le (by exact_mod_cast Nat.le_add_left 1 k)) hu).trans
      (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx => (hg hx).symm), hgK,
    le_on_closure hgM (hgK.continuousOn hα).norm continuousOn_const⟩

end TauCeti
