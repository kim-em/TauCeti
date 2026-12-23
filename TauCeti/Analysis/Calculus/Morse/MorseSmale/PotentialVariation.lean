/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
import TauCeti.Analysis.Calculus.BumpFunction.Path
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# Potential variations make the linearized gradient trajectory equation onto

Let $`f` be a $`C^2` function on a finite-dimensional real inner product space $`E`, and $`\gamma` a
negative gradient trajectory, $`\gamma' = -\nabla f(\gamma)`. Linearizing the trajectory equation at
$`\gamma` gives the trajectory operator $`D_{\gamma} \xi = \xi' + \operatorname{Hess} f(\gamma) \xi`
from $`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)`
({name}`TauCeti.WeakDerivStep.trajectoryOperator`). Changing the potential changes the equation as
well: the derivative of $`(\gamma + \xi)' + \nabla(f + \varepsilon h)(\gamma + \xi) = 0` in the
direction of a potential variation $`h` is the path

$`s \mapsto \nabla h(\gamma(s))`,

so the universal linearization, in the trajectory and the potential together, is
$`(\xi, h) \mapsto D_{\gamma} \xi + \nabla h(\gamma)`. The *potential variations* along $`\gamma` of
class $`C^n` localized in a set $`U` ({forward}`TauCeti.potentialVariations` for γ, n and U) are the
span in $`L^2(\mathbb{R}, E)` of the classes of these paths, for compactly supported $`C^n`
functions $`h` supported in $`U` which vanish on the trajectory. Such an $`h` leaves the values of
the potential along $`\gamma` unchanged, so $`\nabla h` is normal to $`\gamma` at its points.

This file proves that these variations make the universal linearization onto as soon as $`U` is a
neighbourhood of one point $`\gamma s_0` of the trajectory that is not a critical point of $`f`:

* a path orthogonal to the range of $`D_{\gamma}` and to the potential variations vanishes, when
  $`f` is $`C^n` with $`2 \le n` and the gradient is bounded along $`\gamma`
  ({forward (full := TauCeti.eq_zero_of_mem_orthogonal_range_trajectoryOperator_of_mem_orthogonal_potentialVariations)}`eq_zero_of_mem_orthogonal_range_trajectoryOperator_of_mem_orthogonal_potentialVariations`),
  so the range and the variations span $`L^2(\mathbb{R}, E)` whenever the range is closed of finite
  codimension, as for a Fredholm operator
  ({forward}`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top_of_isClosed_of_coFG`);
* along a trajectory between nondegenerate critical points
  ({forward}`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top`), and finitely many
  variations already suffice, given as functions $`h_i`
  ({forward}`IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top`).

The proof goes through the cokernel. A nonzero path $`v` orthogonal to the range of $`D_{\gamma}`
agrees almost everywhere with a solution $`u` of the formal adjoint equation
$`u' = \operatorname{Hess} f(\gamma) u` which vanishes at no time
({name (full := TauCeti.WeakDerivStep.exists_hasDerivAt_ne_zero_of_mem_orthogonal_range_trajectoryOperator)}`WeakDerivStep.exists_hasDerivAt_ne_zero_of_mem_orthogonal_range_trajectoryOperator`).

* *The tangential component.* Since $`\gamma'' = -\operatorname{Hess} f(\gamma) \gamma'` and the
  Hessian is symmetric, the pairing $`\langle u, \nabla f(\gamma) \rangle` is constant
  ({forward}`TauCeti.hasDerivAt_inner_gradient_comp`). As $`u` is square integrable and
  $`\nabla f(\gamma)` is bounded, the constant is $`0`
  ({forward}`TauCeti.inner_gradient_comp_eq_zero_of_memLp`): $`u` is normal to the trajectory
  everywhere.
* *The normal component.* Near the regular point $`\gamma s_0`, the level-hitting time
  $`\tau = \sigma \circ f`, for a local inverse $`\sigma` of $`t \mapsto f(\gamma(t))` near $`s_0`,
  satisfies $`f(\gamma(\tau(x))) = f(x)` and is $`C^n`
  ({name}`IsIntegralCurve.exists_contDiffAt_levelHittingTime`). This is the inverse function theorem
  for $`t \mapsto f(\gamma(t))`, whose derivative $`-\|\nabla f(\gamma(t))\|^2` does not vanish near
  $`s_0`. The function $`g(x) = \langle u(s_0), x - \gamma(\tau(x)) \rangle` vanishes on the
  trajectory near $`\gamma s_0`, and its derivative at $`\gamma s` is
  $`\langle u(s_0), \cdot \rangle` on the vectors normal to $`\nabla f(\gamma s)`. A bump $`\psi` at
  $`\gamma s_0` so small that the trajectory meets it only at times close to $`s_0` makes
  $`h = \psi g` a potential variation whose path pairs with $`u` as
  $`s \mapsto \psi(\gamma(s)) \langle u(s_0), u(s) \rangle`, positive near $`s_0`. So
  $`u (s_0) = 0`, and by uniqueness for linear equations $`u = 0`.

When the range is closed with finite codimension, as a Fredholm range is, the sum of the range and
the variations is closed, and its orthogonal complement is zero.

The metric variations of
{module -checked}`TauCeti.Analysis.Calculus.Morse.MorseSmale.MetricVariation` move the gradient
along $`\gamma` in every direction, including that of the trajectory, so they need no tangential
argument. Potential variations vanishing on $`\gamma` move it only in normal directions, and serve
when the metric is kept fixed and only the function varies; the tangential component of the cokernel
is then excluded by the adjoint identity instead.

## Main definitions

* {forward}`TauCeti.potentialVariations` for γ, n and U: the potential variations of class $`C^n`
  along $`\gamma` localized in $`U`, the smallest submodule containing the paths of these variations
  ({forward}`TauCeti.potentialVariations_le_iff`).

## Main results

* {forward}`TauCeti.inner_gradient_comp_eq_zero_of_memLp`: a square-integrable solution of the
  adjoint equation is normal to the trajectory.
* {forward (full := TauCeti.eq_zero_of_mem_orthogonal_range_trajectoryOperator_of_mem_orthogonal_potentialVariations)}`eq_zero_of_mem_orthogonal_range_trajectoryOperator_of_mem_orthogonal_potentialVariations`:
  a path orthogonal to the range of $`D_{\gamma}` and to the potential variations localized near a
  regular point of $`\gamma` vanishes.
* {forward}`TauCeti.range_trajectoryOperator_sup_potentialVariations_eq_top`: the range of
  $`D_{\gamma}` and the potential variations span $`L^2(\mathbb{R}, E)`.
* {forward}`IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top`: finitely many
  potential variations, given as functions $`h_i`, suffice.

## References

* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* D. Salamon, _Morse theory, the Conley index and Floer homology_, Bull. London Math. Soc. *22*
  (1990), 113--140 (genericity of Morse–Smale data by the Sard–Smale theorem, with the cokernel
  killed by variations and unique continuation for the adjoint equation).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {γ : ℝ → E}

variable (γ) in
/-- The *potential variations* of class $`C^n` along {lean}`γ` localized in {lean}`U`: the span in
$`L^2(\mathbb{R}, E)` of the classes of the paths $`s \mapsto \nabla h(\gamma(s))`, for compactly
supported $`C^n` functions $`h` with support in {lean}`U` which vanish on the trajectory {lean}`γ`.
The path $`s \mapsto \nabla h(\gamma(s))` is the derivative at $`\varepsilon = 0` of the gradient of
$`f + \varepsilon h` along {lean}`γ`, the direction in which varying the potential moves the
gradient trajectory equation at {lean}`γ`. -/
noncomputable def potentialVariations (n : ℕ∞) (U : Set E) :
    Submodule ℝ (Lp E 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))) :=
  Submodule.span ℝ {g | ∃ h : E → ℝ, ContDiff ℝ n h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧
    (∀ s, h (γ s) = 0) ∧
    g =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)] fun s ↦ ∇ h (γ s)}

/-- The class of the path $`s \mapsto \nabla h(\gamma(s))` of a compactly supported $`C^n` function
{lean}`h` supported in {lean}`U` and vanishing on {lean}`γ` is a potential variation. -/
theorem mem_potentialVariations_of_ae_eq {n : ℕ∞} {U : Set E} {h : E → ℝ} (hh : ContDiff ℝ n h)
    (hc : HasCompactSupport h) (hU : tsupport h ⊆ U) (hγ : ∀ s, h (γ s) = 0)
    {g : Lp E 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hg : g =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)] fun s ↦ ∇ h (γ s)) :
    g ∈ potentialVariations γ n U :=
  Submodule.subset_span ⟨h, hh, hc, hU, hγ, hg⟩

/-- A submodule contains the potential variations if and only if it contains the class of the path
$`s \mapsto \nabla h(\gamma(s))` of every compactly supported $`C^n` function $`h` supported in
{lean}`U` and vanishing on {lean}`γ`: the potential variations are the smallest such submodule. -/
theorem potentialVariations_le_iff {n : ℕ∞} {U : Set E}
    {S : Submodule ℝ (Lp E 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)))} :
    potentialVariations γ n U ≤ S ↔ ∀ h : E → ℝ, ContDiff ℝ n h → HasCompactSupport h →
      tsupport h ⊆ U → (∀ s, h (γ s) = 0) →
      ∀ g : Lp E 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)),
        (g =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)] fun s ↦ ∇ h (γ s)) →
        g ∈ S :=
  Submodule.span_le.trans ⟨fun hS h hh hc hU hγ _ hg ↦ hS ⟨h, hh, hc, hU, hγ, hg⟩,
    fun hS _ ⟨h, hh, hc, hU, hγ, hg⟩ ↦ hS h hh hc hU hγ _ hg⟩

/-- Potential variations localized in a smaller set are potential variations localized in a
larger one. -/
theorem potentialVariations_mono {n : ℕ∞} {U V : Set E} (h : U ⊆ V) :
    potentialVariations γ n U ≤ potentialVariations γ n V :=
  Submodule.span_mono fun _ ⟨k, hk, hc, hU, hγ, hg⟩ ↦ ⟨k, hk, hc, hU.trans h, hγ, hg⟩

/-- Potential variations of a higher class are potential variations of a lower class. -/
theorem potentialVariations_anti {m n : ℕ∞} (hmn : m ≤ n) (U : Set E) :
    potentialVariations γ n U ≤ potentialVariations γ m U :=
  Submodule.span_mono fun _ ⟨k, hk, hc, hU, hγ, hg⟩ ↦
    ⟨k, hk.of_le (WithTop.coe_le_coe.2 hmn), hc, hU, hγ, hg⟩

/-! ### Adjoint solutions are normal to the trajectory -/

/-- *The adjoint identity.* Let {lean}`f` be $`C^2`, {lean}`γ` a negative gradient trajectory and
{lean}`u` a solution of the adjoint equation $`u' = \operatorname{Hess} f(\gamma) u` of the
linearized operator. Then $`\langle u, \nabla f(\gamma) \rangle`, the pairing of {lean}`u` with
minus the velocity of {lean}`γ`, has derivative $`0`. -/
theorem hasDerivAt_inner_gradient_comp (hf : ContDiff ℝ 2 f)
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {u : ℝ → E}
    (hu : ∀ s, HasDerivAt u (hessianOperator f (γ s) (u s)) s) (s : ℝ) :
    HasDerivAt (fun t ↦ ⟪u t, ∇ f (γ t)⟫) 0 s := by
  convert (hu s).inner ℝ (hf.contDiffAt.hasDerivAt_gradient_comp (hγ s)) using 1
  have hsym :=
    (hf.contDiffAt (x := γ s)).isSelfAdjoint_hessianOperator.isSymmetric (u s) (∇ f (γ s))
  simp only [ContinuousLinearMap.coe_coe] at hsym
  dsimp only
  rw [map_neg, inner_neg_right, hsym, neg_add_cancel]

/-- *Square-integrable adjoint solutions are normal to the trajectory.* Let {lean}`f` be $`C^2`,
{lean}`γ` a negative gradient trajectory along which $`\nabla f` is bounded, and {lean}`u` a
square-integrable solution of the adjoint equation $`u' = \operatorname{Hess} f(\gamma) u`. Then
{lean}`u s` is orthogonal to $`\nabla f(\gamma s)`, minus the velocity of the trajectory, at every
time {lean}`s`.
-/
theorem inner_gradient_comp_eq_zero_of_memLp (hf : ContDiff ℝ 2 f)
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {u : ℝ → E}
    (hu : ∀ s, HasDerivAt u (hessianOperator f (γ s) (u s)) s) (hu2 : MemLp u 2 volume)
    {C : ℝ} (hC : ∀ s, ‖∇ f (γ s)‖ ≤ C) (s : ℝ) : ⟪u s, ∇ f (γ s)⟫ = 0 := by
  have hd := hasDerivAt_inner_gradient_comp hf hγ hu
  have hconst : (fun t ↦ ⟪u t, ∇ f (γ t)⟫) = fun _ ↦ ⟪u s, ∇ f (γ s)⟫ := funext fun t ↦
    is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t s
  have hmem : MemLp (fun t ↦ ⟪u t, ∇ f (γ t)⟫) 2 volume :=
    hu2.of_le_mul (c := C) (continuous_iff_continuousAt.2 fun t ↦
      (hd t).continuousAt).aestronglyMeasurable (.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)))
  rw [hconst, memLp_const_iff ENNReal.ofNat_ne_top, Real.volume_univ] at hmem
  simpa using hmem

/-! ### A potential variation pairing positively with a normal path -/

/-- *A function vanishing on the trajectory with prescribed normal derivative.* Let {lean}`f` be
$`C^n`, $`n \ne 0`, and {lean}`γ` a negative gradient trajectory with $`\nabla f(\gamma s_0) \ne 0`,
so that {lean}`γ` is $`C^n` as well. For every vector {lean}`w` there is a function $`g`, of class
$`C^n` at the points of an open set $`O \ni \gamma s_0`, which vanishes on the trajectory at times
near {lean}`s₀`, and whose derivative at every point $`\gamma s \in O` is
$`\langle w, \cdot \rangle` on the vectors orthogonal to $`\nabla f(\gamma s)`:
$`g(x) = \langle w, x - \gamma(\sigma(f(x))) \rangle` for the level-hitting time $`\sigma \circ f`
of {name}`IsIntegralCurve.exists_contDiffAt_levelHittingTime`. -/
private theorem exists_contDiffAt_eventually_eq_zero_fderiv_eq_inner {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hn0 : (n : WithTop ℕ∞) ≠ 0)
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {s₀ : ℝ} (hcrit : ∇ f (γ s₀) ≠ 0) (w : E) :
    ∃ O : Set E, IsOpen O ∧ γ s₀ ∈ O ∧ ∃ g : E → ℝ, (∀ x ∈ O, ContDiffAt ℝ n g x) ∧
      (∀ᶠ s in 𝓝 s₀, g (γ s) = 0) ∧
      ∀ s, γ s ∈ O → ∀ v, ⟪v, ∇ f (γ s)⟫ = 0 → fderiv ℝ g (γ s) v = ⟪w, v⟫ := by
  have hγn := hγ.contDiff_neg_gradient hf (Order.one_le_iff_ne_zero.2 (by exact_mod_cast hn0))
  obtain ⟨σ, T, hT, hsT, hσ, -, hσγ⟩ := hγ.exists_contDiffAt_levelHittingTime hf hn0 hcrit
  have hk {x : E} (hx : f x ∈ T) : ContDiffAt ℝ n (fun y ↦ γ (σ (f y))) x :=
    hγn.contDiffAt.comp x ((hσ _ hx).comp x hf.contDiffAt)
  refine ⟨f ⁻¹' T, hT.preimage hf.continuous, hsT, fun x ↦ ⟪w, x - γ (σ (f x))⟫,
    fun x hx ↦ contDiffAt_const.inner ℝ (contDiffAt_id.sub (hk hx)), ?_, fun s hs v hv ↦ ?_⟩
  · filter_upwards [hσγ] with s hs
    rw [hs, sub_self, inner_zero_right]
  -- The derivative of `x ↦ γ (σ (f x))` factors through `fderiv f`, which kills `v`.
  have hfv : fderiv ℝ f (γ s) v = 0 := by rw [← inner_gradient_left, real_inner_comm, hv]
  have hγσ : HasFDerivAt (fun a ↦ γ (σ a)) (fderiv ℝ (fun a ↦ γ (σ a)) (f (γ s))) (f (γ s)) :=
    ((hγn.contDiffAt.comp _ (hσ _ hs)).differentiableAt hn0).hasFDerivAt
  have hg : HasFDerivAt (fun x ↦ ⟪w, x - γ (σ (f x))⟫) ((innerSL ℝ w).comp
      (.id ℝ E - (fderiv ℝ (fun a ↦ γ (σ a)) (f (γ s))).comp (fderiv ℝ f (γ s)))) (γ s) :=
    (innerSL ℝ w).hasFDerivAt.comp _
      ((hasFDerivAt_id _).sub (hγσ.comp _ (hf.differentiable hn0 _).hasFDerivAt))
  simp [hg.fderiv, hfv]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Near a point {lean}`γ s₀` of a negative gradient trajectory which is not a critical point of a
$`C^n` function {lean}`f`, $`2 \le n`, a continuous path {lean}`u` with {lean}`u s₀ ≠ 0` which is
normal to the trajectory pairs positively with the path of some potential variation localized in a
given neighbourhood of {lean}`γ s₀`. The variation is $`h = \psi g`, for the function $`g` of
{name}`TauCeti.exists_contDiffAt_eventually_eq_zero_fderiv_eq_inner` with $`w = u s_0`, and a bump
$`\psi` at {lean}`γ s₀` so small that the trajectory only meets it at times where $`g` vanishes on
{lean}`γ` and $`\langle u(s_0), u(s) \rangle > 0`. -/
private theorem exists_potentialVariation_integral_inner_pos {n : ℕ∞} (hf : ContDiff ℝ n f)
    (hn : 2 ≤ n) (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {U : Set E} {s₀ : ℝ}
    (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) {u : ℝ → E} (huc : Continuous u)
    (hu0 : u s₀ ≠ 0) (hnormal : ∀ s, ⟪u s, ∇ f (γ s)⟫ = 0) :
    ∃ h : E → ℝ, ContDiff ℝ n h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧ (∀ s, h (γ s) = 0) ∧
      HasCompactSupport (fun s ↦ ∇ h (γ s)) ∧ 0 < ∫ s, ⟪∇ h (γ s), u s⟫ := by
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_two.trans_le hn).ne'
  obtain ⟨O, hO, hx₀, g, hgO, hg0, hgd⟩ :=
    exists_contDiffAt_eventually_eq_zero_fderiv_eq_inner hf hn0 hγ hcrit (u s₀)
  -- A bump `ψ` at `γ s₀` inside `U ∩ O`, met by `γ` only at times in a unit interval around `s₀`
  -- where `g` vanishes on `γ`.
  have hvisit := hγ.comap_nhds_le_nhds (fun t ↦ hf.differentiable hn0 _) hcrit
  obtain ⟨V, hV, hVs⟩ := mem_comap.1 (hvisit (inter_mem hg0 (Metric.ball_mem_nhds s₀ one_pos)))
  obtain ⟨ψ, hψ, hψc, hψU, -, hpos⟩ := exists_contDiff_tsupport_subset_integral_comp_mul_pos
    hγ.continuous hvisit (inter_mem (inter_mem hU (hO.mem_nhds hx₀)) hV)
    (continuous_const.inner huc) (real_inner_self_pos.2 hu0)
  have hψO {x : E} (hx : x ∈ tsupport ψ) : x ∈ O := (hψU hx).1.2
  have hψs {s : ℝ} (hs : γ s ∈ tsupport ψ) : g (γ s) = 0 ∧ s ∈ Metric.ball s₀ 1 := hVs (hψU hs).2
  have hh0 {x : E} (hx : x ∉ tsupport ψ) : x ∉ tsupport fun y ↦ ψ y * g y :=
    fun h ↦ hx (tsupport_mul_subset_left h)
  refine ⟨fun x ↦ ψ x * g x, ?_, hψc.mul_right, tsupport_mul_subset_left.trans
    fun x hx ↦ (hψU hx).1.1, fun s ↦ ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using ContDiffOn.contDiff_smul_of_tsupport_subset
      (fun x hx ↦ (hgO x hx).contDiffWithinAt) hO
      (hψ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn fun x hx ↦ hψO hx
  · by_cases hs : γ s ∈ tsupport ψ
    · simp [(hψs hs).1]
    · simp [image_eq_zero_of_notMem_tsupport hs]
  · -- The path of `h` vanishes outside the closed unit ball around `s₀`.
    refine HasCompactSupport.intro (isCompact_closedBall s₀ 1) fun s hs ↦ ?_
    have hs' : γ s ∉ tsupport ψ := fun h ↦ hs (Metric.ball_subset_closedBall (hψs h).2)
    simp [gradient, fderiv_of_notMem_tsupport ℝ (hh0 hs')]
  · -- The path of `h` pairs with `u` as `s ↦ ψ (γ s) ⟪u s₀, u s⟫`.
    refine hpos.trans_eq (integral_congr_ae (.of_forall fun s ↦ ?_))
    dsimp only
    rw [inner_gradient_left]
    by_cases hs : γ s ∈ tsupport ψ
    · rw [fderiv_fun_mul ((hψ.differentiable (by simp)) _)
        ((hgO _ (hψO hs)).differentiableAt hn0)]
      simp [hgd s (hψO hs) (u s) (hnormal s), (hψs hs).1]
    · rw [fderiv_of_notMem_tsupport ℝ (hh0 hs), image_eq_zero_of_notMem_tsupport hs,
        zero_apply, zero_mul]

/-! ### The cokernel is detected by potential variations -/

/-- *Paths orthogonal to the range and to the potential variations vanish.* Let {lean}`f` be $`C^n`
with $`2 \le n`, and {lean}`γ` a negative gradient trajectory along which $`\nabla f` is bounded,
and let {lean}`U` be a neighbourhood of a point {lean}`γ s₀` of the trajectory which is not a
critical point of {lean}`f`. A path $`v \in L^2(\mathbb{R}, E)` orthogonal to the range of the
linearized operator $`\xi \mapsto \xi' + \operatorname{Hess} f(\gamma) \xi` and to the potential
variations of class $`C^n` localized in {lean}`U` vanishes. -/
theorem eq_zero_of_mem_orthogonal_range_trajectoryOperator_of_mem_orthogonal_potentialVariations
    {n : ℕ∞} (hf : ContDiff ℝ n f) (hn : 2 ≤ n) (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    {C : ℝ} (hC : ∀ s, ‖∇ f (γ s)‖ ≤ C)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (γ s))
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0)
    {v : Lp E 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hv : v ∈ (WeakDerivStep.trajectoryOperator (p := 2) AL).rangeᗮ)
    (hvar : v ∈ (potentialVariations γ n U)ᗮ) : v = 0 := by
  have hvol : volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = volume := by simp
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 hn)
  have hA : Continuous fun s ↦ hessianOperator f (γ s) :=
    (hf2.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.comp hγ.continuous
  by_contra hv0
  -- `v` is a nowhere vanishing solution of the adjoint equation `u' = Hess f(γ) u`, the Hessian
  -- being symmetric.
  obtain ⟨u, hu, hvu, hu0⟩ :=
    WeakDerivStep.exists_hasDerivAt_ne_zero_of_mem_orthogonal_range_trajectoryOperator hA
      (fun _ ↦ hf2.contDiffAt.isSelfAdjoint_hessianOperator) hAL hv hv0
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s ↦ (hu s).continuousAt
  -- It is square integrable, hence normal to the trajectory.
  have hu2 : MemLp u 2 volume := hvol ▸ (Lp.memLp v).ae_eq hvu
  have hnormal := inner_gradient_comp_eq_zero_of_memLp hf2 hγ hu hu2 hC
  obtain ⟨h, hh, hhc, hhU, hhγ, hpath_supp, hpos⟩ :=
    exists_potentialVariation_integral_inner_pos hf hn hγ hU hcrit huc (hu0 s₀) hnormal
  -- The path of `h` lies in `L²(ℝ, E)`, as a potential variation localized in `U`.
  have hmem : MemLp (fun s ↦ ∇ h (γ s)) 2
      (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) := by
    rw [hvol]
    exact ((hh.continuous_gradient (by exact_mod_cast (zero_lt_two.trans_le hn).ne')).comp
      hγ.continuous).memLp_of_hasCompactSupport hpath_supp
  have hint : ∫ s, ⟪∇ h (γ s), u s⟫ = ⟪hmem.toLp _, v⟫ := by
    simp only [L2.toLp_inner_of_ae_eq hmem hvu, hvol]
  exact hpos.ne' (hint.trans ((Submodule.mem_orthogonal _ _).1 hvar _
    (mem_potentialVariations_of_ae_eq hh hhc hhU hhγ hmem.coeFn_toLp)))

/-! ### Surjectivity of the universal linearization -/

/-- *Localized potential variations make a linearized operator with closed range of finite
codimension onto.* Let {lean}`f` be $`C^n` with $`2 \le n`, {lean}`γ` a negative gradient trajectory
along which $`\nabla f` is bounded, and {lean}`U` a neighbourhood of a point {lean}`γ s₀` of the
trajectory which is not a critical point of {lean}`f`. If the linearized operator
$`\xi \mapsto \xi' + \operatorname{Hess} f(\gamma) \xi` from $`W^{1,2}(\mathbb{R}, E)` to
$`L^2(\mathbb{R}, E)` has closed range of finite codimension, as a Fredholm operator does, then its
range and the potential variations of class $`C^n` localized in {lean}`U` together span
$`L^2(\mathbb{R}, E)`. -/
theorem range_trajectoryOperator_sup_potentialVariations_eq_top_of_isClosed_of_coFG
    {n : ℕ∞} (hf : ContDiff ℝ n f) (hn : 2 ≤ n) (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    {C : ℝ} (hC : ∀ s, ‖∇ f (γ s)‖ ≤ C)
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (γ s))
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0)
    (hDc : IsClosed ((WeakDerivStep.trajectoryOperator (p := 2) AL).range :
      Set (Lp E 2 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)))))
    (hDf : (WeakDerivStep.trajectoryOperator (p := 2) AL).range.CoFG) :
    (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ potentialVariations γ n U = ⊤ :=
  Submodule.sup_eq_top_of_isClosed_of_coFG hDc hDf fun _ ↦
    eq_zero_of_mem_orthogonal_range_trajectoryOperator_of_mem_orthogonal_potentialVariations
      hf hn hγ hC hAL hU hcrit

/-- *Localized potential variations make the linearized operator onto.* Let {lean}`f` be a $`C^n`
function, $`2 \le n`, on a finite-dimensional real inner product space and {lean}`γ` a negative
gradient trajectory from a nondegenerate critical point {lean}`p` at $`-\infty` to a nondegenerate
critical point {lean}`q` at $`+\infty`. If {lean}`U` is a neighbourhood of a point {lean}`γ s₀` of
the trajectory which is not a critical point of {lean}`f`, the range of the linearized operator
$`\xi \mapsto \xi' + \operatorname{Hess} f(\gamma) \xi` from $`W^{1,2}(\mathbb{R}, E)` to
$`L^2(\mathbb{R}, E)` and the potential variations of class $`C^n` localized in {lean}`U` together
span $`L^2(\mathbb{R}, E)`. In other words, the universal linearization
$`(\xi, h) \mapsto D_{\gamma} \xi + \nabla h(\gamma)` of the trajectory equation, in the trajectory
and the potential, is onto, already for variations $`h` vanishing on {lean}`γ`. -/
theorem range_trajectoryOperator_sup_potentialVariations_eq_top
    {n : ℕ∞} (hf : ContDiff ℝ n f) (hn : 2 ≤ n) (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x))
    {p q : E} (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator f (γ s))
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ potentialVariations γ n U = ⊤ := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 hn)
  have hD := hγ.isFredholm_trajectoryOperator_hessianOperator hf2 hp hq hbot htop hAL
  -- Along a trajectory with limits at both ends, the gradient is bounded.
  have hg := hf2.continuous_gradient (by norm_num)
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendsto (hg.comp hγ.continuous)
    ((hg.tendsto p).comp hbot) ((hg.tendsto q).comp htop)
  exact range_trajectoryOperator_sup_potentialVariations_eq_top_of_isClosed_of_coFG hf hn hγ hC
    hAL hU hcrit hD.isClosed_range hD.finite_coker

open TopologicalSpace in
/-- *Finitely many potential variations, given as functions, make the linearized operator onto.* Let
{lean}`f` be a $`C^n` function, $`2 \le n`, on a finite-dimensional real inner product space and
{lean}`γ` a negative gradient trajectory from a nondegenerate critical point {lean}`p` at $`-\infty`
to a nondegenerate critical point {lean}`q` at $`+\infty`. If {lean}`U` is a neighbourhood of a
point {lean}`γ s₀` that is not a critical point of {lean}`f`, there are finitely many compactly
supported $`C^n` functions $`h_i` supported in {lean}`U` and vanishing on {lean}`γ` such that the
range of the linearized operator $`\xi \mapsto \xi' + \operatorname{Hess} f(\gamma) \xi` and the
classes $`g_i` of the paths $`\nabla h_i(\gamma)` together span $`L^2(\mathbb{R}, E)`: the cokernel
of the linearized operator is finite-dimensional, so finitely many generators of the potential
variations ({name}`TauCeti.potentialVariations`) suffice. -/
theorem _root_.IsIntegralCurve.exists_range_trajectoryOperator_sup_span_gradient_eq_top
    (hγ : IsIntegralCurve γ (fun _ x ↦ -∇ f x)) {n : ℕ∞} (hf : ContDiff ℝ n f) (hn : 2 ≤ n)
    {p q : E} (hp : IsNondegenerateCriticalPoint f p) (hq : IsNondegenerateCriticalPoint f q)
    (hbot : Tendsto γ atBot (𝓝 p)) (htop : Tendsto γ atTop (𝓝 q))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ hessianOperator f (γ s))
    {U : Set E} {s₀ : ℝ} (hU : U ∈ 𝓝 (γ s₀)) (hcrit : ∇ f (γ s₀) ≠ 0) :
    ∃ (N : ℕ) (h : Fin N → E → ℝ) (g : Fin N → Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))),
      (∀ i, ContDiff ℝ n (h i) ∧ HasCompactSupport (h i) ∧ tsupport (h i) ⊆ U ∧
        (∀ s, h i (γ s) = 0) ∧
        g i =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ ∇ (h i) (γ s)) ∧
      (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ (range g) = ⊤ := by
  classical
  -- The generating paths of the potential variations, with their functions.
  set G : Set (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))) :=
    {g | ∃ h : E → ℝ, ContDiff ℝ n h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧
      (∀ s, h (γ s) = 0) ∧ g =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ ∇ h (γ s)}
  have hG : (WeakDerivStep.trajectoryOperator (p := 2) AL).range ⊔ Submodule.span ℝ G = ⊤ :=
    range_trajectoryOperator_sup_potentialVariations_eq_top hf hn hγ hp hq hbot htop hAL hU hcrit
  -- The cokernel of the Fredholm operator `D_γ` is finite-dimensional.
  have := (hγ.isFredholm_trajectoryOperator_hessianOperator (hf.of_le (WithTop.coe_le_coe.2 hn)) hp
    hq hbot htop hAL).finite_coker
  obtain ⟨N, g, hgG, hspan⟩ := Submodule.exists_fin_sup_span_range_eq_top hG
  choose H hH using hgG
  exact ⟨N, H, g, hH, hspan⟩

end FiniteDimensional

end TauCeti
