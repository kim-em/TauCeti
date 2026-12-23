/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.ChangeOfVariables
public import TauCeti.Analysis.PDE.Regularity.Hessian.ContinuousCoefficient.Regularity
public import TauCeti.Analysis.PDE.Regularity.Hessian.CurvedBoundary
public import TauCeti.Analysis.PDE.Regularity.Hessian.HalfSpace.Regularity
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables.Bounds
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Wkp.Embedding
import TauCeti.Analysis.Sobolev.Wkp.Chain
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import scripts.DocRoles

set_option doc.verso true

/-!
# $`W^{2,q}` regularity up to a $`C^{1,1}` boundary for continuous principal coefficients

Let $`E` be a finite-dimensional real inner product space, $`1 < p, q < \infty`, and let
$`\Omega \subseteq \mathbb{R} \times E` be open. This file proves Gilbarg–Trudinger's Lemma 9.16 up
to a curved boundary: a strong solution $`u \in W^{2,p}(\Omega)` of

$`\operatorname{tr}(A D^2u) = f` in $`\Omega`, $`u = 0` on $`\partial\Omega`,

whose principal coefficient $`A` is continuous up to the boundary and elliptic there, and with
$`f \in L^q(\Omega)`, lies in $`W^{2,q}`. The boundary is of class $`C^{1,1}`, as in
Gilbarg–Trudinger:

* {forward (full := TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv)}`exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv`
  (in the TauCeti namespace): near every point $`x_0` of an open set $`U` on which a change of
  variables of class $`C^{1,1}`, of order one with Lipschitz derivative, straightens $`\Omega` to a
  half-space, for solutions vanishing on $`\partial\Omega \cap U`; it is the curved counterpart of
  the statement near a flat boundary portion
  ({name}`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_normalHalfSpace`);
* {forward}`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_isChangeOfVariables`:
  the same for a change of variables of order two, whose derivative is Lipschitz on compact subsets
  of its domain;
* {forward}`TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_locallyLipschitz_fderiv_graph`:
  near a boundary point at which, in rigid coordinates, $`\partial\Omega` is the graph of a
  differentiable function with locally Lipschitz derivative;
* {forward (full := TauCeti.exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_locallyLipschitz_fderiv_graph)}`exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_locallyLipschitz_fderiv_graph`
  (in the TauCeti namespace): on a bounded open set with $`C^{1,1}` boundary,
  $`u \in W^{2,q}(\Omega)` for every $`u \in W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)` solving
  $`\operatorname{tr}(A D^2u) + \langle b, \nabla u\rangle + c u = f` with bounded measurable $`b`
  and $`c`.

A height function of class $`C^2` has a locally Lipschitz derivative, so domains with $`C^2`
boundary are covered.

The exponents $`p` and $`q` are unrelated: the statements improve integrability when $`q > p`. The
local statements also assume that $`u` and $`\nabla u` lie in $`L^q(\Omega)`, as do the interior and
flat statements. The global statement does not: on a bounded domain the integrability of $`u` and
$`\nabla u` is recovered from the equation by the Sobolev embedding. It is the regularity input of
the solvability of the Dirichlet problem in $`W^{2,p}(\Omega) \cap W^{1,p}_0(\Omega)`
(Gilbarg–Trudinger, Theorem 9.15), whose a priori estimate is
{name}`TauCeti.exists_norm_iteratedGradient_le_of_continuousWithinAt_of_locallyLipschitz_fderiv_graph`.

## The argument

* *Flattening.* Let $`\Phi` map the part of $`U'` in the half-space
  $`H = \{a < \operatorname{fst}(x)\}` onto $`\Omega \cap U`, with inverse $`\Psi`, both of class
  $`C^{1,1}`. Then $`v = u \circ \Phi \in W^{2,p}(H \cap U')`
  ({name}`TauCeti.Wkp.compOfLipschitzFDerivL`) solves
  $`\operatorname{tr}(A' D^2v) + \langle b', \nabla v\rangle = f \circ \Phi`
  ({name}`TauCeti.ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_restrictL_eq`) with
  $`A' = D\Psi \circ A \circ D\Psi^\dagger` evaluated at $`\Phi`, which is continuous and elliptic
  at $`\Psi x_0`, and a drift $`b'` involving $`A`, $`D\Psi` and the almost everywhere defined
  $`D^2\Phi`, which is bounded once the chart is restricted to where $`A` is bounded. Zero boundary
  values carry over
  ({name}`TauCeti.Wkp.IsChangeOfVariables.exists_w1p0_value_ae_eq_mul_value_of_ae_eq`).
* *The flat statement.* Since $`v` and $`\nabla v` lie in $`L^q`, so does
  $`f \circ \Phi - \langle b', \nabla v\rangle`, and the statement near a flat boundary portion
  places $`v` in $`W^{2,q}` on a ball about $`\Psi x_0`.
* *Back to $`\Omega`.* Precomposition with $`\Psi` takes that element back to $`W^{2,q}` of
  $`\Omega` near $`x_0`, with value $`v \circ \Psi = u`.
* *Charts of order two and graphs.* The derivatives of a change of variables of order two are
  $`C^1`, hence Lipschitz on compact sets, so restricting the chart to a neighbourhood of $`x_0`
  with compact closure in $`U` gives a chart of class $`C^{1,1}`. A boundary graph of class
  $`C^{1,1}` is flattened by such charts
  ({name}`TauCeti.exists_isChangeOfVariables_normalHalfSpace_of_locallyLipschitz_fderiv`).
* *Gluing.* Interior points are covered by the interior statement
  ({name}`TauCeti.exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn`), and
  the local pieces near the points of the compact closure of $`\Omega` glue
  ({name}`TauCeti.Wkp.exists_value_ae_eq_of_isCompact`). This gives the global statement when $`u`
  and $`\nabla u` lie in $`L^q(\Omega)`.
* *Bootstrap.* A bounded domain with $`C^1` boundary is a Lipschitz domain, on which
  $`W^{2,r_0}(\Omega)` embeds into $`W^{1,r}(\Omega)` for $`1/r_0 - 1/n \le 1/r \le 1/r_0`,
  $`n = \dim (\mathbb{R} \times E)` ({name}`TauCeti.Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain`).
  So $`u \in W^{2,r_0}(\Omega)` puts $`u` and $`\nabla u` in $`L^r(\Omega)`, and then
  $`u \in W^{2,r}(\Omega)` whenever $`r \le q`. Starting from $`r_0 = p`, at most $`n` steps, each
  lowering the reciprocal exponent by at most $`1/n`, reach $`r = q`.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Section 6.2 (straightening the boundary) and Lemma 9.16.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric InnerProductSpace Filter
open scoped ENNReal NNReal Gradient ContDiff Topology

namespace TauCeti

open Wkp

section Transport

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] {Omega U Ω' : Opens F} {Φ Ψ : F → F} {L L' c c' : ℝ}
  {M M' : ℝ≥0}

omit [Fact (1 ≤ q)] in
/-- The restriction to $`\Omega \cap U` of
{name}`TauCeti.Wkp.IsChangeOfVariables.memLp_value_compOfLipschitzFDerivL` and
{name}`TauCeti.Wkp.IsChangeOfVariables.memLp_gradient_firstOrder_compOfLipschitzFDerivL`: if the
value and the weak gradient of $`u \in W^{2,p}(\Omega)` lie in $`L^q(\Omega)`, so do those of
$`u \circ \Phi` on {lean}`Ω'`, for a change of variables {lean}`Φ` of class $`C^{1,1}` from
{lean}`Ω'` into $`\Omega \cap U`. -/
private theorem memLp_value_compOfLipschitzFDerivL_restrictL_and_memLp_gradient
    (hΦ : IsChangeOfVariables 1 Ω' (Omega ⊓ U) Φ L c) (hM : LipschitzOnWith M (fderiv ℝ Φ) Ω')
    (hp : p ≠ ⊤) (u : Wkp mu Omega p 2)
    (huq : MemLp (value 2 u) q (mu.restrict (Omega : Set F)))
    (hgq : MemLp (iteratedGradient 0 (lowerOrder 1 u)) q (mu.restrict (Omega : Set F))) :
    MemLp (value 2 (compOfLipschitzFDerivL hΦ hM hp (restrictL inf_le_left 2 u))) q
        (mu.restrict (Ω' : Set F)) ∧
      MemLp (iteratedGradient 0
          (lowerOrder 1 (compOfLipschitzFDerivL hΦ hM hp (restrictL inf_le_left 2 u)))) q
        (mu.restrict (Ω' : Set F)) := by
  have hD := Measure.restrict_mono (μ := mu)
    (show ((Omega ⊓ U : Opens F) : Set F) ⊆ Omega from fun y hy => hy.1) le_rfl
  refine ⟨hΦ.memLp_value_compOfLipschitzFDerivL hM hp _ ((huq.mono_measure hD).ae_eq
    (value_restrictL_ae inf_le_left 2 u).symm), ?_⟩
  rw [← gradient_firstOrder_one]
  refine hΦ.memLp_gradient_firstOrder_compOfLipschitzFDerivL hM hp _ ?_
  rw [gradient_firstOrder_one, lowerOrder_restrictL]
  exact (hgq.mono_measure hD).ae_eq (iteratedGradient_restrictL_ae inf_le_left 0 _).symm

/-- *Regularity back along a straightening chart.* Let {lean}`Ψ` be a change of variables of class
$`C^{1,1}` from $`\Omega \cap U` into {lean}`Ω'`, continuous on {lean}`U` and a right inverse of
{lean}`Φ` on $`\Omega \cap U`, and let $`x_0 \in U`. If some
$`w \in W^{2,q}(\Omega' \cap B(\Psi x_0, \rho))` has value $`u \circ \Phi` there, then {lean}`u`
lies in $`W^{2,q}(\Omega \cap B(x_0, \rho_1))` for a ball $`B(x_0, \rho_1) \subseteq U`, with its
value and weak Hessian. -/
private theorem exists_wkp_value_ae_eq_of_value_ae_eq_comp
    (hΨ : IsChangeOfVariables 1 (Omega ⊓ U) Ω' Ψ L' c')
    (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) (Omega ⊓ U : Opens F)) (hΨc : ContinuousOn Ψ U)
    (hΦΨ : RightInvOn Ψ Φ (Omega ⊓ U : Opens F)) (hq : q ≠ ⊤) {x₀ : F} (hx₀ : x₀ ∈ U) {ρ : ℝ}
    (hρ : 0 < ρ) (u : Wkp mu Omega p 2) (w : Wkp mu (Ω' ⊓ ⟨ball (Ψ x₀) ρ, isOpen_ball⟩) q 2)
    (hw : (value 2 w : F → ℝ) =ᵐ[mu.restrict
        ((Ω' ⊓ ⟨ball (Ψ x₀) ρ, isOpen_ball⟩ : Opens F) : Set F)] fun x => value 2 u (Φ x)) :
    ∃ ρ₁ > 0, ball x₀ ρ₁ ⊆ U ∧
      ∃ v : Wkp mu (Omega ⊓ ⟨ball x₀ ρ₁, isOpen_ball⟩) q 2,
        (value 2 v : F → ℝ) =ᵐ[mu.restrict
            ((Omega ⊓ ⟨ball x₀ ρ₁, isOpen_ball⟩ : Opens F) : Set F)] value 2 u ∧
        (iteratedGradient 1 v : F → IteratedGradient F 1) =ᵐ[mu.restrict
            ((Omega ⊓ ⟨ball x₀ ρ₁, isOpen_ball⟩ : Opens F) : Set F)] iteratedGradient 1 u := by
  -- A ball about `x₀` inside `U` that `Ψ` maps into `B(Ψ x₀, ρ)`.
  obtain ⟨ρ₁, hρ₁, hρ₁U⟩ := Metric.isOpen_iff.1 (hΨc.isOpen_inter_preimage U.isOpen isOpen_ball)
    x₀ ⟨hx₀, mem_ball_self hρ⟩
  set B : Opens F := Omega ⊓ ⟨ball x₀ ρ₁, isOpen_ball⟩
  have hBΩ : B ≤ Omega := inf_le_left
  have hBD : B ≤ Omega ⊓ U := fun y hy => ⟨hy.1, (hρ₁U hy.2).1⟩
  have hΨB : IsChangeOfVariables 1 B (Ω' ⊓ ⟨ball (Ψ x₀) ρ, isOpen_ball⟩) Ψ L' c' :=
    hΨ.mono_set hBD fun y hy => ⟨hΨ.mapsTo (hBD hy), (hρ₁U hy.2).2⟩
  have hΨMB : LipschitzOnWith M' (fderiv ℝ Ψ) B := hΨM.mono fun y hy => hBD hy
  -- On `B`, the value of `w ∘ Ψ` is `u ∘ Φ ∘ Ψ = u`.
  have hval : (value 2 (compOfLipschitzFDerivL hΨB hΨMB hq w) : F → ℝ)
      =ᵐ[mu.restrict (B : Set F)] value 2 u := by
    filter_upwards [value_compOfLipschitzFDerivL_ae hΨB hΨMB hq w, hΨB.ae_comp hw,
      ae_restrict_mem B.isOpen.measurableSet] with y h1 h2 hy
    rw [h1, h2, hΦΨ (hBD hy)]
  exact ⟨ρ₁, hρ₁, fun y hy => (hρ₁U hy).1, compOfLipschitzFDerivL hΨB hΨMB hq w, hval,
    (iteratedGradient_ae_eq_of_value_ae_eq 1 (hval.trans (value_restrictL_ae hBΩ 2 u).symm)).trans
      (iteratedGradient_restrictL_ae hBΩ 1 u)⟩

omit [MeasurableSpace F] [BorelSpace F] in
/-- *The pulled-back principal coefficient at {lean}`Ψ x₀`.* Let {lean}`Φ` and {lean}`Ψ` be mutually
inverse changes of variables of order one between {lean}`U'` and {lean}`U`, with {lean}`Φ` mapping
{lean}`s` into $`\Omega`, and let $`x_0 \in U`. If {lean}`A` is continuous within $`\Omega` at
{lean}`x₀`, and elliptic there when {lean}`x₀` lies in the closure of $`\Omega`, then
{lean}`TauCeti.PDE.nondivPullbackPrincipal Φ Ψ A` is continuous within {lean}`s` at {lean}`Ψ x₀`,
and elliptic there when {lean}`Ψ x₀` lies in the closure of {lean}`s`. -/
private theorem continuousWithinAt_nondivPullbackPrincipal_and_elliptic {U' : Opens F}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΨ : IsChangeOfVariables 1 U U' Ψ L' c')
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U) {s : Set F} (hs : MapsTo Φ s Omega)
    {A : F → F →L[ℝ] F} {x₀ : F} (hx₀ : x₀ ∈ U) (hcont : ContinuousWithinAt A Omega x₀)
    (hell : x₀ ∈ closure (Omega : Set F) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x₀ ξ, ξ⟫_ℝ) :
    ContinuousWithinAt (PDE.nondivPullbackPrincipal Φ Ψ A) s (Ψ x₀) ∧
      (Ψ x₀ ∈ closure s → ∃ lam : ℝ, 0 < lam ∧
        ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪PDE.nondivPullbackPrincipal Φ Ψ A (Ψ x₀) ξ, ξ⟫_ℝ) := by
  have hx₀' : Ψ x₀ ∈ U' := hΨ.mapsTo hx₀
  have hΦx₀ : Φ (Ψ x₀) = x₀ := hΦΨ hx₀
  have hΦc : ContinuousAt Φ (Ψ x₀) :=
    hΦ.differentiableOn.continuousOn.continuousAt (U'.isOpen.mem_nhds hx₀')
  refine ⟨PDE.continuousWithinAt_nondivPullbackPrincipal hΨ hΦc hs (by rwa [hΦx₀])
    (by rwa [hΦx₀]), fun hcl => ?_⟩
  -- `x₀ = Φ (Ψ x₀)` lies in the closure of `Φ '' s ⊆ Ω`.
  have hcl' := hΦc.continuousWithinAt.mem_closure_image hcl
  rw [hΦx₀] at hcl'
  obtain ⟨lam, hlam, hA₀⟩ := hell (closure_mono hs.image_subset hcl')
  obtain ⟨hpos, hbound⟩ := PDE.nondivPullbackPrincipal_elliptic hΦ hΨ hΨΦ hΦΨ hx₀' hlam
    (by rwa [hΦx₀])
  exact ⟨_, hpos, hbound⟩

omit [Fact (1 ≤ q)] in
/-- *Moving bounded lower-order terms to the right side.* If {lean}`f`, the value of
$`u \in W^{2,p}(\Omega)` and its weak gradient lie in $`L^q(\Omega)`, and {lean}`b` and $`c` are
measurable with $`\|b\| \le \beta` and $`|c| \le \gamma` almost everywhere, then
$`f - \langle b, \nabla u\rangle - c u` lies in $`L^q(\Omega)`. -/
private theorem memLp_sub_inner_sub_mul {b : F → F} {β : ℝ}
    (hb : AEStronglyMeasurable b (mu.restrict (Omega : Set F)))
    (hbβ : ∀ᵐ x ∂mu.restrict (Omega : Set F), ‖b x‖ ≤ β) {c₀ : F → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c₀ (mu.restrict (Omega : Set F)))
    (hcγ : ∀ᵐ x ∂mu.restrict (Omega : Set F), |c₀ x| ≤ γ) (u : Wkp mu Omega p 2) {f : F → ℝ}
    (hf : MemLp f q (mu.restrict (Omega : Set F)))
    (huq : MemLp (value 2 u) q (mu.restrict (Omega : Set F)))
    (hgq : MemLp (iteratedGradient 0 (lowerOrder 1 u)) q (mu.restrict (Omega : Set F))) :
    MemLp (fun x => f x - ⟪b x, iteratedGradient 0 (lowerOrder 1 u) x⟫_ℝ - c₀ x * value 2 u x) q
      (mu.restrict (Omega : Set F)) := by
  refine (hf.sub (hgq.of_le_mul (c := β) (hb.inner (Lp.aestronglyMeasurable _)) ?_)).sub
    (huq.of_le_mul (c := γ) (hc.mul (Lp.aestronglyMeasurable _)) ?_)
  · filter_upwards [hbβ] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  · filter_upwards [hcγ] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

omit [Fact (1 ≤ q)] in
/-- *The pulled-back equation.* Under the hypotheses of
{forward}`TauCeti.exists_wkp_value_ae_eq_of_norm_le`, with {lean}`A` bounded by {lean}`Λ` on
$`\Omega \cap U`, the function $`v = u \circ \Phi` on the flat side $`\Omega' = H \cap U'` solves
$`tr (A' D^2v) = g` almost everywhere on $`\Omega'`, for $`A'` =
{lean}`TauCeti.PDE.nondivPullbackPrincipal Φ Ψ A` and some $`g \in L^q(\Omega')`. -/
private theorem exists_memLp_and_ae_traceCLM_comp_eq (hp_top : p ≠ ⊤) (a : ℝ)
    {Omega U U' : Opens (WithLp 2 (ℝ × E))} {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {L L' c c' : ℝ} {M : ℝ≥0} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (hΦ' : IsChangeOfVariables 1 (normalHalfSpace (E := E) a ⊓ U') (Omega ⊓ U) Φ L c)
    (hΦM' : LipschitzOnWith M (fderiv ℝ Φ) (normalHalfSpace (E := E) a ⊓ U' : Opens _))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hAΦ : AEStronglyMeasurable (fun x => A (Φ x))
      (volume.restrict (normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E))))) {Λ : ℝ}
    (hAΛ : ∀ y ∈ (Omega : Set (WithLp 2 (ℝ × E))) ∩ U, ‖A y‖ ≤ Λ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f x) :
    ∃ g : WithLp 2 (ℝ × E) → ℝ, MemLp g q (volume.restrict
        (normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E)))) ∧
      ∀ᵐ x ∂volume.restrict (normalHalfSpace (E := E) a ⊓ U' : Opens (WithLp 2 (ℝ × E))),
        traceCLM ℝ (WithLp 2 (ℝ × E))
          (PDE.nondivPullbackPrincipal Φ Ψ A x ∘L
            Wkp.iteratedGradient 1
              (compOfLipschitzFDerivL hΦ' hΦM' hp_top (restrictL inf_le_left 2 u)) x) = g x := by
  set Ω' : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) a ⊓ U'
  have hΩ'm : MeasurableSet (Ω' : Set (WithLp 2 (ℝ × E))) := Ω'.isOpen.measurableSet
  have hΦmaps := hΦ'.mapsTo
  have hΦU : MapsTo Φ Ω' U := fun x hx => (hΦmaps hx).2
  have hΦcΩ' : ContinuousOn Φ Ω' := hΦ'.differentiableOn.continuousOn
  set e := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  set v := compOfLipschitzFDerivL hΦ' hΦM' hp_top (restrictL inf_le_left 2 u)
  -- `DΨ(Φ x)` is a right inverse of `DΦ(x)`, by the chain rule for `Φ ∘ Ψ = id` at `Φ x`.
  have hN : ∀ x ∈ (Ω' : Set (WithLp 2 (ℝ × E))), fderiv ℝ Φ x ∘L fderiv ℝ Ψ (Φ x) =
      ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × E)) := fun x hx => by
    simpa [hΨΦ hx.2] using hΨ.fderiv_comp_fderiv_eq_id hΦ hΦΨ hΨΦ (hΦ.mapsTo hx.2)
  have hNm : AEStronglyMeasurable (fun x => fderiv ℝ Ψ (Φ x))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    ((hΨ.contDiffOn.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).comp hΦcΩ'
      hΦU).aestronglyMeasurable hΩ'm
  -- The drift of the pulled-back equation is measurable and bounded.
  have hb' := e.aestronglyMeasurable_apply_sub_sum (Φ := Φ) (A := A) (b := 0) hNm hAΦ
    aestronglyMeasurable_const
  have hb'Λ := fun x (hx : x ∈ (Ω' : Set (WithLp 2 (ℝ × E)))) =>
    e.norm_apply_sub_sum_le (hΨ.norm_fderiv_le _ (hΦmaps hx).2)
      (norm_fderiv_le_of_lipschitzOn ℝ (Ω'.isOpen.mem_nhds hx) hΦM') (hAΛ _ (hΦmaps hx))
      (norm_zero.le : ‖(0 : WithLp 2 (ℝ × E))‖ ≤ 0)
  -- `v = u ∘ Φ` solves `tr (A' D²v) + ⟪b', ∇v⟫ = f ∘ Φ`; move the drift to the right side.
  have hpull := ae_traceCLM_comp_iteratedGradient_compOfLipschitzFDerivL_restrictL_eq e hΦ' hΦM'
    hN hp_top (b := 0) (c₀ := 0) (by filter_upwards [htr] with y hy; simpa using hy)
  obtain ⟨hvq, hgvq⟩ :=
    memLp_value_compOfLipschitzFDerivL_restrictL_and_memLp_gradient hΦ' hΦM' hp_top u huq hgq
  refine ⟨_, memLp_sub_inner_sub_mul hb' ((ae_restrict_iff' hΩ'm).2 (ae_of_all _ hb'Λ))
    (aestronglyMeasurable_const (b := (0 : ℝ))) (ae_of_all _ fun _ => abs_zero.le) v
    (hΦ'.memLp_comp hΩ'm subset_rfl (fun x hx => (hΦmaps hx).1) hf) hvq hgvq, ?_⟩
  filter_upwards [hpull] with x hx
  simp only [PDE.nondivPullbackPrincipal_apply, Pi.zero_apply, zero_mul, add_zero,
    sub_zero] at hx ⊢
  linarith

/-- *Regularity for bounded principal coefficients.* The statement of
{forward}`exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv`,
under the additional hypothesis that {lean}`A` is bounded on $`\Omega \cap U`. -/
private theorem exists_wkp_value_ae_eq_of_norm_le (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q)
    (hq_top : q ≠ ⊤) (a : ℝ) {Omega U U' : Opens (WithLp 2 (ℝ × E))}
    {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {L L' c c' : ℝ} {M M' : ℝ≥0}
    (hΦ : IsChangeOfVariables 1 U' U Φ L c) (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U')
    (hΨ : IsChangeOfVariables 1 U U' Ψ L' c') (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U)
    (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E))))) {Λ : ℝ}
    (hAΛ : ∀ y ∈ (Omega : Set (WithLp 2 (ℝ × E))) ∩ U, ‖A y‖ ≤ Λ)
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ U) (hcont : ContinuousWithinAt A Omega x₀)
    (hell : x₀ ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x₀ ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) {f : WithLp 2 (ℝ × E) → ℝ}
    (hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x)
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f x) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧
      ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) q 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict
            ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
              Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
            =ᵐ[volume.restrict
              ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
                Set (WithLp 2 (ℝ × E)))]
          Wkp.iteratedGradient 1 u := by
  -- The flat side `Ω' = H ∩ U'` and the curved side `Ω ∩ U` of the chart.
  set Ω' : Opens (WithLp 2 (ℝ × E)) := normalHalfSpace (E := E) a ⊓ U' with hΩ'_def
  obtain ⟨hΦ', hΨ'⟩ := hΦ.inf_of_image_eq hΨ hΨΦ himage
  have hΦM' : LipschitzOnWith M (fderiv ℝ Φ) Ω' := hΦM.mono fun x hx => hx.2
  have hΦc : ContinuousOn Φ U' := hΦ.differentiableOn.continuousOn
  have hΨc : ContinuousOn Ψ U := hΨ.differentiableOn.continuousOn
  -- The pulled-back function `v = u ∘ Φ`, and the equation it solves on `Ω'`.
  set v := compOfLipschitzFDerivL hΦ' hΦM' hp_top (restrictL inf_le_left 2 u)
  have hv : Wkp.value 2 v =ᵐ[volume.restrict (Ω' : Set (WithLp 2 (ℝ × E)))]
      fun x => Wkp.value 2 u (Φ x) := by
    filter_upwards [value_compOfLipschitzFDerivL_ae hΦ' hΦM' hp_top (restrictL inf_le_left 2 u),
      hΦ'.ae_comp (value_restrictL_ae inf_le_left 2 u)] with x h1 h2
    rw [h1, h2]
  -- Composition with `Φ` preserves measurability.
  have hD : ((Omega ⊓ U : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) ⊆ Omega :=
    fun y hy => hy.1
  have hAΦ := (hA.mono_ac ((Measure.absolutelyContinuous_of_le_smul
    (hΦ'.map_restrict_le volume)).trans
    (Measure.restrict_mono hD le_rfl).absolutelyContinuous)).comp_aemeasurable hΦ'.aemeasurable
  obtain ⟨g, hg, hvg⟩ := exists_memLp_and_ae_traceCLM_comp_eq hp_top a hΦ hΨ hΨΦ hΦΨ hΦ' hΦM'
    hAΦ hAΛ u hf huq hgq htr
  obtain ⟨hvq, hgvq⟩ :=
    memLp_value_compOfLipschitzFDerivL_restrictL_and_memLp_gradient hΦ' hΦM' hp_top u huq hgq
  -- The flat statement for `v` near `Ψ x₀`.
  obtain ⟨hcont', hell'⟩ := continuousWithinAt_nondivPullbackPrincipal_and_elliptic hΦ hΨ hΨΦ hΦΨ
    (s := (Ω' : Set (WithLp 2 (ℝ × E)))) (fun x hx => (hΦ'.mapsTo hx).1) hx₀ hcont hell
  obtain ⟨ρ, hρ, -, w, hwv, -⟩ :=
    exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_normalHalfSpace hp hp_top
      hq hq_top a (Omega := Ω') (U := U') (by simp [hΩ'_def])
      (by simpa only [← PDE.nondivPullbackPrincipal_apply] using
        (PDE.aestronglyMeasurable_comp_comp_adjoint hΨ Ω'.isOpen.measurableSet
          (hΦc.mono fun x hx => hx.2) (fun x hx => (hΦ'.mapsTo hx).2) hAΦ))
      (hΨ.mapsTo hx₀) hcont' hell' v
      (hΦ'.exists_w1p0_value_ae_eq_mul_value_of_ae_eq hp_top hΦc hΦ.mapsTo
        (hΨc.mono fun y hy => hy.2) hΨ'.mapsTo (hΨΦ.mono fun x hx => hx.2) hu0 hv)
      hg hvq hgvq hvg
  -- Back to `Ω` along `Ψ`.
  exact exists_wkp_value_ae_eq_of_value_ae_eq_comp hΨ' (hΨM.mono fun y hy => hy.2) hΨc
    (hΦΨ.mono fun y hy => hy.2) hq_top hx₀ hρ u w
    (hwv.trans (ae_restrict_of_ae_restrict_of_subset (fun y hy => hy.1) hv))

/-- *$`W^{2,q}` regularity near a boundary portion straightened by a $`C^{1,1}` chart, for
continuous principal coefficients* (Gilbarg–Trudinger, Lemma 9.16). Let $`1 < p, q < \infty`, let
$`\Omega, U, U' \subseteq \mathbb{R} \times E` be open, and let {lean}`Φ` and {lean}`Ψ` be mutually
inverse changes of variables of order one between {lean}`U'` and {lean}`U`, with Lipschitz
derivatives, such that {lean}`Φ` maps the part of {lean}`U'` in the half-space
$`H = \{a < \operatorname{fst}(x)\}` onto $`\Omega \cap U`. Let {lean}`A` be a field of
endomorphisms of $`\mathbb{R} \times E`, measurable on $`\Omega`, and let $`x_0 \in U` be a point at
which {lean}`A` is continuous within $`\Omega` and, if {lean}`x₀` lies in the closure of $`\Omega`,
elliptic: $`\lambda \|\xi\|^2 \le \langle A(x_0)\xi, \xi\rangle` for some $`\lambda > 0`. Let
$`u \in W^{2,p}(\Omega)` vanish on $`\partial\Omega \cap U`, in the sense that
$`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi` compactly supported in {lean}`U`, and solve
$`\operatorname{tr}(A D^2u) = f` almost everywhere on $`\Omega`, where {lean}`f`, the value of
{lean}`u` and its weak gradient lie in $`L^q(\Omega)`. Then there is a ball
$`B(x_0, \rho) \subseteq U` such that {lean}`u` lies in $`W^{2,q}(\Omega \cap B(x_0, \rho))`: some
element $`v` of that space has the value and the weak Hessian of {lean}`u` there.

The point {lean}`x₀` may lie on $`\partial\Omega`, no relation between {lean}`p` and {lean}`q` is
assumed, {lean}`A` need not be symmetric, and nothing is assumed about $`\partial\Omega` outside
{lean}`U`. Such charts flatten the boundary of a domain of class $`C^{1,1}`. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) (a : ℝ)
    {Omega U U' : Opens (WithLp 2 (ℝ × E))} {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {L L' c c' : ℝ} {M M' : ℝ≥0} (hΦ : IsChangeOfVariables 1 U' U Φ L c)
    (hΦM : LipschitzOnWith M (fderiv ℝ Φ) U') (hΨ : IsChangeOfVariables 1 U U' Ψ L' c')
    (hΨM : LipschitzOnWith M' (fderiv ℝ Ψ) U) (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ U) (hcont : ContinuousWithinAt A Omega x₀)
    (hell : x₀ ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x₀ ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) {f : WithLp 2 (ℝ × E) → ℝ}
    (hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x)
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f x) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧
      ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) q 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict
            ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
              Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
            =ᵐ[volume.restrict
              ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
                Set (WithLp 2 (ℝ × E)))]
          Wkp.iteratedGradient 1 u := by
  -- `A` is bounded on `Ω ∩ W` for an open `W ∋ x₀`, by continuity within `Ω`.
  have hnorm := ContinuousWithinAt.norm (f := A) hcont
  obtain ⟨t, ht, htO, hxt⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    (hnorm.tendsto.eventually_lt_const (lt_add_one ‖A x₀‖)))
  let W : Opens (WithLp 2 (ℝ × E)) := ⟨t, htO⟩
  -- Restrict the chart to `U ∩ W`. The restricted flat side lies in `U'`, being the image of
  -- `U ∩ W` under `Ψ`.
  obtain ⟨U'₁, hΦ₁, hΨ₁, hΨΦ₁, hΦΨ₁, himage₁⟩ := hΦ.exists_inf_of_image_eq hΨ hΨΦ hΦΨ himage W
  have hU'₁ : (U'₁ : Set (WithLp 2 (ℝ × E))) ⊆ U' := fun x hx =>
    hΨΦ₁ hx ▸ hΨ.mapsTo (hΦ₁.mapsTo hx).1
  obtain ⟨ρ, hρ, hρU, hv⟩ := exists_wkp_value_ae_eq_of_norm_le hp hp_top hq hq_top a hΦ₁
    (hΦM.mono hU'₁) hΨ₁ (hΨM.mono fun y hy => hy.1) hΨΦ₁ hΦΨ₁ himage₁ hA
    (fun y hy => (ht y hy.2.2 hy.1).le) (U := U ⊓ W) ⟨hx₀, hxt⟩ hcont hell u
    (fun ψ hψ hψc hψs => hu0 ψ hψ hψc fun x hx => (hψs hx).1) hf huq hgq htr
  exact ⟨ρ, hρ, fun y hy => (hρU hy).1, hv⟩

/-- *$`W^{2,q}` regularity near a straightened boundary portion for continuous principal
coefficients* (Gilbarg–Trudinger, Lemma 9.16). The statement of
{name}`exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv`
for mutually inverse changes of variables {lean}`Φ` and {lean}`Ψ` of order two between {lean}`U'`
and {lean}`U`, with no Lipschitz hypothesis: their derivatives are $`C^1`, hence Lipschitz on
compact subsets. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_isChangeOfVariables
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤) (a : ℝ)
    {Omega U U' : Opens (WithLp 2 (ℝ × E))} {Φ Ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {L L' c c' : ℝ} (hΦ : IsChangeOfVariables 2 U' U Φ L c)
    (hΨ : IsChangeOfVariables 2 U U' Ψ L' c') (hΨΦ : LeftInvOn Ψ Φ U') (hΦΨ : RightInvOn Ψ Φ U)
    (himage : Φ '' ((normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) ∩ U') =
      (Omega : Set (WithLp 2 (ℝ × E))) ∩ U)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ U) (hcont : ContinuousWithinAt A Omega x₀)
    (hell : x₀ ∈ closure (Omega : Set (WithLp 2 (ℝ × E))) →
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x₀ ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) {f : WithLp 2 (ℝ × E) → ℝ}
    (hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x)
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f x) :
    ∃ ρ > 0, ball x₀ ρ ⊆ U ∧
      ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩) q 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict
            ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
              Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
            =ᵐ[volume.restrict
              ((Omega ⊓ ⟨ball x₀ ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
                Set (WithLp 2 (ℝ × E)))]
          Wkp.iteratedGradient 1 u := by
  -- Restrict the chart to `U ∩ W` for an open `W ∋ x₀` with compact closure in `U`. The
  -- derivatives of the charts are `C¹`, hence Lipschitz on the compact sets `closure W ⊆ U` and
  -- `Ψ (closure W) ⊆ U'`, which contain the two sides of the restricted chart.
  obtain ⟨W, hWo, hx₀W, hWU, hWc⟩ := exists_open_between_and_isCompact_closure
    isCompact_singleton U.isOpen (singleton_subset_iff.2 hx₀)
  obtain ⟨U'₁, hΦ₁, hΨ₁, hΨΦ₁, hΦΨ₁, himage₁⟩ :=
    hΦ.exists_inf_of_image_eq hΨ hΨΦ hΦΨ himage ⟨W, hWo⟩
  have hΨWc : IsCompact (Ψ '' closure W) :=
    hWc.image_of_continuousOn (hΨ.differentiableOn.continuousOn.mono hWU)
  obtain ⟨M, hΦM⟩ := ((hΦ.contDiffOn_fderiv.locallyLipschitzOn_of_isOpen U'.isOpen).mono
    (hΨ.mapsTo.mono_left hWU).image_subset).exists_lipschitzOnWith_of_compact hΨWc
  obtain ⟨M', hΨM⟩ := ((hΨ.contDiffOn_fderiv.locallyLipschitzOn_of_isOpen U.isOpen).mono
    hWU).exists_lipschitzOnWith_of_compact hWc
  have hU'₁ : (U'₁ : Set (WithLp 2 (ℝ × E))) ⊆ Ψ '' closure W := fun x hx =>
    ⟨Φ x, subset_closure (hΦ₁.mapsTo hx).2, hΨΦ₁ hx⟩
  obtain ⟨ρ, hρ, hρU, hv⟩ :=
    exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv hp
      hp_top hq hq_top a (hΦ₁.mono one_le_two) (hΦM.mono hU'₁) (hΨ₁.mono one_le_two)
      (hΨM.mono fun y hy => subset_closure hy.2) hΨΦ₁ hΦΨ₁ himage₁ hA (x₀ := x₀)
      ⟨hx₀, hx₀W rfl⟩ hcont hell u (fun ψ hψ hψc hψs => hu0 ψ hψ hψc fun x hx => (hψs hx).1) hf
      huq hgq htr
  exact ⟨ρ, hρ, fun y hy => (hρU hy).1, hv⟩

/-- *$`W^{2,q}` regularity near a $`C^{1,1}` boundary graph for continuous principal coefficients*
(Gilbarg–Trudinger, Lemma 9.16). Let $`1 < p, q < \infty` and let
$`\Omega \subseteq \mathbb{R} \times E` be open. Suppose that inside the normal cylinder of
half-height {lean}`h₀` and radius {lean}`r₀`, in rigid coordinates {lean}`e`, $`\Omega` is the
region $`\{\varphi(y) < t\}` above the graph of a differentiable function
$`\varphi : E \to \mathbb{R}` with locally Lipschitz derivative and {lean}`φ 0 = 0`, so that
{lean}`e⁻¹ 0` is a boundary point. Let {lean}`W` be an open neighbourhood of {lean}`e⁻¹ 0`, and let
{lean}`A` be a measurable field of endomorphisms of $`\mathbb{R} \times E`, continuous within
$`\Omega` and elliptic at {lean}`e⁻¹ 0`. Let $`u \in W^{2,p}(\Omega)` vanish on
$`\partial\Omega \cap W`, in the sense that $`\psi u \in W^{1,p}_0(\Omega)` for every smooth $`\psi`
compactly supported in {lean}`W`, and solve $`\operatorname{tr}(A D^2u) = f` almost everywhere on
$`\Omega`, where {lean}`f`, the value of {lean}`u` and its weak gradient lie in $`L^q(\Omega)`. Then
there is a ball $`B(e^{-1} 0, \rho) \subseteq W` such that {lean}`u` lies in
$`W^{2,q}(\Omega \cap B(e^{-1} 0, \rho))`. -/
theorem exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_locallyLipschitz_fderiv_graph
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤)
    {Omega W : Opens (WithLp 2 (ℝ × E))} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {φ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀) (hr₀ : 0 < r₀) (hφ0 : φ 0 = 0)
    (hφ : Differentiable ℝ φ) (hDφ : LocallyLipschitz (fderiv ℝ φ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    (hW : e.symm 0 ∈ W)
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcont : ContinuousWithinAt A Omega (e.symm 0))
    (hell : ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A (e.symm 0) ξ, ξ⟫_ℝ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2) {f : WithLp 2 (ℝ × E) → ℝ}
    (hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x)
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f x) :
    ∃ ρ > 0, ball (e.symm 0) ρ ⊆ W ∧
      ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E)))
          (Omega ⊓ ⟨ball (e.symm 0) ρ, isOpen_ball⟩) q 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict
            ((Omega ⊓ ⟨ball (e.symm 0) ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
              Set (WithLp 2 (ℝ × E)))]
          Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
            =ᵐ[volume.restrict
              ((Omega ⊓ ⟨ball (e.symm 0) ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
                Set (WithLp 2 (ℝ × E)))]
          Wkp.iteratedGradient 1 u := by
  -- Flatten the boundary by `Φ = e⁻¹ ∘ G⁻¹`, `G` graph flattening by `φ`, with inverse `G ∘ e`;
  -- both are of class `C^{1,1}`.
  obtain ⟨U', U, L, M, h0, -, hΦ, hΨ, hΦM, hΨM, himage⟩ :=
    exists_isChangeOfVariables_normalHalfSpace_of_locallyLipschitz_fderiv hh₀ hr₀ hφ0 hφ hDφ
      hgraph
  set G := graphFlattening φ hφ.continuous
  have hΦ0 : (e.symm ∘ G.symm) 0 = e.symm 0 := by simp [G, hφ0]
  -- Restrict the chart to `U ∩ W`; the restricted flat side lies in `U'`.
  obtain ⟨U'₂, hΦ₂, hΨ₂, hΨΦ₂, hΦΨ₂, himage₂⟩ :=
    hΦ.exists_inf_of_image_eq hΨ (fun x _ => by simp) (fun y _ => by simp) himage W
  have hU'₂ : (U'₂ : Set (WithLp 2 (ℝ × E))) ⊆ U' := fun x hx =>
    hΨΦ₂ hx ▸ hΨ.mapsTo (hΦ₂.mapsTo hx).1
  obtain ⟨ρ, hρ, hρU, hv⟩ :=
    exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_continuousWithinAt_of_lipschitzOnWith_fderiv hp
      hp_top hq hq_top 0 hΦ₂ (hΦM.mono hU'₂) hΨ₂ (hΨM.mono fun y hy => hy.1) hΨΦ₂ hΦΨ₂ himage₂ hA
      (x₀ := e.symm 0) ⟨hΦ0 ▸ hΦ.mapsTo h0, hW⟩ hcont (fun _ => hell) u
      (fun ψ hψ hψc hψs => hu0 ψ hψ hψc fun x hx => (hψs hx).2) hf huq hgq htr
  exact ⟨ρ, hρ, fun y hy => (hρU hy).2, hv⟩

/-- Global $`W^{2,q}` regularity on a bounded $`C^{1,1}` domain, under the additional hypothesis
that the value and the weak gradient of {lean}`u` lie in $`L^q(\Omega)`: the local statements at
interior and boundary points, glued along a finite subcover of the compact closure of $`\Omega`. -/
private theorem exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_memLp
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (hu : firstOrder 1 u ∈ w1p0Submodule volume Omega p) {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (huq : MemLp (Wkp.value 2 u) q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hgq : MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) q
      (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) :
    ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega q 2,
      (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
          =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.iteratedGradient 1 u := by
  have hcontΩ : ContinuousOn A Omega := fun y hy => hcont y (subset_closure hy)
  have hA : AEStronglyMeasurable A (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    hcontΩ.aestronglyMeasurable Omega.isOpen.measurableSet
  -- The lower-order terms move to the right side, which stays in `L^q(Ω)`.
  set f₀ := fun x => f x - ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ -
    c x * Wkp.value 2 u x
  have hf₀ : MemLp f₀ q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    memLp_sub_inner_sub_mul hb hbβ hc hcγ u hf huq hgq
  have htr : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) = f₀ x := by
    filter_upwards [heq] with x hx
    simp only [f₀, ← hx]
    ring
  -- Zero boundary values give `ψ u ∈ W^{1,p}_0(Ω)` for every smooth compactly supported `ψ`.
  have hu0 : ∀ ψ : WithLp 2 (ℝ × E) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ v : W1p0 (volume : Measure (WithLp 2 (ℝ × E))) Omega p,
        W1p.value (v : W1p volume Omega p) =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))]
          fun x => ψ x * Wkp.value 2 u x := fun ψ hψ hψc => by
    simpa only [value_firstOrder] using
      W1p.exists_w1p0_value_ae_eq_mul_of_mem_w1p0Submodule hψ hψc hu
  -- Every point of the closure of `Ω` has a neighbourhood `V` with `u ∈ W^{2,q}(Ω ∩ V)`.
  have hloc : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ V : Opens (WithLp 2 (ℝ × E)), x ∈ V ∧
        ∃ w : Wkp (volume : Measure (WithLp 2 (ℝ × E))) (Omega ⊓ V) q 2,
          (Wkp.value 2 w : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict
            ((Omega ⊓ V : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E)))]
            Wkp.value 2 u := fun x hx => by
    by_cases hxΩ : x ∈ (Omega : Set (WithLp 2 (ℝ × E)))
    · -- At an interior point, by the interior statement.
      obtain ⟨ρ, hρ, -, w, hw, -⟩ :=
        exists_wkp_value_ae_eq_of_trace_comp_iteratedGradient_eq_of_continuousOn hp hp_top hq
          hq_top hcontΩ (fun y hy => hell y (subset_closure hy)) u hf₀ huq hgq
          (htr.mono fun y hy => (traceCLM_apply _).symm.trans hy) hxΩ
      refine ⟨⟨ball x ρ, isOpen_ball⟩, mem_ball_self hρ, restrictL inf_le_right 2 w, ?_⟩
      have hsub : ((Omega ⊓ ⟨ball x ρ, isOpen_ball⟩ : Opens (WithLp 2 (ℝ × E))) :
          Set (WithLp 2 (ℝ × E))) ⊆ ball x ρ := fun y hy => hy.2
      exact (value_restrictL_ae inf_le_right 2 w).trans
        (ae_restrict_of_ae_restrict_of_subset hsub hw)
    · -- At a boundary point, by flattening the boundary.
      obtain ⟨e, φ, h₀, r₀, hex, hh₀, hr₀, hφ0, hφ, hDφ, hgraph⟩ :=
        hbdry x ⟨hx, by rwa [Omega.isOpen.interior_eq]⟩
      have hx₀ : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
      obtain ⟨ρ, hρ, -, w, hw, -⟩ :=
        exists_wkp_value_ae_eq_of_traceCLM_comp_eq_of_locallyLipschitz_fderiv_graph
          hp hp_top hq hq_top (W := ⊤) hh₀ hr₀ hφ0 hφ hDφ hgraph trivial hA (hx₀ ▸ hcont x hx)
          (hx₀ ▸ hell x hx) u (fun ψ hψ hψc _ => hu0 ψ hψ hψc) hf₀ huq hgq htr
      exact ⟨⟨ball (e.symm 0) ρ, isOpen_ball⟩, hx₀ ▸ mem_ball_self hρ, w, hw⟩
  -- The local pieces glue along a finite subcover of the compact closure of `Ω`.
  obtain ⟨v, hv⟩ := Wkp.exists_value_ae_eq_of_isCompact hΩ.isCompact_closure subset_closure 2 hloc
  exact ⟨v, hv, iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

omit [Fact (1 ≤ q)] in
/-- One step of the bootstrap behind
{forward}`exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_locallyLipschitz_fderiv_graph`
(in the TauCeti namespace). If the value of {lean}`u` is that of some $`v_0 \in W^{2,r_0}(\Omega)`,
then $`u \in W^{2,r}(\Omega)` for every $`1 < r \le q` with $`1/r_0 \le 1/r + 1/n`,
$`n = \dim (\mathbb{R} \times E)`. The Sobolev embedding $`W^{2,r_0}(\Omega) \to W^{1,r}(\Omega)`
when $`r_0 \le r`, and the inclusion $`L^{r_0}(\Omega) \subseteq L^r(\Omega)` when $`r \le r_0`,
place the value and the weak gradient of {lean}`u` in $`L^r(\Omega)`. -/
private theorem exists_wkp_value_ae_eq_of_value_ae_eq_of_inv_le (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hq_top : q ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (hu : firstOrder 1 u ∈ w1p0Submodule volume Omega p) {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x)
    {r₀ r : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r)] (hr : 1 < r) (hrq : r ≤ q)
    (hr₀ : r₀⁻¹ ≤ r⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹)
    (v₀ : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega r₀ 2)
    (hv₀ : (Wkp.value 2 v₀ : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u) :
    ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega r 2,
      (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u := by
  have hr_top : r ≠ ⊤ := ne_top_of_le_ne_top hq_top hrq
  have : IsFiniteMeasure (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  obtain ⟨L, hL⟩ := exists_isLipschitzDomainWith_of_isBounded_of_locallyLipschitz_fderiv hΩ hbdry
  -- The value and the weak gradient of `u` lie in `L^r(Ω)`.
  obtain ⟨huq, hgq⟩ : MemLp (Wkp.value 2 u) r (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) ∧
      MemLp (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) r
        (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))) := by
    rcases le_total r⁻¹ r₀⁻¹ with h | h
    · obtain ⟨T, hT⟩ := Wkp.exists_w1pEmbeddingL_of_isLipschitzDomain (mu := volume) 1 hr_top
        (by simpa using hr₀) h hL.isLipschitzDomain hΩ
      have hTu := (hT v₀).trans hv₀
      -- `T v₀ ∈ W^{1,r}(Ω)` is a first-order Sobolev function, whose value is `W1p.value`.
      have h₁ : (Wkp.value 1 (T v₀ : Wkp volume Omega r 1) : WithLp 2 (ℝ × E) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u := by
        have h1 : Wkp.value (p := r) 1 (T v₀) = W1p.value (T v₀) := Wkp.value_one (T v₀)
        rw [h1]
        exact hTu
      have hg := iteratedGradient_ae_eq_of_value_ae_eq 0 (z₁ := (T v₀ : Wkp volume Omega r 1))
        (z₂ := lowerOrder 1 u) (h₁.trans (by rw [value_one, value_lowerOrder_one]))
      exact ⟨(Lp.memLp _).ae_eq hTu, (Lp.memLp _).ae_eq hg⟩
    · have hg := iteratedGradient_ae_eq_of_value_ae_eq 0 (z₁ := lowerOrder 1 v₀)
        (z₂ := lowerOrder 1 u)
        (by rwa [value_one, value_one, value_lowerOrder_one, value_lowerOrder_one])
      exact ⟨((Lp.memLp _).ae_eq hv₀).mono_exponent (ENNReal.inv_le_inv.1 h),
        ((Lp.memLp _).ae_eq hg).mono_exponent (ENNReal.inv_le_inv.1 h)⟩
  obtain ⟨v, hv, -⟩ := exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_memLp hp
    hp_top hr hr_top hΩ hbdry hcont hell hb hbβ hc hcγ u hu (hf.mono_exponent hrq) huq hgq heq
  exact ⟨v, hv⟩

omit [Fact (1 ≤ q)] in
/-- The bootstrap ladder behind
{forward}`exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_locallyLipschitz_fderiv_graph`
(in the TauCeti namespace): $`u \in W^{2,r}(\Omega)` for every $`1 < r \le q` with
$`1/p \le 1/r + k/n`, $`n = \dim (\mathbb{R} \times E)`, by induction on {lean}`k`. Each step lowers
the reciprocal exponent by at most $`1/n`, through
{name}`exists_wkp_value_ae_eq_of_value_ae_eq_of_inv_le`. -/
private theorem exists_wkp_value_ae_eq_of_inv_le_add_mul (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hq_top : q ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (hu : firstOrder 1 u ∈ w1p0Submodule volume Omega p) {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) :
    ∀ (k : ℕ) (r : ℝ≥0∞) [Fact (1 ≤ r)], 1 < r → r ≤ q →
      p⁻¹ ≤ r⁻¹ + k * (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)⁻¹ →
      ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega r 2,
        (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u := by
  set n : ℝ≥0∞ := (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ≥0∞)
  intro k
  induction k with
  | zero =>
    intro r _ hr hrq hk
    refine exists_wkp_value_ae_eq_of_value_ae_eq_of_inv_le hp hp_top hq_top hΩ hbdry hcont hell
      hb hbβ hc hcγ u hu hf heq hr hrq ?_ u ae_eq_rfl
    simp only [CharP.cast_eq_zero, zero_mul, add_zero] at hk
    exact hk.trans le_self_add
  | succ k ih =>
    intro r _ hr hrq hk
    rcases le_or_gt r p with hrp | hpr
    · -- For `r ≤ p` the start `r₀ = p` suffices.
      exact exists_wkp_value_ae_eq_of_value_ae_eq_of_inv_le hp hp_top hq_top hΩ hbdry hcont hell
        hb hbβ hc hcγ u hu hf heq hr hrq ((ENNReal.inv_le_inv.2 hrp).trans le_self_add) u
        ae_eq_rfl
    · -- Otherwise go through `r₀` with `1/r₀ = min (1/p) (1/r + 1/n)`.
      set r₀ : ℝ≥0∞ := (min p⁻¹ (r⁻¹ + n⁻¹))⁻¹
      have hr₀ : r₀⁻¹ = min p⁻¹ (r⁻¹ + n⁻¹) := inv_inv _
      have h₁ : 1 < r₀ :=
        ENNReal.one_lt_inv.2 ((min_le_left _ _).trans_lt (ENNReal.inv_lt_one.2 hp))
      have : Fact (1 ≤ r₀) := ⟨h₁.le⟩
      have hr₀q : r₀ ≤ q := by
        rw [← ENNReal.inv_le_inv, hr₀]
        exact le_min (ENNReal.inv_le_inv.2 (hpr.trans_le hrq).le)
          ((ENNReal.inv_le_inv.2 hrq).trans le_self_add)
      have hk₀ : p⁻¹ ≤ r₀⁻¹ + k * n⁻¹ := by
        rw [hr₀]
        rcases le_total p⁻¹ (r⁻¹ + n⁻¹) with h | h
        · rw [min_eq_left h]
          exact le_self_add
        · rw [min_eq_right h]
          convert hk using 1
          push_cast
          ring
      obtain ⟨v₀, hv₀⟩ := ih r₀ h₁ hr₀q hk₀
      exact exists_wkp_value_ae_eq_of_value_ae_eq_of_inv_le hp hp_top hq_top hΩ hbdry hcont hell
        hb hbβ hc hcγ u hu hf heq hr hrq (hr₀ ▸ min_le_right _ _) v₀ hv₀

/-- *Global $`W^{2,q}` regularity on a bounded $`C^{1,1}` domain for continuous principal
coefficients* (Gilbarg–Trudinger, Lemma 9.16). Let $`1 < p, q < \infty` and let
$`\Omega \subseteq \mathbb{R} \times E` be a bounded open set with $`C^{1,1}` boundary: at every
boundary point $`x`, in rigid coordinates $`e` with $`e(x) = 0`, inside a normal cylinder, $`\Omega`
is the region above the graph of a differentiable function $`\varphi` with locally Lipschitz
derivative and $`\varphi 0 = 0`. A $`C^2` height function is one. Let {lean}`A` be a field of
endomorphisms of $`\mathbb{R} \times E`, continuous within $`\Omega` and elliptic at every point of
the closure of $`\Omega`, and let {lean}`b` and {lean}`c` be measurable with $`\|b x\| \le \beta`
and $`|c x| \le \gamma` for almost every $`x \in \Omega`. Let $`u \in W^{2,p}(\Omega)` with
$`u \in W^{1,p}_0(\Omega)` solve

$`\operatorname{tr}(A \circ D^2u) + \langle b, \nabla u\rangle + c u = f` almost everywhere on
$`\Omega`,

where $`f \in L^q(\Omega)`. Then $`u \in W^{2,q}(\Omega)`: some $`v \in W^{2,q}(\Omega)` has the
value and the weak Hessian of {lean}`u`. -/
theorem
    exists_wkp_value_ae_eq_of_traceCLM_comp_add_inner_add_mul_eq_of_locallyLipschitz_fderiv_graph
    (hp : 1 < p) (hp_top : p ≠ ⊤) (hq : 1 < q) (hq_top : q ≠ ⊤)
    {Omega : Opens (WithLp 2 (ℝ × E))}
    (hΩ : Bornology.IsBounded (Omega : Set (WithLp 2 (ℝ × E))))
    (hbdry : ∀ x ∈ frontier (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ φ 0 = 0 ∧ Differentiable ℝ φ ∧
          LocallyLipschitz (fderiv ℝ φ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ φ z.snd < z.fst))
    {A : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)}
    (hcont : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))), ContinuousWithinAt A Omega x)
    (hell : ∀ x ∈ closure (Omega : Set (WithLp 2 (ℝ × E))),
      ∃ lam : ℝ, 0 < lam ∧ ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ ⟪A x ξ, ξ⟫_ℝ)
    {b : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} {β : ℝ}
    (hb : AEStronglyMeasurable b (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hbβ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), ‖b x‖ ≤ β)
    {c : WithLp 2 (ℝ × E) → ℝ} {γ : ℝ}
    (hc : AEStronglyMeasurable c (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (hcγ : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))), |c x| ≤ γ)
    (u : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega p 2)
    (hu : firstOrder 1 u ∈ w1p0Submodule volume Omega p) {f : WithLp 2 (ℝ × E) → ℝ}
    (hf : MemLp f q (volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))))
    (heq : ∀ᵐ x ∂volume.restrict (Omega : Set (WithLp 2 (ℝ × E))),
      traceCLM ℝ (WithLp 2 (ℝ × E)) (A x ∘L Wkp.iteratedGradient 1 u x) +
        ⟪b x, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x⟫_ℝ + c x * Wkp.value 2 u x = f x) :
    ∃ v : Wkp (volume : Measure (WithLp 2 (ℝ × E))) Omega q 2,
      (Wkp.value 2 v : WithLp 2 (ℝ × E) → ℝ)
          =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.value 2 u ∧
        (Wkp.iteratedGradient 1 v : WithLp 2 (ℝ × E) → IteratedGradient (WithLp 2 (ℝ × E)) 1)
          =ᵐ[volume.restrict (Omega : Set (WithLp 2 (ℝ × E)))] Wkp.iteratedGradient 1 u := by
  -- `k = n` steps reach `r = q`, since `1/p ≤ 1 = n · 1/n`.
  obtain ⟨v, hv⟩ := exists_wkp_value_ae_eq_of_inv_le_add_mul hp hp_top hq_top hΩ hbdry hcont hell
    hb hbβ hc hcγ u hu hf heq (Module.finrank ℝ (WithLp 2 (ℝ × E))) q hq le_rfl (by
      rw [ENNReal.mul_inv_cancel (by simp [Module.finrank_pos.ne']) (ENNReal.natCast_ne_top _)]
      exact (ENNReal.inv_le_one.2 Fact.out).trans le_add_self)
  exact ⟨v, hv, iteratedGradient_ae_eq_of_value_ae_eq 1 hv⟩

end TauCeti
