/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Orientation
public import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Frame
public import TauCeti.LinearAlgebra.Orientation.Breaking
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.Morse.Stable.Broken.Crossing
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparison maps of a Morse–Smale pair near a configuration broken at the target

Let $`X_0` and $`X_1` be pseudo-gradients adapted to Morse functions $`f_0` and $`f_1` on a compact
manifold, linear in Morse charts $`\varphi_p` of $`f_0` at a critical point $`p` and $`\varphi_b`,
$`\varphi_r` of $`f_1` at critical points $`b`, $`r`. At a point $`w` of
$`W^u_{X_0}(p) \cap W^s_{X_1}(r)` the comparison map $`C_{pr}(w) : V_p \to V_r`
({name}`TauCeti.IsAdaptedPseudoGradient.pairComparison`) reads the unstable frame of $`W^u_{X_0}(p)`
through the normal coordinates of $`W^s_{X_1}(r)`. Its kernel is the tangent space of the
intersection, which {name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation` orients.

When $`\operatorname{ind}(p) = \operatorname{ind}(r) + 1` the intersection is one-dimensional, and
its arcs break at the target: they accumulate on configurations $`(y_0, z_0)` of a point $`y_0` of
$`W^u_{X_0}(p) \cap W^s_{X_1}(b)`, for a critical point $`b` of $`f_1` of index
$`\operatorname{ind}(p)`, and a trajectory of $`X_1` from $`b` to $`r` through $`z_0`
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation")}`TauCeti.IsAdaptedPseudoGradient.morseTargetBrokenPairSet`).
Comparing the orientation of the arcs with the sign of such a configuration
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation")}`TauCeti.IsAdaptedPseudoGradient.targetBrokenPairSign`)
is what the integral continuation chain map identity
$`\partial_1 \circ \Phi = \Phi \circ \partial_0` needs
({module -checked}`TauCeti.Geometry.Manifold.Morse.Boundary.Pair.Commutation` reduces it to such
signed counts). This file computes the orientation of the arcs near such a configuration, through
the limit of their comparison maps.

* *The comparison maps converge.* Let $`w_n \in W^u_{X_0}(p) \cap W^s_{X_1}(r)` tend to $`y_0`, with
  times $`T_n \to \infty` such that $`\Psi_{T_n} w_n \to z_0` for the flow $`\Psi` of $`X_1`. Then

  $`C_{pr}(w_n) \to B_2 \circ A`,

  where $`A = C_{pb}(y_0) : V_p \to V_b` is the comparison map of the point $`y_0` and
  $`B = (B_1, B_2) = C_{br}(z_0) : V_b \to \mathbb{R} \times V_r` that of the trajectory
  ({name}`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison`)
  ({forward}`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_targetBroken`). The unstable
  frame of $`W^u_{X_0}(p)` converges at $`y_0`, and the normal coordinates of $`W^s_{X_1}(r)` near
  $`y_0` converge to those of $`W^s_{X_1}(b)` followed by $`B_2` on the unstable directions of $`b`:
  this is the dual λ-lemma for normal coordinates
  ({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_stableNormal_comp_of_broken`), applied to the
  passage of the orbits of $`X_1` near $`b`.
* *The orientation of the limiting kernel.* When $`\operatorname{ind}(p) = \operatorname{ind}(b)`
  and $`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`, under the Morse–Smale conditions $`A`
  and $`B` are isomorphisms ({name}`TauCeti.IsAdaptedPseudoGradient.bijective_pairComparison`,
  {name}`TauCeti.IsAdaptedPseudoGradient.bijective_trajectoryComparison`), so $`B_2 \circ A` is onto
  with kernel the line $`A^{-1} (B^{-1} (\mathbb{R} \times 0))`, spanned by the vector $`g` with
  $`B(A(g)) = (1, 0)`: the vector $`F_b(A(g))` of the unstable frame of $`b` at $`z_0` increases
  $`f_1` and has vanishing normal coordinates for $`W^s_{X_1}(r)`, so it is tangent to the
  trajectory through $`z_0`, a positive multiple of $`-X_1 z_0`. Orient this kernel from
  $`\operatorname{op}` and {name}`or` as the intersections are oriented, subspace first. Then a
  vector $`v` of the kernel is positive exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) \, df_1(F_b(A(v))) > 0`, where $`\varepsilon(y_0)` is the sign
  of the point and $`\varepsilon(z_0)` that of the trajectory
  ({forward}`TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken`):
  the limiting kernel is oriented by $`\varepsilon(y_0) \varepsilon(z_0) g`. The linear algebra is
  {name}`Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff`.
* *The orientation of the arcs.* The orientations of the kernels of convergent surjections, read on
  vectors converging to a basis of the limiting kernel, are eventually that of the limit
  ({name}`Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto`). So at the points
  $`w_n`, a vector of $`V_p` close to $`v` spanning the tangent line of the intersection, read
  through the unstable frame, is positive for its orientation exactly when
  $`\varepsilon(y_0) \varepsilon(z_0) \, df_1(F_b(A(v))) > 0`
  ({forward}`TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_targetBroken`).

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_targetBroken)}`tendsto_pairComparison_of_targetBroken`:
  the comparison maps near a configuration broken at the target tend to
  $`\operatorname{snd} \circ C_{br}(z_0) \circ C_{pb}(y_0)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken)}`tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken`:
  the λ-lemma on frames there: rescaled by $`e^{-T}`, the derivatives of $`g \circ \Psi_T` along the
  unstable frame of $`W^u_{X_0}(p)` tend to $`dg_{z_0} \circ F_b(z_0) \circ C_{pb}(y_0)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.surjective_snd_comp_trajectoryComparison_comp_pairComparison)}`surjective_snd_comp_trajectoryComparison_comp_pairComparison`:
  for $`\operatorname{ind}(p) = \operatorname{ind}(b) = \operatorname{ind}(r) + 1` this limit is
  onto, so its kernel is a line ({name}`TauCeti.IsAdaptedPseudoGradient.finrank_ker_of_surjective`).
* {forward (full := TauCeti.IsAdaptedPseudoGradient.basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken)}`basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken`:
  the orientation of that kernel is given by the product of the signs of the point and of the
  trajectory.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.eventually_pairIntersectionOrientation_eq_iff_of_targetBroken)}`eventually_pairIntersectionOrientation_eq_iff_of_targetBroken`:
  so is the orientation of the one-dimensional intersection near the configuration.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations of the spaces of trajectories and of their
  broken ends) and §4.1 (continuation maps).
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapters 4 and 6 (orientations, and invariance of Morse homology by continuation).
* J. Palis and W. de Melo, _Geometric Theory of Dynamical Systems_, Springer, 1982, Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ : M → ℝ} {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁} {p b r : M}
  {φp : MorseChart E f₀ p} {φb : MorseChart E f₁ b} {φr : MorseChart E f₁ r}

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X₀ y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφb : ∀ y ∈ φb.toChart.source,
    φb.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φb.toChart y (X₁ y)) =
      fun i ↦ -(φb.weight i * φb.coord (φb.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X₁ y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφb hφr

/-! ### The limit of the comparison maps -/

omit hφr in
/-- *The orbits near a configuration broken at the target cross the chart of {lean}`b` linearly.*
Let {lean}`y₀` be a point of $`W^u_{X_0}(p) \cap W^s_{X_1}(b)` and {lean}`z₀` a point of
$`W^u_{X_1}(b)`. Let $`w_n \in W^u_{X_0}(p)` tend to {lean}`y₀`, with $`\Psi_{T_n} w_n \to z_0` for
the flow $`\Psi` of {lean}`X₁`. There are a time $`a` of linear forward flow of {lean}`y₀` and a
time $`c` of linear backward flow of {lean}`z₀` in {lean}`φb` such that the unstable frame of
$`W^u_{X_0}(p)` at $`w_n`, read through $`\varphi_b \circ \Psi_a`, converges to the one at
{lean}`y₀`, and eventually the orbit of $`w_n` crosses the chart of {lean}`b` along the linear flow
between the times $`a` and $`T_n - c`. These are the hypotheses of the λ-lemmas near {lean}`b`. -/
private theorem exists_linearTimes_of_targetBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) (hz₀ : z₀ ∈ hX₁.flow.unstableSet b)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwu : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    ∃ a ∈ hX₁.linearForwardTimes φb y₀, ∃ c ∈ hX₁.linearBackwardTimes φb z₀,
      Tendsto (fun n ↦ (mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) (w n)).comp
          (hX₀.unstableFrame φp (w n))) l
        (𝓝 ((mvfderiv 𝓘(ℝ, E) (φb.toChart ∘ hX₁.flow a) y₀).comp (hX₀.unstableFrame φp y₀))) ∧
      ∀ᶠ n in l, ∀ t ∈ Icc 0 (T n - a - c),
        φb.coord.symm (φb.linearFlow t (φb.coord (φb.toChart (hX₁.flow a (w n))))) ∈
          φb.toChart.target := by
  obtain ⟨a, ha⟩ := hX₁.exists_eventually_mem_linearForwardTimes hφb hy₀.2
  obtain ⟨c, hc⟩ := hX₁.exists_eventually_mem_linearBackwardTimes hφb hf₁ hz₀
  replace ha := ha.self_of_nhds hy₀.2
  replace hc := hc.self_of_nhds hz₀
  exact ⟨a, ha, c, hc, tendsto_mvfderiv_toChart_comp_flow_comp_unstableFrame hφp hf₀ hy₀.1
    ((hX₁.mem_linearForwardTimes φb).1 ha).1 hw hwu,
    eventually_forall_linearFlow_mem_target_of_broken hφb hf₁ hy₀.2 ha hz₀ hc hw hz⟩

/-- *Comparison maps of a pair near a configuration broken at the target.* Let {lean}`y₀` be a point
of $`W^u_{X_0}(p) \cap W^s_{X_1}(b)` and {lean}`z₀` a point of $`W^u_{X_1}(b) \cap W^s_{X_1}(r)`, on
a trajectory of {lean}`X₁` from {lean}`b` to {lean}`r`. Let
$`w_n \in W^u_{X_0}(p) \cap W^s_{X_1}(r)` tend to {lean}`y₀`, and $`T_n \to \infty` with
$`\Psi_{T_n} w_n \to z_0` for the flow $`\Psi` of {lean}`X₁`. Then the comparison maps
$`C_{pr}(w_n)` tend to

$`\operatorname{snd} \circ C_{br}(z_0) \circ C_{pb}(y_0)`,

the normal coordinates of $`W^s_{X_1}(r)` along the unstable frame of $`W^u_{X_1}(b)` at {lean}`z₀`,
after the comparison map of the point {lean}`y₀`. -/
theorem tendsto_pairComparison_of_targetBroken (hf₀ : IsMorse 𝓘(ℝ, E) f₀)
    (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ hX₀.pairComparison hX₁ φp φr (w n)) l
      (𝓝 ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((hX₁.trajectoryComparison φb φr z₀).comp (hX₀.pairComparison hX₁ φp φb y₀)))) := by
  -- The orbits of `wₙ` cross the chart `φb` linearly, and the dual λ-lemma for the normal
  -- coordinates of `W^s_{X₁}(r)` near `b` applies to the unstable frame of `W^u_{X₀}(p)`.
  obtain ⟨a, ha, c, hc, hL, hcross⟩ := exists_linearTimes_of_targetBroken hφp hφb hf₀ hf₁ hy₀
    hz₀.1 hw (hwl.mono fun _ hn ↦ hn.1) hz
  have hlim := tendsto_stableNormal_comp_of_broken hφb hφr ha hc hz₀.2 hw
    (hwl.mono fun _ hn ↦ hn.2) hL hT hcross hz
  have hG : (ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp (hX₀.pairComparison hX₁ φp φb y₀)) =
      (hX₁.stableNormal φr z₀).comp ((hX₁.unstableFrame φb z₀).comp
        ((hX₁.stableNormal φb y₀).comp (hX₀.unstableFrame φp y₀))) := by
    ext v : 1
    simp
  rw [hG]
  refine hlim.congr fun n ↦ ?_
  ext v : 1
  rw [ContinuousLinearMap.comp_apply, pairComparison_apply]

omit hφr in
/-- *Derivatives along the unstable frame near a configuration broken at the target (the λ-lemma on
frames).* Let {lean}`y₀` be a point of $`W^u_{X_0}(p) \cap W^s_{X_1}(b)` and {lean}`z₀` a point of
$`W^u_{X_1}(b)`. Let $`w_n \in W^u_{X_0}(p)` tend to {lean}`y₀`, and $`T_n \to \infty` with
$`\Psi_{T_n} w_n \to z_0` for the flow $`\Psi` of {lean}`X₁`. Then for every function {lean}`g`
which is $`C^1` at {lean}`z₀`, the derivatives of $`g \circ \Psi_{T_n}` at $`w_n` along the unstable
frame of $`W^u_{X_0}(p)`, rescaled by $`e^{-T_n}`, tend to

$`dg_{z_0} \circ F_b(z_0) \circ C_{pb}(y_0)`,

the derivative of {lean}`g` along the unstable frame of $`W^u_{X_1}(b)` at {lean}`z₀`, after the
comparison map of the point {lean}`y₀`. -/
theorem tendsto_exp_smul_mvfderiv_comp_flow_comp_unstableFrame_of_targetBroken
    (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : M → F} {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b) (hz₀ : z₀ ∈ hX₁.flow.unstableSet b)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 g z₀) {ι : Type*} {l : Filter ι} {w : ι → M}
    {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀)) (hwu : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p)
    (hT : Tendsto T l atTop) (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀)) :
    Tendsto (fun n ↦ Real.exp (-T n) •
        (mvfderiv 𝓘(ℝ, E) (g ∘ hX₁.flow (T n)) (w n)).comp (hX₀.unstableFrame φp (w n))) l
      (𝓝 ((mvfderiv 𝓘(ℝ, E) g z₀).comp
        ((hX₁.unstableFrame φb z₀).comp (hX₀.pairComparison hX₁ φp φb y₀)))) := by
  obtain ⟨a, ha, c, hc, hL, hcross⟩ := exists_linearTimes_of_targetBroken hφp hφb hf₀ hf₁ hy₀
    hz₀ hw hwu hz
  have hC : (hX₁.stableNormal φb y₀).comp (hX₀.unstableFrame φp y₀) =
      hX₀.pairComparison hX₁ φp φb y₀ := by
    ext v : 1
    rw [ContinuousLinearMap.comp_apply, pairComparison_apply]
  rw [← hC]
  exact hX₁.tendsto_exp_smul_mvfderiv_comp_flow_comp hφb ha hc hg hw hL hT hcross hz

/-! ### The orientation of the limiting kernel -/

section Orientation

variable {y₀ z₀ : M}

/-- *The limit at a configuration broken at the target is onto.* For a Morse–Smale {lean}`X₁`
forming a Morse–Smale pair with {lean}`X₀`, and
$`\operatorname{ind}(p) = \operatorname{ind}(b) = \operatorname{ind}(r) + 1`, at points {lean}`y₀`
of $`W^u_{X_0}(p) \cap W^s_{X_1}(b)` and {lean}`z₀` of a trajectory of {lean}`X₁` from {lean}`b` to
{lean}`r`, the map $`\operatorname{snd} \circ C_{br}(z_0) \circ C_{pb}(y_0)` is onto. -/
theorem surjective_snd_comp_trajectoryComparison_comp_pairComparison (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r) :
    Surjective ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp (hX₀.pairComparison hX₁ φp φb y₀))) :=
  Prod.snd_surjective.comp ((bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hz₀).2.comp
    (bijective_pairComparison hφp hφb h hf₀ hpb hy₀).2)

/-- *The orientation at a configuration broken at the target.* Let {lean}`X₁` be Morse–Smale,
forming a Morse–Smale pair with {lean}`X₀`, and {lean}`p`, {lean}`b`, {lean}`r` critical points with
$`\operatorname{ind}(p) = \operatorname{ind}(b)` and
$`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`, with orientations {lean}`op`, {lean}`ob`,
{name}`or` of their unstable manifolds. Let {lean}`y₀` be a point of
$`W^u_{X_0}(p) \cap W^s_{X_1}(b)` and {lean}`z₀` a point of a trajectory of {lean}`X₁` from
{lean}`b` to {lean}`r`. Orient the kernel of the limit
$`G = \operatorname{snd} \circ C_{br}(z_0) \circ C_{pb}(y_0)` of the comparison maps
({name}`TauCeti.IsAdaptedPseudoGradient.tendsto_pairComparison_of_targetBroken`) from {lean}`op` and
{name}`or`, subspace first, as {name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`
orients the intersections. Then a vector $`v` spanning this kernel is positive exactly when
$`\varepsilon(y_0) \varepsilon(z_0) df_1 (F_b (C_{pb}(y_0) v)) > 0`, where $`\varepsilon(y_0)` is
the sign of the point, $`\varepsilon(z_0)` the sign of the trajectory, and $`F_b` the unstable frame
of $`W^u_{X_1}(b)` at {lean}`z₀`. -/
theorem basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp
        (hX₀.pairComparison hX₁ φp φb y₀))).toLinearMap)) :
    e.orientation = Orientation.shortExactLeft (Submodule.injective_subtype _)
        (LinearMap.exact_subtype_ker_map _)
        (surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁ hpb
          hbr hy₀ hz₀)
        (finrank_ker_of_surjective
          (surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁
            hpb hbr hy₀ hz₀) (by omega))
        φr.finrank_negativeWeight_fun
        (Orientation.reindex ℝ _ (finCongr (by omega)) op) or ↔
      0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
        mvfderiv 𝓘(ℝ, E) f₁ z₀
          (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ (e 0))) := by
  have hA := bijective_pairComparison hφp hφb h hf₀ hpb hy₀
  have hB := bijective_trajectoryComparison hφb hφr h₁ hf₁ hbr hz₀
  obtain ⟨u₁, hu₁, h₁'⟩ := exists_pairSign_eq_and_map_eq (op := op) (oq := ob) (hpq := hpb) hA
  obtain ⟨u₂, hu₂, h₂'⟩ := exists_trajectorySign_eq_and_map_eq (op := ob) (oq := or) (hpq := hbr) hB
  -- The composite `C_{br}(z₀) ∘ C_{pb}(y₀)` carries `op`, with the index recast to `1 + ind r`, to
  -- the product of the two signs times the orientation `[ℝ][or]` of `ℝ × Vr`.
  have hC : Orientation.map _ ((LinearEquiv.ofBijective _ hA).trans (LinearEquiv.ofBijective _ hB))
      (Orientation.reindex ℝ _ (finCongr (by omega)) op) =
      Units.map (Int.castRingHom ℝ).toMonoidHom (u₁ * u₂) •
        (Basis.singleton (Fin 1) ℝ).orientation.prod or (finrank_self ℝ)
          φr.finrank_negativeWeight_fun := by
    simp [Orientation.map_trans, Orientation.map_reindex, h₁', Orientation.reindex_units_smul,
      Orientation.map_units_smul, h₂', MorseChart.trajectoryTargetOrientation_def, smul_smul]
  rw [Orientation.basis_orientation_eq_shortExactLeft_ker_snd_comp_iff _
    (fun _ ↦ by simp [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]) _ _ _ _ _
    hC, hu₁, hu₂]
  simp

/-- *The orientation of the intersection near a configuration broken at the target.* Let {lean}`X₁`
be Morse–Smale, forming a Morse–Smale pair with {lean}`X₀`, and {lean}`p`, {lean}`b`, {lean}`r`
critical points with $`\operatorname{ind}(p) = \operatorname{ind}(b)` and
$`\operatorname{ind}(b) = \operatorname{ind}(r) + 1`, so that $`W^u_{X_0}(p) \cap W^s_{X_1}(r)` is
one-dimensional, oriented by {name}`TauCeti.IsAdaptedPseudoGradient.pairIntersectionOrientation`.
Let {lean}`y₀` be a point of $`W^u_{X_0}(p) \cap W^s_{X_1}(b)`, {lean}`z₀` a point of a trajectory
of {lean}`X₁` from {lean}`b` to {lean}`r`, and $`w_n \in W^u_{X_0}(p) \cap W^s_{X_1}(r)` points
tending to {lean}`y₀` with $`\Psi_{T_n} w_n \to z_0` for times $`T_n \to \infty` and the flow
$`\Psi` of {lean}`X₁`. Let $`v_n \in V_p` tend to a vector $`v_0` spanning the kernel of the limit
$`\operatorname{snd} \circ C_{br}(z_0) \circ C_{pb}(y_0)`. Then eventually, whenever $`v_n` spans
the tangent line of the intersection at $`w_n`, read through the unstable frame, it is positive for
the orientation of the intersection exactly when
$`\varepsilon(y_0) \varepsilon(z_0) df_1 (F_b (C_{pb}(y_0) v_0)) > 0`, where $`\varepsilon(y_0)` is
the sign of the point, $`\varepsilon(z_0)` that of the trajectory and $`F_b` the unstable frame of
$`W^u_{X_1}(b)` at {lean}`z₀`. -/
theorem eventually_pairIntersectionOrientation_eq_iff_of_targetBroken (h₁ : hX₁.IsMorseSmale)
    (h : IsMorseSmalePair hX₀ hX₁) (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁)
    (hpb : manifoldMorseIndex 𝓘(ℝ, E) f₀ p = manifoldMorseIndex 𝓘(ℝ, E) f₁ b)
    (hbr : manifoldMorseIndex 𝓘(ℝ, E) f₁ b = manifoldMorseIndex 𝓘(ℝ, E) f₁ r + 1)
    (hy₀ : y₀ ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet b)
    (hz₀ : z₀ ∈ hX₁.flow.unstableSet b ∩ hX₁.flow.stableSet r)
    (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₀ p)))
    (ob : Orientation ℝ ({i // φb.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ b)))
    (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f₁ r)))
    (e₀ : Basis (Fin 1) ℝ (LinearMap.ker ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((hX₁.trajectoryComparison φb φr z₀).comp
        (hX₀.pairComparison hX₁ φp φb y₀))).toLinearMap))
    {ι : Type*} {l : Filter ι} {w : ι → M} {T : ι → ℝ} (hw : Tendsto w l (𝓝 y₀))
    (hwl : ∀ᶠ n in l, w n ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet r) (hT : Tendsto T l atTop)
    (hz : Tendsto (fun n ↦ hX₁.flow (T n) (w n)) l (𝓝 z₀))
    {v : ι → Fin 1 → {i // φp.weight i < 0} → ℝ}
    (hv : Tendsto v l (𝓝 fun i ↦ (e₀ i : {i // φp.weight i < 0} → ℝ))) :
    ∀ᶠ n in l, ∀ (hC : Surjective (hX₀.pairComparison hX₁ φp φr (w n)))
      (e : Basis (Fin 1) ℝ (LinearMap.ker (hX₀.pairComparison hX₁ φp φr (w n)).toLinearMap)),
      (∀ i, (e i : {i // φp.weight i < 0} → ℝ) = v n i) →
      (hX₀.pairIntersectionOrientation hX₁ φp φr op or (by omega) (w n) hC = e.orientation ↔
        0 < (hX₀.pairSign hX₁ φp φb op ob hpb y₀ * hX₁.trajectorySign φb φr ob or hbr z₀ : ℝ) *
          mvfderiv 𝓘(ℝ, E) f₁ z₀
            (hX₁.unstableFrame φb z₀ (hX₀.pairComparison hX₁ φp φb y₀ (e₀ 0)))) := by
  -- The kernel orientations along the convergent comparison maps are read off the limit, which
  -- `basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken` computes.
  filter_upwards [Orientation.eventually_orientation_eq_shortExactLeft_iff_of_tendsto
    (tendsto_pairComparison_of_targetBroken hφp hφb hφr hf₀ hf₁ hy₀ hz₀ hw hwl hT hz)
    (surjective_snd_comp_trajectoryComparison_comp_pairComparison hφp hφb hφr h₁ h hf₀ hf₁ hpb hbr
      hy₀ hz₀) e₀ hv φr.finrank_negativeWeight_fun
    (Orientation.reindex ℝ _ (finCongr (by omega)) op) or] with n hn hC e he
  rw [eq_comm, pairIntersectionOrientation_def]
  exact (hn hC (finrank_ker_pairComparison hC (by omega)) e he).trans
    (basis_orientation_eq_shortExactLeft_ker_iff_of_targetBroken hφp hφb hφr h₁ h hf₀ hf₁ hpb hbr
      hy₀ hz₀ op ob or e₀)

end Orientation

end IsAdaptedPseudoGradient

end TauCeti
